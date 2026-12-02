from __future__ import annotations

import hashlib
import io
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from yardbird_eval.aws_backend import (
    extract_capture_archive,
    read_user_data,
    refresh_aws_run,
)
from yardbird_eval.common import STATUS_COMPLETED, STATUS_RUNNING


class RefreshAwsRunTests(unittest.TestCase):
    def test_disk_snapshot_streams_capacity_and_inodes_to_run_prefix(self):
        script = read_user_data("matrix", "run", "bucket")
        function = script[script.index("record_disk_usage()"):script.index("(while true; do")]
        shell = """
df() { echo "sample $*"; }
aws() {
    [[ "$1 $2 $3" == 's3 cp -' ]] || return 1
    [[ "$4" =~ ^s3://bucket/benchmarks/run/disk-usage/[0-9]{8}T[0-9]{6}Z[.]txt$ ]] || return 1
    cat
}
""" + function + "\nrecord_disk_usage"
        output = subprocess.check_output(["bash", "-ec", shell], text=True)
        self.assertIn("sample -Pk / /home/ubuntu /tmp", output)
        self.assertIn("sample -Pi / /home/ubuntu /tmp", output)

    @patch("yardbird_eval.aws_backend.save_manifest")
    @patch("yardbird_eval.aws_backend.describe_instance_state", return_value="running")
    @patch("yardbird_eval.aws_backend.s3_object_exists")
    def test_worker_exit_publishes_failure_before_shutdown(self, exists, state, save):
        script = read_user_data("matrix", "run", "bucket")
        handlers = script.split("# Function to log and upload status to S3", 1)[1].split(
            'log_status "INFO" "Starting Yardbird benchmark setup"', 1
        )[0]
        with tempfile.TemporaryDirectory() as directory:
            check = subprocess.run(
                ["bash", "-c", """set -e
aws() { echo "$*" >> calls; }
shutdown() { echo shutdown >> calls; }
""" + handlers + "\nbash -c 'exit 17'"],
                cwd=directory,
            )
            self.assertEqual(check.returncode, 17)
            calls = (Path(directory) / "calls").read_text().splitlines()
        self.assertIn("s3://bucket/benchmarks/run/failure.txt", calls[0])
        self.assertIn("/user-data.log", calls[1])
        self.assertEqual(calls[-1], "shutdown")
        exists.side_effect = lambda bucket, key, region: any(
            f"s3://{bucket}/{key} " in call for call in calls
        )
        subrun = {"status": STATUS_RUNNING, "bucket": "bucket", "region": "us-east-2",
                  "s3_prefix": "benchmarks/run", "instance_id": "i-test"}
        manifest = {"subruns": [subrun], "status": STATUS_RUNNING}
        refresh_aws_run(manifest)
        self.assertEqual(manifest["progress"]["failed"], 1)
        self.assertEqual(subrun["status"], "FAILED")

    @patch("yardbird_eval.aws_backend.save_manifest")
    @patch("yardbird_eval.aws_backend.describe_instance_state", return_value=None)
    @patch("yardbird_eval.aws_backend.s3_object_exists", return_value=False)
    def test_completed_subrun_stays_completed_when_remote_resources_disappear(
        self,
        object_exists,
        describe_instance_state,
        save_manifest,
    ) -> None:
        completed_at = "2026-07-20T09:13:42-05:00"
        manifest = {
            "status": STATUS_COMPLETED,
            "completed_at": completed_at,
            "progress": {
                "completed": 1,
                "failed": 0,
                "running": 0,
                "total": 1,
            },
            "subruns": [
                {
                    "status": STATUS_COMPLETED,
                    "completed_at": completed_at,
                    "bucket": "yardbird-benchmarks",
                    "region": "us-east-2",
                    "s3_prefix": "benchmarks/deep-run",
                    "instance_id": "i-completed",
                }
            ],
        }

        refresh_aws_run(manifest)

        self.assertEqual(manifest["status"], STATUS_COMPLETED)
        self.assertEqual(manifest["subruns"][0]["status"], STATUS_COMPLETED)
        self.assertEqual(manifest["subruns"][0]["completed_at"], completed_at)
        self.assertEqual(
            manifest["progress"],
            {
                "completed": 1,
                "failed": 0,
                "running": 0,
                "total": 1,
            },
        )
        object_exists.assert_not_called()
        describe_instance_state.assert_not_called()
        save_manifest.assert_called_once_with(manifest)


class CaptureArchiveTests(unittest.TestCase):
    def test_cvc5_archive_must_match_digest_before_build(self):
        script = read_user_data("matrix", "run", "bucket", cvc5_deps_prefix="verified")
        helper = "cache_cvc5_archive() {" + script.split("cache_cvc5_archive() {", 1)[1].split(
            '\nif [ "$yardbird_features" = cvc5-backend ];', 1
        )[0]
        digest = hashlib.sha256(b"good").hexdigest()
        for cached, upstream, expected, fetch in [
            ("good", "unused", 0, False), ("bad", "good", 0, True), ("bad", "bad", 1, True)
        ]:
            with self.subTest(cached=cached, upstream=upstream), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                (root / "build/deps/src").mkdir(parents=True)
                (root / "cache").write_text(cached)
                (root / "upstream").write_text(upstream)
                result = subprocess.run(["bash", "-c", """set -e
CVC5_DIR=$PWD
aws() {
    if [[ "$3" == s3://bucket/verified/test.tar ]]; then cp cache "$4"
    else cp "$3" uploaded; fi
}
curl() { touch fetched; cp upstream "${!#}"; }
""" + helper + f"\ncache_cvc5_archive gmp test.tar {digest}"], cwd=root, capture_output=True)
                self.assertEqual(result.returncode, expected, result.stderr)
                self.assertEqual((root / "fetched").exists(), fetch)
                self.assertEqual((root / "uploaded").exists(), fetch and expected == 0)

    def test_worker_capture_switch_is_rendered_explicitly(self) -> None:
        ordinary = read_user_data("deep-concrete", "ordinary", "bucket")
        captured = read_user_data(
            "deep-concrete",
            "captured",
            "bucket",
            capture_solver_journals=True,
        )

        self.assertIn('if [ "false" = "true" ]; then', ordinary)
        self.assertIn('if [ "true" = "true" ]; then', captured)

    def test_benchmark_filters_are_rendered_as_worker_arguments(self) -> None:
        rendered = read_user_data(
            "deep-concrete",
            "filtered",
            "bucket",
            garden_args=[
                "--include",
                "examples/array/hard.vmt",
                "--limit",
                "1",
            ],
        )

        self.assertIn(
            "garden_args=(--include examples/array/hard.vmt --limit 1)",
            rendered,
        )

    def test_worker_updates_main_and_uses_the_selected_repository_config(self) -> None:
        rendered = read_user_data(
            "protocols",
            "latest-main",
            "bucket",
            benchmark_config_path="garden/new_benchmarks_aws_config.yaml",
        )

        self.assertIn("git checkout main", rendered)
        self.assertIn("git pull --ff-only origin main", rendered)
        self.assertIn(
            "benchmark_config_path=garden/new_benchmarks_aws_config.yaml",
            rendered,
        )
        self.assertIn('--config "$benchmark_config_path"', rendered)
        self.assertNotIn("git checkout --detach", rendered)

    def test_capture_archive_is_extracted_under_matrix_root(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            archive_path = root / "captures.tar.gz"
            payload = b"(check-sat)\n"
            with tarfile.open(archive_path, "w:gz") as archive:
                member = tarfile.TarInfo("0000/0007/solver-session.smt2")
                member.size = len(payload)
                archive.addfile(member, io.BytesIO(payload))

            capture_root = root / "captures" / "deep-abstract"
            extract_capture_archive(archive_path, capture_root)

            self.assertEqual(
                (capture_root / "0000" / "0007" / "solver-session.smt2").read_bytes(),
                payload,
            )

    def test_capture_archive_rejects_path_escape(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            archive_path = root / "captures.tar.gz"
            with tarfile.open(archive_path, "w:gz") as archive:
                member = tarfile.TarInfo("../escaped.smt2")
                member.size = 0
                archive.addfile(member, io.BytesIO())

            with self.assertRaisesRegex(RuntimeError, "escapes destination"):
                extract_capture_archive(archive_path, root / "captures")

    @patch("yardbird_eval.aws_backend.save_manifest")
    @patch("yardbird_eval.aws_backend.describe_instance_state", return_value=None)
    @patch("yardbird_eval.aws_backend.s3_object_exists", return_value=False)
    def test_downloaded_subrun_recovers_from_stale_running_status(
        self,
        object_exists,
        describe_instance_state,
        save_manifest,
    ) -> None:
        completed_at = "2026-07-20T09:13:42-05:00"
        manifest = {
            "status": STATUS_RUNNING,
            "completed_at": completed_at,
            "progress": {
                "completed": 0,
                "failed": 0,
                "running": 1,
                "total": 1,
            },
            "subruns": [
                {
                    "status": STATUS_RUNNING,
                    "completed_at": completed_at,
                    "downloaded_at": "2026-07-20T09:13:51-05:00",
                    "bucket": "yardbird-benchmarks",
                    "region": "us-east-2",
                    "s3_prefix": "benchmarks/deep-run",
                    "instance_id": "i-completed",
                }
            ],
        }

        refresh_aws_run(manifest)

        self.assertEqual(manifest["status"], STATUS_COMPLETED)
        self.assertEqual(manifest["subruns"][0]["status"], STATUS_COMPLETED)
        self.assertEqual(manifest["subruns"][0]["completed_at"], completed_at)
        self.assertEqual(manifest["progress"]["completed"], 1)
        self.assertEqual(manifest["progress"]["running"], 0)
        object_exists.assert_not_called()
        describe_instance_state.assert_not_called()
        save_manifest.assert_called_once_with(manifest)



class ApiCredentialTests(unittest.TestCase):
    def test_worker_contains_references_not_controller_secret_values(self):
        with patch.dict("os.environ", {"OPENAI_API_KEY": "controller-secret-do-not-copy"}):
            script = read_user_data("openai", "run", "bucket",
                api_key_parameters={"OPENAI_API_KEY": "/yardbird/openai", "JEV_API_KEY": "/yardbird/jev"},
                git_ref="abc123", region="us-west-2")
        self.assertNotIn("controller-secret-do-not-copy", script)
        self.assertIn("aws ssm get-parameter --name /yardbird/openai", script)
        self.assertIn("--with-decryption", script)
        self.assertIn("export OPENAI_API_KEY", script)
        self.assertNotIn("set -x", script)
        self.assertIn("git fetch origin abc123", script)
        self.assertIn("git checkout --detach FETCH_HEAD", script)
        self.assertIn("partial.json", script)
        self.assertIn("--guided-log-root", script)
        self.assertNotIn("${api_key_setup}", script)

    @patch("yardbird_eval.aws_backend.save_manifest")
    @patch("yardbird_eval.aws_backend.describe_instance_state", return_value="running")
    @patch("yardbird_eval.aws_backend.s3_object_exists", side_effect=lambda bucket, key, region: key.endswith("/results.json"))
    def test_new_worker_waits_for_completion_after_final_api_upload(self, exists, state, save):
        subrun = {"status": STATUS_RUNNING, "bucket": "bucket", "region": "us-east-2",
                  "s3_prefix": "run", "instance_id": "i-test",
                  "requires_completion_marker": True}
        manifest = {"subruns": [subrun], "status": STATUS_RUNNING}
        refresh_aws_run(manifest)
        self.assertEqual(subrun["status"], STATUS_RUNNING)

    @patch("yardbird_eval.aws_backend.save_manifest")
    @patch("yardbird_eval.aws_backend.run_command")
    def test_final_download_replaces_an_earlier_partial_snapshot(self, command, save):
        from yardbird_eval.aws_backend import download_aws_artifacts
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            raw = root / "results.json"
            raw.write_text('{"benchmarks": []}')
            subrun = {"status": STATUS_COMPLETED, "bucket": "bucket", "region": "us-east-2",
                      "s3_prefix": "run", "result_path": str(raw),
                      "download_dir": str(root / "downloads"), "benchmark_type": "openai"}
            def download(bucket, key, destination, region):
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_text("final")
            with patch("yardbird_eval.aws_backend.object_store_download", side_effect=download):
                download_aws_artifacts({"subruns": [subrun]})
            self.assertEqual(raw.read_text(), "final")
            self.assertIn("downloaded_at", subrun)

    def test_invalid_credential_names_and_refs_are_rejected(self):
        for parameters in [{"HOME": "/key"}, {"OPENAI_API_KEY": "secret; echo bad"}]:
            with self.assertRaises(ValueError):
                read_user_data("openai", "run", "bucket", api_key_parameters=parameters)

    @patch("yardbird_eval.aws_backend.save_manifest")
    @patch("yardbird_eval.aws_backend.run_command")
    @patch("yardbird_eval.aws_backend.s3_object_exists", return_value=True)
    def test_partial_sync_does_not_mark_completion(self, exists, command, save):
        from yardbird_eval.aws_backend import sync_partial_aws_artifacts
        with tempfile.TemporaryDirectory() as directory:
            subrun = {"status": STATUS_RUNNING, "bucket": "bucket", "region": "us-east-2",
                      "s3_prefix": "run", "result_path": str(Path(directory) / "results.json")}
            manifest = {"subruns": [subrun]}
            def download(bucket, key, destination, region):
                destination.write_text('{"benchmarks": []}')
            with patch("yardbird_eval.aws_backend.object_store_download", side_effect=download):
                sync_partial_aws_artifacts(manifest)
            self.assertEqual(subrun["status"], STATUS_RUNNING)
            self.assertNotIn("downloaded_at", subrun)
            self.assertIn("partial_synced_at", subrun)

if __name__ == "__main__":
    unittest.main()
