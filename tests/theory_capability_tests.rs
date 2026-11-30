//! Executable support claims: small VMT examples, checked in the actual CLI.
use std::{fs, process::Command};

const OWNERS: &[&str] = &["auto", "array", "quantifiers", "array,quantifiers", "none"];

fn example(name: &str) -> String {
    fs::read_to_string(format!(
        "{}/examples/theories/{name}.vmt",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap()
}

fn run(source: &str, theory: &str) -> std::process::Output {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("input.vmt");
    fs::write(&input, source).unwrap();
    Command::new(env!("CARGO_BIN_EXE_yardbird"))
        .arg("-f")
        .arg(input)
        .args([
            "--theory",
            theory,
            "-d",
            "2",
            "--wall-timeout-secs",
            "10",
            "--json-output",
        ])
        .output()
        .unwrap()
}

fn assert_result(source: &str, theory: &str, counterexample: bool) {
    let output = run(source, theory);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let result: serde_json::Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{theory}: {stderr}"));
    assert_eq!(
        output.status.success(),
        !counterexample,
        "{theory}: {stderr}\n{result}"
    );
    assert_eq!(
        result["counterexample"], counterexample,
        "{theory}: {stderr}"
    );
    assert_eq!(
        result["run_progress"]["deepest_completed_depth"],
        if counterexample { 0 } else { 1 },
        "{theory}: {result}"
    );
    if !counterexample {
        assert_eq!(result["run_progress"]["termination_reason"], "depth_limit");
        assert_eq!(result["unsat_events"].as_array().unwrap().len(), 2);
    }
}

#[test]
fn scalar_bitvectors_have_modular_arithmetic_and_wide_literals() {
    for theory in ["auto", "none"] {
        for name in [
            "bitvector_counter",
            "bitvector_wide_literals",
            "bitvector_operations",
        ] {
            assert_result(&example(name), theory, false);
        }
        assert_result(&example("bitvector_overflow"), theory, true);
    }
}

#[test]
fn bitvector_arrays_and_quantifiers_agree_across_ownership_choices() {
    let safe = example("bitvector_array");
    let unsafe_source = example("bitvector_array_counterexample");
    for theory in OWNERS {
        assert_result(&safe, theory, false);
        assert_result(&unsafe_source, theory, true);
    }
}

#[test]
fn german_array_qi_installs_constant_reads_at_both_property_clients() {
    let output = Command::new(env!("CARGO_BIN_EXE_yardbird"))
        .args([
            "-f",
            "examples/distributed_protocols/german/german.encoding.vmt",
            "--theory",
            "array",
            "--policy",
            "countermodel-guided",
            "--guidance-work",
            "16384",
            "--guidance-action-requirements",
            "always",
            "-d",
            "1",
            "--wall-timeout-secs",
            "10",
            "--track-instantiations",
            "--json-output",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(result["run_progress"]["termination_reason"], "depth_limit");
    let installed = result["indexed_instantiations"].as_array().unwrap();
    for witness in ["yardbird_herbrand_0@0", "yardbird_herbrand_1@0"] {
        let read = format!("(= (Read_client_Bool (ConstArr_client_Bool false) {witness}) false)");
        assert!(
            installed.iter().any(|instance| instance["term"] == read),
            "{read}"
        );
    }
}

#[test]
fn outer_witnesses_preserve_the_dependent_existential_at_each_bound() {
    // The response address must match each individual input address. A ground
    // read at that input also distinguishes the safe and unsafe transitions.
    let fixture = example("bitvector_array_counterexample");
    let exists = "(exists ((j (_ BitVec 8))) (= i j))";
    for (body, unsafe_at_one) in [
        (exists.to_owned(), false),
        (format!("(and (= (select a i) #x0000) {exists})"), true),
    ] {
        let property = format!("(forall ((i (_ BitVec 8))) {body})");
        let source = fixture.replace("(= (select a #x00) #x0000)", &property);
        for owner in ["none", "array"] {
            assert_result(&source, owner, unsafe_at_one);
        }
    }
}

#[test]
fn mixed_integer_bitvector_arrays_preserve_their_sorts() {
    for theory in OWNERS {
        assert_result(&example("mixed_integer_bitvector_array"), theory, false);
    }
}

#[test]
fn quantified_bitvector_counterexample_with_native_quantifiers() {
    for theory in ["none", "array"] {
        assert_result(
            &example("quantified_bitvector_counterexample"),
            theory,
            true,
        );
    }
}

#[test]
#[ignore = "known quantifier-refinement convergence limitation; see examples/theories/README.md"]
fn quantified_bitvector_counterexample_with_yardbird_quantifiers() {
    for theory in ["auto", "quantifiers"] {
        assert_result(
            &example("quantified_bitvector_counterexample"),
            theory,
            true,
        );
    }
}

#[cfg(feature = "cvc5-backend")]
fn cvc5_vmt(input: &std::path::Path, options: &[&str]) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_yardbird"))
        .args(["--solver", "cvc5", "--json-output"])
        .args(options)
        .arg("-f")
        .arg(input)
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&output.stderr)))
}

#[cfg(feature = "cvc5-backend")]
#[test]
fn cvc5_mbqi_handles_nested_paxos_arrays() {
    let fast_paxos = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/distributed_protocols/fast_paxos/fast_paxos.encoding.vmt");
    let result = cvc5_vmt(
        &fast_paxos,
        &[
            "-s",
            "concrete",
            "--property-check-mode",
            "assumptions",
            "-d",
            "2",
        ],
    );
    assert_eq!(
        result["run_progress"]["deepest_completed_depth"], 1,
        "{}",
        result["run_progress"]
    );
}

#[cfg(feature = "cvc5-backend")]
#[test]
fn cvc5_native_arrays_prepare_ticket_initializers_before_quantifier_lowering() {
    let ticket_lock = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/distributed_protocols/ticket_lock/ticket_lock.encoding.vmt");
    let result = cvc5_vmt(
        &ticket_lock,
        &[
            "--policy",
            "countermodel-guided",
            "--theory",
            "quantifiers",
            "-d",
            "1",
        ],
    );
    assert_eq!(
        result["run_progress"]["termination_reason"], "depth_limit",
        "{}",
        result["run_progress"]
    );
}

#[cfg(feature = "cvc5-backend")]
#[test]
fn cvc5_constant_array_writes_preserve_finite_index_domains() {
    let dir = tempfile::tempdir().unwrap();
    // The store can connect all-false to all-true exactly when the index
    // domain is a singleton. In particular, an infinite-domain assumption
    // would incorrectly prove the property in the first case.
    let fixture = "(declare-sort I 0)
        (declare-fun i () I) (declare-fun k () I)
        (declare-fun a () (Array I Bool)) (declare-fun b () (Array I Bool))
        (declare-fun x () Bool) (declare-fun xn () Bool)
        (define-fun .x () Bool (! x :next xn))
        (define-fun init () Bool (! (and DOMAIN (= a ((as const (Array I Bool)) false))
           (= b ((as const (Array I Bool)) true)) (= (store a i true) b)) :init true))
        (define-fun trans () Bool (! (= xn x) :trans true))
        (define-fun prop () Bool (! x :invar-property 0))";
    let input = dir.path().join("defaults.vmt");
    for (domain, expected) in [("true", "counterexample"), ("(not (= i k))", "depth_limit")] {
        fs::write(&input, fixture.replace("DOMAIN", domain)).unwrap();
        let result = cvc5_vmt(
            &input,
            &[
                "-s",
                "concrete",
                "--property-check-mode",
                "assumptions",
                "-d",
                "1",
            ],
        );
        assert_eq!(
            result["run_progress"]["termination_reason"], expected,
            "{}",
            result["run_progress"]
        );
    }
}
