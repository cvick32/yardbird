#!/bin/bash
set -e
exec > >(tee /var/log/user-data.log) 2>&1

# Function to log and upload status to S3
log_status() {
    local status="$1"
    local message="$2"
    echo "[$status] $(date): $message"
    echo "[$status] $(date): $message" | aws s3 cp - s3://${s3_bucket_name}/benchmarks/${unique_benchmark_name}/status.log --region ${aws_region} || true
}

# Function to upload logs to S3
upload_logs() {
    aws s3 cp /var/log/user-data.log s3://${s3_bucket_name}/benchmarks/${unique_benchmark_name}/user-data.log --region ${aws_region} || true
}

# Capture failures from both the root setup and the nested ubuntu build shell.
finish_worker() {
    local exit_code=$?
    if [ "$exit_code" -ne 0 ]; then
        echo "Worker exited with status $exit_code at $(date -u)" |
            aws s3 cp - s3://${s3_bucket_name}/benchmarks/${unique_benchmark_name}/failure.txt --region ${aws_region} || true
    fi
    if [ -n "${disk_monitor_pid:-}" ]; then
        kill "$disk_monitor_pid" 2>/dev/null || true
        wait "$disk_monitor_pid" 2>/dev/null || true
    fi
    upload_logs
    shutdown -h now
}
trap finish_worker EXIT

log_status "INFO" "Starting Yardbird benchmark setup"

# Install dependencies
log_status "INFO" "Installing system dependencies"
apt-get update
if ! apt-get install -y git curl cmake m4 build-essential python3 python3-pip python3-venv python3-yaml awscli pkg-config libssl-dev libclang-dev software-properties-common openjdk-17-jre-headless; then
    log_status "ERROR" "Failed to install system dependencies"
    exit 1
fi

# Stream snapshots directly to S3 so diagnostics do not require free space
# on the root volume, or a responsive Garden results uploader.
record_disk_usage() {
    local timestamp
    timestamp=$(date -u +%Y%m%dT%H%M%SZ)
    {
        echo "UTC $timestamp"
        echo "Filesystem capacity (KiB)"
        df -Pk / /home/ubuntu /tmp
        echo "Filesystem inodes"
        df -Pi / /home/ubuntu /tmp
    } | aws s3 cp - "s3://${s3_bucket_name}/benchmarks/${unique_benchmark_name}/disk-usage/$timestamp.txt" \
        --region ${aws_region} --only-show-errors
}
(while true; do
    record_disk_usage || echo "Disk usage upload failed at $(date -u)"
    sleep 60
done) &
disk_monitor_pid=$!

# Z3 5.4.1 uses the C++20 <format> header, which is unavailable in the GCC 11
# toolchain shipped by Ubuntu 22.04. Install GCC 13 before compiling the
# vendored Z3 source selected in Cargo.toml.
log_status "INFO" "Installing GCC 13 for Z3 5.4.1"
if ! add-apt-repository -y ppa:ubuntu-toolchain-r/test || \
   ! apt-get update || \
   ! apt-get install -y gcc-13 g++-13; then
    log_status "ERROR" "Failed to install GCC 13"
    exit 1
fi

if ! printf '#include <format>\n' | g++-13 -std=c++20 -x c++ -fsyntax-only -; then
    log_status "ERROR" "GCC 13 does not provide the C++20 <format> header"
    exit 1
fi

# Setup ubuntu user environment first
log_status "INFO" "Setting up ubuntu user environment"
chown -R ubuntu:ubuntu /home/ubuntu

# Install Rust as ubuntu user
sudo -u ubuntu bash << 'EOF'
set -e

# Ubuntu 22.04's system CMake predates Z3's minimum of 3.26.
python3 -m pip install --user 'cmake==3.31.6'
export PATH="$HOME/.local/bin:$PATH"

# Force z3-sys/CMake to use a compiler with C++20 <format> support.
export CC=gcc-13
export CXX=g++-13
export AWS_DEFAULT_REGION=${aws_region}

# Function to log inside ubuntu user context
log_status() {
    local status="$1"
    local message="$2"
    echo "[$status] $(date): $message"
}

cd /home/ubuntu

# Install Rust as ubuntu user
log_status "INFO" "Installing Rust as ubuntu user"
if ! curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y; then
    log_status "ERROR" "Failed to install Rust"
    exit 1
fi

# Source cargo environment
source ~/.cargo/env

log_status "INFO" "Using $(${CXX} --version | head -n 1) to build vendored Z3"

# Clone repository
log_status "INFO" "Cloning yardbird repository"
if ! git clone https://github.com/cvick32/yardbird.git; then
    log_status "ERROR" "Failed to clone repository"
    exit 1
fi
cd yardbird

log_status "INFO" "Updating to the latest origin/main"
if ! git checkout main || ! git pull --ff-only origin main; then
    log_status "ERROR" "Failed to update to the latest origin/main"
    exit 1
fi

${pinned_checkout}

benchmark_config_path=${repository_benchmark_config}
if [ ! -f "$benchmark_config_path" ]; then
    log_status "ERROR" "Benchmark configuration not found: $benchmark_config_path"
    exit 1
fi

log_status "INFO" "Using Yardbird commit $(git rev-parse HEAD)"

# Read the checked-out matrix so pinned revisions use their own solver settings.
yardbird_features=$(python3 - "$benchmark_config_path" ${matrix_name} <<'PYTHON'
import sys
import yaml

with open(sys.argv[1]) as config:
    matrix = yaml.safe_load(config)["parameter_matrices"][sys.argv[2]]
if "cvc5" in matrix.get("solvers", []):
    print("cvc5-backend")
PYTHON
)
feature_args=()
if [ -n "$yardbird_features" ]; then
    feature_args=(--features "$yardbird_features")
fi
# cvc5-sys 0.6.1 builds cvc5 1.4.0 in CVC5_DIR/build. Seed the
# ExternalProject download directory so CMake reuses the hash-checked files.
cache_cvc5_archive() {
    local package=$1 archive=$2 digest=$3
    local dest="$CVC5_DIR/build/deps/src/$archive"
    local object="s3://${s3_bucket_name}/${cvc5_deps_prefix}/$archive"
    if aws s3 cp "$object" "$dest" --only-show-errors &&
        echo "$digest  $dest" | sha256sum -c -; then
        return 0
    fi
    curl --fail --location --retry 3 "https://ftp.gnu.org/gnu/$package/$archive" --output "$dest"
    echo "$digest  $dest" | sha256sum -c -
    aws s3 cp "$dest" "$object" --only-show-errors || log_status "WARN" "Could not cache $archive"
}

if [ "$yardbird_features" = cvc5-backend ]; then
    cvc5_binding=$(cargo tree --locked --features cvc5-backend -p yardbird --invert cvc5-sys --depth 0 --prefix none)
    if [ "$cvc5_binding" = "cvc5-sys v0.6.1" ]; then
        export CVC5_DIR=/home/ubuntu/cvc5-1.4.0
        git clone --depth 1 --branch cvc5-1.4.0 https://github.com/cvc5/cvc5.git "$CVC5_DIR"
        mkdir -p "$CVC5_DIR/build/deps/src"
        cache_cvc5_archive gmp gmp-6.3.0.tar.bz2 ac28211a7cfb609bae2e2c8d6058d66c8fe96434f740cf6fe2e47b000d1c20cb
        cache_cvc5_archive mpfr mpfr-4.2.2.tar.xz b67ba0383ef7e8a8563734e2e889ef5ec3c3b898a01d00fa0a6869ad81c6ce01
    fi
fi
log_status "INFO" "Building yardbird with features [$yardbird_features]"
if ! cargo build --release -p yardbird --no-default-features "${feature_args[@]}"; then
    log_status "ERROR" "Failed to build yardbird binary"
    exit 1
fi

log_status "INFO" "Building garden"
if ! cargo build --release -p garden --no-default-features; then
    log_status "ERROR" "Failed to build garden binary"
    exit 1
fi

# Verify garden binary exists
if [ ! -f "./target/release/garden" ]; then
    log_status "ERROR" "Garden binary not found after build"
    exit 1
fi
log_status "INFO" "Garden binary built successfully"

echo "$(cat "$benchmark_config_path")"

log_status "INFO" "Running benchmarks with garden"
capture_root="benchmark_captures_${unique_benchmark_name}"
capture_args=()
garden_args=(${garden_args})
if [ "${capture_solver_journals}" = "true" ]; then
    capture_args=(--profile --solver-capture-root "$capture_root")
    log_status "INFO" "Solver journal capture is enabled"
else
    log_status "INFO" "Solver journal capture is disabled"
fi
# Fetch API credentials through the instance role, after sudo changes user.
# Do not enable shell tracing here.
${api_key_setup}
api_root="benchmark_results_${unique_benchmark_name}.api"
mkdir -p "$api_root"
# Garden requires a fresh root; the sync process tolerates it not existing yet.
rmdir "$api_root"
sync_partial() {
    if [ -f "benchmark_results_${unique_benchmark_name}.json" ]; then
        aws s3 cp "benchmark_results_${unique_benchmark_name}.json" "s3://${s3_bucket_name}/benchmarks/${unique_benchmark_name}/partial.json" --only-show-errors || true
    fi
    if [ -d "$api_root" ]; then
        aws s3 sync "$api_root/" "s3://${s3_bucket_name}/benchmarks/${unique_benchmark_name}/api/" --only-show-errors || true
    fi
}
(while sleep 15; do sync_partial; done) &
sync_pid=$!
trap 'kill "$sync_pid" 2>/dev/null || true; sync_partial' EXIT
if ! ./target/release/garden \
    --config "$benchmark_config_path" \
    --matrix ${matrix_name} \
    --guided-log-root "$api_root" \
    --output benchmark_results_${unique_benchmark_name}.json \
    "${garden_args[@]}" \
    "${capture_args[@]}"; then
    log_status "ERROR" "Benchmark execution failed"
    exit 1
fi

# Verify benchmark results file exists
if [ ! -f "benchmark_results_${unique_benchmark_name}.json" ]; then
    log_status "ERROR" "Benchmark results file not found"
    exit 1
fi
log_status "INFO" "Benchmarks completed successfully"

# Upload results
log_status "INFO" "Uploading results to S3"
if ! aws s3 cp benchmark_results_${unique_benchmark_name}.json s3://${s3_bucket_name}/benchmarks/${unique_benchmark_name}/results.json --region ${aws_region}; then
    log_status "ERROR" "Failed to upload benchmark results"
    exit 1
fi
if [ "${capture_solver_journals}" = "true" ]; then
    # Preserve every solver journal, including incomplete captures from timed-out
    # benchmark processes. Archive the contents rather than the dynamic root name
    # so the controller can extract into its per-matrix capture directory.
    log_status "INFO" "Archiving solver captures"
    capture_archive="benchmark_captures_${unique_benchmark_name}.tar.gz"
    if ! tar -C "$capture_root" -czf "$capture_archive" .; then
        log_status "ERROR" "Failed to archive solver captures"
        exit 1
    fi
    if ! aws s3 cp "$capture_archive" s3://${s3_bucket_name}/benchmarks/${unique_benchmark_name}/captures.tar.gz --region ${aws_region}; then
        log_status "ERROR" "Failed to upload solver captures"
        exit 1
    fi
fi

if [ -d "$api_root" ]; then
    aws s3 sync "$api_root/" "s3://${s3_bucket_name}/benchmarks/${unique_benchmark_name}/api/" --only-show-errors
fi

# Mark completion
log_status "INFO" "Marking completion"
echo "Benchmark completed at $(date)" | aws s3 cp - s3://${s3_bucket_name}/benchmarks/${unique_benchmark_name}/completion.txt --region ${aws_region}

log_status "INFO" "Setup and benchmark complete"
EOF
