$env:CARGO_BUILD_JOBS='2'; Set-Location $PSScriptRoot
cargo build --release --manifest-path probe/Cargo.toml 2>&1 | Select-String -NotMatch Compiling
bun probe.ts; exit $LASTEXITCODE
