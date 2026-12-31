$env:CARGO_BUILD_JOBS='2'
cargo build --manifest-path REPOS/bb-merge/lanes-ready/src/Targets/Spirv/Model/host/Cargo.toml --release --locked
if (!$LASTEXITCODE) { Get-ChildItem REPOS/bb-merge/lanes-ready/src/Targets/Spirv/Model/host/target/release/spv* | Select-Object Name,Length }
exit $LASTEXITCODE
