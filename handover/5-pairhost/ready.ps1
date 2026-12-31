# all from the tree of merge/5-ready: build, machines, pair gate, and the 135 tool checks with compare.ts
$ErrorActionPreference='Continue'; $R='TREES/5-ready'; $T="SCRATCH/readytree/win"; $bad=0
$env:CARGO_BUILD_JOBS='2'; cargo build --manifest-path "$R/src/Targets/Spirv/Model/host/Cargo.toml" --release --locked 2>&1 | Select-Object -Last 1; if ($LASTEXITCODE) { exit 1 }
$bin="$R/src/Targets/Spirv/Model/host/target/release"; Copy-Item "$bin/spvmachine.dll" "SCRATCH/readytree/spvmachine.dll"; Copy-Item "$bin/spvhost.exe" "SCRATCH/readytree/spvhost.exe"
$env:SPVMACHINE="SCRATCH/readytree/spvmachine.dll"; $env:SPVHOST="SCRATCH/readytree/spvhost.exe"; $old='REPO/src/Targets/Spirv/Model/host/target/release/spvhost.exe'
Set-Location $T; New-Item -ItemType Directory -Force .cache | Out-Null; bun tools/compile.ts src/Targets/Spirv/tests/compile.bend .cache/spirv-compile.wasm
bun src/Targets/Pair/tests/raw.ts; if ($LASTEXITCODE) { $bad=1 }
foreach ($d in 'Intel','NVIDIA') { $env:SPV_DEVICE=$d
  bun ../gpu.ts $d $env:SPVHOST $old "$T/.cache/$d" | Select-String 'checks|FAIL'; if ($LASTEXITCODE) { $bad=1 }
  bun ../machines.ts $d | Select-String 'checks|FAIL'; if ($LASTEXITCODE) { $bad=1 }
  bun src/Targets/Pair/tests/gate.ts "$T/.cache/pair-$d" 7 | Select-String 'cases|FAIL'; if ($LASTEXITCODE) { $bad=1 }
  bun src/Targets/Spirv/tests/compare.ts "$T/.cache/cmp-$d"; if ($LASTEXITCODE) { $bad=1 } }
"tool " + (Get-FileHash $env:SPVHOST).Hash.Substring(0,16); exit $bad
