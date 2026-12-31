$G="$PSScriptRoot/gate"; $W='REPOS/bb-merge/lanes-ready/src/Targets/Spirv/Model/host/target/release'
Copy-Item "$W/spvhost.exe","$W/spvmachine.dll" $G; $env:SPVMACHINE="$G/spvmachine.dll"; $new="$G/spvhost.exe"
$old='REPO/src/Targets/Spirv/Model/host/target/release/spvhost.exe'
Set-Location "$G/win"; $bad=0
bun tools/compile.ts src/Targets/Spirv/tests/compile.bend .cache/spirv-compile.wasm
foreach ($d in 'Intel','NVIDIA') {
  bun ../gpu.ts $d $new $old "$G/win/.cache/$d"; if ($LASTEXITCODE) { $bad=1 }
  $env:SPVHOST=$new; $env:SPV_DEVICE=$d
  bun src/Targets/Spirv/tests/compare.ts "$G/win/.cache/cmp-$d"; if ($LASTEXITCODE) { $bad=1 }
}
foreach ($d in 'Intel','NVIDIA') { bun ../machines.ts $d; if ($LASTEXITCODE) { $bad=1 } }
bun src/Targets/Pair/tests/raw.ts; if ($LASTEXITCODE) { $bad=1 }
foreach ($d in 'Intel','NVIDIA') { $env:SPV_DEVICE=$d; bun src/Targets/Pair/tests/gate.ts "$G/win/.cache/pair-$d" 7; if ($LASTEXITCODE) { $bad=1 } }
"tool " + (Get-FileHash $new).Hash.Substring(0,16); exit $bad
