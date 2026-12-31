. "$PSScriptRoot/copy.ps1"; Set-Location "$S/win"; $env:SPVHOST="$W/src/Targets/Spirv/Model/host/target/release/spvhost.exe"
bun src/Targets/Pair/tests/raw.ts; $bad=$LASTEXITCODE
foreach ($d in 'Intel','NVIDIA') { $env:SPV_DEVICE=$d; bun src/Targets/Pair/tests/gate.ts "$S/win/.cache/pair-$d" 7; if ($LASTEXITCODE) { $bad=1 } }
exit $bad
