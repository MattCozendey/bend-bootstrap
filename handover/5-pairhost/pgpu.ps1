$S='SCRATCH'
$new="$S/spvhost-pair.exe"
Copy-Item TREES/5-pairhost/src/Targets/Spirv/Model/host/target/release/spvhost.exe $new
$old='REPO/src/Targets/Spirv/Model/host/target/release/spvhost.exe'
Set-Location "$S/win"
bun tools/compile.ts src/Targets/Spirv/tests/compile.bend .cache/spirv-compile.wasm
$bad=0
foreach ($d in 'Intel','NVIDIA') {
  bun ../gpu.ts $d $new $old "$S/win/.cache/$d"; if ($LASTEXITCODE) { $bad=1 }
  $env:SPVHOST=$new; $env:SPV_DEVICE=$d
  bun src/Targets/Spirv/tests/compare.ts "$S/win/.cache/cmp-$d"; if ($LASTEXITCODE) { $bad=1 }
}
"tool " + (Get-FileHash $new).Hash.Substring(0,16)
exit $bad
