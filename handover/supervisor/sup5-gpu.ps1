$S='HOME/AppData/Local/Temp/claude/s/891024423579/scratchpad'
$new="$S/spvhost-new.exe"
Copy-Item REPOS/bb-merge/5-gates/src/Targets/Spirv/Model/host/target/release/spvhost.exe $new
$old='REPOS/bend-bootstrap/src/Targets/Spirv/Model/host/target/release/spvhost.exe'
Set-Location "$S/win"
bun tools/compile.ts src/Targets/Spirv/tests/compile.bend .cache/spirv-compile.wasm
$bad=0
foreach ($d in 'Intel','NVIDIA') {
  bun ../gpu.ts $d $new $old "$S/win/.cache/$d"; if ($LASTEXITCODE) { $bad=1 }
  $env:SPVHOST=$new; $env:SPV_DEVICE=$d
  bun src/Targets/Spirv/tests/compare.ts "$S/win/.cache/cmp-$d"; if ($LASTEXITCODE) { $bad=1 }
}
exit $bad
