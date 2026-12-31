$S='HOME/AppData/Local/Temp/claude/s/891024423579/scratchpad'
Copy-Item REPOS/bb-merge/5-gates/src/Targets/Spirv/tests/lanes.ts "$S/win/src/Targets/Spirv/tests/lanes.ts"
Set-Location "$S/win"
$env:SPVHOST="$S/spvhost-new.exe"; $env:SPV_DEVICE='NVIDIA'
$t=Get-Date
bun src/Targets/Spirv/tests/lanes.ts "$S/win/.cache/lanes" 7
$c=$LASTEXITCODE; "took $((Get-Date)-$t)"
exit $c
