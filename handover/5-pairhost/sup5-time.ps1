$S='SCRATCH'
$old='REPO/src/Targets/Spirv/Model/host/target/release/spvhost.exe'
Set-Location "$S/win"
$t=Get-Date; $bad=0
foreach ($d in 'Intel','NVIDIA') { bun ../time.ts $d "$S/spvhost-new.exe" $old "$S/win/.cache/$d" 40; if ($LASTEXITCODE) { $bad=1 } }
"took $((Get-Date)-$t)"
exit $bad
