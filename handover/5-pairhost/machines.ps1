. "$PSScriptRoot/copy.ps1"; $bad=0
foreach ($d in 'Intel','NVIDIA') { bun "$S/machines.ts" $d; if ($LASTEXITCODE) { $bad=1 } }
exit $bad
