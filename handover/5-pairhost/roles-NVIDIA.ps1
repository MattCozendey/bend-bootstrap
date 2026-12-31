. "SCRATCH/copy.ps1"; Set-Location "SCRATCH/roles"; $bad=0
bun scratch/trial.ts NVIDIA; if ($LASTEXITCODE) { $bad=1 }
for ($k=0; $k -lt 2000; $k+=250) { bun scratch/trial.ts NVIDIA $k ($k+250) | Select-String 'random|WRONG|FAIL'; if ($LASTEXITCODE) { $bad=1 } }
exit $bad
