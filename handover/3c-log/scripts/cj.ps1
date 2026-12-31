param([string]$Name,[string]$Roots)
& "$PSScriptRoot/job.ps1" -Name $Name -Command "bash WSL_WORKTREE/.cache/merge/comp.sh $Roots" -Light
