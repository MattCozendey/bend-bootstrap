# Judge one root file with our own solver. usage: sv.ps1 NAME ROOT.bend
param([string]$Name,[string]$Root)
$d='WSL_WORKTREE/.cache/merge'
& "$PSScriptRoot/job.ps1" -Name $Name -Command "bash $d/solve.sh $Root $Name" -Double
