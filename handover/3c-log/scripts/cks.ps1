# As ck.ps1, in a small slot (1200 MB). usage: cks.ps1 NAME LIST [TIMEOUT]
param([string]$Name,[string]$List,[int]$Time=120)
$d='WSL_WORKTREE/.cache/merge'
& "$PSScriptRoot/job.ps1" -Name $Name -Command "CHK_TIMEOUT=$Time bash $d/chkset.sh $d/$List" -Small
