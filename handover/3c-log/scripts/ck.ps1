# Check the files of one list. usage: ck.ps1 NAME LIST [TIMEOUT]
param([string]$Name,[string]$List,[int]$Time=300,[switch]$Double)
$d='WSL_WORKTREE/.cache/merge'
$c="CHK_TIMEOUT=$Time bash $d/chkset.sh $d/$List"
if($Double){ & "$PSScriptRoot/job.ps1" -Name $Name -Command $c -Double } else { & "$PSScriptRoot/job.ps1" -Name $Name -Command $c -Light }
