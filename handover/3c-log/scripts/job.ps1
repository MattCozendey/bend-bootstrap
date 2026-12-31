# Run one job through run.ps1, waiting while a slot, the exclusive lock or memory is not free.
param([string]$Name,[string]$Command,[switch]$Light,[switch]$Small,[switch]$Double)
$root='MAIN/.cache/merge'
Set-Location (Join-Path $PSScriptRoot '../..')
$arg=@{Name=$Name;Command=$Command}
if($Light){$arg.Light=$true}; if($Small){$arg.Small=$true}; if($Double){$arg.Double=$true}
for($i=0;$i -lt 2000;$i++){
  try { & "$root/run.ps1" @arg; exit $LASTEXITCODE }
  catch { if("$_" -notmatch 'being used by another|slots|below 6|exclusive job waits'){ throw }; Start-Sleep -Seconds 10 }
}
