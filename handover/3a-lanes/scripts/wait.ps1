# waits for a free slot of run.ps1, then runs it. -Mode Small | Light | Double | Heavy
param([string]$Name,[string]$Command,[string]$Mode='Small')
$root='REPOS\bend-bootstrap\.cache\merge'
[Environment]::CurrentDirectory=(Get-Location).Path
$args2=@{Name=$Name;Command=$Command}
if ($Mode -ne 'Heavy') { $args2[$Mode]=$true }
for ($n=0; $n -lt 2400; $n++) {
  try { & "$root\run.ps1" @args2; exit $LASTEXITCODE }
  catch {
    $m="$_"
    if ($m -notmatch 'being used by another|free .* slots|below 6|exclusive job waits') { Write-Output $m; exit 90 }
    if ($n % 30 -eq 0) { Write-Output "waiting: $m" }
    Start-Sleep -Seconds 5
  }
}
exit 91
