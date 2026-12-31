param([string]$Name,[string]$Command,[switch]$Light)
$ErrorActionPreference='Stop'
$counter = [Diagnostics.PerformanceCounter]::new('Memory','Available Bytes')
$free = $counter.NextValue()
if ($free -lt 6GB) { throw "Windows free $free below 6 GiB" }
$unit = "bbmerge-$([guid]::NewGuid().ToString('N'))"
$log = Join-Path $PSScriptRoot "$Name.log"
$lockPath = Join-Path $PSScriptRoot 'heavy.lock'
$limit = if ($Light) { '3400M' } else { '11500M' }
$handle = if ($Light) { [io.file]::Open($lockPath,'Open','Read','Read') } else { [io.file]::Open($lockPath,'OpenOrCreate','ReadWrite','None') }
try {
  if ($Light) {
    $slot = foreach ($index in 3,2,1,0) {
      try { [io.file]::Open("$lockPath.$index",'OpenOrCreate','ReadWrite','None'); break } catch [IO.IOException] {}
    }
    if (!$slot) { throw 'No light job slot available' }
  }
  $exec = [Diagnostics.ProcessStartInfo]::new('wsl.exe')
  $exec.UseShellExecute=$false
  $exec.CreateNoWindow=$true
  $file = 'REPOS/bend-bootstrap/.cache/merge/' + $Name + '.log'
  $bash = @'
exec >>LOGPATH 2>&1
set -euo pipefail
export CHK_SLOTS=2 CHK_MAXRSS=3200000 BUN_JSC_forceRAMSize=3200000000 LEAN_NUM_THREADS=2
printf "start %s\n" "$(date -Is)"
trap 'code=$?; echo "exit $code at $(date -Is)"; cat "/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak" || true' EXIT
'@
  $bash = $bash.Replace('LOGPATH',$file) + "`n" + $Command
  $argv = @('-e','bash','-lc','exec systemd-run --user --scope --quiet --unit="$1" -p "MemoryMax=$2" -p MemorySwapMax=0 bash -c "$3"','run',$unit,$limit,$bash.Replace("`r",''))
  foreach ($a in $argv) { $exec.ArgumentList.Add($a) }
  $details = "Windows free $free B. $unit $limit. $(Get-Location). $Command"
  Set-Content -LiteralPath $log -Value $details
  Write-Output $details
  $p = [Diagnostics.Process]::Start($exec)
  while (!$p.WaitForExit(400)) {
    if ($counter.NextValue() -lt 4GB -or (Test-Path -LiteralPath "$log.stop")) {
      Write-Output "Watchdog stopping $unit.scope"
      wsl.exe -e bash -lc 'systemctl --user stop "$1.scope"' stop $unit
      $p.WaitForExit()
      break
    }
  }
  Get-Content -LiteralPath $log -Tail 22
  exit $p.ExitCode
} finally {
  if ($slot) { $slot.Dispose() }
  $handle.Dispose()
  $counter.Dispose()
}
