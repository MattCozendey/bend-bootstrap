param([string]$Name,[string]$Command,[switch]$Light,[switch]$Double,[switch]$Small)
$ErrorActionPreference='Stop'
if ($Small -and ($Light -or $Double)) { throw 'Use -Small on its own.' }
if ($Double) { $Light=$true }
$retry = $false
while ($true) {
$shared = $Light -or $Small
$counter = [Diagnostics.PerformanceCounter]::new('Memory','Available Bytes')
$free = $counter.NextValue()
if ($retry -and $free -lt 6GB) { $counter.Dispose(); Start-Sleep -Seconds 3; continue }
if ($free -lt 6GB) { throw "Windows free $free below 6 GiB" }
$unit = "bbmerge-$([guid]::NewGuid().ToString('N'))"
$log = Join-Path $PSScriptRoot "$Name.log"
$lockPath = Join-Path $PSScriptRoot 'heavy.lock'
$lightSlots = 0..3 | ForEach-Object { "$lockPath.$_" }
$smallSlots = 0..2 | ForEach-Object { Join-Path $PSScriptRoot "small.lock.$_" }
$candidates = if ($Small) { $smallSlots } else { $lightSlots }
$limit = if ($Small) { '1200M' } elseif (!$shared) { '11500M' } elseif ($Double) { '5200M' } else { '3400M' }
$needed = if ($Double) { 2 } else { 1 }
$slots = [Collections.Generic.List[IO.FileStream]]::new()
$gate = [Threading.Mutex]::new($false,'Local\bend-bootstrap-merge-slots')
function Enter-MergeSlots {
  try { [void]$gate.WaitOne() } catch [Threading.AbandonedMutexException] {}
}
function Test-NewestMergeJob {
  if (!$shared) { return $true }
  Enter-MergeSlots
  try {
    foreach ($path in ($lightSlots + $smallSlots)) {
      if (!(Test-Path -LiteralPath $path)) { continue }
      try {
        $unused=[IO.File]::Open($path,'Open','ReadWrite','None')
        $unused.Dispose()
        continue
      } catch [IO.IOException] {}
      $reader=[IO.StreamReader]::new([IO.File]::Open($path,'Open','Read','ReadWrite'))
      try { $started=$reader.ReadLine() } finally { $reader.Dispose() }
      if ($started -and [long]$started -gt $stamp) { return $false }
    }
    return $true
  } finally { $gate.ReleaseMutex() }
}
$handle = $null
$wanted = Join-Path $PSScriptRoot 'heavy.wanted'
try {
  # an exclusive job that waits goes first: no new shared job starts while its request is fresh
  if ($shared -and (Test-Path -LiteralPath $wanted) -and ([datetime]::UtcNow - [IO.File]::GetLastWriteTimeUtc($wanted)).TotalSeconds -lt 60) {
    if (!$retry) { throw 'An exclusive job waits for the PC. Try again in a moment.' }
    Start-Sleep -Seconds 2
    continue
  }
  try {
    $handle = if ($shared) { [io.file]::Open($lockPath,'Open','Read','Read') } else { [io.file]::Open($lockPath,'OpenOrCreate','ReadWrite','None') }
  } catch [IO.IOException] {
    if (!$shared) { Set-Content -LiteralPath $wanted -Value $Name -ErrorAction SilentlyContinue }
    if (!$retry) { throw }
    Start-Sleep -Seconds 2
    continue
  }
  if (!$shared) { Remove-Item -LiteralPath $wanted -ErrorAction SilentlyContinue }
  if ($shared) {
    Enter-MergeSlots
    try {
      foreach ($path in $candidates) {
        try { $slots.Add([IO.File]::Open($path,'OpenOrCreate','ReadWrite','Read')) } catch [IO.IOException] {}
        if ($slots.Count -eq $needed) { break }
      }
      if (!$retry -and $slots.Count -ne $needed) { throw "Need $needed free $limit slots" }
    } finally { $gate.ReleaseMutex() }
    if ($slots.Count -ne $needed) { Start-Sleep -Seconds 2; continue }
  }
  $exec = [Diagnostics.ProcessStartInfo]::new('wsl.exe')
  $exec.UseShellExecute=$false
  $exec.CreateNoWindow=$true
  $file = 'REPOS/bend-bootstrap/.cache/merge/' + $Name + '.log'
  $bash = @'
exec >>LOGPATH 2>&1
set -euo pipefail
export CHK_SLOTS=7 CHK_MAXRSS=RSS_LIMIT BUN_JSC_forceRAMSize=BUN_LIMIT LEAN_NUM_THREADS=2
printf "start %s\n" "$(date -Is)"
trap 'code=$?; cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"; if [ "$code" != 0 ]; then grep "^oom_kill " "$cg/memory.events" || true; fi; echo "exit $code at $(date -Is)"; cat "$cg/memory.peak" || true' EXIT
'@
  $bash = $bash.Replace('LOGPATH',$file) + "`n" + $Command
  $rss = if ($Small) { '1070000' } elseif ($Light -and !$Double) { '3100000' } else { '5000000' }
  $ram = if ($Small) { '960000000' } elseif ($Light -and !$Double) { '2900000000' } else { '5000000000' }
  $bash = $bash.Replace('RSS_LIMIT',$rss).Replace('BUN_LIMIT',$ram)
  $argv = @('-e','bash','-lc','exec systemd-run --user --scope --quiet --unit="$1" -p "MemoryMax=$2" -p MemorySwapMax=0 bash -c "$3"','run',$unit,$limit,$bash.Replace("`r",''))
  foreach ($a in $argv) { $exec.ArgumentList.Add($a) }
  $details = "Windows free $free B. $unit $limit. $(Get-Location). $Command"
  if ($retry) { Add-Content -LiteralPath $log -Value $details } else { Set-Content -LiteralPath $log -Value $details }
  Write-Output $details
  Enter-MergeSlots
  try {
    if ($counter.NextValue() -lt 6GB) { throw 'Windows free below 6 GiB' }
    $stamp = [datetime]::UtcNow.Ticks
    foreach ($slot in $slots) {
      $slot.SetLength(0)
      $slot.Write([Text.Encoding]::ASCII.GetBytes([string]$stamp))
      $slot.Flush()
    }
    $p = [Diagnostics.Process]::Start($exec)
  } finally { $gate.ReleaseMutex() }
  $stopped = $false
  while (!$p.WaitForExit(400)) {
    if (($counter.NextValue() -lt 4GB -and (Test-NewestMergeJob)) -or (Test-Path -LiteralPath "$log.stop")) {
      $stopped = $true
      Write-Output "Watchdog stopping $unit.scope"
      wsl.exe -e bash -lc 'systemctl --user stop "$1.scope"' stop $unit
      $p.WaitForExit()
      break
    }
  }
  Get-Content -LiteralPath $log -Tail 22
  $code = $p.ExitCode
  if (!$Small -or $stopped) { exit $code }
  $outOfMemory = $code -eq 137 -or (Select-String -LiteralPath $log -Pattern '^oom_kill [1-9]|^CHK.SH: KILLED \(RSS' -Quiet)
  if (!$outOfMemory) { exit $code }
  $message = 'SMALL memory limit reached (1200M scope or RSS guard). No proof verdict. Retrying the same command with -Light.'
  Add-Content -LiteralPath $log -Value $message
  Write-Output $message
  $Small = $false
  $Light = $true
  $retry = $true
} finally {
  Enter-MergeSlots
  try { foreach ($slot in $slots) { $slot.Dispose() } } finally { $gate.ReleaseMutex(); $gate.Dispose() }
  if ($null -ne $handle) { $handle.Dispose() }
  $counter.Dispose()
}
}
