param([string]$Name,[string]$File)
# The exclusive slot of run.ps1 for a Windows job: same locks, gate, stamp, start and stop limits, and 3400M for the whole job.
$ErrorActionPreference='Stop'
$M='REPO/.cache/merge'
$counter=[Diagnostics.PerformanceCounter]::new('Memory','Available Bytes')
if ($counter.NextValue() -lt 6GB) { throw 'Windows free below 6 GiB' }
$log="$M/$Name.log"
$gate=[Threading.Mutex]::new($false,'Local\bend-bootstrap-merge-slots')
function Enter-Slots { try { [void]$gate.WaitOne() } catch [Threading.AbandonedMutexException] {} }
Add-Type -TypeDefinition @'
using System; using System.Runtime.InteropServices;
public static class Sup5Job {
  [DllImport("kernel32")] public static extern IntPtr CreateJobObjectW(IntPtr a,IntPtr n);
  [DllImport("kernel32")] public static extern bool SetInformationJobObject(IntPtr j,int k,byte[] d,uint b);
  [DllImport("kernel32")] public static extern bool QueryInformationJobObject(IntPtr j,int k,[Out]byte[] d,uint b,IntPtr s);
  [DllImport("kernel32")] public static extern bool AssignProcessToJobObject(IntPtr j,IntPtr p);
  [DllImport("kernel32")] public static extern bool TerminateJobObject(IntPtr j,uint c);
}
'@
$wanted="$M/heavy.wanted"
try { $heavy=[IO.File]::Open("$M/heavy.lock",'OpenOrCreate','ReadWrite','None') } catch [IO.IOException] { Set-Content -LiteralPath $wanted -Value $Name -ErrorAction SilentlyContinue; throw }
Remove-Item -LiteralPath $wanted -ErrorAction SilentlyContinue
$slot=$null; $code=1
try {
  Enter-Slots
  try { foreach ($k in 0..3) { try { $slot=[IO.File]::Open("$M/heavy.lock.$k",'OpenOrCreate','ReadWrite','Read'); break } catch [IO.IOException] {} } } finally { $gate.ReleaseMutex() }
  if ($null -eq $slot) { throw 'Need 1 free light slot' }
  $job=[Sup5Job]::CreateJobObjectW(0,0); $info=[byte[]]::new(144)
  [BitConverter]::GetBytes([int]0x2200).CopyTo($info,16); [BitConverter]::GetBytes([long]3400MB).CopyTo($info,120)
  if (![Sup5Job]::SetInformationJobObject($job,9,$info,144)) { throw 'no job limit' }
  $start=[Diagnostics.ProcessStartInfo]::new('pwsh.exe'); $start.UseShellExecute=$false; $start.CreateNoWindow=$true; $start.RedirectStandardInput=$true
  foreach ($x in '-NoProfile','-Command',"if ([Console]::ReadLine() -ne 'run') { exit 1 }; & '$File' *> '$log'; exit `$LASTEXITCODE") { $start.ArgumentList.Add($x) }
  Enter-Slots
  try {
    if ($counter.NextValue() -lt 6GB) { throw 'Windows free below 6 GiB' }
    $slot.SetLength(0); $slot.Write([Text.Encoding]::ASCII.GetBytes([string][datetime]::UtcNow.Ticks)); $slot.Flush()
    $p=[Diagnostics.Process]::Start($start)
  } finally { $gate.ReleaseMutex() }
  if (![Sup5Job]::AssignProcessToJobObject($job,$p.Handle)) { $p.StandardInput.Close(); throw 'no job' }
  $p.StandardInput.WriteLine('run'); $p.StandardInput.Close()
  while (!$p.WaitForExit(400)) { if ($counter.NextValue() -lt 4GB -or (Test-Path "$log.stop")) { [void][Sup5Job]::TerminateJobObject($job,137); $p.WaitForExit() } }
  [void][Sup5Job]::QueryInformationJobObject($job,9,$info,144,0); $code=$p.ExitCode
  Add-Content $log "exit $code, peak $([BitConverter]::ToUInt64($info,136)) bytes"
} finally { if ($slot) { $slot.Dispose() }; $heavy.Dispose(); $gate.Dispose(); $counter.Dispose() }
exit $code
