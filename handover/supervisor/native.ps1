param([string]$Name,[string]$Command)
$ErrorActionPreference = 'Stop'
$counter = [Diagnostics.PerformanceCounter]::new('Memory','Available Bytes')
$log = Join-Path $PSScriptRoot "$Name.log"
if ($counter.NextValue() -lt 6GB) { throw "Windows free below 6 GiB" }
$lock = [io.file]::Open((Join-Path $PSScriptRoot 'heavy.lock'),'OpenOrCreate','ReadWrite','None')
try {
  Add-Type -TypeDefinition @'
using System;
using System.Runtime.InteropServices;
public static class MergeMemory {
  [DllImport("kernel32",SetLastError=true)] public static extern IntPtr CreateJobObjectW(IntPtr attributes,IntPtr name);
  [DllImport("kernel32",SetLastError=true)] public static extern bool SetInformationJobObject(IntPtr job,int kind,byte[] data,uint bytes);
  [DllImport("kernel32",SetLastError=true)] public static extern bool QueryInformationJobObject(IntPtr job,int kind,[Out]byte[] data,uint bytes,IntPtr size);
  [DllImport("kernel32",SetLastError=true)] public static extern bool AssignProcessToJobObject(IntPtr job,IntPtr proc);
  [DllImport("kernel32",SetLastError=true)] public static extern bool TerminateJobObject(IntPtr job,uint code);
  [DllImport("kernel32")] public static extern bool CloseHandle(IntPtr job);
}
'@
  $job = [MergeMemory]::CreateJobObjectW(0,0)
  $info = [byte[]]::new(144)
  [BitConverter]::GetBytes([int]0x2200).CopyTo($info,16)
  [BitConverter]::GetBytes([long]10GB).CopyTo($info,120)
  if (![MergeMemory]::SetInformationJobObject($job,9,$info,144)) { throw "Cannot set 10 GiB job limit" }
  $start = [Diagnostics.ProcessStartInfo]::new('pwsh.exe')
  $start.UseShellExecute=$false
  $start.CreateNoWindow=$true
  $start.RedirectStandardInput=$true
  $start.ArgumentList.Add('-NoProfile')
  $start.ArgumentList.Add('-Command')
  $start.ArgumentList.Add('if ([Console]::ReadLine() -ne "run") { exit 1 }; $ErrorActionPreference="Stop"; & {' + "`n" + $Command + "`n} *> '$log'; exit `$LASTEXITCODE")
  $free = $counter.NextValue()
  if ($free -lt 6GB) { throw 'Windows free below 6 GiB' }
  Write-Output "Windows free $free bytes. $Name at $(Get-Location) $Command"
  $proc = [Diagnostics.Process]::Start($start)
  if (![MergeMemory]::AssignProcessToJobObject($job,$proc.Handle)) { $proc.StandardInput.Close(); throw 'Windows denied job membership' }
  $proc.StandardInput.WriteLine('run')
  $proc.StandardInput.Close()
  while (!$proc.WaitForExit(400)) {
    if ($counter.NextValue() -lt 4GB -or (Test-Path -LiteralPath "$log.stop")) {
      [MergeMemory]::TerminateJobObject($job,137)
      $proc.WaitForExit()
      break
    }
  }
  if (![MergeMemory]::QueryInformationJobObject($job,9,$info,144,0)) { throw "Peak unavailable" }
  Add-Content -LiteralPath $log -Value "exit $($proc.ExitCode), peak $([BitConverter]::ToUInt64($info,136)) bytes, initial Windows free $free"
  Get-Content -LiteralPath $log -Tail 12
  exit $proc.ExitCode
} finally {
  if ($job) { [void][MergeMemory]::CloseHandle($job) }
  $lock.Dispose()
  $counter.Dispose()
}
