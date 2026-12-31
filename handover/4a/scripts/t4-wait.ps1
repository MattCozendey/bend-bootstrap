param([string]$Name,[string]$Command,[string]$Mode="",[double]$MinFree=6.3)
# waits for memory and for its slots, then runs run.ps1; waits again when another job took the slot first
$need = @{ '' = 0; Light = 1; Double = 2; Small = 1 }[$Mode]
$names = if ($Mode -eq 'Small') { 0..2 | % { "small.lock.$_" } } else { 0..3 | % { "heavy.lock.$_" } }
while ($true) {
  $ok = (Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB -ge $MinFree
  if ($ok -and $Mode) { try { $f=[IO.File]::Open("$PSScriptRoot\heavy.lock",'Open',$(if($Mode){'Read'}else{'ReadWrite'}),$(if($Mode){'Read'}else{'None'})); $f.Dispose() } catch { $ok=$false } }
  if ($ok -and $need) {
    $free = 0
    foreach ($n in $names) { try { $f=[IO.File]::Open("$PSScriptRoot\$n",'OpenOrCreate','ReadWrite','Read'); $f.Dispose(); $free++ } catch {} }
    $ok = $free -ge $need
  }
  if ($ok) {
    $a = @{ Name = $Name; Command = $Command }; if ($Mode) { $a[$Mode] = $true }
    try { & "$PSScriptRoot\run.ps1" @a; exit $LASTEXITCODE } catch { if ("$_" -notmatch 'free|heavy.lock|being used|exclusive job|Try again') { throw } }
  }
  Start-Sleep -Seconds 10
}
