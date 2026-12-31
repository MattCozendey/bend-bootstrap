Set-Location $PSScriptRoot; $bad=0; $t0=Get-Date
Copy-Item REPOS/bb-merge/lanes-ready/src/Targets/Spirv/Model/host/target/release/spvmachine.dll ./spvmachine-lr.dll; $env:SPVMACHINE="$PSScriptRoot/spvmachine-lr.dll"
foreach ($d in 'Intel','NVIDIA') { bun free.ts $d; if ($LASTEXITCODE) { $bad=1 }
  foreach ($k in 1..10) { $w=[Diagnostics.Stopwatch]::StartNew(); $o=bun free.ts $d $k; "$d exit of the process during a build $k ($(if ($k % 2) {'stopped'} else {'not stopped'})): code $LASTEXITCODE, $($w.ElapsedMilliseconds) ms, $o"; if ($LASTEXITCODE) { $bad=1 } } }
Get-WinEvent -FilterHashtable @{LogName='Application';Id=1000;StartTime=$t0} -ErrorAction SilentlyContinue | ? { $_.Message -match 'bun|spvhost' } | % { "crash report: " + ($_.Message.Split("`n")[0..3] -join ' ') }
exit $bad
