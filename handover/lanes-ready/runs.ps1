Set-Location $PSScriptRoot; $bad=0
Copy-Item REPOS/bb-merge/lanes-ready/src/Targets/Spirv/Model/host/target/release/spvhost.exe ./spvhost-lr.exe; $env:SPVHOST="$PSScriptRoot/spvhost-lr.exe"
foreach ($d in 'Intel','NVIDIA') { bun runs.ts $d; if ($LASTEXITCODE) { $bad=1 } }
Get-WinEvent -FilterHashtable @{LogName='Application';Id=1000;StartTime=(Get-Date).AddMinutes(-3)} -ErrorAction SilentlyContinue | ? { $_.Message -match 'spvhost' } | % { "crash report: " + $_.Message.Split("`n")[0..3] }
"tool " + (Get-FileHash ./spvhost-lr.exe).Hash.Substring(0,16); exit $bad
