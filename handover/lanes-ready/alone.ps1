Set-Location $PSScriptRoot; $R='src/Targets/Spirv/Model/host/target/release'; $B='REPOS/bb-merge'
Copy-Item "$B/lanes-ready/$R/spvhost.exe" ./spvhost-lr.exe; Copy-Item "$B/5-pairhost/$R/spvhost.exe" ./spvhost-old.exe
Copy-Item "$B/lanes-ready/$R/spvmachine.dll" ./spvmachine-lr.dll; Copy-Item "$B/5-pairhost/$R/spvmachine.dll" ./spvmachine-old.dll
$env:SPVHOST="$PSScriptRoot/spvhost-lr.exe"; $env:OLDHOST="$PSScriptRoot/spvhost-old.exe"
foreach ($d in 'NVIDIA','Intel') { bun times.ts $d }
foreach ($d in 'NVIDIA','Intel') { foreach ($x in @('old','warm'),@('lr','warm'),@('old','warm'),@('lr','warm'),@('old','done'),@('lr','done'),@('old','busy'),@('lr','busy'),@('lr','stop')) { $env:WHICH=$x[0]; $env:SPVMACHINE="$PSScriptRoot/spvmachine-$($x[0]).dll"; bun leak.ts $d $x[1] | Select-String -NotMatch 'one machine open' } }
exit 0
