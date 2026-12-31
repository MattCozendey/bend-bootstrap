Set-Location $PSScriptRoot; $B='REPOS/bb-merge'; $R='src/Targets/Spirv/Model/host/target/release'
Copy-Item "$B/lanes-ready/$R/spvhost.exe" ./spvhost-lr.exe; Copy-Item "$B/5-pairhost/$R/spvhost.exe" ./spvhost-old.exe
$env:SPVHOST="$PSScriptRoot/spvhost-lr.exe"; $env:OLDHOST="$PSScriptRoot/spvhost-old.exe"
foreach ($d in 'NVIDIA','Intel') { bun times.ts $d quick }; exit 0
