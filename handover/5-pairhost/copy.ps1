$S='SCRATCH'; $W='TREES/5-pairhost'
foreach ($d in 'Pair','Wasm/Model','Spirv/Model','shared') { Get-ChildItem "$W/src/Targets/$d" -Recurse -File -Include *.ts,*.bend | ? { $_.FullName -cnotmatch '\\target\\' } | % { $to="$S/win/"+$_.FullName.Substring($W.Length+1); New-Item -ItemType Directory -Force (Split-Path $to) | Out-Null; Copy-Item $_.FullName $to } }
Copy-Item "$W/src/Targets/Spirv/Model/host/target/release/spvmachine.dll" "$S/spvmachine.dll"
$env:SPVMACHINE="$S/spvmachine.dll"
