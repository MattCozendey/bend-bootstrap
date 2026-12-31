Set-Location $PSScriptRoot; Copy-Item REPOS/bb-merge/lanes-ready/src/Targets/Spirv/Model/host/target/release/spvmachine.dll ./spvmachine-lr.dll
Copy-Item REPOS/bb-merge/5-pairhost/src/Targets/Spirv/Model/host/target/release/spvmachine.dll ./spvmachine-old.dll
foreach ($d in 'NVIDIA','Intel') { foreach ($x in @('old','echo'),@('lr','echo'),@('old','warm'),@('lr','warm'),@('old','done'),@('lr','done'),@('old','busy'),@('lr','busy'),@('lr','stop'),@('lr','stop')) { $env:WHICH=$x[0]; $env:SPVMACHINE="$PSScriptRoot/spvmachine-$($x[0]).dll"; bun leak.ts $d $x[1] | Select-String -NotMatch 'one machine open' } }
exit 0
