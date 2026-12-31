$S='HOME/AppData/Local/Temp/claude/s/891024423579/scratchpad'; $W='REPOS/bb-merge/5-pairhost'
& "$S/pbuild.ps1"; if ($LASTEXITCODE) { exit 1 }
New-Item -ItemType Directory -Force "$S/win/src/Targets/Pair/Model","$S/win/src/Targets/Wasm/Model","$S/win/src/Targets/Spirv/Model" | Out-Null
foreach ($f in 'Pair/Model/machine.ts','Wasm/Model/host.ts','Wasm/Model/thread.ts','Spirv/Model/host.ts','shared/tests/gates.ts') { Copy-Item "$W/src/Targets/$f" "$S/win/src/Targets/$f" }
Copy-Item "$W/src/Targets/Spirv/Model/host/target/release/spvmachine.dll" "$S/spvmachine.dll"
$env:SPVMACHINE="$S/spvmachine.dll"; $bad=0
foreach ($d in 'Intel','NVIDIA') { bun "$S/machines.ts" $d; if ($LASTEXITCODE) { $bad=1 } }
exit $bad
