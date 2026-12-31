$T="SCRATCH/readytree/win"; Set-Location $T; $env:SPVMACHINE="SCRATCH/readytree/spvmachine.dll"; $env:SPVHOST="SCRATCH/readytree/spvhost.exe"
bun ../gpu.ts Intel $env:SPVHOST 'REPO/src/Targets/Spirv/Model/host/target/release/spvhost.exe' "$T/.cache/Intel" | Select-String 'checks|FAIL'; $r=$LASTEXITCODE
"tool " + (Get-FileHash $env:SPVHOST).Hash.Substring(0,16); exit $r
