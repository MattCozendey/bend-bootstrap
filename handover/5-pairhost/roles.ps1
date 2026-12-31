. "$PSScriptRoot/copy.ps1"; Set-Location "$S/roles"; $env:REACH='1'; $env:UNCHECKED='1'
foreach ($k in 'wasm','spirv') { bun tools/compile.ts "scratch/$k.bend" "scratch/$k.book"; if ($LASTEXITCODE) { exit 1 }
  bun -e "import { runModule } from './src/Shared/shared.ts'; runModule('bin/seed.wasm','scratch/$k.book','scratch/$k.wasm')"; if ($LASTEXITCODE) { exit 1 } }
$bad=0; foreach ($d in 'wasm','Intel','NVIDIA') { "== $d"; bun scratch/trial.ts $d; if ($LASTEXITCODE) { $bad=1 } }
exit $bad
