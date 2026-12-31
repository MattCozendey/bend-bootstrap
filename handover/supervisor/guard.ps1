param([Parameter(Mandatory)][string]$Commit)
# checks the whole book of a commit from a clean copy: emission, solver, routes. Log: guard<commit>.log
$d = $PSScriptRoot
$repo = '/mnt/c/' + ((Resolve-Path "$d/../..").Path.Substring(3) -replace '\\','/')
$bash = @'
run="$(mktemp -d /var/tmp/bbmerge-main-line-XXXXXXXX)"
repo=REPO
git --git-dir="$repo/.git" archive COMMIT -- src tools bin frozen lakefile.lean lean-toolchain lake-manifest.json package.json tsconfig.json bun.lock ':!src/Compiler/bench/real.ts' | tar -x -C "$run"
ln -s "$repo/bend" "$run/bend"
mkdir -p "$run/.cache/merge"
cd "$run"
echo "clean git archive COMMIT in $run"
/usr/bin/time -f "elapsed %e peak process %M KiB" env UNCHECKED=1 bun tools/compile.ts src/main.bend .cache/merge/whole.bendtt
wc -c .cache/merge/whole.bendtt
export LEAN_PATH=/var/tmp/bbmerge-0-ms1UghDv/.lake/build/lib/lean
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
export BOOK=.cache/merge/whole.bendtt
echo "Diagnosis only. No acceptance or verdict."
/usr/bin/time -f 'solver host elapsed %e s peak %M KiB' env FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm "$BOOK" .cache/merge/solver.bytes .cache/merge/solver.log
python3 "$repo/../bb-merge/1c/.cache/merge/asked907.py" .cache/merge/whole.bendtt .cache/merge/solver.log COMMIT
'@
$bash = $bash.Replace('REPO',$repo).Replace('COMMIT',$Commit).Replace("`r",'')
$end = (Get-Date).AddMinutes(40)
while ((Get-Date) -lt $end) {
  try { & "$d/run.ps1" -Name "guard$Commit" -Command $bash; exit $LASTEXITCODE }
  catch { if ("$_" -notmatch 'being used|below 6 GiB|cannot access') { throw }; Start-Sleep -Seconds 4 }
}
throw 'The PC did not become free in 40 minutes'
