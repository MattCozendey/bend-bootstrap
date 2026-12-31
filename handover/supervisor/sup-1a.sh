repo=REPOS/bend-bootstrap; c=594d45d16bf61b4fba0c325de085b9587f1fb045
run=$(mktemp -d /var/tmp/sup-1a-XXXXXX); cd "$run"
git --git-dir="$repo/.git" archive $c -- src tools bin frozen lakefile.lean lean-toolchain lake-manifest.json package.json tsconfig.json bun.lock | tar -x
ln -s "$repo/bend" bend; ln -s "$repo/node_modules" node_modules; mkdir -p .cache/merge
bad=0; n=0
for f in $(git --git-dir="$repo/.git" diff --name-only abf1eee5 $c -- '*.bend'); do
  n=$((n+1)); s=$(date +%s); o=$(bash tools/bend-synth/chk.sh "$f" 2>&1); r=$?
  echo "$r $(( $(date +%s)-s ))s $f | $(echo "$o" | tail -1 | cut -c1-140)"
  [ $r = 0 ] || { bad=$((bad+1)); echo "$o" | tail -8 | cut -c1-240; }
done
echo "SUPERVISOR 1a: $n files, $bad with failures"; rm -rf "$run"; [ $bad = 0 ]
