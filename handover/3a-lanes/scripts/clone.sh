set -eu
repo=REPOS/bend-bootstrap
old=$(cat .cache/merge/path)
run=$(mktemp -d /var/tmp/bbmerge-3lanes-XXXXXXXX)
git --git-dir="$repo/.git" archive merge/3a-lanes -- src tools bin frozen lakefile.lean lean-toolchain lake-manifest.json package.json tsconfig.json bun.lock | tar -x -C "$run"
ln -s "$(readlink -f "$old/bend")" "$run/bend"
ln -s "$(readlink -f "$old/node_modules")" "$run/node_modules"
mkdir -p "$run/.cache/merge" "$run/.cache/lanes/lit"
echo "$run" > .cache/merge/path
echo "$old -> $run"
