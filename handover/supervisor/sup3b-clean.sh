# usage: source sup3b-clean.sh COMMIT. A clean git archive of it, like guard065d59b8
repo=REPOS/bend-bootstrap; M=$repo/.cache/merge
run="$(mktemp -d /var/tmp/sup3b-clean-XXXXXXXX)"
git --git-dir="$repo/.git" archive $1 -- src tools bin frozen lakefile.lean lean-toolchain lake-manifest.json package.json tsconfig.json bun.lock | tar -x -C "$run"
ln -s "$repo/bend" "$run/bend"; [ -e "$run/node_modules" ] || ln -s "$repo/node_modules" "$run/node_modules"
mkdir -p "$run/.cache/merge"; cd "$run"; echo "clean git archive $1 in $run"
