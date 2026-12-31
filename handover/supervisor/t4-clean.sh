# usage: source t4-clean.sh COMMIT [PRIOR]. A clean git archive of COMMIT for track 4, with the Lean build of PRIOR
# (else of the baseline main) to start from. Lake rebuilds what differs.
repo=REPOS/bend-bootstrap; M=$repo/.cache/merge
base=/var/tmp/bbmerge-0-ms1UghDv
run="$(mktemp -d /var/tmp/bbmerge-t4-XXXXXXXX)"
git --git-dir="$repo/.git" archive "$1" -- src tools bin frozen lakefile.lean lean-toolchain lake-manifest.json package.json tsconfig.json bun.lock | tar -x -C "$run"
want="$(git --git-dir="$repo/.git" rev-parse "$1:bend")"; have="$(git -C "$repo/bend" rev-parse HEAD)"
[ "$want" = "$have" ] || { echo "submodule $have is not $want"; exit 9; }
cp -a "$base/bend" "$run/bend"; cmp "$run/bend/bend2/bendtt.lean" "$repo/bend/bend2/bendtt.lean"
cp -a "${2:-$base}/.lake" "$run/.lake"; ln -s "$repo/node_modules" "$run/node_modules"
mkdir -p "$run/.cache/merge"; echo "$run" > "$M/t4-path"; cd "$run"; echo "clean git archive $(git --git-dir="$repo/.git" rev-parse "$1") in $run"
