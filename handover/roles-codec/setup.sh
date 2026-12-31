set -euo pipefail
wt=/mnt/REPOS/bb-merge/roles-codec
repo=/mnt/REPOS/bend-bootstrap
old=$(cat /mnt/REPOS/bb-merge/3a-lanes/.cache/merge/path)
run="$(mktemp -d /var/tmp/bbmerge-roles-codec-XXXXXXXX)"
echo "$run" > "$wt/.cache/merge/path"
git --git-dir="$repo/.git" archive merge/roles-codec -- src tools bin package.json tsconfig.json bun.lock ':!src/Compiler/bench/real.ts' | tar -x -C "$run"
rm -rf "$run/bend"; ln -s "$repo/bend" "$run/bend"
[ -e "$repo/node_modules" ] && ln -sfn "$repo/node_modules" "$run/node_modules" || true
mkdir -p "$run/.cache/merge" "$run/scratch"
echo "$run"; ls "$run"
