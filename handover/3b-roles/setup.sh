set -euo pipefail
wt=WORKTREE_WSL
repo=REPO_WSL
old=$(cat LANES_WSL/.cache/merge/path)
run="$(mktemp -d /var/tmp/bbmerge-3b-roles-XXXXXXXX)"
echo "$run" > "$wt/.cache/merge/path"
git --git-dir="$repo/.git" archive merge/3b-roles -- src tools bin package.json tsconfig.json bun.lock ':!src/Compiler/bench/real.ts' | tar -x -C "$run"
rm -rf "$run/bend"; ln -s "$repo/bend" "$run/bend"
[ -e "$repo/node_modules" ] && ln -sfn "$repo/node_modules" "$run/node_modules" || true
mkdir -p "$run/.cache/merge" "$run/scratch"
echo "$run"; ls "$run"
