# A copy of the worktree in WSL with the bend of the main checkout. The worktree has an empty bend.
set -euo pipefail
repo=REPOS/bend-bootstrap
M=$repo/.cache/merge
run=/var/tmp/sup3b-parts
mkdir -p "$run/.cache/merge"
rsync -a --delete src tools bin "$run/"
cp package.json tsconfig.json bun.lock "$run/"
ln -sfn "$repo/bend" "$run/bend"
ln -sfn "$repo/node_modules" "$run/node_modules"
cd "$run"
