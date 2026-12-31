#!/bin/bash
# usage: gh-roots.sh TRACK COMMIT ROOT..   one job on GitHub for each ROOT (a .bend file): its book with all that it imports and the files that prove the laws in it, then our own solver over it.
# Pushes to checks/TRACK-roots only. Read it with: gh-result.sh TRACK-roots
set -e
t=$1; c=$2; shift 2; [[ "$t" =~ ^[a-z0-9-]+$ ]] || { echo 'TRACK: small letters, digits and - only'; exit 1; }
M=REPOS/bend-bootstrap/.cache/merge; L=$M/gh-check.lock
for k in $(seq 1 90); do mkdir "$L" 2>/dev/null && break; [ $k = 90 ] && { echo 'busy, try again'; exit 1; }; sleep 2; done; trap 'rmdir "$L"' EXIT
cd REPOS/bb-merge/checks
test -z "$(git status --porcelain --ignore-submodules=all)" || { echo "the worktree checks is not clean"; exit 1; }
git checkout -q --detach "$c"; mkdir -p .github/workflows .github/parts; cp $M/parts.py .github/parts/parts.py; list=$(printf '"%s", ' "$@"); list=${list%, }
cat > .github/workflows/checks.yml <<Y
# Only on the branches checks/**, never in a pull request: the book of single files through our own solver.
name: checks
on:
  push:
    branches: ["checks/**"]
concurrency:
  group: checks-\${{ github.ref }}
  cancel-in-progress: true
permissions:
  contents: read
jobs:
  root:
    runs-on: ubuntu-24.04
    timeout-minutes: 40
    strategy:
      fail-fast: false
      matrix:
        root: [$list]
    name: \${{ matrix.root }}
    steps:
      - uses: actions/checkout@v4
        with:
          submodules: true
      - uses: oven-sh/setup-bun@v2
        with:
          bun-version: 1.5.0
      - name: Check
        run: |
          mkdir -p work
          python3 .github/parts/parts.py --root "\${{ matrix.root }}"
          UNCHECKED=1 bun tools/compile.ts src/part.bend work/whole.bendtt && wc -c work/whole.bendtt
          FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm work/whole.bendtt work/solver.bytes work/solver.log > work/said.log 2>&1 || echo "the solver ended with \$?"
          grep -E 'NOT FOUND|the solver finds|rror' work/said.log | cut -c1-400 || tail -20 work/said.log
          read -r found all <<< "\$(grep -oE 'the solver finds [0-9]+ of [0-9]+' work/said.log | tail -1 | grep -oE '[0-9]+' | tr '\n' ' ')"
          test -n "\$all" && test "\$found" = "\$all"
Y
git add .github && git commit -qm "Check single files on the branches checks/**

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>"
n=$(git log -p --no-merges --format= HEAD --not --remotes=origin | grep -E '^\+' | grep -ciE 'users[/\\]+|@gmail|password *[=:]|BEGIN [A-Z ]*PRIVATE|gh[pousr]_[A-Za-z0-9]{20}|sk-[A-Za-z0-9]{20}' || true)
[ "$n" = 0 ] || { echo "STOP: $n lines look private; nothing pushed"; exit 1; }
git -c submodule.recurse=false push -qf origin HEAD:refs/heads/checks/$t-roots 2>&1 | grep -iE 'error|reject' || true; echo "pushed $(git rev-parse --short HEAD) to checks/$t-roots: $# jobs"
