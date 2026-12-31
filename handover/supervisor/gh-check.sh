#!/bin/bash
# usage: gh-check.sh TRACK COMMIT [JOIN]: checks the whole book of COMMIT on GitHub, on the branch checks/TRACK. With JOIN it is merged in first;
# when that conflicts, COMMIT is checked alone. Every track may run it, for checks/TRACK only.
# One at a time: it waits up to 3 minutes for another one.
set -eu
git() { command git -c submodule.recurse=false "$@"; }
t=$1; c=$2; j=${3:-}
[[ "$t" =~ ^[a-z0-9-]+$ ]] || { echo 'TRACK: small letters, digits and - only'; exit 1; }
L=REPOS/bend-bootstrap/.cache/merge/gh-check.lock
for k in $(seq 1 90); do mkdir "$L" 2>/dev/null && break; [ $k = 90 ] && { echo 'busy, try again'; exit 1; }; sleep 2; done
trap 'rmdir "$L"' EXIT
cd REPOS/bb-merge/checks
test -z "$(git status --porcelain)" || { echo "the worktree checks is not clean"; exit 1; }
git checkout -q --detach "$c"
if [ -n "$j" ]; then
  if git merge-tree --write-tree "$c" "$j" > /dev/null 2>&1; then git merge -q --no-edit "$j" > /dev/null; echo "with $j"; else echo "conflicts with $j, so alone"; fi
fi
w=checks/main-line; [ -n "${PARTS:-}" ] && w=checks-parts; [ -n "${LEAN:-}" ] && w=checks-lean   # one book; PARTS=1: four parts at the same time (on trial); LEAN=1: one book, the Lean build, its laws and the official WASM tests
git checkout -q $w -- .github/workflows/checks.yml; [ $w = checks-parts ] && git checkout -q $w -- .github/parts/parts.py
# files that src/main.bend does not reach would not be checked at all: import them in this check (NOADD=1: only name them)
b=$(git merge-base merge/main-line HEAD); git add -A src 2>/dev/null
python REPOS/bend-bootstrap/.cache/merge/gh-reach.py $b HEAD $([ -z "${NOADD:-}" ] && echo --add)
git add src/main.bend
git commit -qm "Check the whole book on the branches checks/**

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>"
n=$(git log -p --no-merges --format= HEAD --not --remotes=origin | grep -E '^\+' | grep -ciE 'users[/\\]+|@gmail|password *[=:]|BEGIN [A-Z ]*PRIVATE|gh[pousr]_[A-Za-z0-9]{20}|sk-[A-Za-z0-9]{20}' || true)
if [ "$n" != 0 ]; then echo "STOP: $n lines look private; nothing pushed"; git log -p --no-merges --format='== %h' HEAD --not --remotes=origin | grep -nE '^(== |diff --git|\+.*([Uu]sers[/\\]+mathe|@gmail))' | grep -B1 '^[0-9]*:+' | cut -c1-200 | head -20; exit 1; fi
git push -q -f origin "HEAD:refs/heads/checks/$t" 2>&1 | grep -iE 'error|reject' || true
echo "pushed $(git rev-parse --short HEAD) to checks/$t"
