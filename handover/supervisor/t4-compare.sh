# usage: t4-compare.sh [BOOK]: compares the frozen laws and what they reach between main and BOOK (work/main.bendtt of the scratch folder)
set -euo pipefail
M=REPOS/bend-bootstrap/.cache/merge
cd "$(cat $M/t4-path)"
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
ulimit -s 1953125 || ulimit -s unlimited || true
export BUN_JSC_maxPerThreadStackUsage=800000000
mkdir -p .cache/merge
cp $M/t4-compare/index-book.ts $M/t4-to-book.ts .cache/merge/
bun .cache/merge/t4-to-book.ts "${1:-work/main.bendtt}" work/whole.book
bun .cache/merge/index-book.ts work/whole.book $M/t4-compare/new new $M/ci-milestones.txt
python3 $M/t4-compare/compare.py $M/t4-compare "$(git -C REPOS/bb-merge/4a rev-parse --short HEAD 2>/dev/null || echo c6b554f9)" "${1:-work/main.bendtt}"
