#!/bin/sh
# Makes the work folder that the development scripts of the supersolver expect, on a new
# machine. The scripts under tools/solver-dev/scratchpad were written in one session and name
# that session's scratch folder by its full path, so this script copies them there, and then
# makes what is too large to keep in the repository: the books of Bend's five checker
# benchmarks, a book for each one-def text, and the session module.
#
#   sh tools/solver-dev/setup.sh
#
# It needs bun, and Lean only for the reference writer (TODO.md, "How to build, check and measure").
# SOLVER_SCRATCH names another folder, to try this script only: the scripts keep the full path.
set -e
REPO=$(cd "$(dirname "$0")/../.." && pwd)
S=${SOLVER_SCRATCH:-/tmp/claude-0/s/032191005486/scratchpad}
W=$S/work
mkdir -p "$S"
cp -R "$REPO/tools/solver-dev/scratchpad/." "$S/"
chmod +x "$W"/*.sh
cd "$REPO"
for b in defs_12800 generics_3200 proofs_3200 compute_1600 trees_400; do
  [ -f "$W/$b.book" ] && continue
  bun bend/bend2/main.ts "bend/bench/checker/$b/main.bend" -o "$W/$b.bendtt" > /dev/null
  "$W/book.sh" "$W/$b.bendtt" "$W/$b.book"
done
for t in "$W"/laws/*.bendtt "$W"/edits/*.bendtt "$S"/nbe/edits/*.bendtt "$S"/nbe/hand.bendtt "$S"/speed2/two/*.bendtt "$S"/compute2/*/*.bendtt "$S"/compute3/*/*.bendtt; do
  [ -f "$t" ] || continue
  [ -f "${t%.bendtt}.book" ] || "$W/book.sh" "$t" "${t%.bendtt}.book"
done
"$W/fast.sh" now
echo "the session module is $W/now.wasm; try:"
echo "  bun src/Solver/scripts/drive.ts $W/now.wasm B:$W/laws/laws.book C F:$W/laws/hole.law__add__zero__right.book"
