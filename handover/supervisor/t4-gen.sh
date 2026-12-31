# usage: t4-gen.sh: in the scratch folder of t4-books.sh, with the src/ of worktree 4a: writes the Lean copies from ${BOOK_AT:-work/main.bendtt}
# (src/Program/Generated, then src/Joining/Generated), and copies them to worktree 4a
M=REPOS/bend-bootstrap/.cache/merge; W=REPOS/bb-merge/4a
cd "$(cat $M/t4-path)"
export BOOK_AT="${1:-work/main.bendtt}"
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.elan/bin:$PATH"
rsync -a --include='*/' --include='*.lean' --include='*.ts' --exclude='*' $W/src/ src/
OWN=$(bun $M/t4-own.ts src/Program/Generated/Program.lean); NEED=$(bun $M/t4-own.ts src/Program/Generated/Need.lean)
ST=Shared_2f_shared_3a_,Book_2f_impl_3a_,Eval_2f_impl_3a_,Program_2f_impl_3a_
for p in "Program programVersion $OWN" "Need needVersion $NEED"; do set -- $p
  BOOK=${BOOK_AT:-work/main.bendtt} NAME=$2 SOURCE=src/main.bend OUTPUT=src/Program/Generated/$1.lean ONLY=$3 STRIP=$ST lake lean src/Shared/scripts/Defs.lean -- --tstack=4194304
done
bun src/Joining/generate.ts ${BOOK_AT:-work/main.bendtt}
cp src/Program/Generated/*.lean $W/src/Program/Generated/; cp src/Joining/Generated/*.lean $W/src/Joining/Generated/
