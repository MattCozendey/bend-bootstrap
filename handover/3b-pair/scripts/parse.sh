# parse.sh PAIR FILE...: does our own parser read these files (with their imports)? PAIR: - or the overlay (pair7). In WSL.
wt=WORKTREES/3b-pair; bash $wt/.cache/merge/sync.sh || exit 1
run=$(cat $wt/.cache/merge/path); o=$1; shift
if [ $o != - ]; then rsync -a --delete $run/ $run-$o/ && rsync -rc $wt/.cache/merge/$o/src/ $run-$o/src/; run=$run-$o; fi
cd $run; ls bend/bend2/base.bend >/dev/null || exit 1
for f in "$@"; do
  r=src/zz.bend; { echo "import Base"; echo "import ./Targets/shared/proofs/reach.bend as ReachProof"; echo "import ./Targets/Pair/proofs/partner.bend as OfferProof"; echo "import ./${f#src/} as X"; } > $r
  echo "== $f"; UNCHECKED=1 timeout 300 bun tools/compile.ts $r /tmp/zz.bendtt 2>&1 | grep -v "^ *at \|^$\|^Bun" | tail -4 | cut -c1-300; ls -la /tmp/zz.bendtt 2>/dev/null | cut -c20-60; rm -f $r /tmp/zz.bendtt
done
