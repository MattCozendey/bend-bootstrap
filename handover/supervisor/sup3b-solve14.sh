# sup3b-solve14.sh ROOT [compile|solve]: the book of M/sup3b-ROOT.bend with all that its imports hold, and our solver over each def
set -uo pipefail
M=REPOS/bend-bootstrap/.cache/merge
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
r=$1; b=.cache/merge/$r.bendtt
cp $M/sup3b-$r.bend src/$r.bend
rm -f $b
/usr/bin/time -f 'compile %e s peak %M KiB' env UNCHECKED=1 bun tools/compile.ts src/$r.bend $b 2>&1 | tail -30 | cut -c1-1500
rm -f src/$r.bend
[ -s $b ] || exit 1
ls -l $b; head -c 1500 $b; echo
grep -aoE 'Targets_2f_Pair_2f_Model_2f_proofs_2f_[A-Za-z0-9_.]+' $b | sort -u > $M/sup3b-$r.names; wc -l < $M/sup3b-$r.names
python3 REPOS/bb-merge/3c-log/.cache/merge/asked.py $b src $(cd src; ls Targets/Pair/Model/proofs/*.bend | grep -v pack) 2>&1 | tail -30 | cut -c1-300
[ "${2:-solve}" = compile ] && exit 0
/usr/bin/time -f 'solver %e s peak %M KiB' env FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm $b .cache/merge/$r.bytes .cache/merge/$r.slog 2>&1 | tail -60 | cut -c1-900
c=${PIPESTATUS[0]}; cp .cache/merge/$r.slog $M/sup3b-$r.slog; exit $c
