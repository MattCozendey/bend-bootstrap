# wck.sh TIMEOUT FILE... : checks files of the scratch copy
cd /tmp/walk_wasm; T=$1; shift; O=/tmp/wck_$$; mkdir -p $O
for f in "$@"; do (CHK_TIMEOUT=$T CHK_SLOTS=6 tools/bend-synth/chk.sh $f > $O/$(echo $f | tr / _).log 2>&1) & done; wait
for f in "$@"; do l=$O/$(echo $f | tr / _).log; echo "$(grep -oE 'DONE.*' $l || (echo 'NO RESULT:'; tail -${LT:-6} $l | cut -c1-${W:-500})) $f"; grep -A9 '==== FAIL' $l | cut -c1-${W:-500} | head -${N:-20}; done
