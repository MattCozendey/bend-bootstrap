source REPOS/bend-bootstrap/.cache/merge/coord-sync.sh
set +e
for f in $(cat REPOS/bend-bootstrap/.cache/merge/coord-one.txt); do echo "== $f"; CHK_DIR=/tmp/bend-chk-coord CHK_MINFREE=2000000 bash tools/bend-synth/chk.sh $f 2>&1 | grep -vE '^CHECK|^\$ ' | cut -c1-1500 | head -70; done
