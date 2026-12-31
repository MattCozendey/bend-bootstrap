# usage: t4-chk.sh COMMIT FILE[:REGEX]..: puts the src folder of COMMIT into the scratch archive of t4-path and checks these files by chk.sh.
# Prints for each file the failed lines and the last line.
M=REPOS/bend-bootstrap/.cache/merge; cd "$(cat $M/t4-path)"
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
rm -rf src; git --git-dir=REPOS/bend-bootstrap/.git archive "$1" -- src | tar -x || exit 9; echo "src of $(git --git-dir=REPOS/bend-bootstrap/.git rev-parse "$1")"; shift
for a in "$@"; do f="${a%%:*}"; r="${a#*:}"; [ "$r" = "$a" ] && r=""; s=$(date +%s)
  CHK_DIR=/tmp/bend-chk-t4 bash tools/bend-synth/chk.sh "$f" $r > /tmp/t4chk.out 2>&1; e=$?
  echo "== $f exit $e $(( $(date +%s)-s ))s "; grep -vE '^CHECK|^\$ ' /tmp/t4chk.out | cut -c1-1500 | tail -25
done
