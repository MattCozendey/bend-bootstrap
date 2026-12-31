export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"; cd /var/tmp/bbmerge-fix9
set +e
export CHK_DIR=/tmp/bend-chk-$RANDOM
while [ $# -gt 0 ]; do echo "== $1 $2"; bash tools/bend-synth/chk.sh "$1" "$2" 2>&1 | grep -vE '^CHECK|^\$ ' | cut -c1-1300; shift 2; done
