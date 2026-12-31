# usage: t4-old.sh FILE..: checks the scratch files of old-texts/ in the clean archive of t4-path, by chk.sh
M=REPOS/bend-bootstrap/.cache/merge; cd "$(cat $M/t4-path)"
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
mkdir -p .cache/merge/old-texts; cp $M/old-texts/*.bend .cache/merge/old-texts/
for f in "$@"; do echo "== $f"; CHK_DIR=/tmp/bend-chk-t4 bash tools/bend-synth/chk.sh ".cache/merge/old-texts/$f.bend" 2>&1 | cut -c1-1800 | tail -${TAIL:-60}; done
