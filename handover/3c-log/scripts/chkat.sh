#!/bin/bash
# Check files of one commit in a clean copy. usage: chkat.sh REV LISTFILE
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"; base="$(cat "$dir/lawspath")"; run="/var/tmp/bbmerge-3cl-at-$1"
if [ ! -d "$run/src" ]; then mkdir -p "$run"; rsync -a --exclude src --exclude .lake --exclude .cache --exclude 'zz*' "$base/" "$run/"; tar -xf "$dir/at-$1.tar" -C "$run"; fi
cd "$run"; bad=0
while read -r f re; do echo "== $f $re"; o="$(bash tools/bend-synth/chk.sh "$f" $re 2>&1)" || bad=1; echo "$o" | grep -v '^CHECK \|^\$ sh -c' | cut -c1-900 | head -40; done < "$dir/$2"
exit $bad
