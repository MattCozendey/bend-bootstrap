#!/bin/bash
# One def of one file at several commits: seconds and memory. usage: cmpdef.sh FILE REGEX COMMIT..
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"; f=$1; r=$2; shift 2
for c in "$@"; do bash "$dir/memat.sh" $c >/dev/null 2>&1; cd "/var/tmp/bbmerge-3cl-at-$c"; echo "== $c"; CHK_TIMEOUT=300 /usr/bin/time -f '%e s %M KiB' bash tools/bend-synth/chk.sh "$f" "$r" 2>&1 | grep -v '^\$ sh -c' | tail -6 | cut -c1-300; done
