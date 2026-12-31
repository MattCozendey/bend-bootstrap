#!/bin/bash
# Check one scratch file in the copy, with no sync. usage: try.sh FILE
dir="$(cd "$(dirname "$0")" && pwd)"
cd "$(cat "$dir/lawspath")"; mkdir -p src/zz; cp "$dir/$1" src/zz/$1
timeout 100 bash tools/bend-synth/chk.sh src/zz/$1 2>&1 | cut -c1-900 | tail -50
c=${PIPESTATUS[0]}; rm -r src/zz; exit $c
