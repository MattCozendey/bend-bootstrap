#!/bin/bash
# What is left to prove, from a root file (default src/main.bend). Writes to OUT (default .cache/remaining/):
#   REMAINING.txt  holes (?TODO defs, unfilled laws), by file
#   CRITICAL.txt   the holes that the root reaches
#   LAWS.txt       each law, its fill and where it is used
#   WIRING.txt     unreachable files, import cycles, law uses without their fill imported, double fills
# usage: tools/bend-synth/remaining.sh [ROOT_FILE]   (env OUT: output directory)
cd "$(dirname "$0")/../.." || exit 1
exec python3 tools/bend-synth/remaining.py "$@"
