#!/bin/bash
# union.sh : in a merge with conflicts in src/main.bend only, keeps the import lines of both sides, each once
sed -i '/^<<<<<<< /d;/^=======$/d;/^>>>>>>> /d' src/main.bend
awk '!/^import /{print;next} !s[$0]++' src/main.bend > SCRATCH/m.tmp && cp SCRATCH/m.tmp src/main.bend; git add src/main.bend
