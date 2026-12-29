#!/bin/bash
# ck.sh FILE...  (relative to the repo)
export MSYS_NO_PATHCONV=1
W=${W:-600} N=${N:-24} T=${T:-100} WSLENV=W:N:T timeout ${L:-115} wsl -e bash /mnt/c/Users/mathe/AppData/Local/Temp/claude/s/607709163098/scratchpad/chks.sh /tmp/walk_$$ "$@"
