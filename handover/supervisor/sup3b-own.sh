#!/bin/bash
# sup3b-own.sh FILE..: bun run check over a copy of 3b-parts on Windows (the worktree has no bend), when 6 GB are free
W=REPOS/bb-merge/3b-parts; R=REPOS/bend-bootstrap; D=HOME/AppData/Local/Temp/claude/s/891024423579/scratchpad/win
mkdir -p $D
powershell -NoProfile -Command "foreach (\$x in 'src','tools','bin') { robocopy $W/\$x $D/\$x /MIR /NFL /NDL /NJH /NJS /NP | Out-Null }; foreach (\$x in 'package.json','tsconfig.json','bun.lock') { Copy-Item $W/\$x $D/\$x }; foreach (\$x in 'bend','node_modules') { if (-not (Test-Path $D/\$x)) { New-Item -ItemType Junction -Path $D/\$x -Target $R/\$x | Out-Null } }"
for i in $(seq 1 100); do f=$(powershell -NoProfile -Command "[int]((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB*10)"); [ "$f" -ge 60 ] && break; sleep 5; done
cd HOME/AppData/Local/Temp/claude/s/891024423579/scratchpad/win && bun run check "$@" 2>&1 | grep -v "^\$ bun" | cut -c1-1500 | tail -80
