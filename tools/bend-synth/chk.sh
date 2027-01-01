#!/bin/bash
# Shared runner for chkdefs: many callers (agents, shells) share a few check slots, so the machine
# never runs more checks than it has room for. Runs `bun run chkdefs FILE [REGEX] [flags] --quick --keep-going`.
# usage: tools/bend-synth/chk.sh FILE [REGEX] [chkdefs flags...]
#   Load-only check (fast): chk.sh FILE '^NOMATCH$'
# env:
#   CHK_SLOTS   slots (parallel checks), default 4
#   CHK_DIR     lock directory, default ${TMPDIR:-/tmp}/bend-chk
#   CHK_MAXRSS  KB; a check above it is killed (a type mismatch can force a huge normalization), default 7000000
#   CHK_MINFREE KB of MemAvailable to wait for before starting, default 5000000
#   CHK_TIMEOUT seconds, default 1500
#   CHK_NICE    nice level, default 0
cd "$(dirname "$0")/../.." || exit 1
D=${CHK_DIR:-${TMPDIR:-/tmp}/bend-chk}
mkdir -p "$D"
MAXRSS=${CHK_MAXRSS:-7000000}
descendants() { local c; for c in $(pgrep -P "$1"); do echo "$c"; descendants "$c"; done; }
while true; do
  for i in $(seq 0 $(( ${CHK_SLOTS:-4} - 1 ))); do
    exec {fd}>"$D/slot$i.lock"
    if flock -n $fd; then
      while [ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -lt "${CHK_MINFREE:-5000000}" ]; do sleep 5; done
      nice -n "${CHK_NICE:-0}" timeout "${CHK_TIMEOUT:-1500}" bun run chkdefs "$@" --quick --keep-going 2>&1 &
      pid=$!
      while kill -0 $pid 2>/dev/null; do
        sleep 2
        for p in $(descendants $pid); do
          r=$(awk '/VmRSS/{print $2}' /proc/$p/status 2>/dev/null)
          if [ -n "$r" ] && [ "$r" -gt "$MAXRSS" ]; then
            echo "CHK.SH: KILLED (RSS ${r}KB > ${MAXRSS}KB). The last CHECK line above is the culprit."
            kill $(descendants $pid) $pid 2>/dev/null
          fi
        done
      done
      wait $pid
      exit $?
    fi
    exec {fd}>&-
  done
  sleep 3
done
