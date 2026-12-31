# usage: t4-poll.sh SECONDS LOG..: waits until one of the logs has an exit line that is newer than its .seen mark, or the time ends
cd "$(dirname "$0")"; n=$1; shift; e=$((SECONDS+n))
while [ $SECONDS -lt $e ]; do for l in "$@"; do if grep -q "^exit" $l.log 2>/dev/null && [ ! $l.seen -nt $l.log ]; then touch $l.seen; echo "== $l"; grep -v "^CHECK" $l.log | cut -c1-900 | tail -45; exit 0; fi; done; sleep 4; done; echo waiting; ls -t *.log | head -3
