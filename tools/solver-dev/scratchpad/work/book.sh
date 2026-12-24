#!/bin/sh
# the fast writer with a large stack. usage: book.sh IN.bendtt OUT.book
cd /home/user/bend-bootstrap && sh -c 'ulimit -s 1953125; BUN_JSC_maxPerThreadStackUsage=2000000000 exec bun src/Solver/scripts/book.ts "$@"' -- "$1" "$2"
