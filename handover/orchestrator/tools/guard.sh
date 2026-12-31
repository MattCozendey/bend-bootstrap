# stops my own build OUT when less than $2 MB is left; ends with the program $3
while kill -0 $3 2>/dev/null; do a=$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo); echo "$(date -u +%T) $a" >> $4; if [ $a -lt $2 ]; then p=$(pgrep -f "^bun tools/compile.ts src/main.bend $1"); if [ -n "$p" ]; then kill $p; echo "guard stopped the build at $a MB" >> $4; fi; fi; sleep 1; done
