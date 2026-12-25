# bench.sh WORK [OFFSET]: hidden proofs with little and with much fuel, about 40 s. Another OFFSET gives other defs
cd "$(dirname "$0")"; B=$(realpath "$1")/g_incr.bendtt; ulimit -s 1953125; export BUN_JSC_maxPerThreadStackUsage=2000000000
(timeout 60 bun bench.ts $B 30000 ${2:-0} 5 40 & timeout 60 bun bench.ts $B 1000000 ${2:-0} 10 40 & wait) | cut -c1-250
