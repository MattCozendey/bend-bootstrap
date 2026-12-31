cd /var/tmp/bbmerge-size; f=src/Targets/Spirv/Link/proofs/grow.bend; mkdir -p work
s() { date +%s.%N; }
t=$(s); bash tools/bend-synth/chk.sh $f | tail -2; echo "quick checker: $(echo "$(s) - $t" | bc) s"
t=$(s); UNCHECKED=1 bun tools/compile.ts $f work/sup.bendtt 2>&1 | tail -2; echo "write the book: $(echo "$(s) - $t" | bc) s, $(stat -c %s work/sup.bendtt) bytes"
t=$(s); FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm work/sup.bendtt work/sup.bytes work/sup.log 2>&1 | tail -3; echo "our solver: $(echo "$(s) - $t" | bc) s"
