source REPOS/bend-bootstrap/.cache/merge/lanes-ready-sync.sh
L=HOME/AppData/Local/Temp/claude/s/891024423579/scratchpad/lr
mkdir -p lr; cp $L/asm.ts $L/progs.ts $L/model.ts lr/; python3 $L/runner.py src/Targets/Spirv/Model/tests/program.bend
for x in asks limit jumps; do bun lr/model.ts /var/tmp/bbmerge-lanes-ready/lrwork $x; done
for f in lrwork/m*.spv; do /var/tmp/bbmerge-4a-khronos/build/bin/spirv-val --target-env vulkan1.2 $f && echo "valid $f"; done
