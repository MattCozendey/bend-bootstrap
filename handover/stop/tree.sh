# tree.sh: brings the copy .cache/t8 for gate.sh to the state of this tree, with the lane compiler in place of the one of today
for d in src tools bin; do rm -rf .cache/t8/$d; cp -r $d .cache/t8/; done
cp .cache/t8/src/Targets/Spirv/tests/compile_group.bend .cache/t8/src/Targets/Spirv/tests/compile.bend
