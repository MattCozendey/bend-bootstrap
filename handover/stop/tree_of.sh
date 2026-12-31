# tree_of.sh NAME COMMIT [group]: a tree .cache/NAME for gate.sh with the sources of a commit. group: with the lane compiler as tests/compile.bend, as the product of the join has it
T=.cache/$1; rm -rf $T; mkdir -p $T/bend; git archive $2 src tools bin package.json tsconfig.json | tar x -C $T; ln -sfn $PWD/node_modules $T/node_modules; cp -r .cache/t8/bend/. $T/bend/
[ "$3" = group ] && cp $T/src/Targets/Spirv/tests/compile_group.bend $T/src/Targets/Spirv/tests/compile.bend; true
