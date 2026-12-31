Why Never (never.bend) needs Apart(q). Two books, four digits each: Homes.are_ok, Prog.is_ok, Apart, and "Helper.at of the first cut after 0 steps is wrong".
fib alone gives 1110. fib with one more def with the empty name gives 1101.
It is a run and no proof. The values of the frame are made up (the result does not depend on them), and that the frame has an offer of the run was not run.
To run it, from the repo root:
  cp handover/never-apart/count.bend src/Compiler/zz_count.bend; bun handover/tools/shake.ts $PWD .cache/na src/Compiler/zz_count.bend; rm src/Compiler/zz_count.bend
  bun tools/compile.ts .cache/na/src/Compiler/zz_count.bend .cache/na/count.wasm; bun tools/compile.ts handover/never-apart/fib.bend .cache/na/fib.book
  bun handover/never-apart/go.ts .cache/na/count.wasm .cache/na/fib.book
