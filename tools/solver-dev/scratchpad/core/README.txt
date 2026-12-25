A trial of the core of the new solver, with no proofs: 2026-12-24. TODO.md, "Item 2, the plan", has its results.
It is TypeScript only to try the design fast. The core in Bend is src/Solver/Core/, and its bench/run.ts checks the same books.

store.ts    the terms, each once, in rows of 8 words, and the parser of the text of bend -o
core.ts     the check: weak heads, equality, the rules, and the live check of bendtt.lean
run.ts      checks a book
synth.ts    the search over open defs
bench.ts    hides proofs of a book and finds them again; bench.sh runs it with little and with much fuel
rounds.ts   opens many proofs at once, and works until nothing changes
chunk.ts    asks neighbours alone, as a chunk, and with all others given
birth.ts    makes laws of the goals that defs share
rank.ts     measures the order of the laws; like.ts finds defs that act alike
lab/        a small book and questions on it
mutate.py   damages random defs of a book; diff.sh compares the kernel and the core on them

First make the books, in a folder WORK of your own (some minutes, and 130 MB). `bash lab/make.sh WORK` makes WORK/lab.bendtt.

  bash books.sh WORK
  ulimit -s 1953125; export BUN_JSC_maxPerThreadStackUsage=2000000000
  bun run.ts WORK/g_incr.bendtt    the env: SHARD=0/3 a part, READS=1 the cost of an edit, SLOW=20 the slowest defs,
                                   ONLY=name one def, BUDGET=n the steps that a def may take
  bash diff.sh WORK g_names 500 1  the kernel against the core on 500 damaged defs, with the seed 1
  FUEL=1000000 bun synth.ts WORK/lab.bendtt lab/questions.txt
                                   a line of questions: open defs | defs that they may call | laws to test
  bash bench.sh WORK 3             the unseen defs of TODO.md: 3 for much fuel, 2 for little

A run of synth.ts can take some GB: two at once are safe with 16 GB.
