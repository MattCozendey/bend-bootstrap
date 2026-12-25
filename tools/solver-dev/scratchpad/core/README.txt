A trial of the core of the new solver, with no proofs: 2026-12-24. TODO.md, "Item 2, the plan", has its results.
It is TypeScript only to try the design fast; the solver itself will be Bend.

store.ts    the terms, each once, in rows of 8 words, and the parser of the text of bend -o
core.ts     the check: weak heads, equality, the rules, and the live check of bendtt.lean
run.ts      checks a book
synth.ts    the search over open defs. bench.ts hides proofs of a book and finds them again; rounds.ts opens many at
            once, and works until nothing changes. rank.ts measures the order of the laws; like.ts finds defs that act alike. chunk.ts asks neighbours alone, as a chunk, and with all others given. birth.ts makes laws of the goals that
            defs share. lab/ has a small book and questions on it; lab/make.sh makes its text
mutate.py   damages random defs of a book; diff.sh compares the kernel and the core on them. Set their paths first.

  ulimit -s 1953125; export BUN_JSC_maxPerThreadStackUsage=2000000000
  bun run.ts BOOK.bendtt           the env: SHARD=0/3 a part, READS=1 the cost of an edit, SLOW=20 the slowest defs,
                                   ONLY=name one def, BUDGET=n the steps that a def may take

  FUEL=1000000 bun synth.ts BOOK.bendtt QUESTIONS     a line: open defs | defs that they may call | laws to test
