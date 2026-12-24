A trial of the core of the new solver, with no proofs: 2026-12-24. TODO.md, "Item 2, the plan", has its results.
It is TypeScript only to try the design fast; the solver itself will be Bend.

store.ts    the terms, each once, in rows of 8 words, and the parser of the text of bend -o
core.ts     the check: weak heads, equality, the rules, and the live check of bendtt.lean
mutate.py   damages random defs of a book; diff.sh compares the kernel and the core on them. Set their paths first.

  ulimit -s 1953125; export BUN_JSC_maxPerThreadStackUsage=2000000000
  bun core.ts BOOK.bendtt          the env: SHARD=0/3 a part, READS=1 the cost of an edit, SLOW=20 the slowest defs,
                                   ONLY=name one def, BUDGET=n the steps that a def may take
