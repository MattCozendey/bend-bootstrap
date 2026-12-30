# Refactor handoff on feature/refactor-3

This branch starts at `feature/refactor-2` commit `d4dff66c`. Draft [PR 51](https://github.com/MattCozendey/bend-bootstrap/pull/51) tracks the parent branch. Read `AGENTS.md` and `README.md` before continuing. The previous batch plan and historical measurements remain in `git show d4dff66c:HANDOFF2.md`.

## Scope and limits

- Leave `src/solver_contract/` and the `bend` submodule unchanged. The submodule stays at `6dda2093ab084e21529e1906b3d0e55b8b5ebe50`. Never rebuild it or link it into a worktree.
- Preserve every law and report changes to specifications and law statements. Keep the proof roots reachable. Do not edit frozen statements to bypass a failure.
- The 30–50% figure is a direction. Prefer eliminating duplicated structures and needless dependencies, with no loss of runtime, compile or check performance. Count both source lines and non-whitespace characters. Do not join lines or remove spacing to improve the numbers.
- Inspect shared abstractions, domain boundaries, strict evaluation, sequential dependencies and algorithmic costs between batches. Check the changes with a fresh reviewer. Work on this branch and keep the earlier branches intact.
- Keep this handoff current on each push. Only remove it and `tools/refactor/` in a dedicated cleanup commit when the PR is ready.

## What changed

- Restored compact branching in shared tree lookups, tree updates and stable sorting. Name comparison stops at the first unequal byte. The compiler and the loader use that one comparison.
- The front end skips environment lookup when two variable IDs differ. It stops at the first binding in a composed environment. The loader indexes shared file tails and only slices the bytes of reached items. The last item can reuse its tail. The emitter walks constructor fields directly, carries one budget across siblings and stops unnecessary group and scope scans.
- Selection stops on a decisive use. It constructs only the selected array path and represents skipped levels by a range. Solver search stops on the first relevant hole and reuses counts.
- Both target builds reject oversized inputs before decoding or indexing. A matching home avoids constructing the remaining users. The incremental engine uses the same membership argument.
- SPIR-V linking skips rejected bodies, keeps stable offsets for equal-sized replacements, checks live call slots and caches exact code length and local bounds. The proof root now imports the lane and edit proofs.
- Separated runtime type inspection from swap proofs to make the front compiler buildable. Removed unused structural helpers and replaced problematic proof templates with direct induction or named cases. The WASM linker's two local-count bounds share one induction.
- The checker expanded a 33-step path repeatedly during conversion. Exposing the path and the single update equation directly keeps the recursive proof symbolic. The runtime representation stays the same.

## Measurements

These counts cover tracked `src/**/*.bend` files. Count Unicode characters after removing whitespace with Python `len("".join(source.split()))`. Earlier counts in the parent handoff used a slightly different whitespace convention. The proof group here means paths in `proofs/` plus files named `proof.bend` or `spec.bend`. Some other files also contain proofs.

| Tree | Files | Lines | Non-whitespace characters | Proof and spec lines | Proof and spec characters |
| --- | ---: | ---: | ---: | ---: | ---: |
| main 44b0df73 | 2,014 | 829,100 | 45,853,084 | 724,472 | 42,608,218 |
| Parent d4dff66c | 2,058 | 694,938 | 39,633,109 | 587,936 | 36,332,923 |
| First checkpoint 9a00fe28 | 2,059 | 695,147 | 39,514,366 | 588,072 | 36,213,191 |
| Second checkpoint | 2,060 | 690,035 | 39,089,767 | 582,723 | 35,782,594 |
| Third checkpoint | 2,064 | 687,647 | 38,923,367 | 580,302 | 35,627,812 |
| Fourth checkpoint | 2,067 | 685,723 | 38,845,330 | 578,776 | 35,557,774 |
| Fifth checkpoint f25d753a | 2,072 | 685,527 | 38,677,074 | 578,545 | 35,388,463 |
| Sixth checkpoint | 2,075 | 679,939 | 38,165,735 | 572,951 | 34,876,990 |

Against main, the sixth checkpoint removes 149,161 lines (17.99%) and 7,687,349 non-whitespace characters (16.77%). Against the fifth it removes 5,588 lines, 511,339 characters and 517 top-level definitions net. This is still short of the requested pace. The three new proof files count against the savings. The separate audit utility under tools is outside the Bend totals.

### Sixth checkpoint

This batch touched 846 source files. The shared contexts in Solver replace repeated definition lists, names, marks and terms. Solver and Theory share the reference traversal and closedness proof. Compiler and target proofs reuse Native equality, flat value and instruction views, operation fit, and whole-code results. A common continuation handles the second step of Wasm operations. SPIR-V uses shared argument and tail contracts. The proof of the collector request bound keeps the upper limit symbolic and the status proof uses the layout witness directly. Both had exceeded 4.4 GB during checking.

| Cluster | Lines removed | Non-whitespace characters removed | Declarations in repeated groups | Candidates for review |
| --- | ---: | ---: | ---: | ---: |
| Solver/Core | 1,006 | 84,100 | 466 | 385 |
| Targets/Spirv/Link | 1,687 | 133,085 | 70 | 219 |
| Compiler/Select | 356 | 29,597 | 187 | 51 |
| Compiler/Drive | 687 | 20,341 | 150 | 66 |
| Targets/Wasm/Link | 346 | 74,844 | 129 | 189 |
| Compiler/Flat | 949 | 139,647 | 156 | 64 |
| Compiler/Runtime | 9 | 17,557 | 77 | 32 |
| Seven clusters | 5,040 | 499,171 | 1,235 | 1,006 |

Run `python tools/refactor/domains.py` from the repository root. Pass `files` to list individual modules, `duplicates` to find groups and source locations, `candidates` to find possible reusable declarations, or `laws` to see direct references for each law. The audit covers 116 directories including tests and the protected contract. It counts 2,166 types, 369 laws, 58,257 proof-path definitions, 474 specification-path definitions and 11,555 other definitions. Paths are a proxy. Some proofs live alongside runtime code.

The scan finds 756 groups across 992 files, comprising 1,697 proof definitions, 25 specification definitions, 438 other definitions and 32 types. No two laws match in full under this comparison. The candidate filter flags 1,885 declarations with at least four code lines and no recognized dependencies beyond themselves, Base and the shared pools. The columns overlap. Neither predicate establishes equivalence or safe removal. In particular, Compiler/Names is a byte-keyed map already used outside Compiler. The SPIR-V model has its own bit tree, but replacing it changes the model dependency graph and insertion costs. Wasm's edit merge drops a shadowed entry on equal keys, while stable sorting retains both. Only the run stack is common.

Fresh reviews found strict validation in Incremental/Engine, repeated scans of growing rings in Front/Emit, and repeated reconstruction of colliding label buckets. Shared/set deletion leaves a false-valued node visible to the empty test. A pruning trial cost more instructions and words on the mixed sample and was discarded. Shared/wire also accepts a truncated length-prefixed field. These are open findings. No such runtime behavior was changed in this proof batch.

The project checker passed 34,078 checks across all 846 changed files, using disjoint slices for SPIR-V laws and decode_prog. Preflight passed 846 files. Type checking passed 73. The remaining-law scan found zero missing laws, cycles, bad uses, double fills or duplicate definitions. The one reported placeholder is the parser's literal token. Law declarations, specifications, the solver contract and bend are unchanged. An isolated front-end rebuild produced the identical 26,202,819-byte Wasm binary with SHA-256 `de600fe9a611f75cccc187b4bbc14962860489f128013493f977ecdb6578eabe`. This establishes binary identity for that compiler. Whole-book timing parity remains unverified.

The four Theory users of `term.data_ind` now emit individually in the diagnostic front end. After named callbacks for `words:app.w`, the whole-book U diagnostic reached `Compiler/Naive/proofs/raw:raw.tm` and stopped with “expected a term with no known type”. Whole-book emission remains open. No Lean or kernel checks ran in this batch.

### Fourth checkpoint

- A slot lookup now suffices to detect a missing SPIR-V function. The proofs relate this test to the definedness of the address. Failed validations short-circuit. The runtime handle caches home references in order, including repeats. Both the edit module and its session caller emitted successfully in the front compiler.
- Primitive recognition carries one validated renaming across its dependency walk. On the 13 prefixed float definitions, all IDs matched. Instructions fell from 4,649,349,777 to 1,115,458,509 and allocated words from 37,213,819 to 4,609,346. Standalone checks still reject invalid swaps.
- SIMD dispatch uses common lane operations and computes only the selected fallback. The sampled 932 standard and 142 relaxed WASM SIMD invocations matched. The global initializer and validator now accumulate independent entries by prepending. The fixture comparison covered 53 global modules.
- Compact reference lookup no longer recounts the tail at each step. The reader proof uses the shared list lemmas for lookup, reversed indexing and bounds. The optimized reader still uses its table.
- Value and term views resolve constructor equalities across the compiler. Drive and Select now use the same Flow value sequence proofs.
- An experimental use counter computed sibling trees separately before merging them. It preserved output but cost 0.18% more instructions and 0.25% more allocated words on the fixed front input than the third checkpoint, so it was discarded.

### Third checkpoint

- Selection proofs pass one existing seven-field point through the simulation. The shared continuation and ordinary-operation proof cover tuple, constructor, list, function, expression and pick. Only proof modules changed in this pass. All 740 declarations in the 17 edited files passed the project checker, as did the seven surrounding files checked separately.
- The compiler shares the induction for edits and swaps of numeric terms. The runtime, WASM linker and SPIR-V stages use native word and test views. The SPIR-V linker and build share the upper bound on emitted test steps.
- The SPIR-V edit proof now follows linked steps, carrying the clean-slot and layout hypotheses and preserving old addresses on append. See the clean, patches and trail files under Link/proofs.
- Built the front compiler with the seed in an isolated tree and paired it with its own float library. The 19 programs matched main's instruction and allocation counts. The same 18 programs had identical binaries. The float module was 2.3% smaller. On the fixed front input, the new compiler used 111,492,119,335 instructions and 1,085,521,095 words. The compiler itself was 26,179,017 bytes, 511,928 bytes above main. No Lean or kernel run was used for this batch.

### Second checkpoint

- The machine validity theorem reuses the raw instruction and decoded module proofs. Only the validator reduces on the concrete decoded shader. This cut 4,506 lines and brought the local file check from 74.4 to 12.9 seconds. Reducing the entire theorem directly took 111.2 seconds. The theorem statement is unchanged.
- Batch.run is opt-in. Two sessions share linked code and have separate writable slices. The Bend model produced the same bytes as separate runs for echo and for deep recursion, with short turns and randomized lane scheduling. This exercise covers the model. There was no GPU run or claim of a full equivalence theorem for the host.
- Float addition selects one alignment. Integral conversion defers shifting and rounding when its argument is already integral. The primitive matcher and evidence follow those branches. The generic implementation passed 20,820 binary32 comparisons, including cancellation, signed zero and extreme exponents. Its instructions fell 6.88% and allocations fell 1.49% in that test.
- With the compiler paired with its own host float library, all 19 benchmark instruction and allocation counts matched main. The floats module shrank from 528,711 to 516,746 bytes. The other 18 binaries matched. An intentionally mixed run using the updated compiler and old host library missed the float primitive and regressed. Build and install them together.
- The requested verification path from this point is the project checker. Do not run Lean or the kernel.

### Front compiler against main at the first checkpoint

Rebuilt the front compiler in an isolated tree with Bun 1.5.0 and Lean 4.34.0. Used the repository's front build flow with `lake env lean` for the write step. The seed and self-compiled modules both passed WebAssembly validation. Self-compilation took 25.10 seconds. All 113 source files reachable from `src/front.bend` still match the measured source. The rebuilt module is 26,244,009 bytes, up 576,920 bytes (2.25%) from main's checked-in module.

The counters use one fixed source tree for both compilers. Wall times are the best of three alternating runs on this host. They are samples. In particular, the last row measures front-end translation, not a full build of the repository.

| Input | Instructions, main → branch | Allocated words, main → branch | Best ms, main → branch |
| --- | ---: | ---: | ---: |
| U Shared/shared.bend | 413,795,120 → 405,283,245 | 6,262,327 → 6,236,482 | 96 → 103 |
| M sort.bend | 1,341,838,200 → 1,291,550,760 | 8,234,060 → 7,873,594 | 190 → 190 |
| S echo.bend | 1,242,991,995 → 1,217,332,438 | 7,540,497 → 7,187,538 | 150 → 143 |
| U front.bend | 117,740,304,347 → 111,492,119,335 | 1,185,067,905 → 1,085,521,095 | 9,584 → 9,096 |

- All 19 WASM benchmark modules from `src/Compiler/bench/cost.ts` matched main byte for byte and had identical instruction and allocation counts.
- Three front outputs matched byte for byte. In SPIR-V echo, 101 words differed. They correspond to a one-to-one renumbering of 15 labels from the earlier stable-label change at `78c2528b`. The shader and packed flag bits matched. No GPU execution was measured.
- In individual `chk.sh` timings, `memo_walk` and `memo_edit` returned to 0.1 and 0.2 seconds after the conversion fix. `plain_code` took 10.4 seconds versus 12.1 on main. `arr_set` varied between runs. Main's `read_begin` exceeded the 3.9 GB checker limit while this branch finished in about one second. No complete check-time comparison is available.
- A second tree implementation with erased type parameters saved binary space but used more instructions on the large front input than the selected version. It was discarded.

## Verification and remaining work

The scan with `tools/bend-synth/remaining.sh src/main.bend` found no unfilled laws, duplicate definitions, double fills or import cycles. Its sole `?TODO` hit is inside the error message in `src/Front/Parse/grammar.bend`. This scan checks references and declarations. Only the kernel can validate the full proof.

All 600 inherited WIP files in the ordinary check list have a successful individual run, including retries. The large SPIR-V status file passed 99 declarations in slices. The gate fast-groups proof passed 95 in slices. An import-only proof root has no local definitions. Use `tools/bend-synth/chk.sh FILE [REGEX]` to check any changed file. It trusts imports. Use disjoint selections on large files to bound memory.

`bun run typecheck` passed 73 files. `lake build` completed 370 jobs on the existing generated Lean sources. These results do not validate a newly generated whole book.

The small timing samples varied. In a separate run that rotated all six execution orders for main, the earlier candidate and the final compiler, six warmups preceded 24 samples per compiler and input. Main and the final compiler had medians of 62 and 63 ms on Shared, 160 and 148 ms on sort, and 140 and 136 ms on echo. The Shared wall time remains slightly higher. The four instruction counts fell by 2.06%, 3.75%, 2.06% and 5.31% respectively. The allocation counts fell by 0.41%, 4.38%, 4.68% and 8.40%.

### Blockers before release

1. `FRESH=1 bun tools/verdict.ts WORK` refused the current solver because the Lean library did not match `bin/solver.json`. Do not edit metadata to make this pass.
2. `KERNEL=1 FRESH=1 bun tools/verdict.ts WORK` stopped during emission with “an application past its head's known type”. A diagnostic run on `src/Theory/proofs/part_runs.bend` reported `Book/proofs/view_term:term.data_ind`. Investigate the uses in `swap_walk`, `swap_back`, `swap_run` and `run_rewrite`. Check emitted books as well as local proofs. A successful local check alone missed this failure.
3. `BEND=1 KERNEL=1 FRESH=1 bun tools/verdict.ts WORK` exposed oversized template arguments in `alive_off` and `seen.cells`. Both were rewritten. The subsequent pinned-parser process exited 137 after 212 seconds on a 9.7 GiB host. The two whole-book attempts are diagnostic checkpoints. Neither accepted this branch. Further checks use the project checker.
4. The project checker is the requested judge. The earlier Lean and kernel results are historical diagnostics only. Generated sources, frozen statements and checked-in binaries remain as inherited.

## Specifications and proofs

This branch changed no `spec.bend` file or `law` declaration relative to `d4dff66c`. The shared fold lemmas accept single-use witnesses as ordinary arguments and reorder those parameters. The tree lemmas spell out the same bounded path. Internal induction helpers and their clients changed together. The parent handoff recorded the following items for the eventual PR.

- `src/Targets/Wasm/Link/proofs/num_puts.bend` strengthened `fun.fine` from `fits(32n, 1n+u)` to `fits(32n, u)`.
- `src/Targets/Wasm/Build/spec.bend` moved output names from `Bui.Out` to `Wk.Out`.
- `src/Session/Server/spec.bend` moved the walk, homes, program and output references to `Wk`, and server types to `Sc`.
- The parent reported no SPIR-V spec changes in that batch. Audit the entire lineage against main before release. The historical list is incomplete for the full diff. Include Demand, Front Gate and Load, Incremental Engine, Session, and the moved target specifications.
