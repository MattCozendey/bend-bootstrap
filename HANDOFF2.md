# Refactor handoff on feature/refactor-3

This branch starts at `feature/refactor-2` commit `d4dff66c`. Draft [PR 51](https://github.com/MattCozendey/bend-bootstrap/pull/51) tracks the parent branch. Read `AGENTS.md` and `README.md` before continuing. The previous batch plan and historical measurements remain in `git show d4dff66c:HANDOFF2.md`.

## Scope and limits

- Leave `src/solver_contract/` and the `bend` submodule unchanged. The submodule stays at `6dda2093ab084e21529e1906b3d0e55b8b5ebe50`. Never rebuild it or link it into a worktree.
- Preserve every law and report changes to specifications and law statements. Keep the proof roots reachable. Do not edit frozen statements to bypass a failure.
- The target is 30–50% less code without losing runtime, compile or check performance. Count both source lines and non-whitespace characters. Do not join lines or remove spacing to improve the numbers.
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
| Refactor 49cc7abf | 2,059 | 695,147 | 39,514,366 | 588,072 | 36,213,191 |

Compared with main, this removes 133,953 lines (16.16%) and 6,338,718 non-whitespace characters (13.82%). Compared with the parent, the source gained 209 lines and lost 118,743 non-whitespace characters. Typed proof cases account for much of the extra line count. The structural target remains open.

### Front compiler against main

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

1. `FRESH=1 bun tools/verdict.ts WORK` refused the current solver because the Lean library did not match `bin/solver.json`. Start with the kernel. Do not edit metadata to make this pass.
2. `KERNEL=1 FRESH=1 bun tools/verdict.ts WORK` stopped during emission with “an application past its head's known type”. A diagnostic run on `src/Theory/proofs/part_runs.bend` reported `Book/proofs/view_term:term.data_ind`. Investigate the uses in `swap_walk`, `swap_back`, `swap_run` and `run_rewrite`. Check emitted books as well as local proofs. A successful local check alone missed this failure.
3. `BEND=1 KERNEL=1 FRESH=1 bun tools/verdict.ts WORK` exposed oversized template arguments in `alive_off` and `seen.cells`. Both were rewritten. The subsequent pinned-parser process exited 137 after 212 seconds on a 9.7 GiB host. The two whole-book attempts are diagnostic checkpoints. Neither accepted this branch. Repeat both from the final tree.
4. For SPIR-V, the local lane lemmas and conditional patch theorem pass. Prove that `Linked.step` establishes the clean-slot and layout hypotheses end to end. Verify independent stacks in an actual multi-lane execution before reporting that milestone complete.
5. `src/Shared/num/float.bend` still uses a strict choice between two alignments in `Float.sum.of`. Change the primitive recognizer in `src/Compiler/Prims/impl.bend` and its evidence in `proofs/fl_lib.bend` together. Check the exact result for cancellation, signed zeros and exponent extremes. Rebenchmark front size and speed.
6. After the whole book emits, follow the repository procedure to regenerate the Lean book and joining results, check trusted declarations and frozen statements, then run the fresh verdict, self-host and milestone checks. Generated sources, frozen statements and checked-in binaries remain as inherited. The branch is still a work in progress.

## Specifications and proofs

This branch changed no `spec.bend` file or `law` declaration relative to `d4dff66c`. The shared fold lemmas accept single-use witnesses as ordinary arguments and reorder those parameters. The tree lemmas spell out the same bounded path. Internal induction helpers and their clients changed together. The parent handoff recorded the following items for the eventual PR.

- `src/Targets/Wasm/Link/proofs/num_puts.bend` strengthened `fun.fine` from `fits(32n, 1n+u)` to `fits(32n, u)`.
- `src/Targets/Wasm/Build/spec.bend` moved output names from `Bui.Out` to `Wk.Out`.
- `src/Session/Server/spec.bend` moved the walk, homes, program and output references to `Wk`, and server types to `Sc`.
- The parent reported no SPIR-V spec changes in that batch. Audit the entire lineage against main before release. The historical list is incomplete for the full diff. Include Demand, Front Gate and Load, Incremental Engine, Session, and the moved target specifications.
