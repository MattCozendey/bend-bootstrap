# HANDOFF 2: the compression refactor (branch `feature/refactor`)

You are the new orchestrator. This file is all that you need to continue. Read it in full, then `AGENTS.md`
(it reigns), then `README.md`. Base of the work: `44b0df73`. Nothing is pushed. There is no PR.

## 1. What the user wants

Make the repo much smaller through better abstractions, and lose nothing.

- One concept has one representation. A second one is allowed only where it is proven the same AND measured faster.
- Move general structure out of a domain into `shared`. Domain code must truly be of its domain, in the whole repo.
  Look at structure (types, defs, laws, proofs), not only at equal text. Do it across areas and inside each area,
  also inside `shared`.
- **No loss** in: run time of compiled programs, compile time, check time, strength of the laws, scope (also of
  features that do not exist yet, such as nested languages). Proof effort does not matter. The laws matter.
- WASM is only one target of many. x86, SPIR-V, PTX and any mix of them come later. Share as much as possible. A
  target may specialize through compile-time parameters, **at no cost to WASM**.
- Every target is incremental, SPIR-V too. SPIR-V will have many lanes: do not assume one thread.
- Types must not force an order when a parallel shape can do the same, and the sequential form must still fit it.
- Look for hidden big-O (n^2 and more) in types, defs, laws and proofs.
- After each new type, run the type scan again, until nothing new comes out.
- At the end, tell how much smaller the repo is, proven area apart from run-time code.
- No backward compatibility. Do not ask many questions. Answer short, in simple English (ASD-STE100).

### Hard limits

- `src/solver_contract` is **fully off-limits**. It is unchanged (checked by hash, 2026-12-29). The user once asked to
  rename it to `SolverContract` and later said that it is off-limits: **do not rename it** unless the user says so again.
- The `bend` submodule must not change: not its files, not its commit, not `bend/.git`. See trap 1.
- `AGENTS.md`: the user allows a change only where the refactor makes a line wrong. None is wrong now.
- Ask the user about review sweeps, since proven code was touched (AGENTS 2.1.3 and the end of section 3). Not asked yet.
- Push, and open a PR, only when the user asks. Local commits are wanted.

## 2. State

| Commit | What | State |
|---|---|---|
| `a57be6ea` | One law for each target (`Right`); 14 laws to trust are now 4 | full `lake build` was green |
| `aab43cfc` | Both targets in `src/Targets` | full `lake build` was green |
| `68816aef` | One shared tree replaces `Fns` and `Row` | chk.sh green on its users |
| `91379975`, `48e3c35e` | The tree replaces `Tab` in `Front` and `Demand` | chk.sh green; our parser builds `front.bend` |
| `9c5c38e7` | `bools` and `order_inc` import nothing from the compiler | chk.sh green |
| `65dae48f` | **WIP**: all the rest, see 2.2 | **NOT green** |

Size, committed before the WIP: 1,836 lines fewer. The WIP: 9,197 lines fewer, tools included, with old copies still there.

### 2.1 Done and measured

- Output: the old and the new front compiler give the **same bytes** on 13 programs, on `front.bend` as a book, and on one
  SPIR-V module. That was measured at `48e3c35e`.
- Speed: `48e3c35e` alone ran 1.6 to 1.9% MORE instructions on two inputs. The cause was the default value that `Tree.at`
  passed at each step. In the WIP the default is a compile-time value: `Tree.at(~A, ~z, t, k)`. That runs 0.22 to 0.95%
  FEWER instructions than the base on four cases. The module of the front compiler is 0.7% bigger.
- Laws of the tree and its 10 users that were checked again after that change: 0 failures (memo_base, memo_edit, memo_walk,
  one_bytes, one_numbers, quiet_code, quiet_place, num_mem, num_old, nums).

### 2.2 In the WIP commit, not verified

1. Compile-time default: these files changed but were not checked again after it: the other files of `src/Front` and
   `src/Demand` that import the tree (`git diff --name-only 9c5c38e7 65dae48f -- src/Front src/Demand`), also
   `Front/Load/proofs.bend` (36 s, the slowest) and `Demand/proof.bend`. Their run-time code did build in a copy.
2. Smaller proofs (agent PROOFS): see section 7. The orchestrator has not checked again that all statements are unchanged.
3. One walk (agent WALK): **the SPIR-V part of the repo is broken**: `Spirv/Build/proofs/plain_labs.bend` and
   `Spirv/proofs/laws.bend` did not load ("unknown: impl.Walk"). See section 7 for the part that is outside the repo.
4. SPIR-V linker (agent SPIRV-LINK): new files that pass, but the linker does **not use them yet**. See 4.2.

### 2.3 Never run on the present code

The whole book, `lake build`, `Trusted.lean`, `bendcheck`, `tools/verdict.ts`, `tools/selfhost.ts`, `cost.ts`, `agree.ts`,
`tools/milestones.ts`. `frozen/` still has the old laws, so CI is red until step 9 of section 5.
`src/Program/Generated/{Program,Need}.lean` are old: `scripts/Trusted.lean` fails on them (Program.gives, .largest, .need).

## 3. How to work here

- Check: `chk.sh` only, through WSL. For many files at once, from Git Bash:
  `export MSYS_NO_PATHCONV=1; T=90 W=400 N=10 timeout 112 wsl -e bash /mnt/c/Users/mathe/source/repos/bend-bootstrap/tools/refactor/chks.sh /tmp/x FILE...`
  Read the `DONE ok= fail=` line of EACH file. No line is a failure.
- New proof: first `preflight.ts` and `bun run synth prove FILE DEF` (AGENTS 2.1.6).
- Our parser, which is stricter: `UNCHECKED=1 bun tools/compile.ts src/front.bend OUT.bendtt` must exit 0.
- Lean on Windows: `lake build > LOG 2>&1; echo $?`. Read the exit code and the log.
- Whole book: `UNCHECKED=1 bun tools/compile.ts src/main.bend OUT.bendtt`, about 90 s or more. Then
  `bun src/Joining/generate.ts OUT.bendtt`.

### Traps (each one happened)

1. **Never link or junction the real `bend` folder into a worktree.** A `git checkout` there rewrote `bend/.git`. It was
   repaired to `gitdir: ../.git/modules/bend`, and the submodule is verified as unchanged. Copy `bend/bend2/base.bend` instead.
2. **chk.sh trusts imports.** A file that you broke passes in all of its users. Check each changed file by its own name.
3. "an application past its head's known type" from our parser often only means: a name that no longer exists.
4. A `~` value must be closed. A law that uses `Tree.at` or `Tree.set` inside an expression must take `~A, ~z` itself.
5. Wall times are noise when agents run. Count instructions: `tools/refactor/cntfront.ts`. Keep its input sources fixed: a
   source that changes gives a refusal, which looks like a huge gain.
6. A move of a def changes its full name, so also the frozen hashes and the generated Lean.
7. Bend: `match` only on parameters or pattern variables. A variable that is used twice needs `+`.

## 4. The abstractions

### 4.1 Done: `src/Shared/tree.bend`

A map from numbers with one shape for its content, whatever the order of the puts, so its halves can be made apart.
`Tree.at/set/put(~A, ~z, ...)`; for tables of `Maybe`: `Tree.get/add/drop(~V, ...)`. Laws in `src/Shared/proofs/tree.bend`:
`tree.same/other/again/swap`, `get.*`, `add.*`, `drop.*`. The keys: `tree_key.bend`. Order of U32: `order_inc.bend`.

### 4.2 The SPIR-V linker: written and proven, not used

- `Out.join` (`Spirv/Code/impl.bend`, `proofs/join.bend`): code can be made in parts and joined. Joining is associative.
- `shared/place.bend`: addresses from a tree of sizes. One changed size gives the same as a full rebuild.
- `shared/label.bend`: label numbers that do not depend on the order of use. Proven: 66 or more, under 2^24. Condition:
  fewer than 2^23 labels collide, and **the linker must check that**. It is a copy of WASM's label code (about 2,200 lines
  with proofs): it is a gain only when WASM uses the shared one and drops its own.
- To use the labels, change the proofs that open `Labels{t, n}`: `Spirv/Build/proofs/plain_labs.bend`, `status.bend`,
  `Spirv/Link/proofs/nums.bend`, perhaps `session.bend` and `ins.bend`.

### 4.3 Found, not done (largest first)

| What | Size | Where |
|---|---|---|
| Laws with the same statement, word for word | 681 laws, 1,007 extra copies, about 7,300 lines | one copy in `Shared/proofs` (`schemes.py` lists them) |
| `F(a ++ b)` laws | 261 laws, about 2,500 lines | one split/join theorem |
| Proofs of one shape (`lgg.py`, upper bounds) | Targets 18,300, Compiler 10,700, Solver 3,200 lines | partly done by PROOFS |
| Sets as lists: `Names.has`, `Parts.has`, `U32s.has`, `Homes.has` in loops | n x m each time | one set in `Shared`, with laws |
| Run-time defs of one shape (`lgg.py`) | about 2,700 lines, a floor | `mods.py` shows module pairs |
| Name trie: its shape depends on the order of the puts | 50+ files use it | a canonical shape; must not be slower |
| Leaf tree x4 (`Facts.Tree`, `Wasm.Refs`, ...) | | parallel form of a list, with one "combine" law |
| Bit tree x2 (SPIR-V Model `Tree`, `Wasm.Bytes`) | | one type |
| `Drive.Ix` | | the shared tree |
| Pairs `And`, `Both` x3, `Two`; membership proofs x4; `Quan` x2; `Live` x3 | | one of each |

`Live` stays in the entry programs: `Do` is recognised there without a path.

Order that types force: SPIR-V `Places`, `Labels`, `Code.Out` (4.2 solves these); `Names.Trie`; `Facts.Walk` (the seen set
goes through; another order changes the output); `Front/Short` (global counters; hardest).

### 4.4 The scans: `tools/refactor`

Run from the repo root, with `PYTHONIOENCODING=utf8`.

| Script | Finds |
|---|---|
| `fix.py` | types of one shape. Run it after **each** new type, until nothing changes |
| `schemes.py` | defs by kind of recursion; laws with equal or similar statements |
| `lgg.py runtime\|proof [Area]` | defs that differ only in a few places (anti-unification) |
| `mods.py` | modules that do the same work |
| `bigo.py [-v]` | loops that walk a whole structure at each step. Last result: `bigo.txt`, 219 run-time calls in 166 defs. They are candidates, not proven to be slow |
| `golf.py list\|try` | match columns that a proof does not need (see section 7) |
| `chks.sh`, `cmpchk.sh` | checks in parallel; check time against the base |
| `mkfront.ts`, `cmpfront.ts`, `cntfront.ts` | build a front compiler; same bytes?; exact instructions |
| `tmpl.py`, `tmpl2.py` | already applied. Do not run again |

`mkfront`, `cmpfront`, `cntfront` expect worktrees `base` (44b0df73) and `now` next to the script, each with a copy of
`node_modules` and `bend/bend2/base.bend`. Run them from the scratchpad, not from the repo:
`C:\Users\mathe\AppData\Local\Temp\claude\s\607709163098\scratchpad` (if it still exists).

### 4.5 Usage watch

The user wants: at **93%** of a usage limit, commit all work, whole or partial, and update this file.
`watch.sh 93` waits for that and ends; run it in the background. It reads what `usage.mjs` saves, which must be the status
line of Claude Code. **It is not connected**: `.claude/settings.local.json` already has a status line of the user. Ask the
user before you replace it, or let that script call `usage.mjs` too. Both scripts pass a test with made-up numbers.

## 5. Next steps, in order

1. Make the WIP green: section 2.2, points 1 to 3. Compare statements with `9c5c38e7`. Commit each area apart.
2. Finish the one walk for both targets (section 7).
3. Connect the SPIR-V linker (4.2), and make WASM use `shared/label.bend`, so that the copy goes.
4. One shared linker with the backend as a compile-time parameter. This is the hardest one.
5. `Drive.Ix`, then the rows of 4.3. Run `fix.py` and `bigo.py` again after each.
6. The 1,007 copied laws and the `F(a ++ b)` theorem. They touch many files: do them when no agent runs.
7. Incremental SPIR-V; engine and server generic over the target; stacks for each lane.
8. `src/Program/Generated` again (`src/Shared/scripts/Defs.lean`; its env values for Program and Need are not found yet), new
   book, `generate.ts`, `lake build`, `Trusted.lean`, typecheck. Then the same bytes and the speed against `44b0df73`.
9. `frozen/` (`BendLaws.lean` with `WRITE=1`, `Statements.lean`), then `verdict.ts`, `selfhost.ts`, `cost.ts`, `bin/*.wasm`.
10. The size report. PR text: each old law next to its new one, also the engine laws whose condition got weaker, so the law
    stronger: `fits(32n,1n+u)` is now `fits(32n,u)`. Also the README changes.
11. Clean up what this work made: worktrees `base`, `now`, `rename` in the scratchpad, `~/bend-base-44b0df73` in WSL, and the ref
    `refs/snapshots/before-targets`. First look for links in them.

## 6. The boundaries, and how to divide the work

This is the shape to keep:

- `src/Shared`: knows nothing of compilers or targets. It imports nothing outside itself. Still wrong: `proofs/counts` and
  `proofs/limits` (Compiler/Native), `proofs/divide` (Compiler/Naive/proofs/lin, a general solver that belongs in Shared).
- `src/Targets/shared`: what each target needs (walk, places, labels, outcome, linker). It **never names WASM or SPIR-V**.
  A target gives it what differs, as compile-time parameters. If shared code needs `if WASM`, the cut is wrong.
- `src/Targets/Wasm`, `src/Targets/Spirv`: only what is true of that machine. They never import each other.
- True differences, do not force them together: WASM patches slots of a fixed size, while SPIR-V addresses move; WASM has big
  objects; SPIR-V has lanes and its fixed ids (labels 64 and 65).
- A target is one host backend plus any number of accelerators. A mix such as x86 + SPIR-V is **one** target with one walk.

Agents, at most three at a time, on files that do not overlap, each with its own list of files:

| Agent | Owns |
|---|---|
| WALK | `src/Targets/*/Build/**`, `src/Targets/shared/walk*`, and `src/Incremental/**` where it names the walk |
| LINK | `src/Targets/*/{Link,Code}/**` but not the files of PROOFS, `src/Targets/shared/{place,label}*` |
| PROOFS | `src/Compiler/**/proofs/**`, `src/Theory/proofs/**`, `src/Solver/Core/proofs/**`, `src/Targets/Wasm/Link/proofs/{ops_,sim_,asks_}*` |
| You | `src/Shared/**`, `src/Front/**`, `src/Demand/**`, whole builds, commits, this file |

One agent owns both targets in its area. Never give one agent WASM and another one SPIR-V for the same area: that makes two copies.

Tell each agent: its files; the limits of section 1; the traps of section 3; do not commit; no `lake` and no whole book; work
in the repo and not in a private copy; statements stay unchanged, or are listed; check each changed file by name; build with our
parser when run-time code changes; report counts for each file. Then check its work yourself, and commit it.
