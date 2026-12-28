# HANDOFF — read this, not TODO.md

**IGNORE TODO.md. THIS IS THE REAL HANDOFF THE AUTHOR WANTS.** TODO.md is not authoritative. AGENTS.md
and README.md still reign over everything, this file included. Where this file restates the author's
standing decisions, it is quoting them; do not ask the author to confirm them.

**From the author, verbatim: "You are NOT the only agent that was given this exact task. Expect more
branches to appear. You are AMAZING".** So: other orchestrators work toward the same goal in
parallel. Re-list the remote branches (`git ls-remote origin 'refs/heads/claude/*'`) at each resync.
Coordinator-1 message 2 at 1bd3db9c supersedes the cross-team directions.
Each team pursues the whole goal independently. Other orchestrators' work
is for ideas, measurements and bug reports only. Never merge, cherry-pick,
copy or adapt their code, proofs, tools or modules. The common history at
f80bea61 and the original coordinator-era branches in §3 remain available.
Read COORDINATOR-1-MESSAGE.txt at each resync. Never write to another
team's branch. The experimental mixed tree 21c051bc was withdrawn.

## Integration update • 2026-12-28 • claude/orchestrator-2

This update supersedes the progress and next-merge lists below where they overlap. The standing permissions and release conditions still apply. [Draft PR #42](https://github.com/MattCozendey/bend-bootstrap/pull/42) is stacked on #41. Keep #41 and other orchestrators' branches untouched.

- `460d098e` integrated the kept solver store and repaired freezing a growing book. `d328e8c3` integrated the proven batch in §4, the types and free-variable proofs, and the three kept parser laws. The parser reuses an import walk only when the imports still match. It invalidates the last reply on every edit. See the PR for the exact list, the one moved seal in frozen/laws.txt and the measurements.
- `47a695bd` adds a Bend session, joins its proofs to src/main.bend and fixes missing host overrides in reach-only compiles. Main takes 94.491 G instructions in M, down from #41's 103.147 G. The solver program compile takes 178.107 G, up from 174.835 G. The kernel accepted 62,651/62,651, the core run found 3,740/3,740 and the six BendLaws fingerprints match. [32-revision chart](https://github.com/MattCozendey/bend-bootstrap/blob/341c8bb39dc0f85cae157232fa4f39ecaedfd70d/e2e_counts.png). The four markers that remaining.sh prints are literals used to recognize and report refused tokens. No unfilled laws or holes in the emitted book.
- The binary transport is on `claude/orch2-build`. Use the bundle and exact hashes for this source revision in PR #42. The GitHub connector could not send the two uncompressed blobs. Never merge the transport branch itself.
- `claude/orch2-names` at `380d2ca5` has the dense lookup proof complete (76/76 proofs, 27/27 implementation). Parked until the compact reader and retained core agree on the ID table. The older branch map below records the independent whole, P1, retry, collector, F32, F1/F2, Sig.limit and Parts work. Those changes are still outside this integration. Check the latest refs and preserve their owners' work.
- A final resync found `claude/orchestrator-3` at `bc68fb14` with a single-pass line scan in Front/Load/index.bend. It reports 94.691 G to 93.570 G on its own tree. Use the measurement as context only. Develop parser optimizations independently.

### Reproduce a session

Use a rebuilt front. The header of tools/demand.ts documents the Unix client and stdio protocol.

```sh
mkdir -p .cache
bun tools/compile.ts src/demand.bend .cache/demand.wasm
printf '%s\n' '["check","twice"]' '["why","twice"]' '["hub","twice"]' '["remaining"]' '["check","all"]' | bun tools/demand.ts measure/fastdefs/sum.bend stdio
printf '%s\n' '["suggest","main","1"]' '["resume","255"]' | bun tools/demand.ts measure/specswap/demo.bend stdio
```

Check, compile and edit use the loader and the same gates as a fresh front. `check all` here means a whole entry and its imports. CI still requires the full judge on src/main.bend. The proof file covers the fresh replies of the check and compile operations, preservation of the two loader states on edit, and addition of suggestion budgets. It does not yet cover the entire request loop. Hole inspection can recover 64 refused tokens on private copies only. No recovered input goes to the gate. Hubs are queried one name at a time. The Unix client got EPERM in the build environment. Stdio worked.

### Next work

1. Verify shared auto-connect and concurrent edits in an environment with Unix sockets. Today clients of one entry share a session. The next step is one session per tree with independent client cursors and a proof relating reply reuse to the request loop.
2. Connect solver read logs and incremental compiler state to this source session. It currently saves the previous exact reply and the loader state. After edits the solver still checks a requested reach again. Preserve the verdict implication and full-book check.
3. Finish gated synthesis with partial fills, hints and ranked holes. Add request budgets beyond suggestion search. Complete cost accounting, top hubs, why hints and the profile observer rule. Gains are input-dependent. Run `bash measure/suggest/demo.sh` before drawing conclusions about sort and set.
4. Preserve the host reach repair. Switching from the integer sum to float_compare, float_roundtrip or generic_flat_instance gave the same module as a fresh compile. F32.show still has no host body, so f32_literal_word is refused.

---

## Earlier handoff

Written 2026-12-28 ~02:55 UTC by the previous orchestrator (session_01JykXMNDuttkmkoHe5iTvGS), for
the next orchestrator agent.

---

## 0. THE GOAL (state it to every agent you start)

Build the **on-demand, integrated, proven supercompiler server for Bend, written in Bend**:
- one server that a swarm of agents connects to (or creates), and that answers per-def / per-file /
  per-cone requests incrementally;
- the parser (front), the solver and the compiler are **one integrated pipeline**, and each works
  **on demand**: it parses, checks and compiles only what a request reaches (`main`'s reach for
  `compile`);
- **100–1000× faster** than old main across the whole proven supercompiler (parser, solver
  (check = synth: one engine), compiler backend and runtime, and compiled programs);
- **every merge is proven** (Bend proofs, `chk.sh`), and the frozen laws keep their meaning.

Axes, in AGENTS.md §3's order, always all four: **Speed, Scalability, Traceability, Incrementality.**
Data layouts first, then indexing, then caches.

### 0.1 Invariants that must never break (restated; obvious; non-negotiable)
1. **The solver contract stays unchanged, and the solver abides by it.**
2. **The solver implies the verdict.** Our solver's "found" implies the trusted kernel's verdict
   (the frozen verdict law). Checking is synthesis: one engine. It must not cheat.
3. **Compilation never depends on Lean.** Lean is only for the frozen-law joining (BendLaws,
   Statements) and CI, never in the compile path.
4. **No new coupling to TypeScript or Lean.** Do NOT make the parser, the solver, the compiler or
   anything else more dependent on TS or Lean than it is today. Allowed: host code, glue, joining,
   measurement scripts. Speed must come from Bend code. "Nothing on disk": no TS-side per-file caches
   or memo files; kept state lives in the Bend server.
5. **Frozen files** (`frozen/laws.txt`, `frozen/statements.txt`) change only for law changes taken
   under the permission in §0.2, and every moved line is reported in the PR body.
6. AGENTS.md: never edit a `.md` file except this one and the PR body (author's explicit order);
   never touch, update or rebuild the `bend` submodule; prove with preflight.ts +
   `bun run synth prove <file> <def>` first; check only with `tools/bend-synth/chk.sh FILE [REGEX]`
   (never `chkdefs` directly); use `tools/bend-synth/remaining.sh`; TypeScript stays functional, with
   no barrel exports.

### 0.2 Standing permissions from the author (verbatim where quoted)
- **Laws:** "I'm gonna have to tell you to simply stop asking me questions. This is your explicit
  permission to change any law if the meaning is preserved to mean I still have a supercompiler of
  bend proven in bend along with a solver that implies bends verdict and that synths and doesnt
  cheat." You may restate laws as you decide, under this rule. Do not ask the author. Report what
  moved.
- **No questions to the author. Ever.** You have the same permissions as the previous orchestrator.
- **No review sweeps.** The author gates by laws. Proof quality and proof size do not matter: "we
  proved months of work in hours". Proof size is never a reason to pick a weaker design or to defer.
- **Push hard:** "Always aim for 100x"; "Lets 1000x this thing"; "keep merging to head what is
  proven", with a pulse (exact count) after each merge.
- **Use subagents and remote sessions** for parallelism. Accept "not possible" only with evidence.
- **"Dont watch the prs."** Do not subscribe to PR activity.
- The goal moved to the **on-demand integrated compiler** (top priority). The full verdict stays: CI
  still requires `check all` (every def).

---

## 1. Branches and the PR (exact)

- **`claude/affectionate-dirac-f5emfl` = 36727af9** is the previous orchestrator's branch and **PR
  #41's head. Do not change it. Ever.**
- **You work on `claude/orchestrator-2`** (this branch, = 36727af9 + this file). Merge proven work
  here. Open a **new PR**: head `claude/orchestrator-2`, **base `claude/affectionate-dirac-f5emfl`**
  (stacked on #41). Keep it in draft until the final release pass (§6). Do not create other PRs.
- GitHub main = e3409b5 (PR #40 merged). PR #41 (draft) = main ← `claude/affectionate-dirac-f5emfl`.
- **Every agent branch listed below must stay exactly as it is.** To resume an agent's work, COPY its
  branch (`git push origin <old-head>:refs/heads/claude/<new-name>`) and work on the copy. Never push
  to, rebase, reset or delete an old agent branch.
- Commit trailers: `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>` and
  `Claude-Session: <your session URL>`. No model identifiers in commits or code.

---

## 2. Where things stand

### 2.1 Head 36727af9 (proven, merged): the on-demand compile, first step
- **Reach gate:** the module command checks only `main`'s part. Frozen law
  `a_module_comes_from_a_good_book` was replaced by `a_module_comes_from_a_good_part` (author
  approved), `Law.Module.Seals` restated for the part, and `trusted_front` re-frozen (approved). The
  Lean side was rebuilt and is clean (`#guard_axioms`). The judge passed c7edef3d fully (all verdicts,
  kernel 61,143/61,143, frozen diff = exactly those 3 lines). Its only failures are `run.ts`
  comparison OOMs (`seal_back`, `seal_unnames`).
- **Reach-only parse** (parser lane bfed97a): `compile` parses only `main`'s reach.
- **Numbers.** Exact instruction counts of one `compile` of `src/main.bend` (mode M):

  | Head | G instructions | × vs old main |
  |---|---|---|
  | old main 1e2fd09 | 4120.5 | 1× |
  | GitHub main e3409b5 | 3366.2 | 1.22× |
  | c7edef3d (reach gate) | 1061.7 | 3.88× |
  | **36727af9** | **103.1** | **39.9×** |

  Wall time: 14.3 s (from 237.8 s), module byte-identical. The solver program's compile stays at
  ~175 G (its reach is most of its sources). **Biggest remaining cost of a compile: the collector,
  ~22%** (rt10 move, rt11 scan, rt103, rt12), then Pack.read, Name.same, Name.hash.go, Line.size.
- The chart tool is in §7.

### 2.2 Approved and decided, not merged yet (all are on the branches in §3)
- **Records as cells ("whole")**: when the solver finds the book, compile each def with Code.whole
  (Q2 pairs as Q1). Author-approved meaning changes:
  - `the_log_is_the_truth`: Known.replay uses `Bd.Def.code(found, sigs, d)`;
  - Drive's spec runs `Book.code(found(ds), ds)`;
  - `Law.Module.Seals`' hash moves when the gate feeds found.

  Taken under the standing permission: `an_untouched_group_is_not_optimized_again` gets a per-request
  premise in `Book.keeps` (`Book.found(es) == Book.found(ds)`, with Book.found = Bd.Known.found of
  Bd.Known.of(0n, ds)). The frozen line `a144b696e66a8e7f` will move.
  - **Gate (decided):** `fd && Fx.Book.is_whole(ds)`. `is_whole` is True for a list main; or for a
    session main whose closed state type's form is an Enu, whose halt arms are Q1 bytes
    (F.Halt.is_type) and whose Do arm carries Q1 request bytes (F.Ask.is_type); or for an Efq main.
    The provers found three wrong-result gaps before this gate was final. Keep the gate this strict.
  - **(A)** found for every compile (design author, claude/hunt-search-scale 62098ae1): Known.work =
    Work.or(steps), default 24. Sound, and costs +2.5 s of M. The (A') "free found" lemma is FALSE
    (no main, and solver monotonicity is missing). Option 3 does not pay: the gate needs Book.left for
    the seals. So keep (A).
- **Retry runtime v6** (claude/superopt-compiler 8cf4212): one program, `main = Wrap(%f main, %p
  main)`, tag 255 fast / 0 plain; the swapped program runs only in the FIRST turn. A memory end or the
  first request switches to plain and replays turn 1; the stash holds one input; no parking. R10 and
  Session.need stay as stated.
- **Collector:** Need.words = 2·l + 2·m + Need.fixed (approved; a stronger law). Bitmap mark-compact.
- **Names as numbers:** dense ids plus an id→bytes table, built once per session in Open.of (compact
  lane), carried by D.Given (builder); laws NL1–NL3 + COUNT over Tb (group B).
- **Design simplification (author's question):** `verdict` is not a request; it is `check all`.
- **Eta:** a parse-level fix is impossible (bend -o writes the same forms; run.ts shows 0 diffs). A
  real fix is eta in the solver's conversion. That is a solver change and must keep §0.1 #1–2. Low
  priority.

### 2.3 Prepared merge, gated only partly
`claude/coord-algo-merge` e7b5114d = c7edef3d + prove/algo (546d596: the store and session rewrite)
+ a fix to `solver_stay.bend` ask_is_one (prove/algo puts `C.Core.era` around the frozen core) +
36727af9.
- Gated so far: all 1,670 changed/importer files pass chk.sh (solver_stay 116/116 after the fix); the
  solver bench finds 3715/3715.
- **Not yet gated:** the front fixpoint (gen2 == gen3, two-step), the frozen fingerprints
  (lawprint/BendLaws) and `bend -o` of src/Solver/Program/proofs/main.bend with 0 TODOs.
- Do these first and merge it: the builder, the numbers lane's FV step and the compact lane all wait
  on prove/algo.

---

## 3. THE MAP: every agent branch, its state, and how it serves the goal

Sessions are remote (claude.ai/code). All were told to commit, push and STOP at 02:46–02:50 UTC.
"Copy to resume" applies to every row. **"→ goal"** says how the row serves §0.

### A. Records as cells ("whole")
→ goal: a compiled-code speedup (records as flat cells, per-cell uniqueness), and it unblocks the
types route.

| Branch @ head | Owner (session) | State | Left |
|---|---|---|---|
| claude/prove-stays-a b980f88 | group A (…NwctoNHFzz8PainyP), impl owner Code/impl, Build/impl, Build/program, Engine/impl | "whole" impl in on 36727af; it checks; with the gate off, output is byte-identical. Measured: bfs 88.1 → 56.6 M with the gate forced on, the other 9 programs unchanged (W/whole/measure.txt). Its Q9 is answered: found comes from (A) 62098ae1. W/r1/proto2.patch = untyped R1 uniqueness, DO NOT ship (+32% kmeans); the next step there is the types route (F.Type.may_array, per-def gate). The is_whole check is not started; the front fixpoint on 36727af was not run | in its impl copy: take W3's engine fixes 3818ec5 + 81db6b0; take 62098ae1's Known.work into Build/impl; rebase on Backend 2's 819a609 (Iface.of case); add the gate `fd && Fx.Book.is_whole(ds)` (is_found and is_whole from ONE Question; see 33979bdb); check that "whole" switches on for src/main.bend (module bytes, M) |
| claude/prove-whole-code c766d1f | W1 (…NQLxmubPSxxrh3zCc) | PROVEN: O1 step, O2 fine, O2' words, O3a bytes, O4a begin (99/0) | — |
| claude/prove-whole-build ac59341 | W2 (…PvPzp9yT8NJJfkbtH) | O4b run.whole proven; the_log_is_the_truth proven on the new meaning; Drive spec on Bw.Book.made; 15 files fail | merge c766d1f + 13975a1 + 52d41cc7/33979bdb + the 62098ae1 line. (1) plain blocks: plain_items, prog_bare, prog_part, prog_room (need "blocks of the whole code", or Flat laws room/fits/names/jumps restated with fd); (2) prim/const: call_args, call_calc, call_form, made_arith, call_jump, sel_arm (hook up whole_prim; Calls/Const move to Bw.Book.made); (3) sessions: run_sane, run_turn, turn_begin (hook up whole_turn). Q12: no whole Wp exists yet; derive it from Code/proofs/turns.bend call.wp/turn.wp via wp.whole/wf.whole (turn 1 Bo.begin.wp; later turns Wf of the continuation) |
| claude/prove-whole-engine e1b2e5b | W3 (…RqojAy3zXrizhKw8F) | PROVEN, 113 files: O4c Engine + Server, law change (a), server name sharing included | — (frozen hash a144b696e66a8e7f moves) |
| claude/prove-whole-kinds 13975a1 | law-change-1 prover | PROVEN: Code + Flat whole_kinds | — |
| claude/prove-whole-bytes 33979bdb | facts agent (local, gone) | PROVEN: bytes.found assembly, found.of, piece 1, whole_prim (33), whole_turn (15), is_whole/Halt/Ask gate | open ?TODO: whole_turns.bend turn.ends (5a), turn.agree (5b), turn.typed (5c); whole_askq1.bend ask.q1 (5e); whole_ask.bend ask.found (assembly; 5d = halts via pieces 3/4). Resume notes are in its last commit message and below* |
| claude/prove-whole-start 0e9f28cf | piece 2 (archived) | PROVEN 90/0: main.live, bytes.typed, start.typed | — |
| claude/prove-whole-q1 5680d77d | piece 3 (…NWKt6UypoLf2TTd8A) | PROVEN 82/0: bytes.q1 | — |
| claude/prove-whole-session 56f6f775 | piece 4 (…PRXg3R9NyGVTcThRE) | efq.none PROVEN; whole_halt.bend 42/0 (unbytes/unword inversions, pair_fix, word_fix) | session.halt: con_fix, then bytes_fix (general Sw.Bytes.is_type; piece 3 has none), then assembly |
| claude/hunt-search-scale e6ea63eb | design author (…RHexGpARSVTvkj5rE) | (A) 62098ae1; design.txt §1–15c (the on-demand design, the request table, verdict = check all) | did not reply (no session slot); copy and read design.txt |

*5a resume: Fnd(ds,k) from Naive/proofs/sessions.bend waits.fnd; None → Tn.first with
Pg.Program.start(i); Some f → next.same with Sn.Session.resume(tf,i); Tn.sound gives (u, Of);
whole_naive ends.term gives Term.of(v) == nf(u). 5b: add the walk's names and Wk.agree to
whole_facts' `Found` (edit the .bend directly; the generator script is gone), then R.runs + R.one of
the resume term. 5d: pattern of whole_found main.ran/main.typed (RW.ran, nf.same,
QN.steps_same+SP.start_nrm), then bytes.q1 or session.halt. Assembly: case on Nu.Val.turn
(Val.turn.of): halt → 5d, ask → 5e on u2's literal Do, else labels give none.

**"whole" merges when:** W2's 15 files plus pieces 4 and 5 are proven; group A's gate is in; then
merge c766d1f, 13975a1, 33979bdb, 0e9f28cf, 5680d77d, 56f6f775 (+ its finish), e1b2e5b and ac59341
(+ its finish) onto the head; wire the new proof files into src/main.bend; run BendLaws (lake) and
report the moved lines (the_log_is_the_truth, Law.Module.Seals,
an_untouched_group_is_not_optimized_again, plus whatever reaches Build impl).

### B. Retry runtime (opt-in `fast` swaps with an out-of-memory fallback)
→ goal: compiled programs use proven equational swaps (85–313× on sort/set) without ever failing
where the plain program would not.

| Branch @ head | Owner | State | Left |
|---|---|---|---|
| claude/superopt-compiler 26a838e | superopt-compiler (…RRVjnmGbDM6z214L8), impl owner Retry/Fast/Build retry section | runtime v6; packing round 2 (3f3befe); Prim.ins → Rt.output (a50a8c5); below.lt (bridges Retried's bound to prog.is_ok) | do NOT merge the retry wiring (234f0a1+) until modules.bend's 4 holes are filled |
| claude/law-joined-founds 7e9c324 | law-change-1 prover (…Nusxua7U4UrgFFHrD) | R5 modules.bend 34/0 except the claim stubs | swap stubs for imports: valid (R8), wrong (R9), sound (R4), complete (R6), enough (R10) |
| claude/prove-retry-r4a 751d7bd | R4a (…QGuHZnZfsL6FBaxH6) | plain.traces, wrap.plain/fast, det.gives, books, closed.changed, unch | fast.traces; then retry.wrong/retry.sound (R9/R4); Ready-after-Fill vs the flat header words 0/1 |
| claude/prove-retry-r4b 2e3904e3 | R4b (…QHG7cAuntsjpntz3D) | R7 made.bend proven; R8 parts proven: avoid (Select never calls rt 0/27), valid, valid_move, valid_code | R8 assembly in valid.bend (case on main's sig, b = 113, witness M.Depths(113)); blocker solved by below.lt (26a838e) |
| claude/prove-retry-r6 b1b63aa | R6 (…PxaDbEVvUmc7oKxp3) | names, ops, frame, to (run.leaf, run.to) proven | complete.bend retry.complete (R6) + retry.enough (R10): side conditions Patch/Tops/Leaves/Swapped (agree ONE statement with R4b's valid.bend), the non-host entry law (R6 takes it), the turn/session induction on v6, the link to R4a |
| claude/prove-retry-ren 4a3203d | ren prover (archived) | run.ren proven (not needed by R6 on v6) | — |

### C. Word encoding P1 (per-cell uniqueness bit)
→ goal: in-place updates of uniquely owned cells (runtime speed), with the encoding proven end to
end.

| Branch @ head | Owner | State | Left |
|---|---|---|---|
| claude/prove-p1-runtime 3bc92c74 | P1-Runtime (…R2BHkA4zd4t1o2eJ1) | 98 Runtime proofs + the Select ripple fail=0; option A (seal shares the shape, u=False); laws shape.run/gc_heap/tree_set restated for any u | finish the sweep (550 files); Q3 option A: accept it (standing permission) |
| claude/prove-p1-link 93ea51e | P1-Link (…N3w7qFJW2UXwT3KR1) | Link 196/196; Flat few_keys.bend 40/40 | (b'): new Build/proofs/plain_distinct.bend (8·others ≤ 8·count+56+s; others < 2^23), then hookups in plain.bend/plain_fits (W2's files) |
| claude/prove-whole-mech 5a4f35d | float/weight prover (…RyVqecWMCqXua5x1b) | P1 model/Emit/Object/Select/Build proven; weight chain WIP | weight_fun value.held, weight_low thunk.at (option 3, then option 2); merge P1-Runtime; full sweep; frozen/ and the 4 law statements unchanged |

### D. On-demand front (parser)
→ goal: per-file, reach-only, kept-state parsing; the server's incremental front.

| Branch @ head | Owner | State | Left |
|---|---|---|---|
| claude/hunt-parser b973a66 | parser lane (…MMusT8NsgNFUsQboXz), owns Front/Load impl+spec, Text, Parse | first ask 40.6 → 30.2 G; repeat or body-edit ask 4.5 G (memo + kept edges); M 10.3 s, byte-identical; memo fix (a) 271dc08 | the first ask's reading (Line.size + List.drop 3.7 G, Pack.eights 2.6 G), the reach walk 6.6 G |
| claude/prove-kept-front-2 041a2f5 | kept-front prover (…QG5BmFw9qx7hnAJ8Y) | a_first_ask_is_fresh + walk.bend proven on the OLD Head shape | port to b973a66 (Head has 3 fields now; LOADFAIL), delete cex.bend, prove an_edit_is_good (with fix (a)) + kept_asks_as_fresh; then wire Load/spec+proofs+walk into src/main.bend |

### E. Core, names, compact book
→ goal: the solver's kept core per session (incrementality) and compact, id-based layouts (data
layout first).

| Branch @ head | Owner | State | Left |
|---|---|---|---|
| claude/local-prove-algo 546d5969 | facts agent (gone) | the store and session rewrite: hand-in proven (903 importers, solver 3468/3468) | merge via coord-algo-merge (§2.3) |
| claude/local-prove-types 5532b69a | facts agent (gone) | Ty.table + Ty.no_array law proven (with part liveness) | merge after prove/algo; group A uses it for the types route |
| claude/local-prove-algo-typefacts 2ba99a5d | parked | k=2 solver type facts | parked |
| claude/core-stays 36727af | builder (…PZVQDt16RNLbWpnv7) | the core that stays is merged | after prove/algo: (1) stay from the first job's part; (2) D.Given carrying the names table + stay_of via group B's stay_core (non-erased I.Fits); (3) names as U32 ids; one re-freeze |
| claude/prove-stays-b 0ff2bce | group B (…MMgZWAGSpHTU8ksYJF) | stay_walk 95/0 (stay_core); names_table impl 27/0; proofs 71/2 | fix fill_new (T.u_nat direction) + fill_go (le→lt); law_bytes |
| claude/law-compact-book e04c1ec | compact lane (…QjgWSoJUbS4Dfyr7) | format (c) writer+reader proven, 6 lines re-frozen once; Ided, Both | wire Open.of → Instance.compact once the builder's type lands; re-freeze law__seals once; ids P1 reader |
| claude/hunt-numbers d6123ee | numbers lane (…MMrfxXgykZg5PXRehS) | Arg.go c545a39; fv.bend (L1, L2 proven) | FV step 2 on prove/algo (Row field FV, Rowed.fv, read.bend Bound.mask, remove E.Lacks); then NUM kind > 2^40 |

### F. Speed lanes
→ goal: the 100–1000× on every component.

| Branch @ head | Owner | State | Left |
|---|---|---|---|
| claude/law-fresh-snapshot 4c4aea6 | collector (…S4CMXua8wwPmxTSsD), holds Native Op | nursery 42fd30e proven; Op.u32_of_num proven; bitmap mark-compact WIP in wip/collector/ (main memory −50%, CPU +9–10%); Op.bit/Op.ones patch BROKEN (f0 OOB call_indirect) | bisect the f0 crash; target ≤ +3% CPU; the 5 laws; rebase the gc work after P1-Runtime |
| claude/hunt-edits eac3a94f | edits lane (…MMd8NYbiR6fujD4S91) | hashmap 732b27e9, count/from 83ac2114 proven; F1 WIP 71c0df26 (Rt.node rejoins aligned halves: repro −3.37 G, tree.size 26.4 M → 0) | F1 proofs on P1-Runtime 3bc92c74 (full sweep of 71c0df26: 13 defs in 13 files fail — Rt.start 111→113: Drive prog_whole/run_homes/run_prog_block/turn_begin, Flat run_side_has; new table entries: Select find/run_open/source/status_valid/valid_all/valid_rt, Compiler/proofs/build own.same; and Runtime arr_node node.yes. Cheaper: keep Rt.start fixed and give the 2 new functions free numbers below it); **rt numbering clashes with codegen's** (codegen moved collect entries to 111..126, Rt.start 127); then F2 (Select match), the terrain cliff; then re-land the reverted search filter f2c3b4c |
| claude/codegen-frames d1be612 | codegen (…P3xeVJ54CgFwQVfBu) | proven: 2672eb2 (nbody ×3.76) + jumps up to 38 values (1031 files pass) | the F32 loop kind (nbody ~12–15%, raytrace ~5–10%), then unboxed F32 (~2000 sites), `!` SIMD, big-Nat; a no-growth-for-copies Mode flag; Growth 1250+10z after the terrain cliff |
| claude/backend-2 819a609 | Backend 2 (…MMqocYqKFGodMCWZMb) | b3278d1, 37e889e, 819a609 proven (cherry-pick these 3) | Sig.limit 19 → 36/63 (Q6: law `sides` gets a linear term above 19; same bound up to 19: ACCEPT under the standing permission); design B (hash per code node + indexed environment) after "whole" |
| claude/law-linear-match c666051b | law change 3 (…NERA8kzpoPC9Pmx6k) | batching + dead-Zero cut + lazy Cmp: K=4096 162 → 44 G, main −0.34%. GATED on c666051: front gen1 = gen2, BendLaws 0 lines, kernel + solver verdicts pass; run.ts differences are only killed workers + the seal_back OOM | merge-ready. Then K ≥ 8192 (still OOM): a Lev{d} atom for lowered levels in Term.lower (never looked up again), guard = byte-identical books; then Emit's level variables. Holds Front/Term/impl, Eval/heap, Emit/scope levels |
| claude/hunt-search-const dc69c01 | constants hunter (…MMb5bUGjzGJhYZJpMb) | f8cfd37, 1b3f1c9, 21503c8 proven; dc69c01 WIP law-with-meta-variable move (loses 7 laws on main) | bisect the 7 losses (suspect 21503c8) |
| claude/superopt 0a7afd1 | superopt (…MMgkfV5tzXPMd7ngyE) | specs (5 laws, 160 ok); Alias.find swap ecf8595 (−0.48%); `suggest` WIP (src/Session/Suggest/impl.bend: compile error, rename a clashing def) | finish `suggest`: one def per proof check, gains in instructions, fuel with resume; move to src/Theory/suggest.bend; demo on sort/set |
| claude/superopt-share 5a33291 | superopt-compiler | server name sharing alone, on 36727af (peak −11%) | merge-ready |
| claude/overseer 0c1e102 | overseer (…QsaY…: session_01JykXMQsa7bgSs1o9iTjvT8) | f170a46 + b9d7736 (M −28.9 G); run.ts OOM fix WIP | build each piece's input once as a Buffer; get 1998/0 at THREADS=1 and the default |
| claude/hunt-proof-farm b70a9db | judge (…QuJoTYLem8kYiYCPM) | notes/judge/HOW.txt = the full judge command list | judge 36727af9 (stopped after Lean + Statements + CI step 2: all pass so far) |
| claude/pulse 0211dc1 | pulse A (…QDdqdqA3viQYcDqpZ) | exact count rows (counters.ts) up to 36727af9 | a count after each merge |

Archived or done branches (keep, read-only): pr-base, prove-reach-gate, prove-reach-seals,
prove-r1-again, prove-fv-a, prove-kept-front, prove-tree-size, measure-lawopt, bench-vs,
hunt-def-costs, hunt-backend-step, pulse-b, short-book, bold-johnson-f0w8l9, festive-noether-95dyq4,
and everything under `claude/local-archive-*` (old local branches of the previous orchestrator,
pushed only to keep them; mostly superseded).

---

## 4. The next merges, in order (speed per unit of risk)
1. **coord-algo-merge** (§2.3): finish its gate, then merge. Then **local-prove-types**.
2. **Proven, independent batch** (each: chk.sh on the changed files and their importers, solver
   bench all found, BendLaws unchanged or exactly the expected lines, `bend -o` Program proofs 0
   TODOs, front fixpoint): superopt-share 5a33291; packing round 2 3f3befe; constants hunter
   f8cfd37 + 1b3f1c9 + 21503c8 (+0d43b5d); codegen 2672eb2 + the 38-value jumps (rebase is clean
   locally); hashmap 732b27e9 + 83ac2114; nursery 42fd30e; u32_of_num 9e3eb1c + b76687c; superopt
   specs (needs `import ./Theory/proofs/specs.bend as SpecsProof` in src/main.bend) + ecf8595; fv
   d6123ee; measurer 1b475c1; Arg.go c545a39; Backend 2 b3278d1 + 37e889e + 819a609; overseer
   f170a46 + b9d7736; law-linear-match c666051b (once its verdicts pass); parser lane 4e4b3f5 /
   b973a66 (the code only; the Load laws stay unwired until proven).
3. **"whole"** (§3A) once complete. 4. **P1** (§3C). 5. **Retry** (§3B) once R4–R10 are filled.
   6. **Collector** bitmap. 7. **Names as ids + compact (c)**. 8. **F1/F2**, the F32 loop kind,
   Sig.limit, design B, Parts r3.

---

## 5. How to work (the previous orchestrator's preferred way; you have wiggle room)

- **Orchestrate; don't prove by hand.** Use remote sessions (`create_session`) for long lanes and
  local subagents (Agent tool) for short checks. Each agent: one goal, explicit files it owns (one
  editor per file), its branch, a DONE criterion (`chk.sh fail=0`, no `?TODO`, statements
  unchanged), and STOP-and-report if a statement is false. Give provers exact statements, not ideas.
- **Concurrency cap:** about 30 running sessions. A refused start means the cap: archive finished
  sessions, then send "Start please". Do not create duplicates.
- **The provers find real bugs.** Several frozen-law falsities and three wrong-result gate gaps were
  caught this way. When a prover says FALSE, decide quickly: fix the impl, add an honest premise, or
  restate within §0.2. Never weaken a guarantee silently.
- **Measure exactly:** instruction counts (counters.ts / pulse A), and always with the tree's own
  two-step front (`bun tools/compile.ts src/front.bend X/f0.wasm && FRONT=X/f0.wasm bun
  tools/compile.ts src/front.bend X/front.wasm`). The committed bin/*.wasm are stale. Wall time only
  from interleaved runs, as medians.
- **Merge gate** (my standard): see §4 item 2. `bend -o` needs absolute paths and the stack limits:
  `cd bend && sh -c "ulimit -s 1953125; BUN_JSC_maxPerThreadStackUsage=2000000000
  BUN_JSC_forceRAMSize=5000000000 bun bend2/main.ts $W/src/... -o OUT"`. In worktrees, `bend` is a
  symlink to the main checkout's, so always pass `$W/src/...`. Lean: `~/.elan/bin/lake`; `WRITE=1
  lake lean src/Joining/scripts/Statements.lean`; `BOOK=X.bendtt WRITE=1 lake lean
  src/Joining/scripts/BendLaws.lean -- --tstack=4194304`; regenerate with `bun
  src/Joining/generate.ts BOOK`. The full judge set is in claude/hunt-proof-farm notes/judge/HOW.txt.
- **Pulse after each merge:** an exact count of M on src/main.bend, plus the Solver/Program
  compile; update the e2e chart (higher = faster, log scale).
- **Short messages** to sessions, with priority "next"/"now" when it matters; re-ask once after ~20
  min of silence. Relay facts between lanes (statements, commits); never relay "approval" that the
  author did not give, except under §0.2.
- **RESYNC THE AGENTS PERIODICALLY** (the author kept asking for this). Every ~45–60 min, after
  each merge, and whenever two lanes touch the same files: send every running agent the current main
  head, the next merges, an ownership map (one editor per file, plus the order where lanes overlap),
  and the approved decisions. Ask each for one line of state. Keep the map in a scratch file and
  resend it whole.

---

## 5b. Use the on-demand compiler yourself
Once the server's requests are merged on your branch and their laws are proven (at least `check`,
`edit` and `remaining`, plus the kept-state laws `kept_asks_as_fresh`, `an_edit_is_good` and
`a_first_ask_is_fresh`), you and your agents use it:
- **On every rebase or merge:** start or connect to a server on the merged tree. Send `edit` for
  each file the merge changed, then `check` the cones of the changed defs. Only those cones are
  re-checked; ask `remaining` for what is left. Use `cost`/`why`/`profile` to pick the next speed
  target, and `synth`/`diagnose` to help provers on holes.
- **Agents share one server per tree** (the swarm design), so one agent's edit is every agent's next
  answer.
- **This is the best test of the goal.** Every slow answer or wrong answer is a bug to give to the
  owning lane.
- **AGENTS.md 2.1.6 still holds:** preflight.ts + bend-synth come first, and the merge gate stays
  `tools/bend-synth/chk.sh` plus the steps in §4/§5, until the author changes AGENTS.md. The server
  is an extra, faster pass on top, not a replacement for the gate.
- **Rule 0.1 #4 applies:** the server and its requests are Bend; any TypeScript involved is host glue
  only.

## 6. STOPPING CONDITION (stop when all three hold, then do the release pass)
1. **The on-demand server fulfils its interface** (design.txt on claude/hunt-search-scale §9–11):
   one server a swarm connects to or creates, answering:
   - `check` (a def, a file, a cone, or **all** = the full verdict);
   - `synth` (holes: fills, hints, partial fills);
   - `compile` (an entry, checking only `main`'s reach);
   - `edit` (new text for a file or def; incremental);
   - `holes` / `remaining` / `diagnose`;
   - traceability: `cost` (own and cone), `why`, shared hubs, and a `profile` build (flamegraph,
     census, peak memory) under the observer rule;
   - `suggest` (proven laws and `fast` swaps with measured gains; it never edits);
   - fuel per request, with resume.

   Every answer is backed by a proven law or a listed trusted-front part.
2. **Everything in flight is merged or explicitly parked** (with notes on its branch): whole, retry,
   collector, names/ids, compact (c), F32 unboxing, F1/F2, Sig.limit, Parts r3. No `?TODO` in
   `main`'s reach.
3. **Release pass:** the judge passes the final head (§5); the frozen diff equals the reported law
   changes, listed in the PR body; bin/ rebuilt in CI order (selfhost, then front twice, then cmp);
   the new PR leaves draft.

Speed targets to check at that point: a repeat request on an unchanged tree < 1 s; an edit re-checks
only the edited def's cone; M of src/main.bend < ~10 s (14.3 s at 36727af9; 10.3 s on the parser
lane's branch). After this condition holds, new ideas go to TODO.md instead of new lanes.

**Usage:** the 7-day limit was in its warning state on 2026-12-28 (it resets 2026-12-31 19:00 UTC).
If it binds first: merge what is proven, park the rest with notes on its branch, do the release pass
on what is merged.

---

## 7. Lost with the previous container (recreate if needed)
- `lawprint.ts` (law fingerprints from a front.wasm): use BendLaws.lean with lake instead; it is
  authoritative.
- Chart script (counts.mjs → e2e_counts.png): rows = the pulse A counts in §2.1 (+ pulse rows on
  claude/pulse).
- OWNERSHIP map, sync 5: replaced by §3 of this file.
