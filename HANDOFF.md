# Handoff: feature/server-leftovers

The on-demand server is `src/demand.bend` with `src/Demand/`; `tools/server.ts` is its client.

## Done

Commits, oldest first:

- `ff70472`: `check all` and `check cone` ask about every def of the finished book (before: only names of source declarations, and names not in the book were dropped without a word). Law `check_all_found_is_good`. Rows are named in one walk; a further page only after a done one.
- `02aea88`: law `check_cone_found_is_good`.
- `104141e`: merge of the base branch at `95e9610`.
- Next commit: the two laws no longer use the server's own functions; `check all` refuses foreign code, and its law says so.
- Next commit: `bin/server.wasm`, made by `tools/frontSelfhost.ts`; the CI step compares it; `tools/server.ts` uses it by default.

`src/Front/Gate/part.bend` is as at the base on purpose: the server's walk is `Cone.spare` in `src/Demand/impl.bend`, so `bin/front.wasm` does not change.

### Checks of the committed sources

- `src/Demand/proof.bend`: 371 defs and 8 law fills, 0 fail (in chunks, see below).
- `src/Demand/spec.bend` 49 ok, `src/Demand/impl.bend` 212 ok, `src/demand.bend` 2 ok, `src/main.bend` 1 ok.
- `remaining.sh` after the spec change: only the old `Parse.go` hole.
- `preflight.ts` reports one `[bracket-balance]` at `Load.emit` in `impl.bend`. That def is old and it checks.
- Not reviewed by a second person: the lemmas of `proof.bend` were checked by their author only. The two law fills were checked a second time at `104141e` and passed. The changes after `104141e` were not.
- `synth prove` was asked once (the `cone` law) and found 0. The other new lemmas were written by hand, against AGENTS.md 2.1.6.

### bin/server.wasm

It was built by `bun tools/frontSelfhost.ts WORK` from exactly the committed sources, with the same bytes in bun and node. `bin/front.wasm` came out unchanged. NOT run: the `BEND=1` variant of the tool (CI runs it; whether `bend -o` gives the same server bytes is unknown), and no live test of this last binary.

Live tests, one build before the last: `check all` refused `bend/tests/io/effect_namespace_lib.bend`, and a program that uses `IO.print` of Base was accepted. The place in that error was then a declaration number; it was changed to `file:byte of the declaration`, and this change was not run. Not measured with the refusal: `check all` on `src/main.bend` (before it: 180 s first, 5 s second, 64618 rows FOUND, 5 GB).

## The laws, in words

`check_all_found_is_good` (`src/Demand/spec.bend`): take any server state reached from the open server by any commands, and send `check all`. If the reply has rows (first byte `R`), then:

1. the front and emit give a book `ds` for the current source, from each source declaration as a root (so each law of the source has its proof: a source with an unproven law, or that does not parse, has no book);
2. no file but Base declares a foreign def;
3. there is one row for each def of `ds`, in order, with its name;
4. if the check is done and each row is `1`, each def of `ds` is typed and live in `ds`, and no name is there twice.

`check_cone_found_is_good`: the same for `check cone TARGET`. If the reply has rows, there are a book `ds` of the current source from some roots and names `ks`, one row for each. If done and all `1`: the target (its name, or the kernel's form of it when `ds` has no def of that name) is in `ks` and is a def of `ds`; the defs of `ds` with names in `ks` name nothing outside `ks`; and they are a good book of their own.

What they do not say:

- Nothing about replies with no rows (errors), about replies to `next`, or about `def`, `file`, `synth`, `compile`.
- Not that a good source gets rows, or that rows are FOUND when they could be.
- `cone` does not say `ks` is the smallest part, and does not say from which roots `ds` is. It has no clause about foreign code, and `check cone` does not refuse it.
- The three host files (`L.Path.hosts`) are dropped from the source and are not checked.
- Row counts and lengths are u32 and wrap.

Owner's decisions: `check all` refuses foreign code of the project's own files (not of Base), and its law says so. The test drive of `synth` on our own holes is cancelled. New frozen lines for the new laws are the owner's to decide (nothing in `frozen/` was changed).

## Open

No def is left unchecked. Open work:

### 1. Question on `next`

Can a `check` ever reply with done = False? With fuel 3 on a 7-def program the reply had done = true and all UNKNOWN, and `next` replied `E`. If it never can, say why, and whether done = True could cheaply be proven instead of being a premise. If it can, say what the replies to `next` say, since no law speaks about them. Report only; add no law. Not looked at yet.

### 2. Lean theorem `trusted_full_server`

Leave `trusted_server` in `src/Joining/Server.lean` (it is about the older `src/server.bend`). Add a theorem about the program of `src/demand.bend`. Nothing is written yet.

Premises, as `trusted_server`: `Book.check B = .ok ()`; `Trusted.missing B = []`; each law of a list `fullServerLaws` (compile, trace and client laws, the two check laws, the new compile law) is not missing in `B`, the book of `src/main.bend`; `FullServer.missing B (prune S) = []` with `S` the program of `src/demand.bend`; `wc` (bin/seed.wasm) writes `w` for `S`; the host runs `w` (`Serves B w qs rs`, as for the old server). `demand.bend` has its own type `Live`, so the `missing` function must swap names as `Server.Names` does.

Definitions:

    lp x := le32 x.length ++ x
    compileReq fuel := 'C' :: le32 fuel ++ lp "main"
    checkReq scope fuel target := 'K' :: scope :: le32 fuel ++ lp target     -- scope 2 cone, 3 all
    structure Row := (verdict : UInt8) (name : List UInt8) (hints : List (List UInt8))
    rowBytes r := r.verdict :: lp r.name ++ le32 r.hints.length ++ r.hints.flatMap lp
    replyBytes left spent rows := 'R' :: 1 :: le32 left ++ le32 spent ++ le32 rows.length ++ rows.flatMap rowBytes
    filesAfter before := the Bend term: Demand Spec.files (before.map Cmd.read)
    bookOf files roots := the Bend term: Demand Spec.book files roots
    closed P := for each d in P, d.T and d.v name only names of P (refsIn)
    good P := Book.WellTyped (Book.of P) ∧ Book.Live (Book.of P) ∧ (P.map (·.k)).Nodup

For any engine and choices and any requests `before` (fewer than 2^32-1 in all), with `r` the last reply:

1. compile: `Serves B w (before ++ [compileReq fuel]) rs` and `r.head = 'M'` give, for each naming `nm` with `Quans nm`, `ds P js` with: an EQUATION saying `ds` is what `Load.emit` with module = True gives for `filesAfter before` from the root `main` (`Spec.book` uses module = False, so it is not the same term); `P = Gate.without ds js`; each `d ∈ P` is in `ds`; some `d ∈ P` is `main`; no `k ∈ js` is `main`; no `d ∈ P` names a name of `js`; `P` closed; `good P`; `Runs B (serverFresh P) r.tail`; and for each `bk` that is `P`'s form with `(write bk).length < 2^26`, what `wc` writes for it is `r.tail` (lemma `Server.compiled`). Nothing that `trusted_front` promises may be missing.
2. check all: `Serves B w (before ++ [checkReq 3 fuel target]) rs` and `r.take 2 = ['R',1]` give `ds` with `bookOf (filesAfter before) Spec.roots = ds`, no foreign declaration, some `left spent rows` with `r = replyBytes left spent rows`, and FOR ALL `left spent rows` with `r = replyBytes left spent rows` and `r.length < 2^32`: `rows.map name = ds.map (utf ∘ nm.to ∘ (·.k))`, and if each verdict is `1` then `good ds`.
3. check cone: the same with scope 2: `∃ ds roots ks, bookOf (filesAfter before) roots = ds ∧ ...` (the equation must be in the statement, or `ds` could be any book); for all rows as above `rows.map name = ks`, and if all `1`: the target's kernel name is in `ks` and names `ds`, the part of `ds` with names `ks` is closed and good.

Plan agreed: prove 2 and 3 first and commit them as a theorem of their own, then say how large 1 is before starting it. Do not state 1 with a premise about the engine.

What exists in Lean: `Solver/Proved.lean` (`defs_good_book`, `good_book`) turns the Bend `Defs.Good` into `Book.WellTyped` and `Book.Live`; `Solver/Gate.lean` and `Solver/Front.lean` show the `missing` and renaming pattern; `Joining/Server.lean` has `Talk`, `Serves`, `compiled`, `self_host` use. So 2 and 3 are plumbing (a few hundred lines).

Why 1 is large: it needs a new Bend law about `Handle.compile` (the only new law allowed): the kept front and kept engine give the fresh module after any commands. The engine keeps `old_ds`, `old_t`, `loaded` and `en` across commands, so the proof needs an invariant that `en` equals a session of `incremental_equals_fresh` (`src/Incremental/Engine/spec.bend`), with `Books.same`, and so a proof about `Engine.diff` over every command. Not sized in detail.

Lean setup: `lake` with the repo's toolchain; no `sorry`, no new axioms, the `sound theorem` form; write nothing to `frozen/`.

Also to do: the comment above `trusted_server` must name the premise that the solver's answer for the book stays the same during the edits (part 4).

### 3. `dead FILE` (new server command, after the theorem, own commits)

The task as given:

- Input: the path of a source file. Reply: the names of the declarations of that file that nothing alive uses. An unknown file gives an error, as for the other commands.
- A declaration is alive when the program's `main`, or any law with its proof, of any loaded source file but Base, reaches it. `main` and those laws and proofs are alive themselves. All others are dead. Two dead defs that use each other are both dead. A template is judged by its source name, and not by its copies in the finished book.
- Use the use-graph that the front reads the sources with (`src/Demand/graph.bend`, the memo of `R.Known`), so that a use through an alias, an operator or `do` counts. No second scan of the source and no second traversal: `Reach.path`, `Reach.hubs` and `Reach.holes` already have the walks.
- `tools/server.ts`: subcommand `dead FILE`, in the style of the others, with its usage line.
- Speed: a warm answer on `src/main.bend` in tens of milliseconds, if the graph is filled. Measure the first and the second call.
- Law (owner approved): "every definition that `dead FILE` lists is really not reached by `main` or a law." State it in `src/Demand/spec.bend` about the reply of `Dm.Server.step`, from any reachable state, for the current source, as for `all`: for each name in the reply there is no path in the use-graph from any alive root to it, and the name is declared in FILE. Say the roots directly in the spec, not through a server function. Read the names from the reply's bytes.
- Add no second law. Build the command so the list is complete, and say whether the other direction ("each declaration of FILE that is not listed is reached") would be cheap to prove; the owner decides.
- Live check: in a small program, an unused def, two dead defs that use each other, a def used only by a proof of a law (alive), a template used by an alive def (alive). Then two files of this repo, and check three listed names by hand with grep.
- Add the command to the proof that each step keeps the state right (`step_ok` in `proof.bend`), build `bin/server.wasm` again, make sure the Lean theorem still holds. Do not touch TODO.md.

## How to check

    tools/bend-synth/chk.sh FILE [REGEX]            # never chkdefs
    bun tools/bend-synth/preflight.ts FILE...
    bun run synth prove FILE DEF                    # first step of each new proof (AGENTS.md 2.1.6)
    tools/bend-synth/remaining.sh
    bun tools/frontSelfhost.ts WORKDIR              # builds front.wasm and server.wasm, about 3 min, needs Lean and node
    bun tools/compile.ts src/demand.bend OUT.wasm   # quick server build, about 35 s
    BEND_DEMAND_WASM=OUT.wasm BEND_DEMAND_SOCK=/path/s.sock bun tools/server.ts load F.bend

`src/Demand/proof.bend` with no regex goes over the 7 GB limit of `chk.sh`. Check it in chunks of 60 names: take the names from the lines that start with `def ` (leave out `def Sp.`), and run `chk.sh src/Demand/proof.bend '^(name1|name2|...)$'` for each chunk (escape dots), then `chk.sh src/Demand/proof.bend '^spec:'` for the 8 law fills.

Memory: a `check all` of `src/main.bend` on the server takes 5 GB. `bend -o` on `src/main.bend` took 16 minutes and 12 GB, so a check beside it has about 4 GB on a 16 GB machine.

`synth` in the server: it needs a law with no def, asked by its full name (`Demand/proof:NAME`); on a def that has a body the reply may just give the old body back. In a sample of 14 lemmas of `proof.bend` it found 1; 12 stopped with fuel left, 1 had no answer in 15 s.

One proof note: the laws take `for +u: Unit` and use `Spec.open(u)`; with `Dm.Demand.open()` written in the law, its check builds the server and passes 7 GB.
