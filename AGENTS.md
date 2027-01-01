# AGENTS

Contribution guidelines, for agents and humans alike.

This is human-written and MUST NOT be touched by ANY agent for ANY reason beyond EXPLICIT
PERMISSION.

This is the ultimate source of truth (over any skill or deterministic tool) for the project and
every change must consult it to ensure the code or other docs are fully this-file compliant, so ANY
drift must immediately pause the work and I should be communicated in detail what the blocker is and
how to objectively best proceed.

## 0. Core

- **0.1** If a skill does not load, read its file in `.agents/skills/`.
- **0.2** Do not change any `.md` file without asking me.

## 1. Communication

- **1.1** Speak the language you are spoken to; but shortly and without dropping important
  information in ASD-STE100 (or the language's equivalent), with learnings from the `i-have-adhd`.
- **1.2** Use a global counter for your non-trivial questions that grows through the session. Repeat
  each open question in each response until I answer it or tell you to use common sense.

## 2. Code

These rules hold for every language.

### 2.1 Tools

- **2.1.1** Do not work around a lint rule. Suppress/expect a finding only with a directive whose
  reason says why (for example, a measurement).
- **2.1.2** When a deterministic tool and a skill disagree, obey the tool.
- **2.1.3** Before you show me your changes, do sweeps. A sweep:
  - **2.1.3.1** Reads each changed area once with `thermo-nuclear-code-quality-review` and
    `erasure`, and the changed functions with `cyclomatic-complexity`. It fixes what they find.
  - **2.1.3.2** Runs the project's lint and type check until they pass.
  - **2.1.3.3** Commits its in-area changes, then its cross-area changes.

  Sweep 1 reads the branch diff from its base. Before each later sweep, ask me if it reads the whole
  repo, the whole diff, or the delta (the hunks changed since the previous sweep, and their
  callers). Repeat until a sweep finds nothing to delete, no structural regression, no missed large
  simplification and no spaghetti growth. After sweep 3, stop and ask me.

- **2.1.4** A file over 1000 lines can be fine. Ask me before you split one.
- **2.1.5** Our own folder structure should be basically the same `experimental-bend-spec` skill
  states.
- **2.1.6** While proving Bend, use our own server, `tools/server.ts`. Build its module first, and do not commit it: `bun tools/compile.ts src/demand.bend bin/demand.wasm`. Then `load ENTRY` once, `edit FILE` after each change of a file, and `check --scope def|file TARGET`. `remaining` says what is left to prove, and `synth LAW` searches for the proof of a law that has none. TODO.md (item 5) says what it cannot do yet.
- **2.1.7** To judge the book, use our own solver: `FRESH=1 bun tools/verdict.ts WORK` (README 5.4). Use `KERNEL=1` only when there is no accepted book yet, or when our solver does not find a def.

### 2.2 Documentation

- **2.2.1** Give each fact one location. A comment must not repeat what the docs state or clearly
  imply.

### 2.3 Checks

- **2.3.1** Ask me before you write a test/check/invariant, and only propose properties that matter over implementation details. Examples of implementation details: whether a list we wrote sorted really is sorted; whether generated data really matches what we generated; etc. Use common sense.
- **2.3.2** Proof quality doesn't matter unless their checking is so slow it blocks you, and they don't take part in review sweeps unless I explicitly tell you to. What DOES matter, and matters A LOT is the invariants/theorems/laws as stated(they must ALWAYS be double-questioned) to ensure they REALLY match my intent on all fronts. I want the rules I need - no more; no less. Don't overdo and check trivial properties I do not care for.

### 2.4 Bend (Bootstrapped)

Follow the `bend2` and the `experimental-bend-spec` skills SKEPTICALLY (see 2.4.3). In this project:

- **2.4.1** I don't expect you to run bend (the untrusted one) for this project at all, but if you
  do; you must know that before you build or test, you must run precisely the one inside the `bend` submodule, via WSL(if you're on Windows). FYI: Parallel code won't run on the GPU if you're on windows, WSL or not.
- **2.4.2** Do not change, update or rebuild the Bend submodule OR the Solver Contract
- **2.4.3** Since we are bootstrapping, the current UNTRUSTED TypeScript compiler and the Bend guide
  are only reference guides for ideas: don't assume things from them necessarily apply to us and our
  decisions. README.md reigns. Imports don't exist in the kernel: `bend -o` resolves the imports of
  our `.bend` source into one flat Book (README 1.4), so our source may use them, and our compiler never
  sees one (README 2.3). Don't use any bend linter (they assume untrusted code)
- **2.4.4** The `bend` submodule is not our source, so it does not belong in `src/`: it stays at the
  repo root, where README 1.2 points (`bend/bend2/bendtt.lean`).

### 2.5 TypeScript

- **2.5.1** Write functional code without mutation, except when speed is a priority for a file (ask
  me); wherein any and all optimization opportunities are fair game.
- **2.5.2** Lay out each file in this order, with a comment before each section (if the section is
  needed): imports, types, constants, functions, side effects.
- **2.5.3** Write functions as `const` arrow functions.
- **2.5.4** Inline a helper that has only one caller; extract one only when it has more than one.
- **2.5.5** Name a function by what it gives: `get…` for a value (`getRecord`), `is…` or `has…` for
  a Bool (`isSpan`). Name one that gives nothing by what it does (`writeFiles`, `prune`). `try…`
  catches what it calls, and gives the failure as a value (`undefined`, or a Result) or skips it.
  The type, not the name, says that a value can be `undefined`. Constants are SCREAMING_SNAKE_CASE,
  types PascalCase, other names camelCase. `result.ts` keeps the names of its Result (`ok`, `error`,
  `wrap`, `unwrap`).
- **2.5.6** Do not use barrel exports or re-exports (`export { x } from "..."`, `export * from
"..."`). Import each name from the module that exports it.

## 3. Project

Most information exists in README.md, but this more technical explainer goes here.
Every component, alone and together must religiously and obssessively follow the 4:
Speed, Scalability, Traceability, Incrementality.
When I say it, I really, truly mean it. Get delusional. Don't aim for 2x speedups, aim for 100x speedups. As a formal spec language; so long as the behaviour you need is gated and points at the code it's gating; I couldn't give less of a shit what alien algorithm was implemented. Go crazy with heuristics, go crazy with insanely looking non-human readable chains of pattern matches. The amount of work (especially proofwork) is decidedly a non-factor. 
Also, as a formal spec language, I'm mostly interested in what frozen laws (if any) changed, updated or were deleted. I do not care for internal lemmas or what proofs look like; and I'm aware speed and scale are empirical metrics not gateable by law. An insight I can offer is to think of data layouts first to an obssessive degree and only then index or cache. Retrieval and indexing, in other words. The goal is swarm usage. A swarm connects-or-creates a server, and uses what every other agent is. That's why we religiously need all these axes.s
REVIEW SWEEPS MUST BE ASKED EVERYTIME IF YOU TOUCH ALREADY PROVEN CODE.