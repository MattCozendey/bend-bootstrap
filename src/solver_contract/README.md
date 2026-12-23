# Human Disclaimer

Only human hands may touch this file. Any documentation or source code that references or implements capabilities herein stated must reference or implement said capabilities exactly as stated with no contradiction or even refinement. If any contradiction, refinement or ambiguity is found either during development or before, all work must be paused and a human must be notified so that they decide the way forward.

# Solver Contract

**Core rule (headline):** every `found` is true, every `none` is true, and `unknown` is always allowed.

Bend2 states this contract. The author of a solver `S` proves each **by solver law** guarantee once in Bend2—holding for every value in its **For every** clause—and Bend2 checks those proofs before `S` runs.

A **domain** `D` and a **solver** `S` for `D` satisfy their **by construction** requirements by their Bend2 types or definitions; shared shapes and definitions are fixed by the contract itself. `S` **meets the Solver Contract** for `D` when all **by construction** requirements, the four operations' **by solver law** guarantees, and the read law hold.

| Why true            | About                 | Meaning                                                                                |
| ------------------- | --------------------- | -------------------------------------------------------------------------------------- |
| **by construction** | `D`, `S`, or contract | Enforced by Bend2 types or definitions; illegal ones cannot be built; no proof needed. |
| **by solver law**   | `S`                   | Proven by `S`'s author in Bend2.                                                       |
| **by contract law** | contract              | Proven once; holds for every `D` and every `S` meeting its hypotheses.                 |

## Lifecycle

Typical usage runs steps 1–4, repeating step 3 until `done` is yes (illustration only; states no property):

```mermaid
flowchart TD
  A(["I, fuel"]) --> S1["1. Compile"]
  S1 -->|"compiled, fuel ≤ input"| S2["2. Start session (B, Q)"]
  S2 -->|"session"| S3["3. Next page (fuel, limits)"]
  S3 -->|"next session (done may stay no)"| S3
  S3 -->|"session (done not needed)"| S4["4. End session"]
  S2 -.->|"or end early"| S4
  S4 -->|"compiled, batch (same questions as B)"| E(["Next session"])
```

Step 3 takes no question batch or implied verdict argument; this neither limits a session to serving one batch or implied verdict nor constrains internal storage.

## Types, Relations, and Shapes (`by construction`)

- **Opaque types (`Data` vs `Type`):** the contract never looks inside any type `D` or `S` defines, referring to them only through the relations and `gives` functions below. Only **constraint positions** and **question positions** must be Bend2 `Data` (copyable, reusable). Every other type `D` or `S` defines need only be Bend2 `Type` (single-use works, though `D` or `S` may choose `Data`).
- **Proof relations vs functions:** **holds**, **permits**, **represents**, **serves**, **covers**, both **lists** relations, **has**, and a page's **gives** are proof statements with no contract function (`S` chooses freely how a caller reads pages and cores, tied to those relations by the read law). The **gives** of an instance, question, and question batch are runtime functions provided by `D` (shapes fixed by the contract).
- **Purity:** in Bend2, an outside-world effect (file, clock, network) requires `IO(...)`, and Bend2's check covers every definition a proven law depends on—including `D`'s three `gives` functions and the relation definitions (**gives**, **lists**, **has**)—passing only if that code reaches no such effect. Thus `D`'s three `gives` functions and every code **operation of `S`** (the four operations, any read function `S` provides—proven or by construction—and each added operation with a proven law; matching runs no code) have no `IO` and depend only on their inputs. Consequently, since the four operations take no other values of `S`, all state kept between calls to them lives in compiled instances and sessions. Other code of `S` is not an operation of `S` and has no purity rule.

| Owner | Defines                                      | Proof relations                                                                                                 | Function provided by `D` (`gives`)                        |
| ----- | -------------------------------------------- | --------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------- |
| `D`   | **Worlds**, **constraints**                  | constraint **holds** in world                                                                                   | —                                                         |
| `D`   | **Instances**, **constraint positions**      | —                                                                                                               | constraint, or no constraint, at each constraint position |
| `D`   | **Questions**                                | —                                                                                                               | `obey`, `break`, or `ignore` at each constraint position  |
| `D`   | **Question batches**, **question positions** | —                                                                                                               | question, or no question, at each question position       |
| `D`   | **Witnesses**                                | witness **permits** world (`D` may provide a way to read a witness, or none)                                    | —                                                         |
| `S`   | **Compiled instances**                       | compiled instance **represents** instance                                                                       | —                                                         |
| `S`   | **Sessions**                                 | session **serves** instance, question batch, implied verdict; session **covers** question position              | —                                                         |
| `S`   | **Pages**                                    | page **gives** verdict for question position; two **lists** relations: witness, and core, for question position | —                                                         |
| `S`   | **Cores**                                    | core **has** constraint position                                                                                | —                                                         |

**Fixed shapes:** `fuel`: `U32`, meaningless in the contract (`S` spends it freely); among steps 1–4, only 1 and 3 take and return `fuel` (added operations may take `fuel`). `limits`: four `U32`s (`max_answers_per_page`, `max_witnesses_per_answer`, `max_cores_per_answer`, `max_constraint_keys_per_core`), each counting **distinct** values by **same value** (despite the names: `max_answers_per_page` counts question positions with ≥1 answer, so two verdicts at one position count once; `max_witnesses_per_answer` and `max_cores_per_answer` count per question position; `max_constraint_keys_per_core` counts constraint positions of a core). `verdict`: `found`, `none`, or `unknown` (`unknown` is not an implied verdict). `implied_verdict`: `found`, `none`, or `nothing` (`nothing` is not a verdict; implies no verdict). `done`: yes or no. Tags: `obey`, `break`, `ignore`. The contract declares tags, `limits`, `verdict`, and `implied_verdict` as Bend2 `Data` (reusable), and step 3's return value `(page, session, fuel, done)` as Bend2 `Type` (holds a page and session, which need only be `Type`).

## Definitions (fixed by the contract)

- **position**: unordered `Data` name (`D` chooses each type): **question position** for sessions/pages; **constraint position** for cores.
- **same value**: two positions, witnesses, cores, questions, or question batches are the same when equal as Bend2 values (for laws only; no function has to compute it).
- **matches**: a world **matches** a question for `I` when, at every constraint position where `I` gives a constraint, that constraint does what the question's tag asks (`obey`: holds; `break`: does not hold; `ignore`: holds or not). A question applies to all constraints of `I` at once, so solutions and counterexamples are both matching worlds.
- **answer**: a verdict a page **gives** for a position.
- **implied verdict**: `Q` chooses which verdict (`found` or `none`), if any (`nothing`), the caller need not be told. Leaving a question off a page is always allowed; see **Accounting** for when `done` yes guarantees `Q` **is true of** unanswered question positions.
- **is true of**: for `I`, `Q` **is true of** a question when (`Q` is `found` and some world matches it for `I`) or (`Q` is `none` and no world matches it for `I`); `nothing` is never true.

## Operations and Solver Laws

What the four operations take and return is **by construction**; every **Ensures** of the four operations is **by solver law**. Each **Ensures** holds for all quantified inputs meeting **Requires**, imposing no guarantee otherwise (**represents** and **serves** are defined by `S`'s spec; the four operations' laws apply whenever they hold, and a caller relies on them only where proven—by the four operations' laws on calls meeting **Requires**, or by a proven law in `S`'s spec). One compiled instance may **represent** multiple instances, and one session may **serve** multiple instances, question batches, or implied verdicts; each law holds for each.

### 1. `get_compiled_instance_and_remaining_fuel_from_instance_and_fuel(instance, fuel)` → `(compiled, fuel)`

- **For every** instance `I`, `fuel`. **Requires:** no precondition.
- **Ensures:** returned `fuel` ≤ given `fuel`; returned compiled instance **represents** `I`.

### 2. `get_session_from_compiled_instance_and_question_batch_and_implied_verdict(compiled, question_batch, implied_verdict)` → `session`

- **For every** `I`, `compiled`, question batch `B`, implied verdict `Q`. **Requires:** `compiled` **represents** `I`.
- **Ensures:** returned session **serves** `I`, `B`, `Q`, and **covers** no position.

### 3. `get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(session, fuel, limits)` → `(page, session, fuel, done)`

- **For every** `I`, `B`, `Q`, `session`, `fuel`, `limits`. **Requires:** `session` **serves** `I`, `B`, `Q`.
- **Ensures:**
  - **Handback:** returned `fuel` ≤ given `fuel`; returned session **serves** `I`, `B`, `Q`.
  - **Counts & positions:** page has an answer for ≤ `limits.max_answers_per_page` distinct positions; every answer is at a position where `B` gives a question; per position, page **lists** ≤ `limits.max_witnesses_per_answer` distinct witnesses and ≤ `limits.max_cores_per_answer` distinct cores.
  - **Verdicts:** at question position `p` where `B` gives `q`, every `found` is true (some world matches `q` for `I`), every `none` is true (no world matches `q` for `I`), and `unknown` is never false (always allowed for any question of `B`, yet still an **answer** counted toward `limits.max_answers_per_page` and restricted to positions where `B` gives a question).
  - **Witnesses:** if page **lists** a witness at `p`, then page **gives** `found` at `p`, and for `q` given by `B` at `p`, the witness **permits** at least one world and every permitted world **matches** `q` for `I`.
  - **Cores:** if page **lists** a core at `p`, then page **gives** `none` at `p`, and for `q` given by `B` at `p`, the core is a **valid core** under `limits.max_constraint_keys_per_core`: (1) it **has** ≤ `limits.max_constraint_keys_per_core` distinct constraint positions; (2) at each, `I` gives a constraint tagged `obey` or `break` by `q`; (3) no world exists in which, at every position of the core, the constraint `I` gives there does what `q`'s tag asks (holds for `obey`, does not hold for `break`).
  - **No gaps:** for every position the returned session **covers**, at least one (possibly more) holds: (a) given session covered it; (b) page has an answer for it; (c) `B` gives a question at it and `Q` **is true of** that question for `I`.
  - **Done:** when `done` is yes, returned session **covers** every position where `B` gives a question.

### 4. `get_compiled_instance_and_question_batch_from_session(session)` → `(compiled, question_batch)`

- **For every** `I`, `B`, `Q`, `session`. **Requires:** `session` **serves** `I`, `B`, `Q`.
- **Ensures:** returned compiled instance **represents** `I`; at every question position, returned batch gives an equal question (by **same value**) where `B` gives one, and no question where `B` gives no question. _(Returned values may differ from those step 2 took.)_

### Read law and added operations (in `S`'s spec)

**`S`'s spec** is the Bend2 text declaring `S`'s laws and definitions; the **reviewer** is whoever accepts `S` as a **Sound Solver**. The **operations of `S`** are exactly: (1) the four operations; (2) `S`'s read operations (whichever reason below makes each part of the read law true); and (3) each added operation with a proven law in `S`'s spec. Anything else in `S`'s code—none of these three—is not an operation of `S`: the contract makes no promise about it, and a caller must not take a verdict, witness, or core from it.

- **Read law:** the contract does not list possible ways of reading. `S`'s spec designates freely how a caller reads pages and cores—e.g., functions of `S`; matching on a value of kind `Type` (single-use) or `Data` (reusable), both readable that way; one way for pages and another for cores; or several ways—and **`S`'s read operations** are all of that together, and no other operation. (Any other function reading a page or core with its own proven law is an added operation, outside the read law and reviewer check.)
  - **Ensures:** for every page returned by step 3 on a call meeting **Requires**, and every core listed by such a page, what a caller reads through `S`'s read operations is **exactly** the verdicts, witnesses, and cores (with their question positions) the page **gives** and **lists**, and **exactly** the constraint positions the core **has**—no more, no less—and a caller can read all of one page and all positions of one core even if single-use (not merely each item by separate calls). If `S`'s spec gives no way of reading, a caller reads no verdict, witness, core, or core position, so this holds **exactly when** every such step-3 page **gives** no verdict and **lists** no witness or core.
  - **Why true & reviewer's check:** each way of reading makes its part true either **(1) by solver law** (stated and proven in `S`'s spec, checked by Bend2; e.g., read functions) or **(2) by construction** of `S` (`S`'s spec defines **gives**, **lists**, or **has** solely on parts of the value the caller can see, so the caller tells from the value what they say, no proof; e.g., matching on parts, or empty relations); one solver may combine both. The reviewer makes one check only (outside the three kinds in the "Why true" table; Bend2 checks every proof and cannot make this check): inspecting `S`'s spec and confirming it makes every part of the read law true—in (1), that the proven law actually is the read law ("exactly", both directions, whole page and whole core), and in (2), that the relations speak only about visible parts of the value.
- **Added operations:** what an added operation returns means **exactly** what its proven law says, for calls meeting its conditions, and no more (e.g., if its law says "when it returns yes, some world matches `q` for `I`", yes is a `found` for `q`). For a compiled instance or session from an added operation, the contract's laws prove no **represents** or **serves**: a caller relies on them only where a proven law in `S`'s spec gives them (that operation's law or another proven law in `S`'s spec); otherwise no guarantee from the four operations' laws or the read law applies to that value or any session or page derived from it, and the caller must not take a verdict, witness, or core from them.

## Contract Laws (`by contract law`)

- **Vacuous solver** _(every `D`)_: exists for every `D` and meets the contract; the **by contract law** Bend2 proof proves the laws of the four operations hold for every `D`. Its compiled instance, pages, and cores carry no data; its session is the question batch. Its compiled instance **represents** every instance; step 1 returns the given fuel. Its session **serves** `I`, `B`, `Q` **exactly when** the session and `B` are the **same value**, and **covers** no position. Step 3 returns a page **giving** no verdict and **listing** no witness or core, the given session and fuel, and `done` no; step 4 returns its compiled instance and question batch; its cores **have** no position. Because its spec gives no way of reading and defines **gives** and both **lists** relations as empty, its read law holds **by construction** (no proof; a reviewer still makes the check, and this description gives all it needs).
- **Core sufficiency** _(needs no solver law)_: one **valid core** proves `none`—whenever a core meets the three core conditions above for `q`, `I`, and any `U32` bound (present only because a valid core carries a bound, not from a `limits`, and irrelevant to the conclusion), regardless of any page listing it or giving `none`, no world matches `q` for `I`.
- **Accounting (`accounts for`)** _(uses the solver laws of steps 2 and 3)_: a session serving `I`, `B`, `Q` **accounts for** a set of pages when every position it **covers** has an answer on one of those pages or a question of `B` that `Q` **is true of** for `I`. A **chain** is a path of step 3 calls starting from a session returned by step 2 on a call meeting **Requires** (`compiled` **represents** `I`), which accounts for the empty set of pages; each call takes the prior call's returned session and extends accounting to the prior pages plus its returned page. When one session is passed to two step 3 calls (possible if `S`'s session type is `Data`), there are two chains sharing every call before the split: pre-split pages count for both chains, post-split pages count only for their own chain, and no new starting session is needed. A session returned by step 3 is never a starting session; it is on a chain only if its input session was. Whenever any step 3 call on a chain returns `done` yes, for every question position where `B` gives a question, a page of that chain up to and including that call has an answer for that position, or `Q` **is true of** the question at that position for `I` (if `B` gives the same question at two positions, each counts by itself; with zero page calls there is no `done`). For a session on no such chain (including one from an added operation, which has only what `S`'s proven laws give it), only this accounting conclusion is lost; **Done** still holds for every session that **serves**.

## What the Contract Leaves Free

Intentionally _vacuous_ (requiring no progress while forbidding any false `found` or `none`): every solver must be truthful about its domain even if lazy and solving 0% of it, with no imposed data layout, execution model (e.g., lazy, parallel, or exotic algorithms), or cost. No solver law requires an answer, witness, core, or `done` yes; solver laws constrain only what `S`'s operations return (purity is a Bend2 fact; "must not take" rules bind callers).

| Freedom     | What is free                                                                                                                                                                                                                                                                  |
| ----------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **Answers** | Acting as the **vacuous solver**; answering `unknown`; omitting witnesses/cores; returning `done` no (even after `done` yes); giving multiple differing valid verdicts per question on one page or across pages (e.g., `unknown` and `found`; caller may pick the strongest). |
| **Order**   | Answering questions in any order, on any page, and more than once; covering positions in any order; returning a session covering fewer positions than given. Page contents and core positions have no order.                                                                  |
| **State**   | Sessions may keep arbitrary state between calls; `S` may use **serves** to describe it (a note, not an extra requirement).                                                                                                                                                    |

# Sound Solver

A solver verified to meet the [Solver Contract](#solver-contract): Bend2 has checked every proof needed, and the reviewer has made the one check above. _(A solver whose read law is true, but not yet checked by a reviewer, meets the contract and is not yet a Sound Solver.)_
