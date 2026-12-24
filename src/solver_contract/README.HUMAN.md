# The solver contract, with two switches

**A solver can admit it knows nothing. Every definite answer it gives must be true.**

This is a visual guide to the [Solver Contract](README.md). The contract defines the rules.
The switches below are a small example you can solve by eye. No particular solver is involved.

## 1. Which worlds survive?

Imagine two switches, A and B. Each can be on or off. A **world** is one complete setting
of the switches. Our **instance** has three constraints. Each one makes a statement we
can check in each world.

| World | A is on | B is on | Both are on |
| ----- | :-----: | :-----: | :---------: |
| W1    |    ✗    |    ✗    |      ✗      |
| W2    |    ✓    |    ✗    |      ✗      |
| W3    |    ✗    |    ✓    |      ✗      |
| W4    |    ✓    |    ✓    |      ✓      |

A **question** puts a tag on each constraint. `obey` means the statement must be true.
`break` means it must be false. `ignore` accepts either.

**Q1. Can A be on while the two switches are not both on?**

```mermaid
flowchart TD
    W["W1 · W2 · W3 · W4"] --> A{"A is on · obey"}
    A -->|False| X["W1 and W3 drop out"]
    A -->|True| B["W2 and W4 remain"]
    B --> I["B is on · ignore"]
    I --> C{"Both are on · break"}
    C -->|True| Y["W4 drops out"]
    C -->|False| Z["W2 matches · A on, B off"]
```

This is one way to check the question by hand. All three tags apply at once.
The solver can use any algorithm.

Now try **Q2** and **Q3**. Each row names a question position in the same **batch**.

| Position | A is on | B is on | Both are on |
| -------- | ------- | ------- | ----------- |
| Q1       | obey    | ignore  | break       |
| Q2       | obey    | obey    | break       |
| Q3       | ignore  | obey    | obey        |

<details>
<summary>Which worlds match Q2 and Q3?</summary>

**Q2 has no match.** The first two tags force both switches on. The third forbids that.

**Q3 matches W4 only.** Both switches must be on. Even though the first tag says
`ignore`, the third tag still forces A on.

</details>

## 2. What can the solver say?

| Reality                    | Allowed verdicts   | Forbidden verdict |
| -------------------------- | ------------------ | ----------------- |
| At least one world matches | `found`, `unknown` | `none`            |
| No world matches           | `none`, `unknown`  | `found`           |

A solver can also leave a position off a page. **Silence and `unknown` are different.**
An explicit `unknown` counts as an answer. Silence contributes no answer on that page.

### What can come with an answer?

```mermaid
flowchart TD
    P["Page"] --> F["Q1 · found"]
    P --> N["Q2 · none"]
    P --> U["Q3 · unknown"]
    F -->|Optional witness| W["Permits only W2"]
    W --> M["A on, B off satisfies Q1"]
    N -->|Optional core| C["All three constraint positions"]
    C --> X["Q2 requires and forbids both on"]
```

A **witness** permits at least one world. Every world it permits must match.
For example, if we change Q1 to require only A on, a witness could permit exactly W2 and W4.

A **core** identifies constraint positions. Each must have a constraint tagged `obey`
or `break`. Those requirements alone must be impossible to satisfy together.
The core must fit its size bound. It need not be the smallest possible contradiction.
One valid core suffices to establish `none`, even independently of a page.

A listed witness requires `found` at that position. A listed core requires `none`.
Neither verdict requires the solver to supply evidence on the page.

## 3. How do you ask?

```mermaid
sequenceDiagram
    participant C as Caller
    participant S as Solver

    C->>S: 1. Compile (instance, fuel)
    S-->>C: compiled instance, remaining fuel

    C->>S: 2. Start session (compiled instance, batch, implied verdict)
    S-->>C: session

    loop 0 or more times
        C->>S: 3. Next page (session, fuel, limits)
        S-->>C: page, next session, remaining fuel, done
    end

    C->>S: 4. End session (session)
    S-->>C: compiled instance, batch
```

1. **Compile** returns a compiled value that represents the instance.
2. **Start** creates a session that serves the instance, batch and implied verdict.
   Initially it covers no positions.
3. **Next page** returns four things together. Keep the returned session if you want
   another page. It still serves the same instance, batch and implied verdict.
4. **End** works even before the first page. The compiled value still represents the
   instance. The batch has the same questions at the same positions, including the
   same gaps. The returned values can differ from the original inputs.

These guarantees assume each operation receives what it requires. The ordinary path
above establishes those requirements from one call to the next.

## 4. When does silence mean something?

Choose `none` as the **implied verdict**. The caller is willing to infer that verdict
for unanswered questions when the chain reaches `done = yes`.

Here is one legal run. A dash means the page says nothing at that position.

| Page | Q1      | Q2  | Q3        | done |
| ---- | ------- | --- | --------- | ---- |
| 1    | `found` | —   | —         | no   |
| 2    | —       | —   | `unknown` | yes  |

**After page 1, can you infer Q2 from its absence? What about after page 2?**

<details>
<summary>Reveal what the caller can conclude from the pages</summary>

After page 1, **no**. A later page could still answer Q2.

After page 2, **yes**. Q2 was absent from every page in this chain, and the last call
returned `done = yes`. The implied verdict must be true for Q2.

| Position | Conclusion              | Why                                              |
| -------- | ----------------------- | ------------------------------------------------ |
| Q1       | A match exists          | Page 1 gave `found`                              |
| Q2       | No match exists         | Unanswered throughout the completed chain        |
| Q3       | The pages leave it open | Page 2 gave `unknown`, which counts as an answer |

We can see W4 matches Q3 by looking at the switches. The solver did not tell us that.
**Completion accounts for all three positions, even though one answer is inconclusive.**

</details>

The choice is made at the start of the session.

| Implied verdict | What a position unanswered throughout a completed chain means         |
| --------------- | --------------------------------------------------------------------- |
| `none`          | No world matches                                                      |
| `found`         | Some world matches                                                    |
| `nothing`       | Such a gap is impossible. Every question position received an answer. |

You cannot choose `unknown` as the implied verdict. Two positions count separately even if
they ask the same question.

### Why does the whole chain matter?

If a session is reusable, two calls can start from it. Follow each path separately.

```mermaid
flowchart TD
    S["Start · imply nothing"] --> A["Page 1 · Q1 found"]
    A --> B["Reusable session"]
    B --> L["Left page · Q2 none"]
    B --> R["Right page · Q3 unknown"]
    L --> X["Left still lacks Q3"]
    R --> Y["Right still lacks Q2"]
```

Both paths inherit page 1. Neither can count the other path's later page.
With these pages and `nothing` implied, neither branch can report completion yet.

The [accounting argument](README.md#contract-laws-by-contract-law) has three parts.

1. **Start empty.** The initial session covers no positions.
2. **No gaps.** Each position the next session covers was already covered, has an
   answer on this page, or has a question for which the implied verdict is true.
3. **Done.** When a call returns yes, its returned session covers every question position.

Coverage can shrink. A later call can even return no after yes. The conclusion applies
to the chain through the call that returned yes. You cannot start the argument in the
middle and discard earlier pages.

## 5. How big can a page be?

**Fuel** is a number. The solver decides how to spend it. Compile and next page
each return at most the fuel they received. The contract gives no conversion to
seconds, steps or answers.

**Limits** bound four different counts. All count distinct values.

| Limit                          | What you count                                            |
| ------------------------------ | --------------------------------------------------------- |
| `max_answers_per_page`         | Question positions with at least one verdict on this page |
| `max_witnesses_per_answer`     | Witnesses at one question position                        |
| `max_cores_per_answer`         | Cores at one question position                            |
| `max_constraint_keys_per_core` | Constraint positions in one core                          |

A page can give both `unknown` and `found` at Q1. That uses **one** question position.
A page cannot answer at a position where the batch has no question.

## 6. Why trust what you read?

Imagine a page contains two answers. You can read either one, but reading it consumes
the page and loses the other. **That fails the read law.** The caller must be able
to read the whole page and every position of a listed core, even for single-use values.

| Who establishes what?                           | Example                                          |
| ----------------------------------------------- | ------------------------------------------------ |
| Bend2 types and definitions, by construction    | The available verdicts                           |
| The solver author, with proofs checked by Bend2 | Every `found` has a matching world               |
| A shared contract proof                         | The accounting result for every qualifying chain |

The solver specifies how callers read its pages and cores. A reviewer checks that the
specified ways expose exactly the promised contents, with nothing missing or added.
This can follow from checked proofs, directly visible data, or a combination.

A [Sound Solver](README.md#sound-solver) has both the required Bend2 checks and the
reviewer's check. An added operation guarantees only what its proven law establishes
under its conditions. Arbitrary helper code gives the caller no authority to take an answer.

## 7. Could a solver return empty pages forever?

**Yes.** Imagine every request returns an empty page, the same session, all the fuel
and `done = no`. The contract even describes a solver that does this for every domain.

The contract guarantees truthful answers. It gives no promise of progress.

For the same ideas applied to plot holes, see [Checking a story](../../README.md#checking-a-story).
