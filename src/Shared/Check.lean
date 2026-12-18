import Shared.Nodes

-- Check
-- =====
--
-- The kernel's Book.check (what --verdict runs), on many threads. Book.check runs Def.check on
-- each def in turn, and each Def.check reads only the book and its def, so here each def's
-- Def.check is a task of its own, and all of them run at once. A task writes a line on stderr
-- when it starts and when it ends, as it happens; a failure's reason is on its line, with each
-- newline written \n. Task.spawn and dbgTrace are what they compute in Lean's logic, so
-- checkAll_iff says that this is Book.check.

-- the priority of d's task: the larger d, the sooner it starts, so that it does not start last
def Def.priority (d : Def) : Task.Priority :=
  min Task.Priority.max ((d.T.nodes + d.v.nodes).log2 / 3)

-- each def from index i, with its name and, unless plan skips it, a task that gives its
-- Def.check. plan gives the task's priority and the words of its lines.
def Book.spawn (bk tb : Book) (plan : Nat → Option (Task.Priority × String)) :
    Nat → List Def → List (String × Option (Task (Res Unit)))
  | _, [] => []
  | i, d :: ds =>
    let t := (plan i).map fun (p, s) => Task.spawn (prio := p) fun _ =>
      dbgTrace s!"start {s}" fun _ =>
        let r := Def.check bk tb i d
        let ends := match r with
          | .ok _ => s!"ok {s}"
          | .error e => s!"fail {s} {e.replace "\n" "\\n"}"
        dbgTrace ends fun _ => r
    (d.k, t) :: Book.spawn bk tb plan (i + 1) ds

-- the failures of the tasks, in the book's order, worded as Book.check words its failure
def Book.failures : List (String × Option (Task (Res Unit))) → List String
  | [] => []
  | (k, t) :: ts =>
    match t.map Task.get with
    | some (.error e) => ("In " ++ k ++ ":\n" ++ e) :: Book.failures ts
    | _ => Book.failures ts

-- the failures of the defs that plan does not skip, all checked at once
def Book.checkAll (bk : Book) (plan : Nat → Option (Task.Priority × String)) : List String :=
  Book.failures (Book.spawn bk (Book.of (bk.defs.map ({ · with o := false }))) plan 0 bk.defs)

theorem failures_spawn (bk tb : Book) (plan : Nat → Option (Task.Priority × String))
    (h : ∀ i, (plan i).isSome) :
    ∀ i ds, Book.failures (Book.spawn bk tb plan i ds) = [] ↔ Book.check_from bk tb i ds = .ok ()
  | _, [] => by simp [Book.spawn, Book.failures, Book.check_from]; rfl
  | i, d :: ds => by
    obtain ⟨⟨p, s⟩, hp⟩ := Option.isSome_iff_exists.1 (h i)
    have ih := failures_spawn bk tb plan h (i + 1) ds
    cases hc : Def.check bk tb i d <;>
      simp [Book.spawn, Book.failures, Book.check_from, hp, hc, dbgTrace, Task.spawn, ih,
        Except.mapError, bind, Except.bind]

-- with no def skipped, no def fails exactly when Book.check accepts the book
theorem checkAll_iff (bk : Book) (plan : Nat → Option (Task.Priority × String))
    (h : ∀ i, (plan i).isSome) : Book.checkAll bk plan = [] ↔ Book.check bk = .ok () :=
  failures_spawn bk _ plan h 0 bk.defs
