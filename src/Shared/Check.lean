import Shared.Nodes

-- Check
-- =====
--
-- The kernel's Book.check (what --verdict runs), on many threads. Book.check runs Def.check on
-- each def in turn, and each Def.check reads only the book and its def, so here each def's
-- Def.check is a task of its own, and all of them run at once. A task writes a line on stderr
-- when it starts and when it ends, as it happens; a failure's reason is on its line, with each
-- newline written \n. Task.spawn and dbgTrace are what they compute in Lean's logic, so
-- checkAll_iff says that this is Book.check, and checkAll_cover that runs that together cover every
-- def are too: each run may skip the defs that another run checks.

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

-- a fact about each element of d :: ds, split into d and the rest
theorem forall_cons {α : Type} (P : Nat → α → Prop) (d : α) (ds : List α) :
    (∀ j x, (d :: ds)[j]? = some x → P j x) ↔ P 0 d ∧ ∀ j x, ds[j]? = some x → P (j + 1) x := by
  constructor
  · intro h
    exact ⟨h 0 d (by simp), fun j x hx => h (j + 1) x (by simpa using hx)⟩
  · rintro ⟨h0, h⟩ j x hx
    cases j with
    | zero => simp at hx; subst hx; exact h0
    | succ j => exact h j x (by simpa using hx)

-- no failure among the defs from index i exactly when each def that plan does not skip checks
theorem failures_nil (bk tb : Book) (plan : Nat → Option (Task.Priority × String)) :
    ∀ i ds, Book.failures (Book.spawn bk tb plan i ds) = [] ↔
      ∀ j d, ds[j]? = some d → (plan (i + j)).isSome → Def.check bk tb (i + j) d = .ok ()
  | _, [] => by simp [Book.spawn, Book.failures]
  | i, d :: ds => by
    have ih := failures_nil bk tb plan (i + 1) ds
    have e : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
    simp only [e] at ih
    rw [forall_cons]
    simp only [Nat.add_zero]
    rcases hp : plan i with _ | ⟨p, s⟩
    · simpa [Book.spawn, Book.failures, hp] using ih
    · cases hc : Def.check bk tb i d
      · simp [Book.spawn, Book.failures, hp, hc, dbgTrace, Task.spawn]
      · simpa [Book.spawn, Book.failures, hp, hc, dbgTrace, Task.spawn] using ih

-- Book.check_from accepts exactly when each def from index i checks
theorem check_from_iff (bk tb : Book) :
    ∀ i ds, Book.check_from bk tb i ds = .ok () ↔
      ∀ j d, ds[j]? = some d → Def.check bk tb (i + j) d = .ok ()
  | _, [] => by simp [Book.check_from, pure, Except.pure]
  | i, d :: ds => by
    have ih := check_from_iff bk tb (i + 1) ds
    have e : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
    simp only [e] at ih
    rw [forall_cons]
    simp only [Nat.add_zero]
    cases hc : Def.check bk tb i d
    · simp [Book.check_from, hc, Except.mapError, bind, Except.bind]
    · simpa [Book.check_from, hc, Except.mapError, bind, Except.bind] using ih

-- runs that together cover every def (each def is in some run's plan) all find no failure
-- exactly when Book.check accepts the book: so n processes, one shard each, are Book.check
theorem checkAll_cover (bk : Book) (plans : List (Nat → Option (Task.Priority × String)))
    (hcover : ∀ i, ∃ p ∈ plans, (p i).isSome) :
    (∀ p ∈ plans, Book.checkAll bk p = []) ↔ Book.check bk = .ok () := by
  simp only [Book.checkAll, Book.check, failures_nil, Nat.zero_add]
  rw [check_from_iff]
  simp only [Nat.zero_add]
  constructor
  · intro h j d hj
    obtain ⟨p, hp, hs⟩ := hcover j
    exact h p hp j d hj hs
  · intro h p _ j d hj _
    exact h j d hj

-- each def's place when the defs are ranked by size, largest first
def Book.rank (bk : Book) : Array Nat :=
  -- each size once: a sort compares each def many times
  let size := bk.defs.toArray.map fun d => d.T.nodes + d.v.nodes
  ((List.range size.size).toArray.qsort fun a b => size[a]! > size[b]!).zipIdx.foldl
    (fun r (i, j) => r.set! i j) (Array.replicate size.size 0)

-- the k-th of n shards: the defs dealt out in turn by their rank (Book.rank: by size, so that
-- each shard gets as much work); label gives a def's task priority and the words of its lines.
-- The rank is an argument, computed once: Lean compiles a def that gives a function as one
-- function of all its arguments, so a rank computed inside would be computed at each def
def Book.shard (rank : Array Nat) (n k : Nat) (label : Nat → Task.Priority × String)
    (i : Nat) : Option (Task.Priority × String) :=
  if rank[i]! % n == k then some (label i) else none

-- n shards (n > 0) of one rank all find no failure exactly when Book.check accepts the book: so
-- n processes, one shard each, are Book.check
theorem checkAll_shards (bk : Book) (rank : Array Nat) (n : Nat)
    (label : Nat → Task.Priority × String) (hn : 0 < n) :
    (∀ k < n, Book.checkAll bk (Book.shard rank n k label) = []) ↔ Book.check bk = .ok () := by
  rw [← checkAll_cover bk ((List.range n).map fun k => Book.shard rank n k label)]
  · constructor
    · intro h p hp
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      exact h k hk
    · intro h k hk
      exact h _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
  · intro i
    refine ⟨Book.shard rank n (rank[i]! % n) label,
      List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ hn), rfl⟩, ?_⟩
    simp [Book.shard]
