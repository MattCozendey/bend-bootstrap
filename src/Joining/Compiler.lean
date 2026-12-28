import Joining.OrLaw
import Joining.GivesRun
import Joining.NeedRun

-- Compiler
-- ========
--
-- README 2.5: when the interpreter (Interpreter/Program.lean) runs our own
-- compiler, the main of main.bend, on the bytes that the Lean writer
-- writes for a book bk, the bytes w that it gives follow the laws of 2.5
-- (Compiler/Wasm/spec.bend), in each book B that --verdict accepts for main.bend
-- (Book.check B = .ok ()) and that holds main.bend's defs (Trusted B):
-- the Bend version of WASM, run on w on any engine (Wasm.Engine), gives only
-- what bk gives (no wrong result), and when bk gives something, it gives it,
-- runs out of memory or of call stack, or the engine refuses w, in one fuel
-- for all of the engine's other choices (no other failure), and with the
-- memory of 3.1, on an engine that grants each grow, accepts w and holds
-- frames frames at each call, it gives it (enough memory); and w is never
-- outside the subset (in subset).

open Quan Term

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

-- the frames that Program.frames() gives (src/Program/impl.bend)
def frames : Nat := 16

-- Facts
-- -----

-- the list of bytes that a term reads back as is that term
theorem unbits_eq : unbits n w = some v → w = bits n v := by
  fun_induction unbits n w generalizing v
  all_goals intro h
  all_goals simp_all
  · subst h; rfl
  all_goals rename_i n w ih
  all_goals obtain ⟨a, ha, rfl⟩ := h
  all_goals rw [ih ha]
  all_goals simp [bits, ctor]
  all_goals congr 1; omega

theorem unbytes_eq : unbytes v = some bs → v = bytes bs := by
  fun_induction unbytes v generalizing bs
  all_goals intro h
  all_goals simp_all
  · subst h; rfl
  rename_i w t v l hx _
  subst h
  rw [unbits_eq hx]
  simp [bytes, list, byte, ctor, toUInt8_toNat (Gives.unbits_lt hx)]

-- in main.bend's book, renamed back to our code's names (Impl.lean), the versions hold
theorem Trusted.holds (hB : Trusted B) : Holds (Rename.book impl B) := by
  have sub (ds : List Def) (hs : ∀ d ∈ ds, d ∈ evalVersion ++ reader ++ programVersion ++ needVersion ++ trustedVersion) :
      Contains (Rename.book impl B) ds :=
    Rename.contains_book impl_ok fun d hd => by
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      exact hB.defs _ (List.mem_map_of_mem (hs d' hd'))
  exact ⟨sub _ (by simp +contextual), sub _ (by simp +contextual), sub _ (by simp +contextual)⟩

-- Program.gives in main.bend's book is Lean's Gives
theorem Trusted.gives (hB : Trusted B) :
    Runs B (givesOf (write bk) i n) (Form.some (bytes o)) ↔ Gives bk i o n := by
  rw [← Gives.gives_iff hB.holds, Rename.runs_iff' impl_ok]
  simp [Rename.term_spine, Rename.arg, Rename.term, givesOf]

-- main, our compiler, steps to Compiler.compile on its input
theorem Trusted.main (hB : Trusted B) : Eval B (start p) (compileOf p) := by
  have hk := hB.get (d := «trustedVersion.main») (by simp [trustedVersion])
  simp only [Rename.defn, «trustedVersion.main», impl_main] at hk
  exact Eval.walk (xs := [(Q1, bytes p)]) hk (.cons (fun _ => value_bytes) .nil)
    (by simp [walk, Rename.term, bindsAt, Quan.live, takes, Term.sub, Env.sub, Term.spine, compileOf,
      unspine, Gives.dbytes])

-- the bytes w that the interpreter gives for our compiler on the bytes p
-- are what Compiler.compile(p) runs to
theorem Trusted.compiles (hB : Trusted B) (hw : interp B fuel p = some (w, k)) :
    Runs B (compileOf p) (bytes w) := by
  obtain ⟨⟨v, hs, hv, hu⟩, -⟩ := interp_iff.1 hw
  cases unbytes_eq hu
  have : ∀ u, Steps B k (start p) u → Value B u → Runs B (compileOf p) u := by
    intro u s hv
    cases s with
    | refl => exact (eval_value hB.main hv).elim
    | step e s => cases eval_det e hB.main; exact ⟨_, s, hv⟩
  exact this _ hs hv

-- the run of WASM on Compiler.compile(p) is its run on the module that
-- Compiler.compile(p) runs to
theorem Trusted.wasm (hB : Trusted B) (rc : Runs B c (bytes w))
    (hr : Runs B (wasmRun f w i e) r) : Runs B (wasmOf f c i e) r := by
  have hk := hB.get (d := «trustedVersion.Wasm.run») (by simp [trustedVersion])
  refine Kit.runs_args hk (.v rfl value_nat (.r rfl rc (.v rfl value_bytes (.v rfl plain_engine.value .nil)))) ?_ hr
  intro j hj; simp at hj
  rcases j with _ | _ | _ | _ | j <;> first | omega |
    simp [Rename.defn, Rename.term, «trustedVersion.Wasm.run», walk, bindsAt, Quan.live, takes, Gives.dnat]

-- The theorems
-- ------------

-- no wrong result: a result that the Bend version of WASM gives for the module
-- that our compiler writes is one that the book gives
sound theorem no_wrong_result (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hw : interp B fuel (write bk) = some (w, k))
    (hr : Runs B (wasmRun f w i e) (resultOf o)) :
    ∃ n, Gives bk i o n := by
  obtain ⟨n, r⟩ := law_no_wrong_result hc hB (hB.wasm (hB.compiles hw) hr)
  exact ⟨n, hB.gives.1 r⟩

-- a run goes on through the steps that it takes
theorem Runs.of_steps (s : Steps B n a b) (r : Runs B a v) : Runs B b v := by
  induction s with
  | refl => exact r
  | step e _ ih =>
    obtain ⟨k, s', hv⟩ := r
    cases s' with
    | refl => exact (eval_value e hv).elim
    | step e' s'' => cases eval_det e e'; exact ih ⟨_, s'', hv⟩

-- the run of WASM on Compiler.compile(p) steps to its run on the module that
-- Compiler.compile(p) runs to
theorem Trusted.wasm_steps (hB : Trusted B) (rc : Runs B c (bytes w))
    (hr : Runs B (wasmOf f c i e) r) : Runs B (wasmRun f w i e) r := by
  have hk := hB.get (d := «trustedVersion.Wasm.run») (by simp [trustedVersion])
  obtain ⟨_, s, -⟩ := rc
  have vf : Value B (App Q2 (Ref (impl "Wasm.run")) (Form.nat f)) :=
    Kit.part (xs := [(Q2, _)]) hk (.cons (fun _ => value_nat) .nil)
      (by simp [Rename.defn, Rename.term, «trustedVersion.Wasm.run», walk, bindsAt, Quan.live, takes, Gives.dnat])
  exact Runs.of_steps (s.app_x vf rfl).app_f.app_f hr

-- no other failure: when the book gives a result, the Bend version of WASM, run
-- on the module that our compiler writes on an engine of m pages, gives it,
-- runs out of memory or of call stack, or the engine refuses the module, in
-- one fuel f for all of the engine's other choices: its answers gs to grows,
-- whether it accepts the module (a), its answers cs to calls, and its bits x
sound theorem no_other_failure (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hw : interp B fuel (write bk) = some (w, k)) (hg : Gives bk i o n) :
    ∃ f, ∀ gs a cs x, ∃ r ∈ [resultOf o, outOfMemory, outOfStack, refused],
      Runs B (wasmRun f w i ⟨m, gs, a, cs, x⟩) r := by
  obtain ⟨f, h⟩ := law_no_other_failure (m := m) hc hB (hB.gives.2 hg)
  refine ⟨f, fun gs a cs x => ?_⟩
  obtain ⟨r, hr, rr⟩ := h gs a cs x
  exact ⟨r, hr, hB.wasm_steps (hB.compiles hw) rr⟩

-- in subset: the Bend version of WASM, run on the module that our compiler
-- writes, is never unsupported
sound theorem in_subset (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hw : interp B fuel (write bk) = some (w, k)) :
    ¬ Runs B (wasmRun f w i e) unsupported :=
  fun hr => law_in_subset hc hB (hB.wasm (hB.compiles hw) hr)

-- in main.bend's book, renamed back to our code's names (Impl.lean), the versions that
-- Program.need and Program.memory need hold
theorem Trusted.needHolds (hB : Trusted B) : NeedHolds (Rename.book impl B) := by
  have sub (ds : List Def) (hs : ∀ d ∈ ds, d ∈ evalVersion ++ reader ++ programVersion ++ needVersion ++ trustedVersion) :
      Contains (Rename.book impl B) ds :=
    Rename.contains_book impl_ok fun d hd => by
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      exact hB.defs _ (List.mem_map_of_mem (hs d' hd'))
  exact ⟨hB.holds, sub _ (by simp +contextual),
    sub [«trustedVersion.Nat.is__le»] (by simp [trustedVersion]) «trustedVersion.Nat.is__le» (by simp)⟩

-- F fits in the memory of m pages exactly when Nat.is_le(Program.need(p, i, n),
-- Program.memory(m)) runs to True in main.bend's book
theorem Trusted.big (hB : Trusted B) (hm : need bk i n ≤ memory m) :
    Runs B (bigOf (write bk) i n m) (Form.bool true) := by
  have r := Gives.big_run (bk := bk) (i := i) (n := n) (m := m) hB.needHolds
  rw [decide_eq_true hm] at r
  have := (Rename.runs_iff' impl_ok).1 r
  simpa [Rename.term_spine, Rename.arg, Rename.term, bigOf, Form.bool, impl_ctor] using this

-- Bool.and(x, y), on runs of x and y
theorem and_run (h : Holds R) (rx : Runs R x (Form.bool a)) (ry : Runs R y (Form.bool b)) :
    Runs R (App Q1 (App Q1 (Ref "Bool.and") x) y) (Form.bool (a && b)) := by
  have hk : Book.get R "Bool.and" = some «evalVersion.Bool.and» := h.eval «evalVersion.Bool.and» (by simp [evalVersion])
  show Runs R (spine (Ref _) [(Q1, _), (Q1, _)]) _
  refine Kit.runs_args hk (.r rfl rx (.r rfl ry .nil)) ?_ ?_
  · intro j hj; simp at hj
    rcases j with _ | _ | j <;> first | omega | (cases a <;> nwalks «evalVersion.Bool.and»)
  · cases a <;> cases b <;> exact Kit.call hk (.cons (fun _ => value_bool) (.cons (fun _ => value_bool) .nil))
      (u := Form.bool _) (by nwalks «evalVersion.Bool.and») (.refl value_bool)

-- Wasm.holds(cs, n) says whether each answer of cs is at least n
theorem holds_run (h : NeedHolds R) (hh : Book.get R "Wasm.holds" = some «trustedVersion.Wasm.holds») :
    Runs R (App Q2 (App Q1 (Ref "Wasm.holds") (Form.nats cs)) (Form.nat n)) (Form.bool (cs.all (n ≤ ·))) := by
  have vs : ∀ cs, Values R [(Q1, Form.nats cs), (Q2, Form.nat n)] := fun _ =>
    .cons (fun _ => plain_nats.value) (.cons (fun _ => value_nat) .nil)
  induction cs with
  | nil =>
    exact Kit.call hh (vs []) (u := Form.bool true)
      (by simp only [Form.nats, List.map]; nwalks «trustedVersion.Wasm.holds») (.refl value_bool)
  | cons c cs ih =>
    refine Kit.call hh (vs _)
      (u := App Q1 (App Q1 (Ref "Bool.and") (App Q1 (App Q1 (Ref "Nat.is__le") (Form.nat n)) (Form.nat c)))
        (App Q2 (App Q1 (Ref "Wasm.holds") (Form.nats cs)) (Form.nat n)))
      (by simp only [Form.nats, List.map]; nwalks «trustedVersion.Wasm.holds») ?_
    simpa using and_run h.holds (Gives.is_le_run h Gives.nat_run Gives.nat_run) ih

-- Wasm.holds(cs, Program.frames()), in main.bend's book, holds when each
-- answer of cs is at least frames
theorem Trusted.holdsRun (hB : Trusted B) (hd : ∀ c ∈ cs, frames ≤ c) : Runs B (holdsOf cs) (Form.bool true) := by
  have sub (ds : List Def) (hs : ∀ d ∈ ds, d ∈ evalVersion ++ reader ++ programVersion ++ needVersion ++ trustedVersion) :
      Contains (Rename.book impl B) ds :=
    Rename.contains_book impl_ok fun d hd => by
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      exact hB.defs _ (List.mem_map_of_mem (hs d' hd'))
  have hh := sub [«trustedVersion.Wasm.holds»] (by simp [trustedVersion]) «trustedVersion.Wasm.holds» (by simp)
  have hf := sub [«trustedVersion.Program.frames»] (by simp [trustedVersion]) «trustedVersion.Program.frames» (by simp)
  have rf : Runs (Rename.book impl B) (Ref "Program.frames") (Form.nat frames) :=
    Kit.call (xs := []) hf .nil (u := Form.nat 16) (by nwalks «trustedVersion.Program.frames») (.refl value_nat)
  have r : Runs (Rename.book impl B) (App Q2 (App Q1 (Ref "Wasm.holds") (Form.nats cs)) (Ref "Program.frames"))
      (Form.bool true) := by
    show Runs _ (spine (Ref "Wasm.holds") [(Q1, Form.nats cs), (Q2, Ref "Program.frames")]) _
    refine Kit.runs_args hh (.v rfl plain_nats.value (.r rfl rf .nil)) ?_ ?_
    · intro j hj; simp at hj
      rcases j with _ | _ | j <;> first | omega |
        (cases cs <;> simp only [Form.nats, List.map] <;> nwalks «trustedVersion.Wasm.holds»)
    · have := holds_run hB.needHolds hh (cs := cs) (n := frames)
      rwa [List.all_eq_true.2 (fun c hc => decide_eq_true (hd c hc))] at this
  have := (Rename.runs_iff' impl_ok).1 r
  simpa [Rename.term, holdsOf, Form.bool, impl_ctor] using this

-- enough memory: with the memory that F of README 3.1 asks, on an engine
-- that grants each grow within its pages, accepts the module, and holds
-- frames frames at each call, the Bend version of WASM, run on the module
-- that our compiler writes, gives the result that the book gives, in one
-- fuel f for all such answers cs to calls and all bits x
sound theorem enough_memory (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hw : interp B fuel (write bk) = some (w, k)) (hg : Gives bk i o n)
    (hm : need bk i n ≤ memory m) :
    ∃ f, ∀ cs, (∀ c ∈ cs, frames ≤ c) → ∀ x, Runs B (wasmRun f w i ⟨m, [], true, cs, x⟩) (resultOf o) := by
  obtain ⟨f, r⟩ := law_enough_memory hc hB (hB.gives.2 hg) (hB.big hm)
  exact ⟨f, fun cs hd x => hB.wasm_steps (hB.compiles hw) (r cs (hB.holdsRun hd) x)⟩
