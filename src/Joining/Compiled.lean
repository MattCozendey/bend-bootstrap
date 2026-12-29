import Joining.NeedRun
import Joining.Proved

-- Compiled
-- ========
--
-- In main.bend's book B (Trusted.lean): what the interpreter's run of our compiler, its main, gives is what
-- Compiler.compile runs to (compiles); and an engine whose answers to calls are at least frames holds
-- Program.frames frames at each call (holdsRun).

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

-- a run goes on through the steps that it takes
theorem Runs.of_steps (s : Steps B n a b) (r : Runs B a v) : Runs B b v := by
  induction s with
  | refl => exact r
  | step e _ ih =>
    obtain ⟨k, s', hv⟩ := r
    cases s' with
    | refl => exact (eval_value e hv).elim
    | step e' s'' => cases eval_det e e'; exact ih ⟨_, s'', hv⟩

-- in main.bend's book, renamed back to our code's names (Impl.lean), the versions that
-- Session.need and Program.memory need hold
theorem Trusted.needHolds (hB : Trusted B) : NeedHolds (Rename.book impl B) := by
  have sub (ds : List Def) (hs : ∀ d ∈ ds, d ∈ evalVersion ++ reader ++ programVersion ++ needVersion ++ trustedVersion) :
      Contains (Rename.book impl B) ds :=
    Rename.contains_book impl_ok fun d hd => by
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      exact hB.defs _ (List.mem_map_of_mem (hs d' hd'))
  exact ⟨hB.holds, sub _ (by simp +contextual),
    sub [«trustedVersion.Nat.is__le»] (by simp [trustedVersion]) «trustedVersion.Nat.is__le» (by simp)⟩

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
