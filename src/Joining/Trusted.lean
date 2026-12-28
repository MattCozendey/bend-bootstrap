import Joining.Values
import Book.Generated.Reader
import Joining.Generated.Exists
import Program.Generated.Program
import Program.Generated.Need

-- Trusted
-- =======
--
-- The book of src/main.bend, whose main is our
-- own compiler, and which holds the laws of Compiler/Wasm/spec.bend with their proofs: what
-- the theorems of Compiler.lean ask of a book B that the interpreter runs.
-- B holds the Lean versions of our code's defs that the theorems need, under
-- the names that main.bend's book gives them (Impl.lean), its main,
-- Wasm.run, Wasm.holds and Program.frames, Base's Exists, and a def of the type of each law: a theorem
-- needs a law's proof to exist, not to be a given one.

open Quan Term

set_option linter.unusedSimpArgs false

-- the versions of our code's defs (from its own book), and of main.bend's
-- main, Wasm.run, Wasm.holds and Program.frames (with our code's names as in Generated/), under
-- the names that main.bend's book gives them
def trustedDefs : List Def := (evalVersion ++ reader ++ programVersion ++ needVersion ++ trustedVersion).map (Rename.defn impl)

-- our compiler, by name and type only: so no theorem depends on how it is made (README 4.1)
def compiler : String × Term := (impl "Compiler.compile", «trustedVersion.Compiler.compile».2)

-- it and the laws of Compiler/Wasm/spec.bend, by name and type (with our code's names as in
-- Generated/)
def laws : List (String × Term) :=
  [compiler, «trustedVersion.Compiler_2f_Wasm_2f_spec_3a_no__wrong__result», «trustedVersion.Compiler_2f_Wasm_2f_spec_3a_no__other__failure»,
    «trustedVersion.Compiler_2f_Wasm_2f_spec_3a_enough__memory», «trustedVersion.Compiler_2f_Wasm_2f_spec_3a_in__subset»]

-- B has a def named l.1, of the type l.2 under the names of main.bend's book
def Declares (B : Book) (l : String × Term) : Prop :=
  ∃ d, Book.get B l.1 = some d ∧ d.T = Rename.term impl l.2

structure Trusted (B : Book) : Prop where
  defs : Contains B trustedDefs
  exists_ : Contains B existsVersion
  declares : ∀ l ∈ laws, Declares B l

-- the names of the defs that Trusted asks of bk and that bk lacks, or holds
-- otherwise: none, when bk holds what Trusted asks (Trusted.of_missing). The
-- scripts run it
def Trusted.missing (bk : Book) : List String :=
  let same (a b : Def) : Bool := a.k == b.k && a.T == b.T && a.v == b.v && a.o == b.o
  let bad := (trustedDefs ++ existsVersion).filter fun d => match bk.get d.k with
    | some d' => !same d d'
    | none => true
  let badLaws := laws.filter fun (k, T) => match bk.get k with
    | some d => d.T != Rename.term impl T
    | none => true
  bad.map (·.k) ++ badLaws.map (·.1)

theorem Trusted.of_missing (h : Trusted.missing B = []) : Trusted B := by
  simp only [Trusted.missing, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨hd, hl⟩ := h
  have get (d : Def) (m : d ∈ trustedDefs ++ existsVersion) : Book.get B d.k = some d := by
    have := hd d m
    revert this
    cases hg : Book.get B d.k with
    | none => simp
    | some d' =>
      obtain ⟨k, T, v, o⟩ := d
      obtain ⟨k', T', v', o'⟩ := d'
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
        Option.some.injEq]
      intro ⟨⟨⟨hk, hT⟩, hv⟩, ho⟩
      subst hk hT hv ho
      rfl
  refine ⟨fun d m => get d (List.mem_append_left _ m), fun d m => get d (List.mem_append_right _ m), ?_⟩
  rintro ⟨k, T⟩ m
  have := hl _ m
  revert this
  cases hg : Book.get B k with
  | none => simp
  | some d => simp [Declares, hg]

-- The terms of the theorems
-- -------------------------

-- an engine's choices (Wasm/impl.bend's Wasm.Engine): the most pages of its
-- memory, its answers to grows, whether it accepts the module, its answers
-- to calls, and its bits
structure Engine where
  pages : UInt64
  grows : List Bool
  accepts : Bool
  calls : List Nat
  bits : List Bool

-- Wasm.Engine{pages, grows, accepts, calls, bits}
def engineOf (e : Engine) : Term :=
  ctor (impl "Wasm.Engine")
    [_root_.bits 64 e.pages.toNat, Form.bools e.grows, Form.bool e.accepts, Form.nats e.calls, Form.bools e.bits]

-- the Bend version of WASM (Wasm/impl.bend's Wasm.run), run with the fuel f on the
-- module w, the input i and the engine e
def wasmRun (f : Nat) (w i : List UInt8) (e : Engine) : Term :=
  spine (Ref (impl "Wasm.run")) [(Q2, Form.nat f), (Q1, bytes w), (Q1, bytes i), (Q1, engineOf e)]

-- Wasm.Outcome.result{o}
def resultOf (o : List UInt8) : Term := ctor (impl "Wasm.Outcome.result") [bytes o]

-- Wasm.Outcome.out_of_memory{}
def outOfMemory : Term := ctor (impl "Wasm.Outcome.out__of__memory") []

-- Wasm.Outcome.out_of_stack{}
def outOfStack : Term := ctor (impl "Wasm.Outcome.out__of__stack") []

-- Wasm.Outcome.refused{}
def refused : Term := ctor (impl "Wasm.Outcome.refused") []

-- Wasm.Outcome.unsupported{}: the module is outside the subset (README 1.6)
def unsupported : Term := ctor (impl "Wasm.Outcome.unsupported") []

-- Facts
-- -----

@[simp] theorem ren_bytes : Term.ren r (bytes bs) = bytes bs := plain_bytes.ren
@[simp] theorem sub_bytes : Term.sub s (bytes bs) = bytes bs := plain_bytes.sub
@[simp] theorem ren_nat : Term.ren r (Form.nat n) = Form.nat n := plain_nat.ren
@[simp] theorem sub_nat : Term.sub s (Form.nat n) = Form.nat n := plain_nat.sub
@[simp] theorem ren_bits : Term.ren r (bits n v) = bits n v := plain_bits.ren
@[simp] theorem sub_bits : Term.sub s (bits n v) = bits n v := plain_bits.sub

theorem plain_bool : Plain (Form.bool a) := by cases a <;> exact plain_ctor nofun

@[simp] theorem ren_bool : Term.ren r (Form.bool a) = Form.bool a := plain_bool.ren
@[simp] theorem sub_bool : Term.sub s (Form.bool a) = Form.bool a := plain_bool.sub
@[simp] theorem ren_bools : Term.ren r (Form.bools gs) = Form.bools gs := plain_bools.ren
@[simp] theorem sub_bools : Term.sub s (Form.bools gs) = Form.bools gs := plain_bools.sub
@[simp] theorem ren_nats : Term.ren r (Form.nats cs) = Form.nats cs := plain_nats.ren
@[simp] theorem sub_nats : Term.sub s (Form.nats cs) = Form.nats cs := plain_nats.sub

theorem plain_engine : Plain (engineOf e) :=
  plain_ctor (by simp [plain_bits, plain_bools, plain_bool, plain_nats])

@[simp] theorem ren_engine : Term.ren r (engineOf e) = engineOf e := plain_engine.ren
@[simp] theorem sub_engine : Term.sub s (engineOf e) = engineOf e := plain_engine.sub

-- a def of the versions, under its name in main.bend's book
theorem Trusted.get (hB : Trusted B) (hd : d ∈ evalVersion ++ reader ++ programVersion ++ needVersion ++ trustedVersion) :
    Book.get B (impl d.k) = some (Rename.defn impl d) :=
  hB.defs _ (List.mem_map_of_mem hd)

-- impl renames none of Base's types
theorem baseTypes_kept (hd : d ∈ baseTypes) : Rename.defn impl d = d := by
  simp only [baseTypes, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Rename.defn, Rename.term, «evalVersion.Nat», «evalVersion.Nat.arms», «evalVersion.List»,
      «evalVersion.List.arms», «evalVersion.Word», «evalVersion.Word.Nil»,
      «evalVersion.Word.Nil.arms», «evalVersion.Word.Con», «evalVersion.Word.Con.arms», «evalVersion.Bool»,
      «evalVersion.Bool.arms», «evalVersion.Maybe», «evalVersion.Maybe.arms»]

theorem Trusted.types (hB : Trusted B) : Contains B baseTypes := by
  intro d hd
  have h1 : d ∈ evalVersion ++ reader ++ programVersion ++ needVersion ++ trustedVersion := by
    simp only [baseTypes, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [evalVersion]
  have h2 := baseTypes_kept hd
  have := hB.get h1
  rwa [h2, show impl d.k = d.k from congrArg Def.k h2] at this

-- a closed, live call on plain arguments
theorem closed_call (h : ∀ a ∈ xs, Plain a.2) : Term.Closed (spine (Ref k) xs) :=
  closed_spine.2 ⟨fun _ => rfl, fun a ha => (h a ha).closed⟩

theorem live_call' (hk : Book.get B k = some d) (h : ∀ a ∈ xs, Plain a.2) :
    Term.Live B (spine (Ref k) xs) := by
  refine live_spine.2 ⟨?_, fun a ha _ => (h a ha).live⟩
  obtain ⟨j, hj⟩ := index_of_get hk
  simp [Term.Live, Term.live, called, unspine, hj, index_lt hj]

-- the type of a law, from its def
theorem Trusted.law {l : String × Term} (hB : Trusted B) (hl : l ∈ _root_.laws) :
    Typed B [] (Ref l.1) (Rename.term impl l.2) := by
  obtain ⟨d, hd, hT⟩ := hB.declares l hl
  have := Typed.ref (Γ := []) (σ := Var) hd
  rwa [sub_var, hT] at this

-- an engine is a value of Wasm.Engine
theorem typed_engine (hB : Trusted B) (cl : Book.Closed B) :
    Typed B [] (engineOf e) (Ref (impl "Wasm.Engine")) := by
  have hT := hB.types
  have hE := hB.get (d := «trustedVersion.Wasm.Engine») (by simp [trustedVersion])
  have hA := hB.get (d := «trustedVersion.Wasm.Engine.arms») (by simp [trustedVersion])
  simp only [Rename.defn, Rename.term, «trustedVersion.Wasm.Engine», «trustedVersion.Wasm.Engine.arms», impl_Word,
    impl_nat, impl_List, impl_Bool, impl_Nat, impl_unit, List.map] at hE hA
  simp only [engineOf, ctor, List.foldr]
  refine typed_pair (A := Enu [impl "Wasm.Engine"]) (Bt := App Q1 (Ref (impl "Wasm.Engine.arms")) (Var 0))
    (.lab (by simp)) ?_ (.step (.delta hE (cl _ _ hE)) .refl)
  simp only [Term.inst, Term.sub, Subst.one]
  refine typed_pair (A := App Q1 (Ref "Word") (Form.nat 64))
    (Bt := Sig Q1 listBools (Sig Q1 (Ref "Bool") (Sig Q1 listNats (Sig Q1 listBools (Enu ["()"])))))
    (typed_bits hT cl) ?_ ?_
  · simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, listBools, listNats]
    refine typed_pair (Bt := Sig Q1 (Ref "Bool") (Sig Q1 listNats (Sig Q1 listBools (Enu ["()"]))))
      (typed_bools hT cl) ?_ .refl
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, listBools, listNats]
    have hb : Typed B [] (Form.bool e.accepts) (Ref "Bool") := by
      have := typed_bool hT cl (e.accepts = true)
      cases ha : e.accepts <;> simpa [Form.bool, ha] using this
    refine typed_pair (Bt := Sig Q1 listNats (Sig Q1 listBools (Enu ["()"]))) hb ?_ .refl
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, listBools, listNats]
    refine typed_pair (Bt := Sig Q1 listBools (Enu ["()"])) (typed_nats hT cl) ?_ .refl
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, listBools]
    refine typed_pair (Bt := Enu ["()"]) (typed_bools hT cl) (typed_label (ks := ["()"]) (by simp) ?_) .refl
    simp only [Term.inst, Term.sub]; exact .refl
  · exact .step (.app (.delta hA (cl _ _ hA)) par_refl) (.step (.hit par_refl) .refl)
