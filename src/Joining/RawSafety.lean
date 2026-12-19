import Joining.RawResult

open Quan Term

def rawSafeType : Term :=
  let run := spine (Ref (impl "Wasm.run"))
    [(Q1, Var 3), (Q1, App Q2 (Ref "install") (Var 2)), (Q1, Var 1), (Q1, Var 0)]
  All Q2 (Ref "Nat") <| All Q2 listBytes <| All Q2 listBytes <| All Q2 (Ref (impl "Wasm.Engine")) <|
    All Q1 (Eql run unsupported (Ref (impl "Wasm.Outcome"))) (Ref "Empty")

-- A run returning unsupported would give the checked safety law
-- an equality proof and therefore a closed, live inhabitant of Empty.
theorem law_raw_safe {B : Book} {f : Nat} {p i : List UInt8} {m : UInt32} {gs : List Bool}
    (hc : Book.check B = .ok ()) (hB : CompilerProof currentBody B)
    (check : routeCheck B "raw__safe" rawSafeType = true) :
    ¬ Runs B (wasmOf f (App Q2 (Ref "install") (bytes p)) i m gs) unsupported := by
  intro hr
  unfold routeCheck at check
  cases hd : B.get "raw__safe" with
  | none => simp [hd] at check
  | some d =>
    simp only [hd, beq_iff_eq] at check
    have cl := (book_check B hc).2.1
    have hT := hB.types
    have law := Typed.ref (Γ := []) (σ := Var) hd
    rw [sub_var, check, rawSafeType] at law
    have h := Typed.app (Typed.app (Typed.app (Typed.app law (typed_nat hT cl (n := f)))
      (typed_bytes hT cl (bs := p))) (typed_bytes hT cl (bs := i))) (typed_engine hB cl (m := m) (gs := gs))
    simp [spine, unsupported, ctor, Term.inst, Term.sub, Subst.one, Subst.up, Term.ren] at h
    have hr' : Runs B (App Q1 (App Q1 (App Q1 (App Q1 (Ref (impl "Wasm.run")) (Form.nat f))
        (App Q2 (Ref "install") (bytes p))) (bytes i)) (engineOf m gs))
        (Tup Q1 (Lab (impl "Wasm.Outcome.unsupported")) (Lab "()")) := hr
    have app := Typed.app h (runs_rfl hc hr' (T := Ref (impl "Wasm.Outcome")))
    have pa : ∀ a ∈ [(Q2, Form.nat f), (Q2, bytes p), (Q2, bytes i), (Q2, engineOf m gs), (Q1, Rfl)], Plain a.2 := by
      simp [plain_nat, plain_bytes, plain_engine, Plain.rfl]
    exact not_empty hc hB (closed_call pa) (live_call' hd pa) app
