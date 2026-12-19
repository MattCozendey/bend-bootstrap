import Joining.Routes

open Quan Term

-- The proof binder adds one de Bruijn level in the two conclusions.
def rawType : Term :=
  let gives := fun (module : String) (n : Nat) =>
    Eql (spine (Ref (impl "Wasm.run")) [(Q1, Var (n + 4)), (Q1, App Q2 (Ref module) (Var (n + 3))),
      (Q1, Var (n + 2)), (Q1, Var (n + 1))])
      (ctor (impl "Wasm.Outcome.result") [Var n]) (Ref (impl "Wasm.Outcome"))
  All Q2 (Ref "Nat") <| All Q2 listBytes <| All Q2 listBytes <| All Q2 (Ref (impl "Wasm.Engine")) <|
    All Q2 listBytes <| All Q1 (gives "install" 0) <|
      App Q0 (App Q0 (Ref "Or") (gives (impl "Compiler.compile") 1))
        (Eql (App Q2 (Ref "dispatch") (Var 3)) (Var 1) listBytes)

private theorem raw_checked {B : Book} {k : String} {t : Term} (h : routeCheck B k t = true) :
    ∃ d, B.get k = some d ∧ d.T = t := by
  unfold routeCheck at h
  split at h
  · contradiction
  · exact ⟨_, by assumption, eq_of_beq h⟩

theorem law_raw_result {B : Book} {f : Nat} {p i o : List UInt8} {m : UInt32} {gs : List Bool}
    (hc : Book.check B = .ok ()) (hB : CompilerProof currentBody B)
    (check : routeCheck B "raw__result" rawType = true)
    (hd : routeCheck B "dispatch" (All Q2 listBytes listBytes) = true)
    (hr : Runs B (wasmOf f (App Q2 (Ref "install") (bytes p)) i m gs) (resultOf o)) :
    Runs B (wasmOf f (compileOf p) i m gs) (resultOf o) ∨ Runs B (App Q2 (Ref "dispatch") (bytes i)) (bytes o) := by
  obtain ⟨_, hraw, ht⟩ := raw_checked check
  have cl := (book_check B hc).2.1
  have hT := hB.types
  have law := Typed.ref (Γ := []) (σ := Var) hraw
  rw [sub_var, ht, rawType] at law
  have h := Typed.app (Typed.app (Typed.app (Typed.app (Typed.app law (typed_nat hT cl (n := f)))
    (typed_bytes hT cl (bs := p))) (typed_bytes hT cl (bs := i))) (typed_engine hB cl (m := m) (gs := gs)))
    (typed_bytes hT cl (bs := o))
  simp [spine, ctor, Term.inst, Term.sub, Subst.one, Subst.up, Term.ren] at h
  have hr' : Runs B (App Q1 (App Q1 (App Q1 (App Q1 (Ref (impl "Wasm.run")) (Form.nat f))
      (App Q2 (Ref "install") (bytes p))) (bytes i)) (engineOf m gs))
      (Tup Q1 (Lab (impl "Wasm.Outcome.result")) (Tup Q1 (bytes o) (Lab "()"))) := hr
  have app := Typed.app h (runs_rfl hc hr' (T := Ref (impl "Wasm.Outcome")))
  simp only [Term.inst, Term.sub, sub_bytes, sub_nat, sub_engine] at app
  have pa : ∀ a ∈ [(Q2, Form.nat f), (Q2, bytes p), (Q2, bytes i), (Q2, engineOf m gs), (Q2, bytes o),
      (Q1, Rfl)], Plain a.2 := by
    simp [plain_nat, plain_bytes, plain_engine, Plain.rfl]
  rcases or_conv hc hB.ors (closed_call pa) (live_call' hraw pa) app with hw | hd'
  · have hk : Book.get B (impl "Wasm.run") = _ := hB.get (d := «trustedVersion.Wasm.run») (by simp [compilerDefs])
    have hcmp : Book.get B (impl "Compiler.compile") = _ :=
      hB.get (d := compileDef currentBody) (by simp [compilerDefs])
    have pc : Term.Closed (compileOf p) := closed_call (xs := [(Q2, bytes p)]) (by simp [plain_bytes])
    have lc : Term.Live B (compileOf p) := live_call' (xs := [(Q2, bytes p)]) hcmp (by simp [plain_bytes])
    have cw : Term.Closed (wasmOf f (compileOf p) i m gs) :=
      closed_spine.2 ⟨fun _ => rfl, by simp [plain_nat.closed, pc, plain_bytes.closed, plain_engine.closed]⟩
    have lw : Term.Live B (wasmOf f (compileOf p) i m gs) :=
      live_args hk (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;>
          first | exact lc | exact plain_nat.live | exact plain_bytes.live | exact plain_engine.live)
    exact .inl (conv_runs hc cw lw (typed_wasm hB cl) (typed_outcome hB) (plain_ctor (by simp [plain_bytes])) hw)
  · obtain ⟨_, lookup, ty⟩ := raw_checked hd
    have dispatch := Typed.ref (Γ := []) (σ := Var) lookup
    rw [sub_var, ty] at dispatch
    have call := Typed.app dispatch (typed_bytes hT cl (bs := i))
    exact .inr (conv_runs hc (closed_call (xs := [(Q2, bytes i)]) (by simp [plain_bytes]))
      (live_call' (xs := [(Q2, bytes i)]) lookup (by simp [plain_bytes])) call
      (typed_listBytes hT cl) plain_bytes hd')
