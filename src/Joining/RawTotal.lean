import Joining.RawResult

open Quan Term

-- Both deployment laws take the same five inputs, the evaluation of
-- the program and the dispatch result on the same input.
private def rawPremises (conclusion : Term) : Term :=
  All Q2 listBytes <| All Q2 listBytes <| All Q2 (Ref "Nat") <| All Q2 listBytes <| All Q2 (Ref "U32") <|
    All Q1 (Eql (spine (Ref (impl "Program.gives")) [(Q1, Var 4), (Q1, Var 3), (Q1, Var 2)])
      (ctor "Some" [Var 1]) maybeList) <|
    All Q1 (Eql (App Q2 (Ref "dispatch") (Var 4)) (Var 2) listBytes) conclusion

-- Each conclusion is under two more binders, either f and gs, or big and f.
private def rawOutcome (fuel answers value : Term) : Term :=
  Eql (spine (Ref (impl "Wasm.run")) [(Q1, fuel), (Q1, App Q2 (Ref "install") (Var 8)),
    (Q1, Var 7), (Q1, ctor (impl "Wasm.Engine") [Var 4, answers])]) value (Ref (impl "Wasm.Outcome"))

def rawTotalType : Term :=
  rawPremises <| App Q0 (App Q0 (Ref "Exists") (Ref "Nat")) <| Lam Q0 <| All Q2 listBools <|
    App Q0 (App Q0 (Ref "Or") (rawOutcome (Var 1) (Var 0) (ctor (impl "Wasm.Outcome.result") [Var 5])))
      (rawOutcome (Var 1) (Var 0) outOfMemory)

def rawMemoryType : Term :=
  rawPremises <| All Q1 (Eql (App Q1 (App Q1 (Ref (impl "Nat.is__le"))
    (spine (Ref (impl "Program.need")) [(Q2, Var 6), (Q1, Var 5), (Q1, Var 4)]))
    (App Q1 (Ref (impl "Program.memory")) (Var 2))) (ctor "True" []) (Ref "Bool")) <|
  App Q0 (App Q0 (Ref "Exists") (Ref "Nat")) <| Lam Q0 <|
    rawOutcome (Var 0) (ctor "Nil" []) (ctor (impl "Wasm.Outcome.result") [Var 5])

private theorem checkedDecl {B : Book} {k : String} {t : Term} (h : routeCheck B k t = true) :
    ∃ d, B.get k = some d ∧ d.T = t := by
  unfold routeCheck at h
  split at h
  · contradiction
  · exact ⟨_, by assumption, eq_of_beq h⟩

private theorem typedInstalled (hB : CompilerProof currentBody B) (cl : Book.Closed B)
    (install : routeCheck B "install" (All Q2 listBytes listBytes) = true) :
    Typed B [] (wasmOf f (App Q2 (Ref "install") (bytes p)) i m gs) (Ref (impl "Wasm.Outcome")) := by
  have hT := hB.types
  have h1 := Typed.ref (Γ := []) (σ := Var) (hB.get (d := «trustedVersion.Wasm.run») (by simp [compilerDefs]))
  obtain ⟨_, hi, ht⟩ := checkedDecl install
  have h2 := Typed.ref (Γ := []) (σ := Var) hi
  rw [sub_var, ht] at h2
  simp [sub_var, Rename.defn, Rename.term, «trustedVersion.Wasm.run»] at h1
  have hc := Typed.app h2 (typed_bytes hT cl (bs := p))
  simp [Term.inst, Term.sub, listBytes, word8] at hc
  have := Typed.app (Typed.app (Typed.app (Typed.app h1 (typed_nat hT cl (n := f))) hc)
    (typed_bytes hT cl (bs := i))) (typed_engine hB cl (m := m) (gs := gs))
  simpa [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, wasmOf, spine] using this

theorem law_raw_total (hc : Book.check B = .ok ()) (hB : CompilerProof currentBody B)
    (check : routeCheck B "raw__total" rawTotalType = true)
    (install : routeCheck B "install" (All Q2 listBytes listBytes) = true)
    (hg : Runs B (givesOf p i n) (Form.some (bytes o)))
    (dispatch : Runs B (App Q2 (Ref "dispatch") (bytes i)) (bytes o)) :
    ∃ f, ∀ gs, Runs B (wasmOf f (App Q2 (Ref "install") (bytes p)) i m gs) (resultOf o) ∨ Runs B (wasmOf f (App Q2 (Ref "install") (bytes p)) i m gs) outOfMemory := by
  have hT := hB.types
  have ⟨wt, lv⟩ := book_check B hc
  have cl := lv.1
  obtain ⟨_, hd, ht⟩ := checkedDecl check
  have h0 := Typed.ref (Γ := []) (σ := Var) hd
  rw [sub_var, ht, rawTotalType, rawPremises] at h0
  have h1 := Typed.app (Typed.app (Typed.app (Typed.app (Typed.app h0 (typed_bytes hT cl (bs := p)))
    (typed_bytes hT cl (bs := i))) (typed_nat hT cl (n := n))) (typed_bytes hT cl (bs := o)))
    (typed_u32' hT cl (m := m))
  simp [rawOutcome, spine, ctor, outOfMemory, Term.inst, Term.sub, Subst.one, Subst.up, Term.ren,
    listBytes, word8, maybeList, listBools] at h1
  have hg' : Runs B (App Q1 (App Q1 (App Q1 (Ref (impl "Program.gives")) (bytes p)) (bytes i)) (Form.nat n))
      (Tup Q1 (Lab "Some") (Tup Q1 (bytes o) (Lab "()"))) := hg
  have he := Typed.app h1 (runs_rfl hc hg' (T := maybeList))
  simp only [Term.inst, Term.sub, Subst.up, Term.ren, sub_bytes, sub_nat, sub_u32] at he
  have h2 := Typed.app he (runs_rfl hc dispatch (T := listBytes))
  simp only [Term.inst, Term.sub, Subst.up, Term.ren, sub_bytes, sub_u32] at h2
  have hN : Typed B [] (Ref "Nat") T2 := by
    have := Typed.ref (Γ := []) (σ := Var) (hT «evalVersion.Nat» (by simp [baseTypes]))
    simpa [sub_var, «evalVersion.Nat»] using this
  have pa : ∀ a ∈ [(Q2, bytes p), (Q2, bytes i), (Q2, Form.nat n), (Q2, bytes o), (Q2, Form.u32 m),
      (Q1, Rfl), (Q1, Rfl)], Plain a.2 := by
    simp [plain_nat, plain_bytes, plain_u32, Plain.rfl]
  obtain ⟨w, dw, tw, cw⟩ := exists_all_or_conv hc hB.exists_ hB.ors (closed_call pa) (live_call' hd pa) h2 hN
  obtain ⟨f, rfl⟩ := canon_nat wt hT cl (data_value dw) tw
  have hk : Book.get B (impl "Wasm.run") = _ := hB.get (d := «trustedVersion.Wasm.run») (by simp [compilerDefs])
  obtain ⟨_, hcmp, _⟩ := checkedDecl install
  have pc : Term.Closed (App Q2 (Ref "install") (bytes p)) := closed_call (xs := [(Q2, bytes p)]) (by simp [plain_bytes])
  have lc : Term.Live B (App Q2 (Ref "install") (bytes p)) := live_call' (xs := [(Q2, bytes p)]) hcmp (by simp [plain_bytes])
  refine ⟨f, fun gs => ?_⟩
  have cw' : Term.Closed (wasmOf f (App Q2 (Ref "install") (bytes p)) i m gs) :=
    closed_spine.2 ⟨fun _ => rfl, by simp [plain_nat.closed, pc, plain_bytes.closed, plain_engine.closed]⟩
  have lw : Term.Live B (wasmOf f (App Q2 (Ref "install") (bytes p)) i m gs) :=
    live_args hk (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        first | exact lc | exact plain_nat.live | exact plain_bytes.live | exact plain_engine.live)
  have hgs : Typed B [] (Form.bools gs) _ := typed_bools hT cl (gs := gs)
  have c := cw (Form.bools gs) plain_bools (by simpa [Term.inst, Term.sub, Subst.one, listBools] using hgs)
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_bytes, sub_u32] at c
  rcases c with c | c
  · exact .inl (conv_runs hc cw' lw (typedInstalled hB cl install) (typed_outcome hB)
      (plain_ctor (by simp [plain_bytes])) (by simpa [wasmOf, engineOf, spine, ctor, resultOf, outOfMemory] using c))
  · exact .inr (conv_runs hc cw' lw (typedInstalled hB cl install) (typed_outcome hB) (plain_ctor nofun)
      (by simpa [wasmOf, engineOf, spine, ctor, resultOf, outOfMemory] using c))

theorem law_raw_memory (hc : Book.check B = .ok ()) (hB : CompilerProof currentBody B)
    (check : routeCheck B "raw__memory" rawMemoryType = true)
    (install : routeCheck B "install" (All Q2 listBytes listBytes) = true)
    (hg : Runs B (givesOf p i n) (Form.some (bytes o)))
    (dispatch : Runs B (App Q2 (Ref "dispatch") (bytes i)) (bytes o)) (hb : Runs B (bigOf p i n m) (Form.bool true)) :
    ∃ f, Runs B (wasmOf f (App Q2 (Ref "install") (bytes p)) i m []) (resultOf o) := by
  have hT := hB.types
  have ⟨wt, lv⟩ := book_check B hc
  have cl := lv.1
  obtain ⟨_, hd, ht⟩ := checkedDecl check
  have h0 := Typed.ref (Γ := []) (σ := Var) hd
  rw [sub_var, ht, rawMemoryType, rawPremises] at h0
  have h1 := Typed.app (Typed.app (Typed.app (Typed.app (Typed.app h0 (typed_bytes hT cl (bs := p)))
    (typed_bytes hT cl (bs := i))) (typed_nat hT cl (n := n))) (typed_bytes hT cl (bs := o)))
    (typed_u32' hT cl (m := m))
  simp [rawOutcome, spine, ctor, Term.inst, Term.sub, Subst.one, Subst.up, Term.ren,
    listBytes, word8, maybeList] at h1
  have hg' : Runs B (App Q1 (App Q1 (App Q1 (Ref (impl "Program.gives")) (bytes p)) (bytes i)) (Form.nat n))
      (Tup Q1 (Lab "Some") (Tup Q1 (bytes o) (Lab "()"))) := hg
  have he := Typed.app h1 (runs_rfl hc hg' (T := maybeList))
  simp only [Term.inst, Term.sub, Subst.up, sub_bytes, sub_nat, sub_u32] at he
  have h2 := Typed.app he (runs_rfl hc dispatch (T := listBytes))
  simp only [Term.inst, Term.sub, Subst.up, sub_bytes, sub_nat, sub_u32] at h2
  have hb' : Runs B (App Q1 (App Q1 (Ref (impl "Nat.is__le")) (App Q1 (App Q1 (App Q2 (Ref (impl "Program.need"))
      (bytes p)) (bytes i)) (Form.nat n))) (App Q1 (Ref (impl "Program.memory")) (Form.u32 m)))
      (Tup Q1 (Lab "True") (Lab "()")) := hb
  have h3 := Typed.app h2 (runs_rfl hc hb' (T := Ref "Bool"))
  simp only [Term.inst, Term.sub, Subst.up, sub_bytes, sub_u32] at h3
  have hN : Typed B [] (Ref "Nat") T2 := by
    have := Typed.ref (Γ := []) (σ := Var) (hT «evalVersion.Nat» (by simp [baseTypes]))
    simpa [sub_var, «evalVersion.Nat»] using this
  have pa : ∀ a ∈ [(Q2, bytes p), (Q2, bytes i), (Q2, Form.nat n), (Q2, bytes o), (Q2, Form.u32 m),
      (Q1, Rfl), (Q1, Rfl), (Q1, Rfl)], Plain a.2 := by
    simp [plain_nat, plain_bytes, plain_u32, Plain.rfl]
  obtain ⟨w, dw, tw, cw⟩ := exists_conv hc hB.exists_ (closed_call pa) (live_call' hd pa) h3 hN
  obtain ⟨f, rfl⟩ := canon_nat wt hT cl (data_value dw) tw
  have hk : Book.get B (impl "Wasm.run") = _ := hB.get (d := «trustedVersion.Wasm.run») (by simp [compilerDefs])
  obtain ⟨_, hcmp, _⟩ := checkedDecl install
  have pc : Term.Closed (App Q2 (Ref "install") (bytes p)) := closed_call (xs := [(Q2, bytes p)]) (by simp [plain_bytes])
  have lc : Term.Live B (App Q2 (Ref "install") (bytes p)) := live_call' (xs := [(Q2, bytes p)]) hcmp (by simp [plain_bytes])
  have cw' : Term.Closed (wasmOf f (App Q2 (Ref "install") (bytes p)) i m []) :=
    closed_spine.2 ⟨fun _ => rfl, by simp [plain_nat.closed, pc, plain_bytes.closed, plain_engine.closed]⟩
  have lw : Term.Live B (wasmOf f (App Q2 (Ref "install") (bytes p)) i m []) :=
    live_args hk (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        first | exact lc | exact plain_nat.live | exact plain_bytes.live | exact plain_engine.live)
  simp only [Term.inst, Term.sub, Subst.one, sub_bytes, sub_u32] at cw
  exact ⟨f, conv_runs hc cw' lw (typedInstalled hB cl install) (typed_outcome hB) (plain_ctor (by simp [plain_bytes])) cw⟩
