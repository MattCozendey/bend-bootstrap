import Joining.SelfHost

open Quan Term

-- The checked path law either forwards the whole input or consumes one marker.
def routeType (b : UInt8) (target : String) (strip : Bool) : Term :=
  let input := ctor "Con" [byte b, Var 0]
  All Q2 listBytes (Eql (App Q2 (Ref "dispatch") input)
    (App Q2 (Ref target) (if strip then Var 0 else input)) listBytes)

private theorem allBody {Γ : List Term} {B : Book} {A C T : Term}
    (h : Typed B Γ (All Q2 A C) T) : Typed B (A :: Γ) C T1 := by
  generalize eq : All Q2 A C = t at h
  induction h <;> try cases eq
  · assumption
  · exact ‹_ → _› rfl

private theorem rhsTyped {Γ : List Term} {B : Book} {a b A T : Term}
    (h : Typed B Γ (Eql a b A) T) : Typed B Γ b A := by
  generalize eq : Eql a b A = t at h
  induction h <;> try cases eq
  · assumption
  · exact ‹_ → _› rfl

theorem route_runs {B : Book} {key target : String} {d dt : Def} {b : UInt8}
    {strip : Bool} {xs o : List UInt8} (hc : Book.check B = .ok ()) (hB : CompilerProof body B)
    (hd : Book.get B key = some d) (ht : d.T = routeType b target strip)
    (htarget : Book.get B target = some dt)
    (r : Runs B (App Q2 (Ref "dispatch") (bytes (b :: xs))) (bytes o)) :
    Runs B (App Q2 (Ref target) (bytes (if strip then xs else b :: xs))) (bytes o) := by
  obtain ⟨wt, lv⟩ := book_check B hc
  have ty := (wt _ _ hd).1
  have law := Typed.ref (Γ := []) (σ := Var) hd
  rw [sub_var] at law
  rw [ht, routeType] at ty law
  have x := typed_bytes hB.types lv.1 (bs := xs)
  have app := Typed.app law x
  have body := typed_inst (allBody ty) x
  have subByte : ∀ s, Term.sub s (byte b) = byte b := fun _ => plain_bits.sub
  have subList : ∀ s, Term.sub s listBytes = listBytes := fun _ => rfl
  have cons : bytes (b :: xs) = ctor "Con" [byte b, bytes xs] := rfl
  have rhs : Term.inst (if strip then Var 0 else ctor "Con" [byte b, Var 0]) (bytes xs) =
      bytes (if strip then xs else b :: xs) := by
    cases strip <;> simp [Term.inst, ctor, Term.sub, Subst.one, subByte, cons]
  have arg : Term.inst (ctor "Con" [byte b, Var 0]) (bytes xs) = bytes (b :: xs) := by
    simp [Term.inst, ctor, Term.sub, Subst.one, subByte, cons]
  simp only [Term.inst] at rhs arg
  simp only [Term.inst, Term.sub, rhs, arg, subList] at app body
  have path := adequate B _ _ _ _ _ hc
    (closed_call (k := key) (xs := [(Q2, bytes xs)]) (by simp [plain_bytes]))
    (live_call' hd (by simp [plain_bytes])) app crefl
  have out := adequate B Rfl _ _ _ _ hc (fun _ => rfl) (by rfl)
    (runs_rfl hc r (T := listBytes)) crefl
  exact conv_runs hc
    (closed_call (k := target) (xs := [(Q2, bytes (if strip then xs else b :: xs))]) (by simp [plain_bytes]))
    (live_call' (xs := [(Q2, bytes (if strip then xs else b :: xs))]) htarget (by simp [plain_bytes])) (rhsTyped body) (typed_listBytes hB.types lv.1)
    plain_bytes (conv_trans (csym path) out)
