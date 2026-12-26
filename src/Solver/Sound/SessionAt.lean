import Solver.Claim
import Solver.Answered

-- SessionAt
-- =========
--
-- What a proof of Law.Session (src/Solver/Core/run_law.bend) about the def m says at given values, in a book B that has
-- it and the theory: when the bytes that the commands cs send are those of the defs ds, and the reply to a C has a
-- 1, the def of that place is good.

open Quan Term

set_option maxRecDepth 100000

namespace Sound

variable {B : Book}

-- Law.Session(m), as `bend -o` writes it
def sessionT (m : String) : Term := App Q1 (Ref "Law.Session") (Lam Q1 (Lam Q1 (App Q1 (App Q1 (Ref m) (Var 1)) (Var 0))))

-- the session of at most N requests, as a function of the first one; and the reply to the request a after the requests before
def beginOf (m : String) (N : Term) : Term := Lam Q1 (App Q1 (App Q1 (Ref m) N) (Var 0))
def replyOf (before : List (List UInt8)) (a k : Term) : Term :=
  App Q1 (App Q1 (App Q1 (Ref "Session.reply") (Form.texts before)) a) k

-- the C for c defs from the def s on
def askT (s c : Nat) : Term := App Q1 (App Q1 (Ref "Command.ask") (Ops.u32 s)) (Ops.u32 c)

theorem has_u32 [Code B] : _root_.Has B (Ops.u32 v) (Ref "U32") := by
  have cl := (Code.lv (B := B)).1
  have a := Code.has (B := B) «theoryVersion.U32» (by simp [theoryVersion])
  have b := Code.has (B := B) «theoryVersion.U32.arms» (by simp [theoryVersion])
  refine (plain_ctor (by simp [plain_bits]) : Plain (Ops.u32 v)).has
    (typed_pair (A := Enu ["U32"]) (Bt := App Q1 (Ref "U32.arms") (Var 0)) (typed_label (by simp) .refl) ?_ (.step (.delta a (cl _ _ a)) .refl))
  exact typed_pair (A := App Q1 (Ref "Word") (Form.nat 32)) (Bt := Enu ["()"]) (typed_bits types_of cl) (typed_label (by simp) .refl)
    (.step (.app (.delta b (cl _ _ b)) par_refl) (.step (.hit par_refl) .refl))

theorem plain_defs' : Plain (Form.defs ds) := by
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds)
  rw [← defsF_utf nm hn]
  exact plain_defs nm

theorem has_defs [Code B] : _root_.Has B (Form.defs ds) defsT := by
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds)
  have h : Val (defsF nm ds) (den (B := B) [] defsT) := (val_defs nm).2 ⟨ds, rfl⟩
  rw [defsF_utf nm hn] at h
  exact plain_defs'.has (Val.at h)

theorem session_at [Code B] {s c j : Nat} (hk : Book.get B l = some d) (hT : d.T = sessionT m) (hN : _root_.Has B N (Ref "Nat"))
    (h1 : mk B (App Q1 (Ref "Book.read") (App Q1 (App Q1 (Ref "Commands.book") (Form.texts cs)) (ctor "Nil" []))) =
      mk B (Form.some (Form.defs ds)))
    (h2 : mk B (App Q1 (App Q1 (Ref "Bytes.at") (replyOf cs (askT s c) (beginOf m N))) (App Q1 (App Q1 (Ref "Nat.add") (Form.nat 12)) (Form.nat j))) =
      mk B (Form.some (byte 49))) :
    ∃ v, Val v (mk B (App Q0 (App Q0 (Ref "Good") (Form.defs ds))
      (App Q1 (Ref "U32.to__nat") (App Q1 (App Q1 (Ref "U32.add") (Ops.u32 s)) (App Q1 (Ref "U32.from__nat") (Form.nat j)))))) := by
  have hc : Book.Sound B := ⟨Code.wt, Code.lv⟩
  have cl := hc.2.1
  have hS := Code.has (B := B) «theoryVersion.Law.Session» (by simp [theoryVersion])
  have p := Proved.law hc hk
  rw [hT] at p
  have p := p.unfold hc hS
  simp [«theoryVersion.Law.Session», spine, Term.betas, Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, Ren.up] at p
  have p := p.app hN
  have p := p.app (a := Form.defs ds) has_defs
  have p := p.app (a := Form.texts cs) (has_texts types_of cl)
  have p := p.app (a := Ops.u32 s) has_u32
  have p := p.app (a := Ops.u32 c) has_u32
  have p := p.app (a := Form.nat j) (has_nat types_of cl)
  have rN r : ren r N = N := closed_ren hN.closed
  have p := p.app (a := Rfl) ⟨fun _ => rfl, rfl, by
    simp only [Term.sub, Env.sub]
    exact .rfl (mk_eq.1 h1)⟩
  have p := p.app (a := Rfl) ⟨fun _ => rfl, rfl, by
    simp only [Term.sub, Env.sub, Subst.up, rN]
    refine .rfl (mk_eq.1 (h2.trans ?_))
    show _ = qTup Q1 (mk B (Lab "Some")) (qTup Q1 (mk B (App Q1 (Ref "Byte.from__u32") (Ref "U32.lit49"))) (mk B (Lab "()")))
    rw [show mk B (App Q1 (Ref "Byte.from__u32") (Ref "U32.lit49")) = mk B (byte 49) from tag.found]
    rfl⟩
  obtain ⟨-, ⟨q, hq⟩, -⟩ := p
  obtain ⟨v, hv⟩ := Has.val hq
  exact ⟨v, hv⟩

end Sound
