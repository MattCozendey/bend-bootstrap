import Lean.Parser.Command
import Shared.Code
import Joining.Generated.Exists

-- Join
-- ====
--
-- README 2.5: what the Bend laws of a sound book (Book.Sound) say about runs.
-- --verdict is Book.check on the kernel's parse of the `bend -o` text, and gives it.
-- The kernel's adequate (bend/bend2/bendtt.lean) turns a checked proof of a == b
-- into a conversion of a and b, and conv_runs turns that into a run.
-- runs_rfl goes the other way, so a real run can feed a law's "if" part,
-- and exists_conv reads the witness out of a "there is" proof (Base's Exists).

open Quan Term

-- Data with no dead part: labels, Rfl, and pairs of it at a live quantity
inductive Plain : Term → Prop
  | lab : Plain (Lab k)
  | rfl : Plain Rfl
  | tup : q.live = true → Plain a → Plain b → Plain (Tup q a b)

-- a pair reduces only to a pair at its quantity, field by field
private theorem pars_tup : Pars B (Tup q x y) c →
    ∃ x' y', c = Tup q x' y' ∧ Pars B x x' ∧ Pars B y y' := by
  intro h
  generalize e : Tup q x y = t at h
  induction h generalizing x y with
  | refl => subst e; exact ⟨_, _, rfl, .refl, .refl⟩
  | step s _ ih =>
    subst e; cases s with
    | tup s1 s2 =>
      obtain ⟨x', y', rfl, p1, p2⟩ := ih rfl
      exact ⟨x', y', rfl, .step s1 p1, .step s2 p2⟩

-- a plain term reduces only to itself
private theorem plain_fix (hb : Plain b) : Pars B b c → c = b := by
  induction hb generalizing c with
  | lab => exact fun h => pars_fix h
  | rfl => exact fun h => pars_fix h
  | tup _ _ _ iha ihb =>
    intro h
    obtain ⟨x', y', rfl, p1, p2⟩ := pars_tup h
    rw [iha p1, ihb p2]

-- a Data term that reduces to a plain term is that term
private theorem data_pars (hb : Plain b) : Data v → Pars B v b → v = b := by
  induction hb generalizing v with
  | lab =>
    intro hv h; cases hv with
    | lab => exact (pars_fix h).symm
    | rfl => cases pars_fix h
    | tup => obtain ⟨_, _, e, _⟩ := pars_tup h; cases e
  | rfl =>
    intro hv h; cases hv with
    | lab => cases pars_fix h
    | rfl => rfl
    | tup => obtain ⟨_, _, e, _⟩ := pars_tup h; cases e
  | tup hq _ _ iha ihb =>
    intro hv h; cases hv with
    | lab => cases pars_fix h
    | rfl => cases pars_fix h
    | tup da db =>
      obtain ⟨_, _, e, p1, p2⟩ := pars_tup h
      cases e
      rw [iha (da hq) p1, ihb db p2]

-- a closed typed term whose evaluation is accessible runs to a value it reduces to
private theorem runs_acc (wt : Book.WellTyped B) (lv : Book.Live B) :
    Acc (fun u t => Eval B t u) t → Typed B [] t A → ∃ v, Runs B t v ∧ Pars B t v := by
  intro hacc
  induction hacc with
  | intro t _ ih =>
    intro ht
    rcases progress B t A wt lv ht with hv | ⟨u, e⟩
    · exact ⟨t, Runs.refl hv, .refl⟩
    · have pu := eval_pars lv.1 e
      obtain ⟨v, r, p⟩ := ih u e (pars_sr wt ht pu)
      exact ⟨v, Runs.step e r, pars_trans pu p⟩

-- What a theorem asks of a book
-- -----------------------------

-- all that our theorems use of a book: its defs are well typed, and closed and live. The kernel's
-- check gives it (of_check), and so does a proven solver that found the book (src/Solver/Chain.lean)
def Book.Sound (B : Book) : Prop := Book.WellTyped B ∧ Book.Live B

theorem Book.Sound.of_check (h : Book.check B = .ok ()) : Book.Sound B := book_check B h

-- the kernel's adequate, from Sound
theorem Book.Sound.adequate (h : Book.Sound B) (hc : Term.Closed t) (hl : Term.Live B t) (ht : Typed B [] t T)
    (c : Conv B T (Eql a b A)) : Conv B a b := by
  obtain ⟨wt, lv⟩ := h
  obtain ⟨v, ⟨_, _, vv⟩, p⟩ := runs_acc wt lv (halts B t lv hc hl) ht
  exact (canon_eql wt vv (.conv (pars_sr wt ht p) (.conv c))).2

-- `sound theorem t (hc : Book.check B = .ok ()) ...` states two theorems: Book.Sound.t, the same
-- statement from Book.Sound B, which the proof proves; and t itself, as it is written, from it
open Lean Lean.Parser.Command Lean.Parser.Term in
macro "sound " "theorem " n:ident bs:bracketedBinder* " : " T:term v:declVal : command => do
  let name := mkIdent (`Book.Sound ++ n.getId)
  let mut binders := #[]
  let mut args := #[]
  for b in bs do
    match b with
    | `(bracketedBinder| (hc : Book.check $B = .ok ())) =>
      binders := binders.push (← `(bracketedBinder| ($(mkIdent `hc) : Book.Sound $B)))
      args := args.push (← `(Book.Sound.of_check $(mkIdent `hc)))
    | `(bracketedBinder| ($xs* : $_)) =>
      binders := binders.push b
      args := args ++ xs.map fun x => ⟨x.raw⟩
    | _ => binders := binders.push b
  let sound ← `(theorem $name:ident $binders:bracketedBinder* : $T $v:declVal)
  let own ← `(theorem $n:ident $bs:bracketedBinder* : $T := $name $args*)
  return ⟨mkNullNode #[sound, own]⟩

-- in a sound book, a closed, live term a of a Data type,
-- that converts to the plain b, runs to b
theorem conv_runs : Book.Sound B → Term.Closed a → Term.Live B a →
    Typed B [] a A → Typed B [] A T2 → Plain b → Conv B a b → Runs B a b := by
  intro hc hcl hl ht hT hb hv
  obtain ⟨wt, lv⟩ := hc
  obtain ⟨v, r, pv⟩ := runs_acc wt lv (halts B a lv hcl hl) ht
  obtain ⟨c, pa, pb⟩ := hv
  cases plain_fix hb pb
  obtain ⟨d, p1, p2⟩ := confluent B a v _ pv pa
  cases plain_fix hb p2
  obtain ⟨n, s, vv⟩ := r
  have dv := canon_data wt vv (pars_sr wt ht pv) hT
  rw [← data_pars hb dv p1]
  exact ⟨n, s, vv⟩

-- a run's steps are reductions
private theorem steps_pars (cl : Book.Closed B) : Steps B n a b → Pars B a b := by
  intro s
  induction s with
  | refl => exact .refl
  | step e _ ih => exact pars_trans (eval_pars cl e) ih

-- in a sound book, a run of a to b proves a == b
theorem runs_rfl : Book.Sound B → Runs B a b → Typed B Γ Rfl (Eql a b T) := by
  rintro hc ⟨_, s, _⟩
  exact .rfl ⟨b, steps_pars hc.2.1 s, .refl⟩

-- substituting into a shifted term undoes the shift
private theorem one_ren : sub (Subst.one v) (ren Nat.succ t) = t := by
  rw [sub_ren]; exact sub_var t

-- canonical forms for pairs: a closed value at a Σ type is a pair of its fields
private theorem canon_sig (wt : Book.WellTyped B) (v : Value B t) (h : Typed B [] t T)
    (c : Conv B T (Sig q X Y)) :
    ∃ a b, t = Tup q a b ∧ Typed B [] a X ∧ Typed B [] b (Term.inst Y a) := by
  have hf := value_form wt v (.conv h (.conv c)) (by simp [former])
  cases v <;> simp [↓spine_ft.2, tform, former] at hf
  obtain ⟨U, ⟨A', B', rfl, h1, h2⟩, f, -⟩ := gen h
  obtain ⟨rfl, hA, hB⟩ := conv_bin (.inr rfl) (fits_conv f c (by simp [former]))
  exact ⟨_, _, rfl, .conv h1 (.conv hA), .conv h2 (.conv (conv_sub hB))⟩

-- Base's Exists A P unfolds to a Σ over the one label "Tuple"
private theorem exists_pars (cl : Book.Closed B)
    (hE : Book.get B "Exists" = some «existsVersion.Exists»)
    (hS : Book.get B "Sigma" = some «existsVersion.Sigma») :
    Pars B (App Q0 (App Q0 (Ref "Exists") A) P)
      (Sig Q1 (Enu ["Tuple"])
        (App Q1
          (App Q0
            (App Q0 (App Q0 (App Q0 (Ref "Sigma.arms") (ren Nat.succ (Lab "Q1"))) (ren Nat.succ (Lab "Q1")))
              (ren Nat.succ A))
            (ren Nat.succ (Lam Q0 (App Q0 (ren Nat.succ P) (Var 0)))))
          (Var 0))) := by
  refine .step (.app (.app (.delta hE (cl _ _ hE)) par_refl) par_refl) ?_
  dsimp only [«existsVersion.Exists»]
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up]
  refine .step (.beta par_refl par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.app (.app (.app (.app (.delta hS (cl _ _ hS)) par_refl) par_refl) par_refl) par_refl) ?_
  dsimp only [«existsVersion.Sigma»]
  refine .step (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up]
  refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.beta par_refl par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  exact .refl

-- Sigma.arms at "Tuple" unfolds to the Σ of the two fields
private theorem arms_pars (cl : Book.Closed B)
    (hA : Book.get B "Sigma.arms" = some «existsVersion.Sigma.arms») :
    Pars B (App Q1 (App Q0 (App Q0 (App Q0 (App Q0 (Ref "Sigma.arms") q0) q1) A) P) (Lab "Tuple"))
      (Sig Q1 A (Sig Q1 (App Q0 (ren Nat.succ P) (Var 0)) (Enu ["()"]))) := by
  refine .step (.app (.app (.app (.app (.app (.delta hA (cl _ _ hA)) par_refl) par_refl) par_refl) par_refl) par_refl) ?_
  dsimp only [«existsVersion.Sigma.arms»]
  refine .step (.app (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.up]
  refine .step (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.up, sub_succ]
  refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ]
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.hit par_refl) ?_
  exact .refl

-- in a sound book that holds Base's Exists, a closed, live
-- proof e that there is a y : A with x == z, for a Data type A, has a witness w:
-- a Data value of type A at which x and z convert
theorem exists_conv : Book.Sound B → Contains B existsVersion →
    Term.Closed e → Term.Live B e →
    Typed B [] e (App Q0 (App Q0 (Ref "Exists") A) (Lam Q0 (Eql x z T))) →
    Typed B [] A T2 →
    ∃ w, Data w ∧ Typed B [] w A ∧ Conv B (Term.inst x w) (Term.inst z w) := by
  intro hc hk hcl hl ht hA
  obtain ⟨wt, lv⟩ := hc
  have hE := hk «existsVersion.Exists» (by simp [existsVersion])
  have hS := hk «existsVersion.Sigma» (by simp [existsVersion])
  have hR := hk «existsVersion.Sigma.arms» (by simp [existsVersion])
  obtain ⟨v, ⟨_, _, vv⟩, pv⟩ := runs_acc wt lv (halts B e lv hcl hl) ht
  have hv := pars_sr wt ht pv
  -- the pair of the label and the rest
  obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig wt vv hv ⟨_, exists_pars lv.1 hE hS, .refl⟩
  have ⟨va, vb⟩ := value_tup vv
  obtain ⟨k, hk', rfl⟩ := canon_enu wt (va rfl) ha
  simp only [List.mem_singleton] at hk'; subst hk'
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at hb
  -- the pair of the witness and the rest
  obtain ⟨w, b', rfl, hw, hb'⟩ := canon_sig wt vb hb ⟨_, arms_pars lv.1 hR, .refl⟩
  have ⟨vw, vb'⟩ := value_tup vb
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at hb'
  -- the pair of the proof and the unit
  obtain ⟨p, u, rfl, hp, -⟩ := canon_sig wt vb' hb' crefl
  have hxz : Pars B (App Q0 (Lam Q0 (App Q0 (ren Nat.succ (Lam Q0 (Eql x z T))) (Var 0))) w)
      (Eql (Term.inst x w) (Term.inst z w) (Term.inst T w)) := by
    refine .step (.beta par_refl par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, one_ren]
    refine .step (.beta par_refl par_refl) ?_
    exact .refl
  obtain ⟨-, c⟩ := canon_eql wt ((value_tup vb').1 rfl) (.conv hp (.conv ⟨_, hxz, .refl⟩))
  exact ⟨w, canon_data wt (vw rfl) hw hA, hw, c⟩
