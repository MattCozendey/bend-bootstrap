import Solver.scripts.Lean.Red

-- Typing
-- ======
--
-- A closed value of the type Fits<ds, U, T> or Typed<ds, G, t, T> on data forms is a derivation of the
-- kernel's Fits or Typed.

open Quan Term

set_option linter.unusedVariables false

namespace Sound

vals fitsV := cl "Fits" [(Q0, Var 0), (Q0, Var 1), (Q0, Var 2)]
vals typedV := cl "Typed" [(Q0, Var 0), (Q0, Var 1), (Q0, Var 2), (Q0, Var 3)]
reds! data_2 ["Term.T2"] := [("all", cl "Typed.data" [(Q1, Var 0), (Q1, Var 1), (Q1, ctor "Quan.Q2" []), (Q1, Var 2)])]

variable {B : Book} [Code B] (nm : Naming) [Quans nm] {l : List (Qt B)} {ds : List Def}

-- Functions
-- ---------

omit [Code B] in
theorem Val.to {X Y : Qt B} (h : Val w X) (e : X = Y) : Val w Y := e ▸ h

-- a closed, live term of a type runs to a value of it
theorem run_val (hc : Term.Closed t) (hl : Term.Live B t) (h : Typed B [] t T) : ∃ v, Val v (mk B T) := by
  induction halts B t (Code.lv (B := B)) hc hl with
  | intro t _ ih =>
    rcases progress B t T (Code.wt (B := B)) (Code.lv (B := B)) h with hv | ⟨u, e⟩
    · exact ⟨t, hv, hc, hl, T, h, rfl⟩
    · have p := eval_pars (Code.lv (B := B)).1 e
      exact ih u e (pars_closed p hc) (_root_.ev (Code.lv (B := B)) e (closed_ren hc) hl).1 (pars_sr (Code.wt (B := B)) h p)

-- a function's value on a value runs to a value of its codomain
theorem val_app (hf : Val f (den l (All q A C))) (hx : Val x (den l A)) : ∃ v, Val v (den (mk B x :: l) C) := by
  rw [den_eq] at hf hx
  rw [den_cons, ← env_cons]
  exact run_val (t := App q f x) (fun s => by rw [sub, hf.closed, hx.closed]) (live_app.2 ⟨hf.live, fun _ => hx.live⟩) (.app hf.at hx.at)

-- Substitutions
-- -------------

theorem below_mono : ∀ {t : Term} {m n}, m ≤ n → below t m = true → below t n = true := by
  intro t
  induction t <;> intro m n h hb <;> simp only [below, Bool.and_eq_true, decide_eq_true_iff] at hb ⊢
  case Var => omega
  all_goals first
    | exact ⟨‹∀ {m n}, m ≤ n → below _ m = true → below _ n = true› h hb.1, by rename_i i1 i2; first | exact i2 h hb.2 | exact i2 (Nat.succ_le_succ h) hb.2⟩
    | (rename_i i1; first | exact i1 h hb | exact i1 (Nat.succ_le_succ h) hb)
    | (rename_i i1 i2; exact ⟨i1 h hb.1, by first | exact i2 h hb.2 | exact i2 (Nat.succ_le_succ h) hb.2⟩)
    | (rename_i i1 i2 i3; exact ⟨⟨i1 h hb.1.1, by first | exact i2 h hb.1.2 | exact i2 (Nat.add_le_add_right h 2) hb.1.2⟩, i3 h hb.2⟩)

theorem below_all : ∀ t : Term, ∃ n, below t n = true := by
  have S {t n} (h : below t n = true) : below t (n + 1) = true := below_mono (Nat.le_succ n) h
  intro t
  induction t with
  | Var i => exact ⟨i + 1, by simp [below]⟩
  | Ref | Enu | Lab | Efq | Rfl => exact ⟨0, rfl⟩
  | Typ _ a | Prj _ a => exact a
  | Lam _ _ a => obtain ⟨n, a⟩ := a; exact ⟨n, S a⟩
  | Ann _ _ a b | Min _ _ a b | App _ _ _ a b | Tup _ _ _ a b | Mat _ _ _ a b =>
    obtain ⟨m, a⟩ := a; obtain ⟨n, b⟩ := b
    exact ⟨max m n, by simp only [below, Bool.and_eq_true]; exact ⟨below_mono (Nat.le_max_left ..) a, below_mono (Nat.le_max_right ..) b⟩⟩
  | Let _ _ _ a b | All _ _ _ a b | Sig _ _ _ a b =>
    obtain ⟨m, a⟩ := a; obtain ⟨n, b⟩ := b
    exact ⟨max m n, by simp only [below, Bool.and_eq_true]; exact ⟨below_mono (Nat.le_max_left ..) a, below_mono (by omega) b⟩⟩
  | Eql _ _ _ a b c | Rwt _ _ _ a b c =>
    obtain ⟨m, a⟩ := a; obtain ⟨n, b⟩ := b; obtain ⟨k, c⟩ := c
    exact ⟨m + n + k, by simp only [below, Bool.and_eq_true]; exact ⟨⟨below_mono (by omega) a, below_mono (by omega) b⟩, below_mono (by omega) c⟩⟩

theorem up_same {s r : Subst} {d : Nat} (h : ∀ i < d, s i = r i) : ∀ i < d + 1, Subst.up s i = Subst.up r i
  | 0, _ => rfl
  | i + 1, l => by simp [Subst.up, h i (by omega)]

theorem sub_same : ∀ {t : Term} {d s r}, below t d = true → (∀ i < d, s i = r i) → sub s t = sub r t
  | Var i, _, _, _, hb, h => by simp only [below, decide_eq_true_iff] at hb; exact h i hb
  | Ref _, _, _, _, _, _ | Enu _, _, _, _, _, _ | Lab _, _, _, _, _, _ | Efq, _, _, _, _, _ | Rfl, _, _, _, _, _ => rfl
  | Ann _ _, _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, sub_same hb.1 h, sub_same hb.2 h]
  | Term.Min _ _, _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, sub_same hb.1 h, sub_same hb.2 h]
  | App _ _ _, _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, sub_same hb.1 h, sub_same hb.2 h]
  | Tup _ _ _, _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, sub_same hb.1 h, sub_same hb.2 h]
  | Mat _ _ _, _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, sub_same hb.1 h, sub_same hb.2 h]
  | Let _ _ _, _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, sub_same hb.1 h, sub_same hb.2 (up_same h)]
  | All _ _ _, _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, sub_same hb.1 h, sub_same hb.2 (up_same h)]
  | Sig _ _ _, _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, sub_same hb.1 h, sub_same hb.2 (up_same h)]
  | Typ _, _, _, _, hb, h | Prj _, _, _, _, hb, h => by simp only [below] at hb; simp only [sub, sub_same hb h]
  | Lam _ _, _, _, _, hb, h => by simp only [below] at hb; simp only [sub, sub_same hb (up_same h)]
  | Eql _ _ _, _, _, _, hb, h => by
    simp only [below, Bool.and_eq_true] at hb; simp only [sub, sub_same hb.1.1 h, sub_same hb.1.2 h, sub_same hb.2 h]
  | Rwt _ _ _, _, _, _, hb, h => by
    simp only [below, Bool.and_eq_true] at hb
    simp only [sub, sub_same hb.1.1 h, sub_same hb.1.2 (up_same (up_same h)), sub_same hb.2 h]

theorem env_sub_map : ∀ {xs : List Term} {i} (h : i < xs.length), Env.sub xs i = xs[i]
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => env_sub_map (xs := xs) (by simpa using h)

-- on two terms, each substitution is a list of terms
theorem sub_list (g h : Term) (s : Subst) : ∃ e : List Term, sub s g = sub (Env.sub e) g ∧ sub s h = sub (Env.sub e) h := by
  obtain ⟨m, hm⟩ := below_all g; obtain ⟨n, hn⟩ := below_all h
  have hs : ∀ i < m + n, s i = Env.sub ((List.range (m + n)).map s) i := fun i hi => by
    rw [env_sub_map (by simpa using hi)]; simp
  exact ⟨_, sub_same hm fun i hi => hs i (by omega), sub_same hn fun i hi => hs i (by omega)⟩

-- Forms from equal parts
-- ----------------------

variable {l : List (Qt B)}

omit [Code B] [Quans nm] in
theorem typ_c (h : x = mk B (termF nm a)) : qTup Q1 (mk B (Lab "Term.Typ")) (qTup Q1 x (mk B (Lab "()"))) = mk B (termF nm (Typ a)) := by
  subst h; rfl
omit [Code B] [Quans nm] in
theorem enu_c (h : x = mk B (namesF nm a)) : qTup Q1 (mk B (Lab "Term.Enu")) (qTup Q1 x (mk B (Lab "()"))) = mk B (termF nm (Enu a)) := by
  subst h; rfl
omit [Code B] [Quans nm] in
theorem all_c (hq : q = mk B (Form.quan r)) (h : x = mk B (termF nm a)) (h' : y = mk B (termF nm b)) :
    qTup Q1 (mk B (Lab "Term.All")) (qTup Q1 q (qTup Q1 x (qTup Q1 y (mk B (Lab "()"))))) = mk B (termF nm (All r a b)) := by
  subst hq h h'; rfl
omit [Code B] [Quans nm] in
theorem eql_c (h : x = mk B (termF nm a)) (h' : y = mk B (termF nm b)) (h'' : z = mk B (termF nm c)) :
    qTup Q1 (mk B (Lab "Term.Eql")) (qTup Q1 x (qTup Q1 y (qTup Q1 z (mk B (Lab "()"))))) = mk B (termF nm (Eql a b c)) := by
  subst h h' h''; rfl
omit [Code B] [Quans nm] in
theorem terms_c (h : x = mk B (termF nm a)) (h' : y = mk B (termsF nm b)) :
    qTup Q1 (mk B (Lab "Con")) (qTup Q1 x (qTup Q1 y (mk B (Lab "()")))) = mk B (termsF nm (a :: b)) := by
  subst h h'; rfl
omit [Quans nm] in
theorem inst_c (h : x = mk B (termF nm a)) (h' : y = mk B (termF nm b)) : ⟪"Term.inst" Q1 x Q1 y⟫ = mk B (termF nm (inst a b)) := by
  subst h h'; exact inst_q nm
theorem kindof_c (h : x = mk B (termF nm a)) : ⟪"Term.kindof" Q1 (mk B (Form.quan q)) Q1 x⟫ = mk B (termF nm (kindof q a)) := by
  subst h; exact kindof_q nm
omit [Code B] [Quans nm] in
theorem mt {a b : Option Term} (h : mk B (Form.maybe (termF nm) a) = mk B (Form.maybe (termF nm) b)) : a = b :=
  maybe_inj (termF_inj nm) (plain_eq (plain_maybe fun _ => plain_term nm) (plain_maybe fun _ => plain_term nm) h)
omit [Code B] in
theorem yes {p : Prop} [Decidable p] (h : mk B (Form.bool (decide p)) = mk B (Form.bool true)) : p := of_decide_eq_true (bl h)
omit [Code B] in
theorem rel_c (h : x = x') (h' : y = y') : qApp Q0 (qApp Q0 f x) y = qApp (B := B) Q0 (qApp Q0 f x') y' := by subst h h'; rfl

-- Fits
-- ----

-- the type Conv<ds, subst(a, e, 0), Lab "Q2">
theorem conv_fun (e : List Term) (a : Term) : qApp Q0 (qApp Q0 (qApp Q0 (mk B (Ref "Conv")) (mk B (defsF nm ds)))
      ⟪"Term.subst" Q1 (mk B (termF nm a)) Q2 (mk B (termsF nm e)) Q2 (mk B (Form.nat 0))⟫) ⟪"Term.quan" Q1 (mk B (Form.quan Q2))⟫ =
    relQ nm B "Conv" ds (sub (Env.sub e) a) (Lab "Q2") := rel_c (subst_q nm) (term_quan_q nm (p := Q2))

theorem fits_of {w U T : Term} {uq tq : Qt B} (h0 : Val w (qApp Q0 (qApp Q0 (qApp Q0 (mk B (Ref "Fits")) (mk B (defsF nm ds))) uq) tq))
    (eU : uq = mk B (termF nm U)) (eT : tq = mk B (termF nm T)) : Fits (Book.of ds) U T := by
  subst eU eT
  generalize hs : sizeOf w = s
  induction s using Nat.strongRecOn generalizing w U T with
  | _ s ih =>
  subst hs
  have g0 := (fitsV.iff (l := [mk B (defsF nm ds), mk B (termF nm U), mk B (termF nm T)])).1 h0
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨c, _, rfl, hc, s1⟩ := fields_val.1 s0
    cases fields_end.1 s1
    exact .conv (conv_of nm hc)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨g, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨h, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨f, _, rfl, hf, s3⟩ := fields_val.1 s2
    obtain ⟨_, rfl, eU, s4⟩ := fields_eql.1 s3
    obtain ⟨_, rfl, eT, s5⟩ := fields_eql.1 s4
    cases fields_end.1 s5
    cases tm nm (b := Typ g) eU; cases tm nm (b := Typ h) eT
    refine .typ fun s hh => ?_
    obtain ⟨e, e1, e2⟩ := sub_list g h s
    rw [e1]; rw [e2] at hh
    obtain ⟨c, hc⟩ := conv_to nm (B := B) hh
    obtain ⟨f1, h1⟩ := val_app hf ((val_terms nm).2 ⟨e, rfl⟩)
    obtain ⟨f2, h2⟩ := val_app h1 (hc.to (conv_fun nm e h).symm)
    exact conv_of nm (h2.to (conv_fun nm e g))
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨ks, _, rfl, s1⟩ := (fields_names nm).1 s0
    obtain ⟨js, _, rfl, s2⟩ := (fields_names nm).1 s1
    obtain ⟨_, rfl, es, s3⟩ := fields_eql.1 s2
    obtain ⟨_, rfl, eU, s4⟩ := fields_eql.1 s3
    obtain ⟨_, rfl, eT, s5⟩ := fields_eql.1 s4
    cases fields_end.1 s5
    cases tm nm (b := Enu ks) eU; cases tm nm (b := Enu js) eT
    exact .enu (yes ((names_within_q nm).symm.trans es))
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨A, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨B, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨C, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨D, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨pA, _, rfl, hpA, s6⟩ := fields_val.1 s5
    obtain ⟨pB, _, rfl, hpB, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, eU, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eT, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := All q A B) eU; cases tm nm (b := All q C D) eT
    exact .all (ih _ (by sz) hpA rfl) (ih _ (by sz) hpB rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨M, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨p1, _, rfl, hp1, s2⟩ := fields_val.1 s1
    obtain ⟨p2, _, rfl, hp2, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    exact .trans (ih _ (by sz) hp1 rfl) (ih _ (by sz) hp2 rfl)
  exact (arms_nil.1 g0).elim

-- Typed
-- -----

theorem typed_of {w t T : Term} {G : List Term} {gq tq Tq : Qt B}
    (h0 : Val w (qApp Q0 (qApp Q0 (qApp Q0 (qApp Q0 (mk B (Ref "Typed")) (mk B (defsF nm ds))) gq) tq) Tq))
    (eG : gq = mk B (termsF nm G)) (et : tq = mk B (termF nm t)) (eT : Tq = mk B (termF nm T)) : Typed (Book.of ds) G t T := by
  generalize hs : sizeOf w = s
  induction s using Nat.strongRecOn generalizing w G t T gq tq Tq with
  | _ s ih =>
  subst eG et eT hs
  have g0 := (typedV.iff (l := [mk B (defsF nm ds), mk B (termsF nm G), mk B (termF nm t), mk B (termF nm T)])).1 h0
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨i, _, rfl, s1⟩ := fields_nat.1 s0
    obtain ⟨A, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨_, rfl, eg, s3⟩ := fields_eql.1 s2
    obtain ⟨_, rfl, et, s4⟩ := fields_eql.1 s3
    obtain ⟨_, rfl, eT, s5⟩ := fields_eql.1 s4
    cases fields_end.1 s5
    cases tm nm (b := Var i) et
    have eT := tm nm (eT.trans (shift_q nm (d := i + 1) (c := 0))); rw [shifts_zero] at eT; subst eT
    exact .var (mt nm (b := some A) ((ctx_get_q nm).symm.trans eg))
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨k, _, rfl, s1⟩ := (fields_name nm).1 s0
    obtain ⟨n, _, rfl, s2⟩ := (fields_name nm).1 s1
    obtain ⟨D, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨v, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨o, _, rfl, s5⟩ := fields_bool.1 s4
    obtain ⟨e, _, rfl, s6⟩ := (fields_terms nm).1 s5
    obtain ⟨_, rfl, eg, s7⟩ := fields_eql.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eT, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := Ref k) et; cases tm nm (eT.trans (subst_q nm))
    exact .ref (σ := Env.sub e) (d := ⟨n, D, v, o⟩) (md nm (b := some ⟨n, D, v, o⟩) ((book_get_q nm).symm.trans eg))
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨x, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨pT, _, rfl, hpT, s2⟩ := fields_val.1 s1
    obtain ⟨px, _, rfl, hpx, s3⟩ := fields_val.1 s2
    obtain ⟨_, rfl, et, s4⟩ := fields_eql.1 s3
    cases fields_end.1 s4
    cases tm nm (b := Ann x T) et
    exact .ann (ih _ (by sz) hpT rfl rfl (T1_q nm) rfl) (ih _ (by sz) hpx rfl rfl rfl rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨v, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨V, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨f, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨pv, _, rfl, hpv, s5⟩ := fields_val.1 s4
    obtain ⟨pd, _, rfl, hpd, s6⟩ := fields_val.1 s5
    obtain ⟨pf, _, rfl, hpf, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    cases fields_end.1 s8
    cases tm nm (b := Let q v f) et
    exact .lett (ih _ (by sz) hpv rfl rfl rfl rfl) (fun e => by subst e; exact ih _ (by sz) (hpd.to (data_2.all _ _ _)) rfl rfl (T2_q nm) rfl) (ih _ (by sz) hpf rfl (inst_q nm) rfl rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨pq, _, rfl, hpq, s2⟩ := fields_val.1 s1
    obtain ⟨_, rfl, et, s3⟩ := fields_eql.1 s2
    obtain ⟨_, rfl, eT, s4⟩ := fields_eql.1 s3
    cases fields_end.1 s4
    cases tm nm (b := Typ q) et; cases tm nm (eT.trans (T1_q nm))
    exact .typ (ih _ (by sz) hpq rfl rfl (enu_c nm (quans_q nm)) rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨a, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨b, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨pa, _, rfl, hpa, s3⟩ := fields_val.1 s2
    obtain ⟨pb, _, rfl, hpb, s4⟩ := fields_val.1 s3
    obtain ⟨_, rfl, et, s5⟩ := fields_eql.1 s4
    obtain ⟨_, rfl, eT, s6⟩ := fields_eql.1 s5
    cases fields_end.1 s6
    cases tm nm (b := Term.Min a b) et; cases tm nm (eT.trans (enu_c nm (quans_q nm)))
    exact .min (ih _ (by sz) hpa rfl rfl (enu_c nm (quans_q nm)) rfl) (ih _ (by sz) hpb rfl rfl (enu_c nm (quans_q nm)) rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨A, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨B, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨pA, _, rfl, hpA, s4⟩ := fields_val.1 s3
    obtain ⟨pB, _, rfl, hpB, s5⟩ := fields_val.1 s4
    obtain ⟨_, rfl, et, s6⟩ := fields_eql.1 s5
    obtain ⟨_, rfl, eT, s7⟩ := fields_eql.1 s6
    cases fields_end.1 s7
    cases tm nm (b := All q A B) et; cases tm nm (eT.trans (T1_q nm))
    exact .all (ih _ (by sz) hpA rfl rfl (kindof_c nm (T1_q nm)) rfl) (ih _ (by sz) hpB rfl rfl (T1_q nm) rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨p, _, rfl, s2⟩ := fields_quan.1 s1
    obtain ⟨A, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨B, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨f, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨_, rfl, el, s6⟩ := fields_eql.1 s5
    obtain ⟨pd, _, rfl, hpd, s7⟩ := fields_val.1 s6
    obtain ⟨pf, _, rfl, hpf, s8⟩ := fields_val.1 s7
    obtain ⟨_, rfl, et, s9⟩ := fields_eql.1 s8
    obtain ⟨_, rfl, eT, s10⟩ := fields_eql.1 s9
    cases fields_end.1 s10
    cases tm nm (b := Lam q f) et; cases tm nm (b := All p A B) eT
    exact .lam (yes (lives_as_q.symm.trans el)) (fun e => by subst e; exact ih _ (by sz) (hpd.to (data_2.all _ _ _)) rfl rfl (T2_q nm) rfl) (ih _ (by sz) hpf rfl rfl rfl rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨f, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨x, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨A, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨B, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨pf, _, rfl, hpf, s6⟩ := fields_val.1 s5
    obtain ⟨px, _, rfl, hpx, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eT, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := App q f x) et; cases tm nm (eT.trans (inst_q nm))
    exact .app (ih _ (by sz) hpf rfl rfl (all_c nm (r := q) (a := A) (b := B) rfl rfl rfl) rfl) (ih _ (by sz) hpx rfl rfl rfl rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨A, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨B, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨g, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨pA, _, rfl, hpA, s5⟩ := fields_val.1 s4
    obtain ⟨pB, _, rfl, hpB, s6⟩ := fields_val.1 s5
    obtain ⟨_, rfl, et, s7⟩ := fields_eql.1 s6
    obtain ⟨_, rfl, eT, s8⟩ := fields_eql.1 s7
    cases fields_end.1 s8
    cases tm nm (b := Sig q A B) et; cases tm nm (b := Typ g) eT
    exact .sig (ih _ (by sz) hpA rfl rfl (kindof_c nm (a := Typ g) rfl) rfl) (ih _ (by sz) hpB rfl rfl (typ_c nm (up_q nm)) rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨a, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨b, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨A, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨B, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨pa, _, rfl, hpa, s6⟩ := fields_val.1 s5
    obtain ⟨pb, _, rfl, hpb, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eT, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := Tup q a b) et; cases tm nm (b := Sig q A B) eT
    exact .tup (ih _ (by sz) hpa rfl rfl rfl rfl) (ih _ (by sz) hpb rfl rfl (inst_q nm) rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨r, _, rfl, s2⟩ := fields_quan.1 s1
    obtain ⟨h, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨A, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨B, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨P, _, rfl, s6⟩ := (fields_term nm).1 s5
    obtain ⟨_, rfl, el, s7⟩ := fields_eql.1 s6
    obtain ⟨ph, _, rfl, hph, s8⟩ := fields_val.1 s7
    obtain ⟨_, rfl, et, s9⟩ := fields_eql.1 s8
    obtain ⟨_, rfl, eT, s10⟩ := fields_eql.1 s9
    cases fields_end.1 s10
    cases tm nm (b := Prj h) et; cases tm nm (b := All q (Sig r A B) P) eT
    exact .prj (bl (b := true) (quan_live_q.symm.trans el)) (ih _ (by sz) hph rfl rfl (all_c nm quan_fld_q rfl (all_c nm rfl rfl (at_pair_q nm))) rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨ks, _, rfl, s1⟩ := (fields_names nm).1 s0
    obtain ⟨_, rfl, et, s2⟩ := fields_eql.1 s1
    obtain ⟨_, rfl, eT, s3⟩ := fields_eql.1 s2
    cases fields_end.1 s3
    cases tm nm (b := Enu ks) et; cases tm nm (eT.trans (T2_q nm))
    exact .enu
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨k, _, rfl, s1⟩ := (fields_name nm).1 s0
    obtain ⟨ks, _, rfl, s2⟩ := (fields_names nm).1 s1
    obtain ⟨_, rfl, ek, s3⟩ := fields_eql.1 s2
    obtain ⟨_, rfl, et, s4⟩ := fields_eql.1 s3
    obtain ⟨_, rfl, eT, s5⟩ := fields_eql.1 s4
    cases fields_end.1 s5
    cases tm nm (b := Lab k) et; cases tm nm (b := Enu ks) eT
    exact .lab (yes ((names_has_q nm).symm.trans ek))
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨k, _, rfl, s2⟩ := (fields_name nm).1 s1
    obtain ⟨ks, _, rfl, s3⟩ := (fields_names nm).1 s2
    obtain ⟨h, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨m, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨P, _, rfl, s6⟩ := (fields_term nm).1 s5
    obtain ⟨_, rfl, el, s7⟩ := fields_eql.1 s6
    obtain ⟨_, rfl, ek, s8⟩ := fields_eql.1 s7
    obtain ⟨ph, _, rfl, hph, s9⟩ := fields_val.1 s8
    obtain ⟨pm, _, rfl, hpm, s10⟩ := fields_val.1 s9
    obtain ⟨_, rfl, et, s11⟩ := fields_eql.1 s10
    obtain ⟨_, rfl, eT, s12⟩ := fields_eql.1 s11
    cases fields_end.1 s12
    cases tm nm (b := Mat k h m) et; cases tm nm (b := All q (Enu ks) P) eT
    exact .mat (bl (b := true) (quan_live_q.symm.trans el)) (yes ((names_has_q nm).symm.trans ek)) (ih _ (by sz) hph rfl rfl (inst_c nm (b := Lab k) rfl rfl) rfl) (ih _ (by sz) hpm rfl rfl (all_c nm rfl (enu_c nm (names_erase_q nm)) rfl) rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨P, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨_, rfl, el, s3⟩ := fields_eql.1 s2
    obtain ⟨_, rfl, et, s4⟩ := fields_eql.1 s3
    obtain ⟨_, rfl, eT, s5⟩ := fields_eql.1 s4
    cases fields_end.1 s5
    cases tm nm (b := Efq) et; cases tm nm (b := All q (Enu []) P) eT
    exact .efq (bl (b := true) (quan_live_q.symm.trans el))
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨a, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨b, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨A, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨pA, _, rfl, hpA, s4⟩ := fields_val.1 s3
    obtain ⟨pa, _, rfl, hpa, s5⟩ := fields_val.1 s4
    obtain ⟨pb, _, rfl, hpb, s6⟩ := fields_val.1 s5
    obtain ⟨_, rfl, et, s7⟩ := fields_eql.1 s6
    obtain ⟨_, rfl, eT, s8⟩ := fields_eql.1 s7
    cases fields_end.1 s8
    cases tm nm (b := Eql a b A) et; cases tm nm (eT.trans (T2_q nm))
    exact .eql (ih _ (by sz) hpA rfl rfl (T1_q nm) rfl) (ih _ (by sz) hpa rfl rfl rfl rfl) (ih _ (by sz) hpb rfl rfl rfl rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨a, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨b, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨A, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨c, _, rfl, hc, s4⟩ := fields_val.1 s3
    obtain ⟨_, rfl, et, s5⟩ := fields_eql.1 s4
    obtain ⟨_, rfl, eT, s6⟩ := fields_eql.1 s5
    cases fields_end.1 s6
    cases tm nm (b := Rfl) et; cases tm nm (b := Eql a b A) eT
    exact .rfl (conv_of nm hc)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨e, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨P, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨f, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨a, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨b, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨A, _, rfl, s6⟩ := (fields_term nm).1 s5
    obtain ⟨pe, _, rfl, hpe, s7⟩ := fields_val.1 s6
    obtain ⟨pP, _, rfl, hpP, s8⟩ := fields_val.1 s7
    obtain ⟨pt, _, rfl, hpt, s9⟩ := fields_val.1 s8
    obtain ⟨pf, _, rfl, hpf, s10⟩ := fields_val.1 s9
    obtain ⟨_, rfl, et, s11⟩ := fields_eql.1 s10
    cases fields_end.1 s11
    cases tm nm (b := Rwt e P f) et
    exact .rwt (ih _ (by sz) hpe rfl rfl (eql_c nm (a := a) (b := b) (c := A) rfl rfl rfl) rfl) (ih _ (by sz) hpP (terms_c nm (eql_c nm (b := Var 0) (up_q nm) rfl (up_q nm)) (terms_c nm rfl rfl)) rfl (T1_q nm) rfl)
      (fits_of nm hpt (inst_c nm (inst_c nm rfl (up_q nm)) rfl) rfl) (ih _ (by sz) hpf rfl rfl (inst_c nm (inst_c nm (b := Rfl) rfl rfl) rfl) rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨U, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨p, _, rfl, hp, s2⟩ := fields_val.1 s1
    obtain ⟨c, _, rfl, hc, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    exact .conv (ih _ (by sz) hp rfl rfl rfl rfl) (fits_of nm hc rfl rfl)
  exact (arms_nil.1 g0).elim

end Sound
