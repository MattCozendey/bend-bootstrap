import Joining.Trusted
import Joining.Join

-- Proved
-- ======
--
-- What a proof of a law says about runs, in a sound book B
-- (Book.Sound, Join.lean), whatever the defs of B are. Proved B e T: B has a
-- closed, live proof of the type T, whose variables have the values e. There
-- is a rule for each form of T: a ∀ takes a value (app), a type steps to
-- another one (red), a Σ gives its first part (sigma), a pair both of its
-- parts (pair), an Either one of them (either), and the sides of an equation
-- run to the same plain terms (eq). A law of B has a proof (law).

open Quan Term

set_option linter.unusedSimpArgs false

-- Base's Either, under its names in main.bend's book
def eitherVersion : List Def := [«trustedVersion.Either», «trustedVersion.Either.arms»]

theorem Trusted.either (hB : Trusted B) : Contains B eitherVersion := by
  intro d hd
  simp only [eitherVersion, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · simpa [Rename.defn, Rename.term, «trustedVersion.Either»] using hB.get (d := «trustedVersion.Either») (by simp [trustedVersion])
  · simpa [Rename.defn, Rename.term, «trustedVersion.Either.arms»] using hB.get (d := «trustedVersion.Either.arms») (by simp [trustedVersion])

-- a closed, live call on closed, live arguments
theorem live_args (hk : Book.get B k = some d) (h : ∀ a ∈ xs, Term.Live B a.2) :
    Term.Live B (spine (Ref k) xs) := by
  refine live_spine.2 ⟨?_, fun a ha _ => h a ha⟩
  obtain ⟨j, hj⟩ := index_of_get hk
  simp [Term.Live, Term.live, called, unspine, hj, index_lt hj]

-- a closed, live term t of the type T in B
structure Has (B : Book) (t T : Term) : Prop where
  closed : Term.Closed t
  live : Term.Live B t
  typed : Typed B [] t T

-- T is a type at the values e of its variables, the last variable first, and has a proof there
def Proved (B : Book) (e : List Term) (T : Term) : Prop :=
  (∀ a ∈ e, Term.Closed a ∧ Term.Live B a) ∧ (∃ p, Has B p (sub (Env.sub e) T)) ∧ ∃ K, Typed B [] (sub (Env.sub e) T) K

-- Values
-- ------

theorem Has.ref (hk : Book.get B k = some d) : Has B (Ref k) d.T := by
  refine ⟨fun _ => rfl, live_args (xs := []) hk nofun, ?_⟩
  have h := Typed.ref (Γ := []) (σ := Env.sub []) hk
  rwa [env_nil] at h

theorem Has.app (h : Has B f (All q A C)) (hx : Has B x A) : Has B (App q f x) (Term.inst C x) :=
  ⟨fun s => by simp only [Term.sub]; rw [h.closed s, hx.closed s], live_app.2 ⟨h.live, fun _ => hx.live⟩, Typed.app h.typed hx.typed⟩

-- a term of a type is one of each type that converts to it
theorem Has.at (h : Has B t T) (c : Conv B T T') : Has B t T' := ⟨h.closed, h.live, .conv h.typed (.conv c)⟩

theorem Plain.has (h : Plain t) (ht : Typed B [] t T) : Has B t T := ⟨h.closed, h.live, ht⟩

-- a pair reduces only to a pair at its quantity, field by field (as Join.lean's)
theorem pars_pair : Pars B (Tup q x y) c →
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

-- a plain term reduces only to itself (as Join.lean's)
theorem Plain.fix (hb : Plain b) : Pars B b c → c = b := by
  induction hb generalizing c with
  | lab => exact fun h => pars_fix h
  | rfl => exact fun h => pars_fix h
  | tup _ _ _ iha ihb =>
    intro h
    obtain ⟨x', y', rfl, p1, p2⟩ := pars_pair h
    rw [iha p1, ihb p2]

theorem Plain.former (h : Plain b) : b.former ∈ [10, 11, 12] := by
  cases h <;> simp [Term.former]

-- a call that needs more arguments reduces to no plain term
private theorem call_no (cl : Book.Closed B) (hb : Plain b) (hk : Book.get B k = some d)
    (w : Walk B d.v [] xs none) (h : Pars B (spine (Ref k) xs) b) : False := by
  obtain ⟨u, p, hu | ⟨-, tk⟩⟩ := walk_pars' w
  · cases hu
  rw [env_nil] at p
  obtain ⟨c, p1, p2⟩ := confluent B _ u b (.step (par_spine (.delta hk (cl _ _ hk))) p) h
  cases hb.fix p2
  have hf := pars_former p1 (by cases u <;> simp_all [takes, Term.former])
  have hm := hb.former
  rw [hf] at hm
  cases u <;> simp_all [takes, Term.former]

-- a value that reduces to a plain term is that term
theorem value_plain (cl : Book.Closed B) (hb : Plain b) : Value B v → Pars B v b → v = b := by
  induction hb generalizing v with
  | lab =>
    intro vv h
    have hf (n : v.former ≠ 0) := pars_former h n
    cases vv with
    | lab => exact (pars_fix h).symm
    | call hk _ w => exact (call_no cl .lab hk w h).elim
    | _ => simp [Term.former] at hf
  | rfl =>
    intro vv h
    have hf (n : v.former ≠ 0) := pars_former h n
    cases vv with
    | rfl => rfl
    | call hk _ w => exact (call_no cl .rfl hk w h).elim
    | _ => simp [Term.former] at hf
  | tup hq ha hb iha ihb =>
    intro vv h
    have hf (n : v.former ≠ 0) := pars_former h n
    cases vv with
    | tup va vb =>
      obtain ⟨_, _, e, p1, p2⟩ := pars_pair h
      cases e
      rw [iha (va hq) p1, ihb vb p2]
    | call hk _ w => exact (call_no cl (.tup hq ha hb) hk w h).elim
    | _ => simp [Term.former] at hf

-- a run keeps a term closed and live, and a run is a reduction (as OrLaw.lean's)
theorem steps_has (hc : Book.Sound B) (s : Steps B n t u) : Has B t T → Has B u T ∧ Pars B t u := by
  have ⟨wt, lv⟩ := hc
  induction s with
  | refl => exact fun h => ⟨h, .refl⟩
  | step e _ ih =>
    intro h
    have p := eval_pars lv.1 e
    have ⟨h', p'⟩ := ih ⟨pars_closed p h.closed, (ev lv e (closed_ren h.closed) h.live).1, pars_sr wt h.typed p⟩
    exact ⟨h', pars_trans p p'⟩

-- a closed, live term runs to a value of its type
theorem Has.value (hc : Book.Sound B) (h : Has B t T) : ∃ v, Value B v ∧ Has B v T ∧ Runs B t v ∧ Pars B t v := by
  have ⟨wt, lv⟩ := hc
  have go : ∀ t, Has B t T → ∃ v, Value B v ∧ Runs B t v := by
    intro t h
    induction halts B t lv h.closed h.live with
    | intro t _ ih =>
      rcases progress B t T wt lv h.typed with hv | ⟨u, e⟩
      · exact ⟨t, hv, .refl hv⟩
      · have ⟨v, vv, r⟩ := ih u e (steps_has hc (.step e .refl) h).1
        exact ⟨v, vv, .step e r⟩
  obtain ⟨v, vv, r⟩ := go t h
  obtain ⟨n, s, _⟩ := r
  have ⟨h', p⟩ := steps_has hc s h
  exact ⟨v, vv, h', ⟨n, s, vv⟩, p⟩

-- a closed, live term that converts to a plain term runs to it
theorem Has.runs (hc : Book.Sound B) (h : Has B t T) (hb : Plain b) (c : Conv B t b) : Runs B t b := by
  have ⟨_, lv⟩ := hc
  obtain ⟨v, vv, _, r, pv⟩ := h.value hc
  obtain ⟨c, pa, pb⟩ := c
  cases hb.fix pb
  obtain ⟨d, p1, p2⟩ := confluent B t v _ pv pa
  cases hb.fix p2
  exact value_plain lv.1 hb vv p1 ▸ r

theorem Has.conv (hc : Book.Sound B) (h : Has B t T) (r : Runs B t v) : Conv B t v := by
  obtain ⟨_, s, _⟩ := r
  exact ⟨v, (steps_has hc s h).2, .refl⟩

-- what such a term reduces to runs to the same plain terms
theorem Has.pars_runs (hc : Book.Sound B) (h : Has B t T) (p : Pars B t u) (lu : Term.Live B u) (hv : Plain v)
    (r : Runs B t v) : Runs B u v := by
  have ⟨wt, lv⟩ := hc
  have hu : Has B u T := ⟨pars_closed p h.closed, lu, pars_sr wt h.typed p⟩
  exact hu.runs hc hv (conv_trans ⟨u, .refl, p⟩ (h.conv hc r))

-- Types
-- -----

private theorem all_inv (h : Typed B Γ (All q A C) K) : Typed B (A :: Γ) C T1 := by
  generalize e : All q A C = t at h
  induction h generalizing A C with
  | all _ hB => cases e; exact hB
  | conv _ _ ih => exact ih e
  | _ => cases e

private theorem all_dom (h : Typed B Γ (All q A C) K) : ∃ K, Typed B Γ A K := by
  generalize e : All q A C = t at h
  induction h generalizing A C with
  | all hA _ => cases e; exact ⟨_, hA⟩
  | conv _ _ ih => exact ih e
  | _ => cases e

private theorem eql_inv (h : Typed B Γ (Eql a b T) K) : Typed B Γ a T ∧ Typed B Γ b T := by
  generalize e : Eql a b T = t at h
  induction h with
  | eql _ ha hb => cases e; exact ⟨ha, hb⟩
  | conv _ _ ih => exact ih e
  | _ => cases e

private theorem sig_inv (h : Typed B Γ (Sig q A C) K) : (∃ K, Typed B Γ A K) ∧ ∃ K, Typed B (A :: Γ) C K := by
  generalize e : Sig q A C = t at h
  induction h generalizing A C with
  | sig hA hB => cases e; exact ⟨⟨_, hA⟩, ⟨_, hB⟩⟩
  | conv _ _ ih => exact ih e
  | _ => cases e

private theorem var_inv (h : Typed B Γ (Var i) K) : ∃ A, Γ[i]? = some A := by
  generalize e : Var i = t at h
  induction h with
  | var hA => cases e; exact ⟨_, hA⟩
  | conv _ _ ih => exact ih e
  | _ => cases e

private theorem ref_inv (h : Typed B Γ (Ref k) K) : ∃ d, Book.get B k = some d := by
  generalize e : Ref k = t at h
  induction h with
  | ref hk => cases e; exact ⟨_, hk⟩
  | conv _ _ ih => exact ih e
  | _ => cases e

-- a term of calls, labels, pairs and variables
def Term.first : Term → Bool
  | Var _ | Ref _ | Lab _ | Rfl => true
  | App _ f x => first f && first x
  | Tup _ a b => first a && first b
  | _ => false

private theorem live_tup : Term.Live B (Tup q a b) ↔ (q.live = true → Term.Live B a) ∧ Term.Live B b := by
  cases hq : q.live <;> simp [Term.Live, Term.live, hq]

-- such a term is closed and live at closed, live values, when it is typed there
theorem first_has (he : ∀ a ∈ e, Term.Closed a ∧ Term.Live B a) (hf : t.first = true) (ht : Typed B [] (sub (Env.sub e) t) T) :
    Has B (sub (Env.sub e) t) T := by
  suffices h : Term.Closed (sub (Env.sub e) t) ∧ Term.Live B (sub (Env.sub e) t) from ⟨h.1, h.2, ht⟩
  induction t generalizing T with
  | Var i =>
    simp only [Term.sub] at ht ⊢
    clear hf
    induction e generalizing i with
    | nil => obtain ⟨_, h⟩ := var_inv ht; simp at h
    | cons a e ih =>
      cases i with
      | zero => exact he a List.mem_cons_self
      | succ i => exact ih (fun a m => he a (List.mem_cons_of_mem _ m)) i ht
  | Ref k => exact ⟨fun _ => rfl, live_args (xs := []) (ref_inv ht).choose_spec nofun⟩
  | Lab | Rfl => exact ⟨fun _ => rfl, by simp [Term.sub, Term.Live, Term.live]⟩
  | App q f x ihf ihx =>
    simp only [Term.first, Bool.and_eq_true] at hf
    obtain ⟨_, ⟨_, _, _, h1, h2⟩, _⟩ := gen ht
    have ⟨c1, l1⟩ := ihf hf.1 h1
    have ⟨c2, l2⟩ := ihx hf.2 h2
    exact ⟨fun s => by simp only [Term.sub]; rw [c1 s, c2 s], live_app.2 ⟨l1, fun _ => l2⟩⟩
  | Tup q a b iha ihb =>
    simp only [Term.first, Bool.and_eq_true] at hf
    obtain ⟨_, ⟨_, _, _, h1, h2⟩, _⟩ := gen ht
    have ⟨c1, l1⟩ := iha hf.1 h1
    have ⟨c2, l2⟩ := ihb hf.2 h2
    exact ⟨fun s => by simp only [Term.sub]; rw [c1 s, c2 s], live_tup.2 ⟨fun _ => l1, l2⟩⟩
  | _ => simp [Term.first] at hf

-- The rules
-- ---------

theorem Proved.law (hc : Book.Sound B) (hk : Book.get B k = some d) : Proved B [] d.T := by
  refine ⟨nofun, ⟨Ref k, ?_⟩, T1, ?_⟩ <;> rw [env_nil]
  · exact .ref hk
  · exact (hc.1 k d hk).1

-- a proof of a ∀ gives one of its type at a value a
theorem Proved.app (h : Proved B e (All q A C)) (ha : Has B a (sub (Env.sub e) A)) : Proved B (a :: e) C := by
  obtain ⟨he, ⟨p, hp⟩, K, hT⟩ := h
  refine ⟨List.forall_mem_cons.2 ⟨⟨ha.closed, ha.live⟩, he⟩, ⟨App q p a, fun s => ?_, live_app.2 ⟨hp.live, fun _ => ha.live⟩, ?_⟩, T1, ?_⟩
  · simp only [Term.sub]; rw [hp.closed s, ha.closed s]
  · rw [env_inst]; exact Typed.app hp.typed ha.typed
  · rw [env_inst]; exact typed_inst (all_inv hT) ha.typed

theorem Proved.red (hc : Book.Sound B) (h : Proved B e T) (r : Pars B T T') : Proved B e T' := by
  obtain ⟨he, ⟨p, hp⟩, K, hT⟩ := h
  have r' := pars_map (sub (Env.sub e)) (par_sub · fun _ => par_refl) r
  exact ⟨he, ⟨p, hp.closed, hp.live, .conv hp.typed (.conv ⟨_, r', .refl⟩)⟩, K, pars_sr hc.1 hT r'⟩

-- t with its redexes of a λ and an argument done, once
def Term.betas : Term → Term
  | App q f x =>
    match betas f with
    | Lam _ b => inst b (betas x)
    | f => App q f (betas x)
  | All q A C => All q (betas A) (betas C)
  | Lam q f => Lam q (betas f)
  | Tup q a b => Tup q (betas a) (betas b)
  | Eql a b T => Eql (betas a) (betas b) (betas T)
  | t => t

theorem pars_betas (t : Term) : Pars B t t.betas := by
  induction t with
  | App q f x ihf ihx =>
    have h := pars2 (App q) .app ihf ihx
    simp only [Term.betas]
    split
    · rename_i e; rw [e] at h; exact pars_trans h (.step (.beta par_refl par_refl) .refl)
    · exact h
  | All q A C ihA ihC => exact pars2 (All q) .all ihA ihC
  | Lam q f ih => exact pars_map (Lam q) (fun p => .lam p (.inl rfl)) ih
  | Tup q a b iha ihb => exact pars2 (Tup q) .tup iha ihb
  | Eql a b T iha ihb ihT => exact pars3 Eql .eql iha ihb ihT
  | _ => exact .refl

private theorem spine_unspine : ∀ t xs, spine (unspine t xs).1 (unspine t xs).2 = spine t xs
  | App q f x, xs => spine_unspine f ((q, x) :: xs)
  | Var _, _ | Ref _, _ | Ann _ _, _ | Let _ _ _, _ | Typ _, _ | Term.Min _ _, _ | All _ _ _, _ | Lam _ _, _
  | Sig _ _ _, _ | Tup _ _ _, _ | Prj _, _ | Enu _, _ | Lab _, _ | Mat _ _ _, _ | Efq, _ | Eql _ _ _, _ | Rfl, _
  | Rwt _ _ _, _ => rfl

-- a type that is a call of a def unfolds: the def's body at the arguments, and the calls of
-- the arguments in it
theorem Proved.unfold (hc : Book.Sound B) (hk : Book.get B k = some d) (h : Proved B e T)
    (hT : unspine T [] = (Ref k, xs) := by rfl) : Proved B e (spine d.v xs).betas.betas := by
  have cl := hc.2.1
  have e1 := spine_unspine T []
  rw [hT] at e1
  rw [← show spine (Ref k) xs = T from e1] at h
  exact h.red hc (.step (par_spine (.delta hk (cl _ _ hk))) (pars_trans (pars_betas _) (pars_betas _)))

theorem Runs.pars (cl : Book.Closed B) (h : Runs B t v) : Pars B t v := by
  obtain ⟨n, s, hv⟩ := h
  induction s with
  | refl => exact .refl
  | step e _ ih => exact pars_trans (eval_pars cl e) (ih hv)

-- a proof of an equation whose sides reduce to the same term
theorem pars_eq (ha : Pars B a v) (hb : Pars B b v) : Has B Rfl (Eql a b T) := ⟨fun _ => rfl, rfl, .rfl ⟨v, ha, hb⟩⟩

theorem runs_eq (hc : Book.Sound B) (ha : Runs B a v) (hb : Runs B b v) : Has B Rfl (Eql a b T) :=
  have cl := hc.2.1
  pars_eq (ha.pars cl) (hb.pars cl)

-- the first side of an equation, X at the values e, is a closed, live, typed term
theorem Proved.first (h : Proved B e (Eql x z T)) (hX : sub (Env.sub e) x = X := by rfl) (hx : x.first = true := by rfl) :
    Has B X (sub (Env.sub e) T) := by
  subst hX
  obtain ⟨he, -, K, hT⟩ := h
  exact first_has he hx (eql_inv hT).1

-- the same of an equation that a ∀ asks for
theorem Proved.asks (h : Proved B e (All q (Eql x z T) C)) (hX : sub (Env.sub e) x = X := by rfl) (hx : x.first = true := by rfl) :
    Has B X (sub (Env.sub e) T) := by
  subst hX
  obtain ⟨he, -, K, hT⟩ := h
  obtain ⟨_, hT⟩ := all_dom hT
  exact first_has he hx (eql_inv hT).1

theorem Proved.conv (hc : Book.Sound B) (h : Proved B e (Eql x z T)) :
    Conv B (sub (Env.sub e) x) (sub (Env.sub e) z) :=
  have ⟨_, ⟨p, hp⟩, _⟩ := h
  hc.adequate hp.closed hp.live hp.typed crefl

-- the sides of an equation, X and Z at the values e, run to the same plain terms
theorem Proved.eq (hc : Book.Sound B) (h : Proved B e (Eql x z T)) (hw : Plain w)
    (hX : sub (Env.sub e) x = X := by rfl) (hZ : sub (Env.sub e) z = Z := by rfl)
    (hx : x.first = true := by rfl) (hz : z.first = true := by rfl) : Runs B X w ↔ Runs B Z w := by
  subst hX hZ
  have c := h.conv hc
  obtain ⟨he, -, K, hT⟩ := h
  have ⟨tx, tz⟩ := eql_inv hT
  have X := first_has he hx tx
  have Z := first_has he hz tz
  exact ⟨fun r => Z.runs hc hw (conv_trans (csym c) (X.conv hc r)), fun r => X.runs hc hw (conv_trans c (Z.conv hc r))⟩

-- the first side of an equation whose other side is plain runs to it
theorem Proved.gives (hc : Book.Sound B) (h : Proved B e (Eql x z T)) (hw : Plain w)
    (hX : sub (Env.sub e) x = X := by rfl) (hZ : sub (Env.sub e) z = w := by rfl)
    (hx : x.first = true := by rfl) (hz : z.first = true := by rfl) : Runs B X w :=
  (h.eq hc hw hX hZ hx hz).2 (.refl hw.value)

-- Base's types of proofs
-- ----------------------

-- Sigma<g0, g1, A, P>
def sigmaOf (g0 g1 A P : Term) : Term := App Q0 (App Q0 (App Q0 (App Q0 (Ref "Sigma") g0) g1) A) P

-- Either<g0, g1, X, Y>
def eitherOf (g0 g1 X Y : Term) : Term := App Q0 (App Q0 (App Q0 (App Q0 (Ref "Either") g0) g1) X) Y

private theorem one_ren : sub (Subst.one v) (ren Nat.succ t) = t := by
  rw [sub_ren]; exact sub_var t

private theorem one_up : inst (ren (Ren.up Nat.succ) t) (Var 0) = t := by
  rw [inst, sub_ren]
  have : Subst.one (Var 0) ∘ Ren.up Nat.succ = Var := by funext i; cases i <;> rfl
  rw [this]; exact sub_var t

-- Sigma unfolds to a Σ over the one label "Tuple" (as Join.lean's)
private theorem sigma_pars (cl : Book.Closed B) (hS : Book.get B "Sigma" = some «existsVersion.Sigma») :
    Pars B (sigmaOf g0 g1 A P)
      (Sig Q1 (Enu ["Tuple"])
        (App Q1 (App Q0 (App Q0 (App Q0 (App Q0 (Ref "Sigma.arms") (ren Nat.succ g0)) (ren Nat.succ g1))
          (ren Nat.succ A)) (ren Nat.succ P)) (Var 0))) := by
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

-- Sigma.arms at "Tuple" unfolds to the Σ of the two fields (as Join.lean's)
private theorem arms_pars (cl : Book.Closed B) (hA : Book.get B "Sigma.arms" = some «existsVersion.Sigma.arms») :
    Pars B (App Q1 (App Q0 (App Q0 (App Q0 (App Q0 (Ref "Sigma.arms") g0) g1) A) P) (Lab "Tuple"))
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

theorem tup_inv (h : Term.Closed (Tup Q1 a b) ∧ Term.Live B (Tup Q1 a b)) :
    (Term.Closed a ∧ Term.Live B a) ∧ Term.Closed b ∧ Term.Live B b := by
  have hs s := h.1 s
  simp only [Term.sub, Tup.injEq] at hs
  have hl := live_tup.1 h.2
  exact ⟨⟨fun s => (hs s).2.1, hl.1 rfl⟩, fun s => (hs s).2.2, hl.2⟩

private theorem conv_inst (c : Conv B v w) : Conv B (inst P v) (inst P w) := by
  obtain ⟨u, p1, p2⟩ := c
  have go {a} (p : Pars B a u) : Pars B (inst P a) (inst P u) :=
    pars_map (inst P) (fun h => par_sub par_refl fun i => by cases i; exact h; exact par_refl) p
  exact ⟨_, go p1, go p2⟩

-- a term of A and one of P at it make one of the Σ
theorem Has.sigma (cl : Book.Closed B) (hS : Contains B existsVersion) (ha : Has B a A) (hb : Has B b (App Q0 P a)) :
    Has B (ctor "Tuple" [a, b]) (sigmaOf g0 g1 A P) := by
  have h1 := hS «existsVersion.Sigma» (by simp [existsVersion])
  have h2 := hS «existsVersion.Sigma.arms» (by simp [existsVersion])
  refine ⟨fun s => by simp only [ctor, List.foldr, Term.sub, ha.closed s, hb.closed s], ?_, ?_⟩
  · simp only [ctor, List.foldr]
    exact live_tup.2 ⟨fun _ => rfl, live_tup.2 ⟨fun _ => ha.live, live_tup.2 ⟨fun _ => hb.live, rfl⟩⟩⟩
  · refine typed_pair (A := Enu ["Tuple"]) (.lab (by simp)) ?_ (sigma_pars cl h1)
    simp only [Term.inst, Term.sub, Subst.one, one_ren]
    refine typed_pair (A := A) (Bt := Sig Q1 (App Q0 (ren Nat.succ P) (Var 0)) (Enu ["()"])) ha.typed ?_ (arms_pars cl h2)
    simp only [Term.inst, Term.sub, Subst.one, one_ren]
    exact typed_pair (Bt := Enu ["()"]) hb.typed (typed_label (ks := ["()"]) (by simp) .refl) .refl

-- a proof of a Σ gives its first part, a value w, and a proof of the second one at w, and at
-- each term w' of its type that converts to it
theorem Proved.sigma_at (hc : Book.Sound B) (hS : Contains B existsVersion) (h : Proved B e (sigmaOf g0 g1 A (Lam Q0 P))) :
    (∃ K, Typed B [] (sub (Env.sub e) A) K) ∧ ∃ w, Value B w ∧ Has B w (sub (Env.sub e) A) ∧
      ∀ w', Has B w' (sub (Env.sub e) A) → Conv B w w' → Proved B (w' :: e) P := by
  obtain ⟨he, ⟨p, hp⟩, K, hT⟩ := h
  have ⟨wt, lv⟩ := hc
  have h1 := hS «existsVersion.Sigma» (by simp [existsVersion])
  have h2 := hS «existsVersion.Sigma.arms» (by simp [existsVersion])
  -- the types of its parts
  obtain ⟨-, K1, t1⟩ := sig_inv (pars_sr wt hT (sigma_pars lv.1 h1))
  have t2 := typed_inst t1 (.lab (k := "Tuple") (by simp))
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at t2
  obtain ⟨tA, K2, t3⟩ := sig_inv (pars_sr wt t2 (arms_pars lv.1 h2))
  obtain ⟨⟨K3, tP⟩, -⟩ := sig_inv t3
  -- a value of it is the pair of the label and the rest
  obtain ⟨v, vv, hv, -⟩ := hp.value hc
  obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig wt vv hv.typed ⟨_, sigma_pars lv.1 h1, .refl⟩
  have ⟨va, vb⟩ := value_tup vv
  have ⟨_, cb, lb⟩ := tup_inv ⟨hv.closed, hv.live⟩
  obtain ⟨k, hk, rfl⟩ := canon_enu wt (va rfl) ha
  simp only [List.mem_singleton] at hk; subst hk
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at hb
  -- the pair of the first part and the rest
  obtain ⟨w, b', rfl, hw, hb'⟩ := canon_sig wt vb hb ⟨_, arms_pars lv.1 h2, .refl⟩
  have ⟨vw, vb'⟩ := value_tup vb
  have ⟨⟨cw, lw⟩, cb', lb'⟩ := tup_inv ⟨cb, lb⟩
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at hb'
  -- the pair of the proof and the unit
  obtain ⟨q, u, rfl, hq, -⟩ := canon_sig wt vb' hb' crefl
  obtain ⟨⟨cq, lq⟩, -⟩ := tup_inv ⟨cb', lb'⟩
  have r (w) : Pars B (App Q0 (Lam Q0 (sub (Subst.up (Env.sub e)) P)) w) (sub (Env.sub (w :: e)) P) := by
    rw [env_inst]; exact .step (.beta par_refl par_refl) .refl
  refine ⟨tA, w, vw rfl, ⟨cw, lw, hw⟩, fun w' hw' c => ?_⟩
  have tw := typed_inst tP hw'.typed
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at tw
  have c' : Conv B (sub (Env.sub (w :: e)) P) (sub (Env.sub (w' :: e)) P) := by
    rw [env_inst, env_inst]; exact conv_inst c
  exact ⟨List.forall_mem_cons.2 ⟨⟨hw'.closed, hw'.live⟩, he⟩,
    ⟨q, cq, lq, .conv hq (.conv (conv_trans ⟨_, r w, .refl⟩ c'))⟩, _, pars_sr wt tw (r w')⟩

theorem Proved.sigma (hc : Book.Sound B) (hS : Contains B existsVersion) (h : Proved B e (sigmaOf g0 g1 A (Lam Q0 P))) :
    (∃ K, Typed B [] (sub (Env.sub e) A) K) ∧ ∃ w, Value B w ∧ Has B w (sub (Env.sub e) A) ∧ Proved B (w :: e) P :=
  have ⟨tA, w, vw, hw, q⟩ := Proved.sigma_at hc hS h
  ⟨tA, w, vw, hw, q w hw crefl⟩

-- the same for an Exists<A, P>
theorem Proved.exists_typed (hc : Book.Sound B) (hS : Contains B existsVersion)
    (h : Proved B e (App Q0 (App Q0 (Ref "Exists") A) (Lam Q0 P))) :
    (∃ K, Typed B [] (sub (Env.sub e) A) K) ∧ ∃ w, Value B w ∧ Has B w (sub (Env.sub e) A) ∧ Proved B (w :: e) P := by
  have cl := hc.2.1
  have hE := hS «existsVersion.Exists» (by simp [existsVersion])
  refine Proved.sigma (g0 := Lab "Q1") (g1 := Lab "Q1") hc hS (h.red hc ?_)
  refine .step (.app (.app (.delta hE (cl _ _ hE)) par_refl) par_refl) ?_
  dsimp only [«existsVersion.Exists»]
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up]
  refine .step (.beta par_refl par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, one_ren, Term.ren]
  refine .step (.app par_refl (.lam (.beta par_refl par_refl) (.inl rfl))) ?_
  rw [one_up]
  exact .refl

theorem Proved.exists (hc : Book.Sound B) (hS : Contains B existsVersion)
    (h : Proved B e (App Q0 (App Q0 (Ref "Exists") A) (Lam Q0 P))) :
    ∃ w, Value B w ∧ Has B w (sub (Env.sub e) A) ∧ Proved B (w :: e) P := (h.exists_typed hc hS).2

-- a proof of a pair gives a proof of both of its parts
theorem Proved.pair (hc : Book.Sound B) (hS : Contains B existsVersion) (hP : Book.get B "Pair" = some «baseVersion.Pair»)
    (h : Proved B e (App Q0 (App Q0 (Ref "Pair") X) Y)) : Proved B e X ∧ Proved B e Y := by
  have cl := hc.2.1
  have r : Pars B (App Q0 (App Q0 (Ref "Pair") X) Y) (sigmaOf (Lab "Q1") (Lab "Q1") X (Lam Q0 (ren Nat.succ Y))) := by
    refine .step (.app (.app (.delta hP (cl _ _ hP)) par_refl) par_refl) ?_
    dsimp only [«baseVersion.Pair»]
    refine .step (.app (.beta par_refl par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, sigmaOf]
    refine .step (.beta par_refl par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, one_ren, Term.ren]
    exact .refl
  obtain ⟨tX, w, -, hw, -, ⟨q, hq⟩, K, tY⟩ := Proved.sigma hc hS (h.red hc r)
  have e1 : sub (Env.sub (w :: e)) (ren Nat.succ Y) = sub (Env.sub e) Y := by rw [sub_ren]; rfl
  rw [e1] at hq tY
  exact ⟨⟨h.1, ⟨w, hw⟩, tX⟩, h.1, ⟨q, hq⟩, K, tY⟩

-- Either unfolds to a Σ over Inl and Inr (as OrLaw.lean's)
private theorem either_pars (cl : Book.Closed B) (hE : Book.get B "Either" = some «trustedVersion.Either») :
    Pars B (eitherOf g0 g1 X Y)
      (Sig Q1 (Enu ["Inl", "Inr"]) (App Q1 (App Q0 (App Q0 (App Q0 (App Q0 (Ref "Either.arms")
        (ren Nat.succ g0)) (ren Nat.succ g1)) (ren Nat.succ X)) (ren Nat.succ Y)) (Var 0))) := by
  refine .step (.app (.app (.app (.app (.delta hE (cl _ _ hE)) par_refl) par_refl) par_refl) par_refl) ?_
  dsimp only [«trustedVersion.Either»]
  refine .step (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up]
  refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.beta par_refl par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  exact .refl

-- Either.arms at Inl, and at Inr, unfolds to the Σ of its field (as OrLaw.lean's)
private theorem side_pars (cl : Book.Closed B) (hA : Book.get B "Either.arms" = some «trustedVersion.Either.arms») :
    Pars B (App Q1 (App Q0 (App Q0 (App Q0 (App Q0 (Ref "Either.arms") g0) g1) X) Y) (Lab "Inl"))
      (Sig Q1 X (Enu ["()"])) ∧
    Pars B (App Q1 (App Q0 (App Q0 (App Q0 (App Q0 (Ref "Either.arms") g0) g1) X) Y) (Lab "Inr"))
      (Sig Q1 Y (Enu ["()"])) := by
  constructor <;>
  · refine .step (.app (.app (.app (.app (.app (.delta hA (cl _ _ hA)) par_refl) par_refl) par_refl) par_refl) par_refl) ?_
    dsimp only [«trustedVersion.Either.arms»]
    refine .step (.app (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.up]
    refine .step (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.up, sub_succ]
    refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ]
    refine .step (.app (.beta par_refl par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
    first
      | exact .step (.hit par_refl) .refl
      | exact .step (.miss (by decide) par_refl) (.step (.hit par_refl) .refl)

-- a proof of an Either gives a proof of one of its sides
theorem Proved.either (hc : Book.Sound B) (ho : Contains B eitherVersion) (h : Proved B e (eitherOf g0 g1 X Y)) :
    Proved B e X ∨ Proved B e Y := by
  obtain ⟨he, ⟨p, hp⟩, K, hT⟩ := h
  have ⟨wt, lv⟩ := hc
  have h1 := ho «trustedVersion.Either» (by simp [eitherVersion])
  have h2 := ho «trustedVersion.Either.arms» (by simp [eitherVersion])
  -- X and Y are types
  obtain ⟨-, K1, t1⟩ := sig_inv (pars_sr wt hT (either_pars lv.1 h1))
  have side (k : String) (hk : k ∈ ["Inl", "Inr"]) := typed_inst t1 (.lab hk)
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at side
  have tX := (sig_inv (pars_sr wt (side "Inl" (by simp)) (side_pars lv.1 h2).1)).1
  have tY := (sig_inv (pars_sr wt (side "Inr" (by simp)) (side_pars lv.1 h2).2)).1
  obtain ⟨v, vv, hv, -⟩ := hp.value hc
  obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig wt vv hv.typed ⟨_, either_pars lv.1 h1, .refl⟩
  have ⟨va, vb⟩ := value_tup vv
  obtain ⟨-, cb, lb⟩ := tup_inv ⟨hv.closed, hv.live⟩
  obtain ⟨k, hk, rfl⟩ := canon_enu wt (va rfl) ha
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · obtain ⟨q, u, rfl, hq, -⟩ := canon_sig wt vb hb ⟨_, (side_pars lv.1 h2).1, .refl⟩
    obtain ⟨⟨cq, lq⟩, -⟩ := tup_inv ⟨cb, lb⟩
    exact .inl ⟨he, ⟨q, cq, lq, hq⟩, tX⟩
  · obtain ⟨q, u, rfl, hq, -⟩ := canon_sig wt vb hb ⟨_, (side_pars lv.1 h2).2, .refl⟩
    obtain ⟨⟨cq, lq⟩, -⟩ := tup_inv ⟨cb, lb⟩
    exact .inr ⟨he, ⟨q, cq, lq, hq⟩, tY⟩

-- Empty has no proof
theorem Proved.empty (hc : Book.Sound B) (hE : Book.get B "Empty" = some «trustedVersion.Empty»)
    (h : Proved B e (Ref "Empty")) : False := by
  obtain ⟨-, ⟨p, hp⟩, -⟩ := h
  have ⟨wt, lv⟩ := hc
  obtain ⟨v, vv, hv, -⟩ := hp.value hc
  obtain ⟨a, b, rfl, ha, -⟩ := canon_sig wt vv hv.typed ⟨_, .step (.delta hE (lv.1 _ _ hE)) .refl, .refl⟩
  obtain ⟨k, hk, -⟩ := canon_enu wt ((value_tup vv).1 rfl) ha
  simp at hk

-- Reductions
-- ----------

-- a call goes to the leaf of its walk
theorem pars_call (cl : Book.Closed B) (hk : Book.get B k = some d) (w : walk B d.v [] xs = some (some u)) :
    Pars B (spine (Ref k) xs) u := by
  obtain ⟨_, p, e | ⟨e, _⟩⟩ := walk_pars' (walk_iff.1 w) <;> cases e
  rw [env_nil] at p; exact .step (par_spine (.delta hk (cl _ _ hk))) p

-- where the walk of a call goes in a def's body, as walk has it, but for arguments of any form: conversion does not wait
-- for values
def leaf : Term → Env → List Arg → Term
  | Lam _ f, e, (_, x) :: xs => leaf f (x :: e) xs
  | Let _ v f, e, xs => leaf f (sub (Env.sub e) v :: e) xs
  | Prj h, e, (q, Tup r a b) :: xs => leaf h e ((Quan.fld r q, a) :: (q, b) :: xs)
  | Mat k h m, e, (q, Lab j) :: xs => if j = k then leaf h e xs else leaf m e ((q, Lab j) :: xs)
  | t, e, xs => spine (sub (Env.sub e) t) xs

theorem leaf_pars : Pars B (spine (sub (Env.sub e) t) xs) (leaf t e xs) := by
  fun_induction leaf t e xs with
  | case1 e p f q x xs ih => exact .step (par_spine (a := App ..) (.beta par_refl par_refl)) (by rw [← env_inst]; exact ih)
  | case2 e p v f xs ih => exact .step (par_spine (.unlet par_refl par_refl)) (by rw [← env_inst]; exact ih)
  | case3 e h q r a b xs ih => exact .step (par_spine (a := App ..) (.split par_refl par_refl par_refl)) ih
  | case4 e h m q j xs ih => exact .step (par_spine (a := App ..) (.hit par_refl)) ih
  | case5 e k h m q j xs n ih => exact .step (par_spine (a := App ..) (.miss n par_refl)) ih
  | case6 => exact .refl

theorem pars_leaf (cl : Book.Closed B) (hk : Book.get B k = some d) : Pars B (spine (Ref k) xs) (leaf d.v [] xs) := by
  have p := leaf_pars (B := B) (t := d.v) (e := []) (xs := xs)
  rw [env_nil] at p
  exact .step (par_spine (.delta hk (cl _ _ hk))) p

theorem pars_app (pf : Pars B f f') (px : Pars B x x') : Pars B (App q f x) (App q f' x') := pars2 _ .app pf px
theorem pars_tup (pa : Pars B a a') (pb : Pars B b b') : Pars B (Tup q a b) (Tup q a' b') := pars2 _ .tup pa pb
