import Solver.scripts.Lean.Protocol

-- Renamed
-- =======
--
-- The kernel's theory under a renaming of names (src/Joining/Rename.lean): a book of a .bend file holds our
-- theory under other names than theoryVersion, and what is typed and live there is so in the renamed book.

open Quan Term

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Rename

variable {σ : String → String} {B : Book}

theorem term_eq (h : Ok σ) : term σ a = term σ b ↔ a = b :=
  ⟨fun e => by rw [← term_term h (t := a), e, term_term h], fun e => e ▸ rfl⟩

theorem closed_term (h : Ok σ) (c : Term.Closed t) : Term.Closed (term σ t) := fun s => by
  have := term_sub (σ := σ) (s := term σ ∘ s) (t := t)
  rw [c] at this
  have e : term σ ∘ term σ ∘ s = s := funext fun i => term_term h
  rw [e] at this; exact this.symm

theorem term_lab (h : Ok σ) (hk : k ∈ QS) : (term σ a = Lab k) ↔ a = Lab k := by
  conv => lhs; rw [show Lab k = term σ (Lab k) by simp [term, h.qs k hk]]
  exact term_eq h

theorem term_qmin (h : Ok σ) : term σ (Term.qmin a b) = Term.qmin (term σ a) (term σ b) := by
  have q0 : σ "Q0" = "Q0" := h.qs _ (by simp [QS])
  have q1 : σ "Q1" = "Q1" := h.qs _ (by simp [QS])
  rw [Sound.qmin_cases, Sound.qmin_cases (term σ a)]
  simp only [term_lab h (k := "Q0") (by simp [QS]), term_lab h (k := "Q1") (by simp [QS]), term_lab h (k := "Q2") (by simp [QS])]
  split; · rfl
  split; · rfl
  split; · simp [term, q0]
  split; · simp [term, q0]
  split; · simp [term, q1]
  rfl

theorem get_some (h : Ok σ) (e : Book.get B k = some d) : Book.get (book σ B) (σ k) = some (defn σ d) := by
  rw [get_book h, h.inv, e]; rfl

theorem par_term (h : Ok σ) (p : Par B t u) : Par (book σ B) (term σ t) (term σ u) := by
  induction p <;> simp only [term, term_inst, term_qmin h]
  case var => exact .var
  case ref => exact .ref
  case ann a b => exact .ann a b
  case lett a b => exact .lett a b
  case typ a => exact .typ a
  case min a b => exact .min a b
  case all a b => exact .all a b
  case lam e a => exact .lam a e
  case app a b => exact .app a b
  case sig a b => exact .sig a b
  case tup a b => exact .tup a b
  case prj a => exact .prj a
  case enu => exact .enu
  case lab => exact .lab
  case mat a b => exact .mat a b
  case efq => exact .efq
  case eql a b c => exact .eql a b c
  case rfl => exact .rfl
  case rwt a b c => exact .rwt a b c
  case delta e c => exact .delta (get_some h e) (closed_term h c)
  case unann a => exact .unann a
  case unlet a b => exact .unlet a b
  case beta a b => exact .beta a b
  case split a b c => exact .split a b c
  case hit a => exact .hit a
  case miss n _ a => exact .miss (fun e => n (h.inj.1 e)) a
  case cast a => exact .cast a
  case meet a b => exact .meet a b

theorem pars_term (h : Ok σ) (p : Pars B t u) : Pars (book σ B) (term σ t) (term σ u) := by
  induction p with
  | refl => exact .refl
  | step p _ ih => exact .step (par_term h p) ih

theorem conv_term (h : Ok σ) : Conv B t u → Conv (book σ B) (term σ t) (term σ u) :=
  fun ⟨c, p, q⟩ => ⟨_, pars_term h p, pars_term h q⟩

theorem conv_term' (h : Ok σ) (c : Conv (book σ B) (term σ t) (term σ u)) : Conv B t u := by
  have := conv_term h c; rwa [book_book h, term_term h, term_term h] at this

theorem fits_term (h : Ok σ) (f : Fits B t u) : Fits (book σ B) (term σ t) (term σ u) := by
  induction f with
  | conv c => exact .conv (conv_term h c)
  | @typ g' g f =>
    refine .typ fun s c => ?_
    have q : Lab "Q2" = term σ (Lab "Q2") := by simp [term, h.qs "Q2" (by simp [QS])]
    have e (t : Term) : sub s (term σ t) = term σ (sub (term σ ∘ s) t) := by
      rw [term_sub]; congr 1; funext i; exact (term_term h).symm
    rw [e, q] at c ⊢
    exact conv_term h (f _ (conv_term' h c))
  | enu s => exact .enu (List.map_subset _ s)
  | all _ _ a b => exact .all a b
  | trans _ _ a b => exact .trans a b

theorem term_T1 (h : Ok σ) : term σ T1 = T1 := by simp [T1, term, h.qs "Q1" (by simp [QS])]
theorem term_T2 (h : Ok σ) : term σ T2 = T2 := by simp [T2, term, h.qs "Q2" (by simp [QS])]
theorem term_QS (h : Ok σ) : term σ (Enu QS) = Enu QS := by
  simp [term, QS, h.qs "Q0" (by simp [QS]), h.qs "Q1" (by simp [QS]), h.qs "Q2" (by simp [QS])]
theorem term_kindof (h : Ok σ) : term σ (kindof q K) = kindof q (term σ K) := by
  cases q <;> simp [kindof, term_T1 h, term_T2 h]
theorem map_erase (h : Ok σ) {ks : List String} : (ks.erase k).map σ = (ks.map σ).erase (σ k) := by
  induction ks with
  | nil => rfl
  | cons j ks ih =>
    simp only [List.map_cons, List.erase_cons]
    have : (σ j == σ k) = (j == k) := by rw [Bool.eq_iff_iff]; simp [h.inj]
    rw [this]; cases j == k <;> simp [ih]

theorem typed_term (h : Ok σ) (t : Typed B Γ x T) : Typed (book σ B) (Γ.map (term σ)) (term σ x) (term σ T) := by
  induction t
  case var e => rw [term_ren]; exact .var (by simp [e])
  case ref e => rw [term_sub]; exact .ref (get_some h e)
  case ann a b => exact .ann (by rwa [term_T1 h] at a) b
  case lett a b c => exact .lett a (fun e => by have := b e; rwa [term_T2 h] at this) (by rwa [term_inst] at c)
  case typ a => rw [term_T1 h]; exact .typ (by rwa [term_QS h] at a)
  case min a b => rw [term_QS h] at *; exact .min a b
  case all a b => rw [term_kindof h, term_T1 h] at a; rw [term_T1 h] at b ⊢; exact .all a b
  case lam e _ _ a b => exact .lam e (fun e => by have := a e; rwa [term_T2 h] at this) b
  case app a b => rw [term_inst]; exact .app a b
  case sig a b => rw [term_kindof h] at a; simp only [term, term_ren] at b; exact .sig a b
  case tup a b => rw [term_inst] at b; exact .tup a b
  case prj r _ _ _ _ e _ a =>
    refine .prj e ?_
    simp only [term, term_sub] at a
    have e : term σ ∘ Subst.tup r = Subst.tup r := by funext i; cases i <;> rfl
    rw [e] at a; exact a
  case enu => rw [term_T2 h]; exact .enu
  case lab e => exact .lab (List.mem_map_of_mem e)
  case mat e m _ _ a b =>
    rw [term_inst] at a; simp only [term, map_erase h] at b
    exact .mat e (List.mem_map_of_mem m) a b
  case efq e => exact .efq e
  case eql a b c => rw [term_T1 h] at a; rw [term_T2 h]; exact .eql a b c
  case rfl c => exact .rfl (conv_term h c)
  case rwt c _ a b d =>
    rw [term_T1 h] at b
    simp only [List.map_cons, term, term_ren] at b
    simp only [term_inst, term_ren, term] at d
    have c := fits_term h c
    simp only [term_inst, term_ren] at c
    exact .rwt a b c d
  case conv b a => exact .conv a (fits_term h b)


-- The live check
-- --------------

theorem uses_term : uses (term σ t) i = uses t i := by
  induction t generalizing i <;> simp [term, uses, *]

def guard (σ : String → String) (g : Guard) : Guard :=
  { g with book := book σ g.book, hits := g.hits.map fun h => (h.1, σ h.2) }

theorem at_term (h : Ok σ) {g : Guard} : (guard σ g).at j π (term σ x) = g.at j π x := by
  cases x <;> simp only [term, Guard.at, guard]
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, c, m, ⟨rfl, rfl⟩, e⟩; exact h.inj.1 e ▸ m
  · exact fun m => ⟨_, _, _, m, ⟨rfl, rfl⟩, rfl⟩

theorem pat_guard {g : Guard} : (guard σ g).pat j = g.pat j := by
  simp only [Guard.pat, guard, List.map_map, Function.comp_def]

theorem cmp_term (h : Ok σ) {g : Guard} (p : Pat) :
    (∀ π x, Pat.cmp (guard σ g) j p π (term σ x) = Pat.cmp g j p π x) ∧
    (∀ π x, Pat.fields (guard σ g) j p π (term σ x) = Pat.fields g j p π x) ∧
    (∀ bad π x, Pat.visit (guard σ g) j bad p π (term σ x) = Pat.visit g j bad p π x) := by
  induction p with
  | hole =>
    have F : ∀ π x, Pat.fields (guard σ g) j .hole π (term σ x) = Pat.fields g j .hole π x := by
      intro π x; unfold Pat.fields; rw [at_term h]
    exact ⟨fun π x => by unfold Pat.cmp; rw [F], F, fun bad π x => by unfold Pat.visit; rfl⟩
  | pair a b iha ihb =>
    have F : ∀ π x, Pat.fields (guard σ g) j (.pair a b) π (term σ x) = Pat.fields g j (.pair a b) π x := by
      intro π x; unfold Pat.fields; rw [at_term h]
      cases x <;> simp only [term, iha.1, ihb.2.1, at_term h]
    have V : ∀ bad π x, Pat.visit (guard σ g) j bad (.pair a b) π (term σ x) = Pat.visit g j bad (.pair a b) π x := by
      intro bad π x; unfold Pat.visit; rw [iha.1, ihb.2.2]
    exact ⟨fun π x => by unfold Pat.cmp; rw [F]; simp only [ihb.2.2], F, V⟩

theorem descend_term (h : Ok σ) {g : Guard} : Arg.descend (guard σ g) j (xs.map (arg σ)) = Arg.descend g j xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨q, x⟩ := a
    have : Arg.cmp (guard σ g) j (arg σ (q, x)) = Arg.cmp g j (q, x) := by
      simp only [arg, Arg.cmp, pat_guard, (cmp_term h _).1]; rfl
    simp only [List.map_cons, Arg.descend, this, ih]

theorem index_book (h : Ok σ) : Book.index (book σ B) (σ k) = Book.index B k := by
  simp only [index_find, book, Book.of, List.findIdx?_map]
  congr 1; funext d
  rw [Bool.eq_iff_iff]
  simp only [Function.comp, defn, beq_iff_eq, h.inj]

theorem called_term (h : Ok σ) {g : Guard} : Term.called (guard σ g) (term σ t) = Term.called g t := by
  have u := unspine_term (σ := σ) (t := t) (xs := [])
  simp only [List.map_nil] at u
  unfold Term.called; rw [u]
  generalize unspine t [] = p
  obtain ⟨f, xs⟩ := p
  cases f <;> simp only [term]
  simp only [descend_term h, guard, index_book h]
  have := descend_term h (g := g) (j := 0) (xs := xs)
  simp only [guard] at this; simp only [this]; rfl

theorem bind_guard {g : Guard} : Guard.bind (guard σ g) t = guard σ (Guard.bind g t) := rfl

theorem live_term (h : Ok σ) {g : Guard} : Term.live (guard σ g) top (term σ t) = Term.live g top t := by
  have C {g : Guard} (t : Term) : Term.called (guard σ g) (term σ t) = Term.called g t := called_term h
  induction t generalizing g top <;> simp only [term, Term.live, uses_term, bind_guard, *]
  case Ref k => have := C (g := g) (Ref k); simp only [term] at this; rw [this]
  case App q f x _ _ => have := C (g := g) (App q f x); simp only [term] at this; rw [this]

theorem next_guard {g : Guard} : Guard.next (guard σ g) ps l = ((Guard.next g ps l).1, guard σ (Guard.next g ps l).2.1, (Guard.next g ps l).2.2) := by
  cases ps <;> rfl

theorem tree_term (h : Ok σ) : ∀ {t : Term} {g : Guard} {ps}, Term.tree (guard σ g) ps (term σ t) = Term.tree g ps t
  | Lam q f, g, ps => by simp only [term, Term.tree, next_guard, uses_term, bind_guard, tree_term h (t := f)]
  | Prj a, g, ps => by simp only [term, Term.tree, next_guard, tree_term h (t := a)]
  | Mat k a b, g, ps => by
    have e (g : Guard) (p : Tag) : { guard σ g with hits := p.toList.map (·, σ k) ++ (guard σ g).hits } =
        guard σ { g with hits := p.toList.map (·, k) ++ g.hits } := by
      cases p <;> simp [guard]
    simp only [term, Term.tree, next_guard, tree_term h (t := b)]
    rw [e, tree_term h (t := a)]
  | Efq, g, ps => rfl
  | App q f x, g, ps => by
    have n := node_term (σ := σ) (t := App q f x)
    have l := live_term h (g := g) (top := true) (t := App q f x)
    cases x <;> simp only [term] at n l ⊢ <;> simp only [Term.tree, n, l]
    rw [show (guard σ g).tags = g.tags from rfl, tree_term h (t := f)]
  | Var _, g, ps => live_term h (t := Var _)
  | Ref _, g, ps => live_term h (t := Ref _)
  | Ann _ _, g, ps => live_term h (t := Ann _ _)
  | Let _ _ _, g, ps => live_term h (t := Let _ _ _)
  | Typ _, g, ps => live_term h (t := Typ _)
  | Term.Min _ _, g, ps => live_term h (t := Term.Min _ _)
  | All _ _ _, g, ps => live_term h (t := All _ _ _)
  | Sig _ _ _, g, ps => live_term h (t := Sig _ _ _)
  | Tup _ _ _, g, ps => live_term h (t := Tup _ _ _)
  | Enu _, g, ps => live_term h (t := Enu _)
  | Lab _, g, ps => live_term h (t := Lab _)
  | Eql _ _ _, g, ps => live_term h (t := Eql _ _ _)
  | Rfl, g, ps => live_term h (t := Rfl)
  | Rwt _ _ _, g, ps => live_term h (t := Rwt _ _ _)

-- Books
-- -----

theorem get_of (h : Ok σ) (e : Book.get (book σ B) k = some d) : ∃ c, Book.get B (σ k) = some c ∧ d = defn σ c := by
  rw [get_book h] at e
  obtain ⟨c, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨c, e1, rfl⟩

theorem typed_book (h : Ok σ) (w : Book.WellTyped B) : Book.WellTyped (book σ B) := by
  intro k d e
  obtain ⟨c, e1, rfl⟩ := get_of h e
  obtain ⟨a, b, c⟩ := w _ _ e1
  have a := typed_term h a
  rw [term_T1 h] at a
  exact ⟨a, typed_term h b, closed_term h c⟩

theorem live_book (h : Ok σ) (l : Book.Live B) : Book.Live (book σ B) := by
  refine ⟨fun k d e => ?_, fun k i d e1 e2 => ?_⟩
  · obtain ⟨c, e1, rfl⟩ := get_of h e
    exact closed_term h (l.1 _ _ e1)
  · obtain ⟨c, e, rfl⟩ := get_of h e2
    rw [← h.inv k, index_book h] at e1
    exact (tree_term h (g := ⟨B, i, [], [], []⟩)).trans (l.2 _ _ _ e1 e)

theorem has_term (h : Ok σ) (p : Has B t T) : Has (book σ B) (term σ t) (term σ T) := by
  refine ⟨closed_term h p.closed, ?_, typed_term h p.typed⟩
  have := live_term h (g := ⟨B, B.length, [], [], []⟩) (top := true) (t := t)
  unfold Term.Live
  rw [show (book σ B).length = B.length by simp [book, Book.length, Book.of]]
  exact this.trans p.live

end Rename

-- a book that holds the defs of the theory under other names shows T, when it has a proof of T under them
theorem Supersolver.Shown.of_renamed (h : Rename.Ok σ) (wt : Book.WellTyped B) (lv : Book.Live B)
    (hc : Contains B (theoryVersion.map (Rename.defn σ))) (hp : Has B p (Rename.term σ T)) : Shown T :=
  have hC : Sound.Code (Rename.book σ B) := ⟨Rename.typed_book h wt, Rename.live_book h lv, Rename.contains_book h hc⟩
  have hq : Has (Rename.book σ B) (Rename.term σ p) T := by have := Rename.has_term h hp; rwa [Rename.term_term h] at this
  ⟨_, _, hC, (Sound.Has.val hq).choose_spec⟩

#print axioms Supersolver.Shown.of_renamed
