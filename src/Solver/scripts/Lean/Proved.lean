import Solver.scripts.Lean.Good
import Solver.scripts.Laws

-- Proved
-- ======
--
-- What a closed, live term of a type of the solver's laws gives in the kernel's theory, for a book ds
-- that is there as data (Form.defs ds). B is a well typed, live book with the defs of theoryVersion.

open Quan Term

namespace Sound

-- the types, on the data of ds
def defGoodT (ds : List Def) (i : Nat) (d : Def) : Term := cl "Def.Good" [(Q1, Form.defs ds), (Q1, Form.nat i), (Q1, Form.defn d)]
def defsGoodT (ds : List Def) : Term := cl "Defs.Good" [(Q1, Form.defs ds), (Q1, Form.nat 0), (Q1, Form.defs ds)]
def distinctT (ds : List Def) : Term := cl "Defs.Distinct" [(Q1, Form.defs ds)]

theorem Has.val [Code B] (h : _root_.Has B p T) : ∃ v, Val v (mk B T) := run_val h.closed h.live h.typed

-- names whose data is their UTF-8 bytes, for the names in S
theorem name_all (S : List String) : ∃ nm : Naming, Quans nm ∧ ∀ s ∈ S, nm.to s = utf s := by
  obtain ⟨nm, h⟩ := naming (["Q0", "Q1", "Q2"] ++ S)
  exact ⟨nm, ⟨fun q => h _ (by cases q <;> simp [qname])⟩, fun s hs => h s (by simp [hs])⟩

theorem def_good_sound [Code B] (h : _root_.Has B p (defGoodT ds i d)) : DefGood ds i d := by
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds ++ defsNames [d])
  obtain ⟨v, h⟩ := Has.val h
  have e1 : defsF nm ds = Form.defs ds := defsF_utf nm fun k hk => hn k (by simp [hk])
  have e2 : defsF nm [d] = Form.defs [d] := defsF_utf nm fun k hk => hn k (List.mem_append_right _ hk)
  have e2 : defF nm d = Form.defn d := by have := list_inj' e2; simpa using this
  unfold defGoodT at h
  rw [← e1, ← e2] at h
  exact def_good_of nm h

theorem find_index {ds : List Def} : ∀ {i}, ds.findIdx? (·.k == k) = some i → ds.find? (·.k == k) = some d → ds[i]? = some d := by
  induction ds with
  | nil => simp
  | cons c ds ih =>
    intro i e1 e2
    rw [List.findIdx?_cons] at e1; rw [List.find?_cons] at e2
    cases h : c.k == k <;> simp only [h] at e1 e2
    · simp only [Bool.false_eq_true, ite_false] at e1
      obtain ⟨j, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
      exact ih e3 e2
    · simp at e1 e2; subst e1 e2; rfl

theorem good_book {ds : List Def} (h : ∀ (n : Nat) (d : Def), ds[n]? = some d → DefGood ds n d) : Book.WellTyped (Book.of ds) ∧ Book.Live (Book.of ds) := by
  have g {k : String} {d : Def} (e : Book.get (Book.of ds) k = some d) : ∃ n : Nat, ds[n]? = some d := by
    rw [get_find] at e
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 (List.mem_of_find?_eq_some e)
    exact ⟨n, List.getElem?_eq_getElem hn⟩
  refine ⟨fun k d e => ?_, fun k d e => ?_, fun k i d e1 e2 => ?_⟩
  · obtain ⟨n, e⟩ := g e; exact ⟨(h n d e).type, (h n d e).body, (h n d e).closed⟩
  · obtain ⟨n, e⟩ := g e; exact (h n d e).closed
  · refine (h i d ?_).live
    rw [index_find] at e1; rw [get_find] at e2
    have e1 : ds.findIdx? (·.k == k) = some i := e1
    have e2 : ds.find? (·.k == k) = some d := e2
    exact find_index e1 e2

theorem defs_good_book [Code B] (nm : Naming) [Quans nm] (hn : ∀ s ∈ defsNames ds, nm.to s = utf s) (h : Val v (mk B (defsGoodT ds))) :
    Book.WellTyped (Book.of ds) ∧ Book.Live (Book.of ds) := by
  unfold defsGoodT at h
  rw [← defsF_utf nm hn] at h
  exact good_book fun n d e => by have := defs_good_of nm (i := 0) h n d e; rwa [Nat.zero_add] at this

theorem distinct_nodup [Code B] (nm : Naming) (hn : ∀ s ∈ defsNames ds, nm.to s = utf s) (h : Val v (mk B (distinctT ds))) :
    (ds.map (·.k)).Nodup := by
  unfold distinctT at h
  rw [← defsF_utf nm hn] at h
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  simp only [List.length_map] at hi hj
  have e1 := distinct_of nm h (List.getElem?_eq_getElem hi)
  have e2 := distinct_of nm h (List.getElem?_eq_getElem hj)
  simp only [List.getElem_map] at e
  rw [e, e2] at e1
  simp at e1; omega

theorem goods_sound [Code B] (h : _root_.Has B p (defsGoodT ds)) : Book.WellTyped (Book.of ds) ∧ Book.Live (Book.of ds) := by
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds)
  obtain ⟨v, h⟩ := Has.val h
  exact defs_good_book nm hn h

theorem distinct_sound [Code B] (h : _root_.Has B p (distinctT ds)) : (ds.map (·.k)).Nodup := by
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds)
  obtain ⟨v, h⟩ := Has.val h
  exact distinct_nodup nm hn h

-- what Law.Book and Law.Def of src/Solver/Core/laws.bend give
def bookT (ds : List Def) : Term := cl "Sigma" [(Q0, Lab "Q1"), (Q0, Lab "Q1"), (Q0, defsGoodT ds), (Q0, Lam Q0 (distinctT ds))]
def goodT (ds : List Def) (i : Nat) : Term := cl "Good" [(Q0, Form.defs ds), (Q0, Form.nat i)]

theorem book_val [Code B] (h : Val v (mk B (bookT ds))) :
    (ds.map (·.k)).Nodup ∧ Book.WellTyped (Book.of ds) ∧ Book.Live (Book.of ds) := by
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds)
  have c s : sub s (distinctT ds) = distinctT ds := by
    have d : sub s (Form.defs ds) = Form.defs ds := by rw [← defsF_utf nm hn]; exact (plain_defs nm).sub
    simp only [distinctT, Sound.cl, spine, sub, d]
  have e : den [] (Lam Q0 (distinctT ds)) = mk B (Lam Q0 (distinctT ds)) := by rw [den_eq, sub, c]
  have e : mk B (bookT ds) = ⟪"Sigma" Q0 (mk B (Lab "Q1")) Q0 (mk B (Lab "Q1")) Q0 (mk B (defsGoodT ds)) Q0 (den [] (Lam Q0 (distinctT ds)))⟫ := by
    rw [e]; rfl
  obtain ⟨a, b, ha, hb⟩ := val_sigma (h.to e)
  exact ⟨distinct_nodup nm hn (hb.to (by rw [den_eq, c])), defs_good_book nm hn ha⟩

theorem book_sound [Code B] (h : _root_.Has B p (bookT ds)) :
    (ds.map (·.k)).Nodup ∧ Book.WellTyped (Book.of ds) ∧ Book.Live (Book.of ds) :=
  book_val (Has.val h).choose_spec

theorem good_sound [Code B] (h : _root_.Has B p (goodT ds i)) :
    ∃ d, ds[i]? = some d ∧ DefGood ds i d ∧ Book.index (Book.of ds) d.k = some i := by
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds)
  obtain ⟨v, h⟩ := Has.val h
  unfold goodT at h
  rw [← defsF_utf nm hn] at h
  exact good_of nm h

-- Proven
-- ------

vals provenV := cl "Proven" [(Q0, Var 0), (Q0, Var 1)]
reds! keep_if := each Forms.bool fun b => cl "Defs.keep.if" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
reds! keep' ["Names.has", "Defs.keep.if"] := [("Nil", cl "Defs.keep" [(Q1, ctor "Nil" []), (Q2, Var 1)]),
  ("Con", cl "Defs.keep" [(Q1, ctor "Con" [ctor "Def" [Var 0, Var 1, Var 2, Var 3], Var 4]), (Q2, Var 10)])]

variable (nm : Naming)

theorem keep_if_q [Code B] {x y : Qt B} : ⟪"Defs.keep.if" Q1 (mk B (Form.bool b)) Q1 x Q1 y⟫ =
    if b then qTup Q1 (mk B (Lab "Con")) (qTup Q1 x (qTup Q1 y (mk B (Lab "()")))) else y := by
  cases b
  · exact keep_if.False x y
  · exact keep_if.True x y

theorem keep_q [Code B] : ∀ {ds : List Def}, ⟪"Defs.keep" Q1 (mk B (defsF nm ds)) Q2 (mk B (namesF nm ks))⟫ = mk B (defsF nm (ds.filter fun d => ks.contains d.k))
  | [] => keep'.Nil (mk B (namesF nm ks))
  | d :: ds => by
    refine (keep'.Con (mk B (nameF nm d.k)) (mk B (termF nm d.T)) (mk B (termF nm d.v)) (mk B (Form.bool d.o)) (mk B (defsF nm ds)) (mk B (namesF nm ks))).trans ?_
    rw [names_has_q, keep_if_q, keep_q]
    by_cases h : d.k ∈ ks <;> simp [h] <;> rfl

theorem proven_val [Code B] (h : Val v (mk B (Solver.provenOf ds k))) :
    ∃ ks d, Book.get (Solver.keep ds ks) k = some d ∧ Book.WellTyped (Solver.keep ds ks) ∧ Book.Live (Solver.keep ds ks) := by
  obtain ⟨nm, _, hn⟩ := name_all (k :: defsNames ds)
  unfold Solver.provenOf at h
  rw [← defsF_utf nm fun s hs => hn s (.tail _ hs), ← nameF_utf nm (hn k (.head _))] at h
  have g0 := (provenV.iff (l := [mk B (defsF nm ds), mk B (nameF nm k)])).1 h
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨ks, _, rfl, s1⟩ := (fields_names nm).1 s0
    obtain ⟨d, _, rfl, s2⟩ := (fields_def nm).1 s1
    obtain ⟨_, rfl, e1, s3⟩ := fields_eql.1 s2
    obtain ⟨g, _, rfl, hg, s4⟩ := fields_val.1 s3
    have K := keep_q nm (B := B) (ks := ks) (ds := ds)
    have e1 : ⟪"Book.get" Q1 ⟪"Defs.keep" Q1 (mk B (defsF nm ds)) Q2 (mk B (namesF nm ks))⟫ Q2 (mk B (nameF nm k))⟫ = mk B (Form.maybe (defF nm) (some d)) := e1
    have hg : Val g (⟪"Defs.Good" Q1 ⟪"Defs.keep" Q1 (mk B (defsF nm ds)) Q2 (mk B (namesF nm ks))⟫ Q1 (mk B (Form.nat 0)) Q1 ⟪"Defs.keep" Q1 (mk B (defsF nm ds)) Q2 (mk B (namesF nm ks))⟫⟫) := hg
    rw [K] at e1 hg
    rw [book_get_q] at e1
    exact ⟨ks, d, md nm e1, good_book fun n d e => by have := defs_good_of nm (i := 0) hg n d e; rwa [Nat.zero_add] at this⟩
  · exact (arms_nil.1 g0).elim

theorem proven_sound [Code B] (h : _root_.Has B p (Solver.provenOf ds k)) :
    ∃ ks d, Book.get (Solver.keep ds ks) k = some d ∧ Book.WellTyped (Solver.keep ds ks) ∧ Book.Live (Solver.keep ds ks) :=
  proven_val (Has.val h).choose_spec

end Sound

theorem proven_is_well_typed (h : ∀ d ∈ theoryVersion, d ∈ solverVersion) : proven_is_well_typed_statement solverVersion :=
  fun _ _ _ _ ⟨wt, lv⟩ c hp => have : Sound.Code _ := ⟨wt, lv, fun d hd => c d (h d hd)⟩; Sound.proven_sound hp

#print axioms proven_is_well_typed
#print axioms Sound.goods_sound
#print axioms Sound.distinct_sound
#print axioms Sound.book_sound
#print axioms Sound.good_sound
