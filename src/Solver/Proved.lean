import Solver.Sound.Good
import Solver.Laws

-- Proved
-- ======
--
-- What a closed, live term of a type of the solver's laws gives in the kernel's theory, for a book ds
-- that is there as data (Form.defs ds). B is a well typed, live book with the defs of theoryVersion.

open Quan Term

namespace Sound

-- the types, on the data of ds
def defsGoodT (ds : List Def) : Term := cl "Defs.Good" [(Q1, Form.defs ds), (Q1, Form.nat 0), (Q1, Form.defs ds)]
def distinctT (ds : List Def) : Term := cl "Defs.Distinct" [(Q1, Form.defs ds)]

theorem Has.val [Code B] (h : _root_.Has B p T) : ∃ v, Val v (mk B T) := run_val h.closed h.live h.typed

-- names whose data is their UTF-8 bytes, for the names in S
theorem name_all (S : List String) : ∃ nm : Naming, Quans nm ∧ ∀ s ∈ S, nm.to s = utf s := by
  obtain ⟨nm, h⟩ := naming (["Q0", "Q1", "Q2"] ++ S)
  exact ⟨nm, ⟨fun q => h _ (by cases q <;> simp [qname])⟩, fun s hs => h s (by simp [hs])⟩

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

theorem distinct_names [Code B] (nm : Naming) (h : Val v (⟪"Defs.Distinct" Q1 (mk B (defsF nm ds))⟫)) : (ds.map (·.k)).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  simp only [List.length_map] at hi hj
  have e1 := distinct_of nm h (List.getElem?_eq_getElem hi)
  have e2 := distinct_of nm h (List.getElem?_eq_getElem hj)
  simp only [List.getElem_map] at e
  rw [e, e2] at e1
  simp at e1; omega

theorem distinct_nodup [Code B] (nm : Naming) (hn : ∀ s ∈ defsNames ds, nm.to s = utf s) (h : Val v (mk B (distinctT ds))) :
    (ds.map (·.k)).Nodup := by
  unfold distinctT at h
  rw [← defsF_utf nm hn] at h
  exact distinct_names nm h

-- what Law.Whole of src/Solver/Program/spec.bend gives
def bookT (ds : List Def) : Term := cl "Sigma" [(Q0, Lab "Q1"), (Q0, Lab "Q1"), (Q0, defsGoodT ds), (Q0, Lam Q0 (distinctT ds))]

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

-- the def at the index of the first def of a name is the first def of that name
theorem get_of_index {ds : List Def} (hi : Book.index (Book.of ds) k = some i) (hd : ds[i]? = some d) : Book.get (Book.of ds) k = some d := by
  rw [index_find] at hi; rw [get_find]
  have hi : ds.findIdx? (·.k == k) = some i := hi
  show ds.find? (·.k == k) = some d
  rw [List.findIdx?_eq_some_iff_getElem] at hi
  obtain ⟨h, hp, hb⟩ := hi
  rw [List.getElem?_eq_getElem h] at hd
  cases hd
  rw [List.find?_eq_some_iff_getElem]
  exact ⟨hp, i, h, rfl, fun j hj => by simpa using hb j hj⟩

theorem proven_val [Code B] (h : Val v (mk B (Solver.provenOf ds k))) : DefRight (Book.of ds) k := by
  obtain ⟨nm, _, hn⟩ := name_all (k :: defsNames ds)
  unfold Solver.provenOf at h
  rw [← defsF_utf nm fun s hs => hn s (.tail _ hs), ← nameF_utf nm (hn k (.head _))] at h
  have g0 := (provenV.iff (l := [mk B (defsF nm ds), mk B (nameF nm k)])).1 h
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨i, _, rfl, s1⟩ := fields_nat.1 s0
    obtain ⟨d, _, rfl, s2⟩ := (fields_def nm).1 s1
    obtain ⟨_, rfl, e1, s3⟩ := fields_eql.1 s2
    obtain ⟨_, rfl, e2, s4⟩ := fields_eql.1 s3
    obtain ⟨g, _, rfl, hg, _⟩ := fields_val.1 s4
    have e1 : ⟪"List.get" Q0 (mk B (Lab "Q2")) Q0 (mk B (Ref "Def")) Q1 (mk B (defsF nm ds)) Q1 (mk B (Form.nat i))⟫ = mk B (Form.maybe (defF nm) (some d)) := e1
    have e2 : ⟪"Book.index" Q1 (mk B (defsF nm ds)) Q2 (mk B (nameF nm k))⟫ = mk B (Form.maybe Form.nat (some i)) := e2
    rw [list_get_q] at e1
    rw [index_q] at e2
    have e1 := md nm e1
    have e2 := maybe_inj nat_inj' (plain_eq (plain_maybe fun _ => plain_nat) (plain_maybe fun _ => plain_nat) e2)
    have g := def_good_of nm (d := d) (i := i) hg
    exact ⟨i, d, e2, get_of_index e2 e1, g.type, g.body, g.closed, g.live⟩
  · exact (arms_nil.1 g0).elim

theorem proven_sound [Code B] (h : _root_.Has B p (Solver.provenOf ds k)) : DefRight (Book.of ds) k :=
  proven_val (Has.val h).choose_spec

end Sound

theorem proven_is_well_typed (h : ∀ d ∈ theoryVersion, d ∈ solverVersion) : proven_is_well_typed_statement solverVersion :=
  fun _ _ _ _ ⟨wt, lv⟩ c hp => have : Sound.Code _ := ⟨wt, lv, fun d hd => c d (h d hd)⟩; Sound.proven_sound hp
