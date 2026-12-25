import Solver.scripts.Lean.Norm
import Solver.scripts.Lean.Names

-- Forms
-- =====
--
-- The data forms of src/Shared/DataForm.lean, but with the names read through a one to one map nm of
-- the Strings onto the lists of bytes (Names.lean), and what they are in Qt, terms up to conversion.

open Quan Term

namespace Sound

abbrev Naming := Same String (List UInt8)

variable {B : Book} (nm : Naming)

def nameF (k : String) : Term := bytes (nm.to k)

def namesF (ks : List String) : Term := list (ks.map (nameF nm))

def termF : Term → Term
  | Var i => ctor "Term.Var" [Form.nat i]
  | Ref k => ctor "Term.Ref" [nameF nm k]
  | Ann x T => ctor "Term.Ann" [termF x, termF T]
  | Let q v f => ctor "Term.Let" [Form.quan q, termF v, termF f]
  | Typ q => ctor "Term.Typ" [termF q]
  | Term.Min a b => ctor "Term.Min" [termF a, termF b]
  | All q A B => ctor "Term.All" [Form.quan q, termF A, termF B]
  | Lam q f => ctor "Term.Lam" [Form.quan q, termF f]
  | App q f x => ctor "Term.App" [Form.quan q, termF f, termF x]
  | Sig q A B => ctor "Term.Sig" [Form.quan q, termF A, termF B]
  | Tup q a b => ctor "Term.Tup" [Form.quan q, termF a, termF b]
  | Prj h => ctor "Term.Prj" [termF h]
  | Enu ks => ctor "Term.Enu" [namesF nm ks]
  | Lab k => ctor "Term.Lab" [nameF nm k]
  | Mat k h m => ctor "Term.Mat" [nameF nm k, termF h, termF m]
  | Efq => ctor "Term.Efq" []
  | Eql a b T => ctor "Term.Eql" [termF a, termF b, termF T]
  | Rfl => ctor "Term.Rfl" []
  | Rwt e P f => ctor "Term.Rwt" [termF e, termF P, termF f]

def termsF (ts : List Term) : Term := list (ts.map (termF nm))

def defF (d : Def) : Term := ctor "Def" [nameF nm d.k, termF nm d.T, termF nm d.v, Form.bool d.o]

def defsF (ds : List Def) : Term := list (ds.map (defF nm))

def cmpF : Ordering → Term
  | .lt => ctor "LT" []
  | .eq => ctor "EQ" []
  | .gt => ctor "GT" []

-- Plain
-- -----

theorem plain_quan : Plain (Form.quan q) := by cases q <;> exact plain_ctor nofun

theorem plain_bool : Plain (Form.bool b) := plain_ctor nofun

theorem plain_cmp : Plain (cmpF o) := by cases o <;> exact plain_ctor nofun

theorem plain_name : Plain (nameF nm k) := plain_bytes

theorem plain_map {f : α → Term} {xs : List α} (h : ∀ x, Plain (f x)) : Plain (list (xs.map f)) := plain_list (by
  intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact h b)

theorem plain_names : Plain (namesF nm ks) := plain_map fun _ => plain_name nm

theorem plain_term : Plain (termF nm t) := by
  induction t <;> simp only [termF] <;> apply plain_ctor <;>
    simp [*, plain_nat, plain_quan, plain_name, plain_names]

theorem plain_terms : Plain (termsF nm ts) := plain_map fun _ => plain_term nm

theorem plain_def : Plain (defF nm d) := plain_ctor (by simp [plain_name, plain_term, plain_bool])

theorem plain_defs : Plain (defsF nm ds) := plain_map fun _ => plain_def nm

theorem plain_maybe {f : α → Term} (h : ∀ x, Plain (f x)) : Plain (Form.maybe f o) := by
  cases o <;> simp only [Form.maybe, Form.some] <;> exact plain_ctor (by simp [h])

-- a pair reduces only to a pair at its quantity, field by field
theorem pars_tup' : Pars B (Tup q x y) c → ∃ x' y', c = Tup q x' y' ∧ Pars B x x' ∧ Pars B y y' := by
  intro h
  generalize e : Tup q x y = t at h
  induction h generalizing x y with
  | refl => subst e; exact ⟨_, _, rfl, .refl, .refl⟩
  | step s _ ih =>
    subst e; cases s with
    | tup s1 s2 =>
      obtain ⟨x', y', rfl, p1, p2⟩ := ih rfl
      exact ⟨x', y', rfl, .step s1 p1, .step s2 p2⟩

theorem plain_fix' (hb : Plain b) : Pars B b c → c = b := by
  induction hb generalizing c with
  | lab => exact fun h => pars_fix h
  | rfl => exact fun h => pars_fix h
  | tup _ _ _ iha ihb =>
    intro h
    obtain ⟨x', y', rfl, p1, p2⟩ := pars_tup' h
    rw [iha p1, ihb p2]

-- plain terms of one class are one term
theorem plain_eq (ha : Plain a) (hb : Plain b) (h : mk B a = mk B b) : a = b := by
  obtain ⟨c, h1, h2⟩ := mk_eq.1 h
  exact (plain_fix' ha h1).symm.trans (plain_fix' hb h2)

-- One to one
-- ----------

theorem bytes_inj (h : bytes a = bytes b) : a = b := by
  have := congrArg unbytes h; simpa [unbytes_bytes] using this

theorem nameF_inj (h : nameF nm a = nameF nm b) : a = b := nm.inj (bytes_inj h)

theorem list_inj' {xs ys : List Term} : list xs = list ys → xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> intro h <;> have := (ctor_inj h).1 <;> simp_all [list]
  | cons x xs ih =>
    cases ys with
    | nil => intro h; have := (ctor_inj h).1; simp_all [list]
    | cons y ys => intro h; have := (ctor_inj h).2; simp at this; rw [this.1, ih this.2]

theorem map_inj' {f : α → Term} (hf : ∀ {a b}, f a = f b → a = b) : ∀ {xs ys : List α}, list (xs.map f) = list (ys.map f) → xs = ys
  := fun h => (List.map_inj_right fun _ _ => hf).1 (list_inj' h)

theorem nat_inj' {a b : Nat} : Form.nat a = Form.nat b → a = b := by
  induction a generalizing b with
  | zero => cases b <;> intro h <;> have := (ctor_inj h).1 <;> simp_all
  | succ n ih =>
    cases b with
    | zero => intro h; have := (ctor_inj h).1; simp at this
    | succ m => intro h; have := (ctor_inj h).2; simp at this; exact congrArg (· + 1) (ih this)

theorem quan_inj' {a b : Quan} : Form.quan a = Form.quan b → a = b := by
  cases a <;> cases b <;> intro h <;> have := (ctor_inj h).1 <;> simp_all [Form.quan]

theorem bool_inj' {a b : Bool} : Form.bool a = Form.bool b → a = b := by
  cases a <;> cases b <;> intro h <;> have := (ctor_inj h).1 <;> simp_all [Form.bool]

theorem termF_inj {a b : Term} : termF nm a = termF nm b → a = b := by
  induction a generalizing b <;> cases b <;> intro h <;> (try rfl) <;> simp only [termF] at h <;>
    have ⟨hk, hf⟩ := ctor_inj h <;> (try simp at hk) <;>
    revert hf <;> simp only [List.cons.injEq, and_true, and_imp] <;> intros <;>
    simp only [Term.Var.injEq, Term.Ref.injEq, Term.Ann.injEq, Term.Let.injEq, Term.Typ.injEq,
      Term.Min.injEq, Term.All.injEq, Term.Lam.injEq, Term.App.injEq, Term.Sig.injEq,
      Term.Tup.injEq, Term.Prj.injEq, Term.Enu.injEq, Term.Lab.injEq, Term.Mat.injEq,
      Term.Eql.injEq, Term.Rwt.injEq] <;>
    (try refine ⟨?_, ?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
    first
      | rfl
      | exact nat_inj' ‹_›
      | exact quan_inj' ‹_›
      | exact map_inj' (nameF_inj nm) ‹_›
      | exact nameF_inj nm ‹_›
      | (apply_assumption; assumption)

theorem defF_inj {d d' : Def} : defF nm d = defF nm d' → d = d' := by
  cases d; cases d'
  intro h
  simp only [defF] at h
  have := (ctor_inj h).2
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨hk, hT, hv, ho⟩ := this
  rw [nameF_inj nm hk, termF_inj nm hT, termF_inj nm hv, bool_inj' ho]

theorem some_inj {a b : Term} (h : Form.some a = Form.some b) : a = b := by
  have := (ctor_inj h).2; simpa using this

theorem maybe_inj {f : α → Term} (hf : ∀ {a b}, f a = f b → a = b) {a b : Option α}
    (h : Form.maybe f a = Form.maybe f b) : a = b := by
  cases a <;> cases b <;> simp only [Form.maybe] at h
  · rfl
  · have := (ctor_inj h).1; simp at this
  · have := (ctor_inj h).1; simp at this
  · rw [hf (some_inj h)]

-- The names of a book
-- -------------------

-- the names of a term
def names : Term → List String
  | Var _ => []
  | Ref k => [k]
  | Ann x T => names x ++ names T
  | Let _ v f => names v ++ names f
  | Typ q => names q
  | Term.Min a b => names a ++ names b
  | All _ A B => names A ++ names B
  | Lam _ f => names f
  | App _ f x => names f ++ names x
  | Sig _ A B => names A ++ names B
  | Tup _ a b => names a ++ names b
  | Prj h => names h
  | Enu ks => ks
  | Lab k => [k]
  | Mat k h m => k :: names h ++ names m
  | Efq => []
  | Eql a b T => names a ++ names b ++ names T
  | Rfl => []
  | Rwt e P f => names e ++ names P ++ names f

def defsNames (ds : List Def) : List String := ds.flatMap fun d => d.k :: names d.T ++ names d.v

theorem nameF_utf (h : nm.to k = utf k) : nameF nm k = Form.name k := congrArg bytes h

theorem termF_utf : ∀ {t}, (∀ k ∈ names t, nm.to k = utf k) → termF nm t = Form.term t := by
  intro t
  induction t <;> intro h <;> simp only [termF, Form.term, names, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq] at h ⊢ <;>
    (try simp_all [nameF_utf])
  case Enu ks => unfold namesF; congr 3; exact List.map_congr_left fun k hk => nameF_utf nm (h k hk)

theorem defsF_utf (h : ∀ k ∈ defsNames ds, nm.to k = utf k) : defsF nm ds = Form.defs ds := by
  unfold defsF Form.defs
  congr 1
  refine List.map_congr_left fun d hd => ?_
  have h' : ∀ k, k = d.k ∨ k ∈ names d.T ∨ k ∈ names d.v → nm.to k = utf k := fun k hk =>
    h k (List.mem_flatMap.2 ⟨d, hd, by simpa [or_assoc] using hk⟩)
  simp only [defF, Form.defn]
  rw [nameF_utf nm (h' _ (.inl rfl)), termF_utf nm fun k hk => h' k (.inr (.inl hk)), termF_utf nm fun k hk => h' k (.inr (.inr hk))]

end Sound
