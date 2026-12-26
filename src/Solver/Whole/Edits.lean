import Solver.Whole.Red
import Solver.Whole

-- Edits
-- =====
--
-- Edit.defs and Edit.holes of Whole.lean are what Instance.change (src/Solver/Core/solver_laws.bend) gives, on data.

open Quan Term

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Sound

open Supersolver

-- Data
-- ----

def namesT' (ks : List String) : Term := list (ks.map Form.name)
def instF (ds : List Def) (holes : List String) : Term := ctor "Instance" [Form.defs ds, namesT' holes]

-- a constructor with the classes of its fields
def qCtor (k : String) (xs : List (Qt B)) : Qt B := qTup Q1 (mk B (Lab k)) (xs.foldr (qTup Q1) (mk B (Lab "()")))

-- Reductions
-- ----------

private def d2 : Term := ctor "Def" [Var 2, Var 3, Var 4, Var 5]
private def old : Term := ctor "Def" [Var 6, Var 7, Var 8, Var 9]
private def I : Term := ctor "Instance" [Var 0, Var 1]

wreds! change ["Defs.put", "Names.put", "Defs.insert", "Defs.count", "Defs.drop", "Names.drop"] :=
  [("put", cl "Instance.change" [(Q1, I), (Q1, ctor "Change.put" [d2, Var 6])]),
   ("before", cl "Instance.change" [(Q1, I), (Q1, ctor "Change.before" [d2, Var 7, Var 6])]),
   ("drop", cl "Instance.change" [(Q1, I), (Q1, ctor "Change.drop" [Var 6])])]
wreds! put ["Defs.put.at", "Nat.is__gt", "Defs.count"] := [("all", cl "Defs.put" [(Q2, Var 0), (Q2, d2)])]
wreds! put_at ["Defs.add", "Defs.swap"] := each Forms.bool fun b => cl "Defs.put.at" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
wreds! add := [("Nil", cl "Defs.add" [(Q1, ctor "Nil" []), (Q1, Var 0)]), ("Con", cl "Defs.add" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, Var 2)])]
wreds! swap ["Name.is__eq", "Defs.put.if"] := [("Nil", cl "Defs.swap" [(Q1, ctor "Nil" []), (Q2, d2)]),
  ("Con", cl "Defs.swap" [(Q1, ctor "Con" [old, Var 0]), (Q2, d2)])]
wreds! put_if := each Forms.bool fun b => cl "Defs.put.if" [(Q1, b), (Q1, Var 10), (Q1, Var 11), (Q1, Var 12), (Q1, Var 13)]
wreds! count ["Name.is__eq", "Defs.count.if"] := [("Nil", cl "Defs.count" [(Q1, ctor "Nil" []), (Q2, Var 0)]),
  ("Con", cl "Defs.count" [(Q1, ctor "Con" [old, Var 0]), (Q2, Var 1)])]
wreds! count_if := each Forms.bool fun b => cl "Defs.count.if" [(Q1, b), (Q1, Var 10)]
wreds! nat_gt ["Nat.cmp"] := [("all", cl "Nat.is__gt" [(Q1, Var 0), (Q1, Var 1)])]
wreds! cmp_gt := each Forms.cmp fun b => cl "Cmp.is__gt" [(Q1, b)]
wreds! insert' ["Defs.put", "Defs.before"] := each Forms.nat fun n => cl "Defs.insert" [(Q1, n), (Q1, Var 10), (Q1, Var 11), (Q1, Var 12)]
wreds! before' ["Name.is__eq", "Defs.before.if"] := [("Nil", cl "Defs.before" [(Q1, ctor "Nil" []), (Q2, Var 1), (Q2, Var 2)]),
  ("Con", cl "Defs.before" [(Q1, ctor "Con" [old, Var 0]), (Q2, Var 1), (Q2, Var 2)])]
wreds! before_if := each Forms.bool fun b => cl "Defs.before.if" [(Q1, b), (Q1, Var 10), (Q2, Var 11), (Q1, Var 12), (Q1, Var 13)]
wreds! drop' ["Names.has", "Defs.drop.if"] := [("Nil", cl "Defs.drop" [(Q1, ctor "Nil" []), (Q2, Var 1)]),
  ("Con", cl "Defs.drop" [(Q1, ctor "Con" [old, Var 0]), (Q2, Var 1)])]
wreds! drop_if := each Forms.bool fun b => cl "Defs.drop.if" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
wreds! names_drop ["Name.is__eq", "Names.drop.if"] := [("Nil", cl "Names.drop" [(Q1, ctor "Nil" []), (Q2, Var 1)]),
  ("Con", cl "Names.drop" [(Q1, ctor "Con" [Var 0, Var 1]), (Q2, Var 2)])]
wreds! names_drop_if := each Forms.bool fun b => cl "Names.drop.if" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
wreds! append := [("Nil", cl "List.append" [(Q0, Var 0), (Q0, Var 1), (Q1, ctor "Nil" []), (Q1, Var 2)]),
  ("Con", cl "List.append" [(Q0, Var 0), (Q0, Var 1), (Q1, ctor "Con" [Var 2, Var 3]), (Q1, Var 4)])]
wreds! names_put ["List.append", "Names.drop"] := each Forms.bool fun b => cl "Names.put" [(Q1, Var 10), (Q2, Var 11), (Q1, b)]

variable {B : Book} [Whole B]

theorem mk_ctor : mk B (ctor k fs) = qCtor k (fs.map (mk B)) := by
  unfold ctor qCtor
  rw [mk_Tup]; congr 1
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.foldr, List.map, mk_Tup, ih]

theorem form_name_eq {j k : String} : ⟪"Name.is__eq" Q1 (mk B (Form.name j)) Q1 (mk B (Form.name k))⟫ = mk B (Form.bool (decide (j = k))) := by
  refine bytes_is_eq_q.trans ?_
  congr 2; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun h => name_inj (congrArg bytes h), fun h => by rw [h]⟩

theorem form_has {ks : List String} {k : String} : ⟪"Names.has" Q1 (mk B (namesT' ks)) Q2 (mk B (Form.name k))⟫ = mk B (Form.bool (decide (k ∈ ks))) := by
  obtain ⟨nm, _, hn⟩ := name_all (k :: ks)
  have e : namesF nm ks = namesT' ks := congrArg list (List.map_congr_left fun j hj => nameF_utf nm (hn j (.tail _ hj)))
  have := names_has_q (B := B) nm (ks := ks) (k := k)
  rw [e, nameF_utf nm (hn k (.head _))] at this
  simpa using this

-- the calls with a lambda for what comes after
theorem count_q : ∀ {ds : List Def} {k : String}, ⟪"Defs.count" Q1 (mk B (Form.defs ds)) Q2 (mk B (Form.name k))⟫ = mk B (Form.nat (ds.countP (·.k == k)))
  | [], k => count.Nil (mk B (Form.name k))
  | o :: ds, k => by
    refine (count.Con (mk B (Form.defs ds)) (mk B (Form.name k)) (mk B (Form.name o.k)) (mk B (Form.term o.T)) (mk B (Form.term o.v)) (mk B (Form.bool o.o))).trans ?_
    rw [form_name_eq, count_q, List.countP_cons]
    by_cases h : o.k = k
    · simp only [h, decide_true, beq_self_eq_true, ite_true]; exact count_if.True _
    · simp only [h, decide_false, beq_iff_eq, ite_false]; exact count_if.False _

theorem add_def_q : ∀ {ds : List Def} {d : Def}, ⟪"Defs.add" Q1 (mk B (Form.defs ds)) Q1 (mk B (Form.defn d))⟫ = mk B (Form.defs (ds ++ [d]))
  | [], d => add.Nil (mk B (Form.defn d))
  | o :: ds, d => by
    refine (add.Con (mk B (Form.defn o)) (mk B (Form.defs ds)) (mk B (Form.defn d))).trans ?_
    rw [add_def_q]; rfl

theorem swap_q : ∀ {ds : List Def} {d : Def}, ⟪"Defs.swap" Q1 (mk B (Form.defs ds)) Q2 (mk B (Form.defn d))⟫ = mk B (Form.defs (swapDef d ds))
  | [], d => swap.Nil (mk B (Form.name d.k)) (mk B (Form.term d.T)) (mk B (Form.term d.v)) (mk B (Form.bool d.o))
  | o :: ds, d => by
    refine (swap.Con (mk B (Form.defs ds)) (mk B (Form.name d.k)) (mk B (Form.term d.T)) (mk B (Form.term d.v)) (mk B (Form.bool d.o))
      (mk B (Form.name o.k)) (mk B (Form.term o.T)) (mk B (Form.term o.v)) (mk B (Form.bool o.o))).trans ?_
    rw [form_name_eq]
    by_cases h : o.k = d.k
    · simp only [h, decide_true, swapDef, ite_true]; exact put_if.True _ _ _ _
    · simp only [h, decide_false, swapDef, ite_false]
      refine (put_if.False _ _ _ _).trans ?_
      rw [den_beta]
      exact congrArg (fun x => qCtor "Con" [mk B (Form.defn o), x]) (swap_q (ds := ds) (d := d))

theorem nat_gt_q : ⟪"Nat.is__gt" Q1 (mk B (Form.nat a)) Q1 (mk B (Form.nat b))⟫ = mk B (Form.bool (decide (b < a))) := by
  refine (nat_gt.all _ _).trans ?_
  rw [nat_cmp_q]
  have : ⟪"Cmp.is__gt" Q1 (mk B (cmpF (compare a b)))⟫ = mk B (Form.bool (compare a b == .gt)) := by
    cases compare a b
    · exact cmp_gt.LT
    · exact cmp_gt.EQ
    · exact cmp_gt.GT
  rw [this]; congr 2; rw [Bool.eq_iff_iff]; simp [Nat.compare_eq_gt]

theorem put_q {ds : List Def} {d : Def} : ⟪"Defs.put" Q2 (mk B (Form.defs ds)) Q2 (mk B (Form.defn d))⟫ = mk B (Form.defs (putDef d ds)) := by
  refine (put.all (mk B (Form.defs ds)) (mk B (Form.name d.k)) (mk B (Form.term d.T)) (mk B (Form.term d.v)) (mk B (Form.bool d.o))).trans ?_
  rw [count_q]
  unfold putDef
  generalize ds.countP (·.k == d.k) = n
  refine (congrArg (fun x => ⟪"Defs.put.at" Q1 x Q1 (mk B (Form.defs ds)) Q1 (mk B (Form.defn d))⟫) (nat_gt_q (a := n) (b := 1))).trans ?_
  by_cases h : 1 < n
  · rw [ite_eq_left h, decide_eq_true h]; exact (put_at.True _ _).trans add_def_q
  · rw [ite_eq_right h, decide_eq_false h]; exact (put_at.False _ _).trans swap_q

theorem before_q : ∀ {ds : List Def} {d : Def} {k : String},
    ⟪"Defs.before" Q1 (mk B (Form.defs ds)) Q2 (mk B (Form.defn d)) Q2 (mk B (Form.name k))⟫ = mk B (Form.defs (beforeDef d k ds))
  | [], d, k => before'.Nil _ _
  | o :: ds, d, k => by
    refine (before'.Con (mk B (Form.defs ds)) (mk B (Form.defn d)) (mk B (Form.name k))
      (mk B (Form.name o.k)) (mk B (Form.term o.T)) (mk B (Form.term o.v)) (mk B (Form.bool o.o))).trans ?_
    rw [form_name_eq]
    by_cases h : o.k = k
    · rw [beforeDef, ite_eq_left h, decide_eq_true h]; exact before_if.True (mk B (Form.defn d)) (mk B (Form.defn o)) _ (mk B (Form.defs ds))
    · rw [beforeDef, ite_eq_right h, decide_eq_false h]
      refine (before_if.False _ _ _ _).trans ?_
      rw [den_beta]
      exact congrArg (fun x => qCtor "Con" [mk B (Form.defn o), x]) (before_q (ds := ds) (d := d) (k := k))

theorem insert_q {ds : List Def} {d : Def} {k : String} :
    ⟪"Defs.insert" Q1 (mk B (Form.nat (ds.countP (·.k == d.k)))) Q1 (mk B (Form.defs ds)) Q1 (mk B (Form.defn d)) Q1 (mk B (Form.name k))⟫ =
      mk B (Form.defs ((Edit.before d k o).defs ds)) := by
  unfold Edit.defs
  by_cases h : ds.countP (·.k == d.k) = 0
  · simp only [h, ite_true]; exact (insert'.Zero (mk B (Form.defs ds)) (mk B (Form.defn d)) (mk B (Form.name k))).trans before_q
  · simp only [h, ite_false]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hn]; exact (insert'.Succ (mk B (Form.nat n)) (mk B (Form.defs ds)) (mk B (Form.defn d)) (mk B (Form.name k))).trans put_q

theorem drop_q : ∀ {ds : List Def} {k : String}, ⟪"Defs.drop" Q1 (mk B (Form.defs ds)) Q2 (mk B (namesT' [k]))⟫ = mk B (Form.defs (ds.filter (·.k ≠ k)))
  | [], k => drop'.Nil _
  | o :: ds, k => by
    refine (drop'.Con (mk B (Form.defs ds)) (mk B (namesT' [k])) (mk B (Form.name o.k)) (mk B (Form.term o.T)) (mk B (Form.term o.v)) (mk B (Form.bool o.o))).trans ?_
    rw [form_has, drop_q, List.filter_cons]
    by_cases h : o.k = k
    · simp only [h, List.mem_singleton, decide_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]; exact drop_if.True _ _
    · simp only [h, List.mem_singleton, decide_false, ne_eq, not_false_eq_true, decide_true, ite_true]; exact drop_if.False _ _

theorem names_drop_q : ∀ {ks : List String} {k : String}, ⟪"Names.drop" Q1 (mk B (namesT' ks)) Q2 (mk B (Form.name k))⟫ = mk B (namesT' (ks.filter (· ≠ k)))
  | [], k => names_drop.Nil _
  | j :: ks, k => by
    refine (names_drop.Con (mk B (Form.name j)) (mk B (namesT' ks)) (mk B (Form.name k))).trans ?_
    rw [form_name_eq, names_drop_q, List.filter_cons]
    by_cases h : j = k
    · simp only [h, decide_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]; exact names_drop_if.True _ _
    · simp only [h, decide_false, ne_eq, not_false_eq_true, decide_true, ite_true]; exact names_drop_if.False _ _

theorem names_append {A : Qt B} : ∀ {xs ys : List Term}, ⟪"List.append" Q0 (mk B (Lab "Q2")) Q0 A Q1 (mk B (list xs)) Q1 (mk B (list ys))⟫ = mk B (list (xs ++ ys))
  | [], ys => append.Nil _ _ _
  | x :: xs, ys => by
    refine (append.Con (mk B (Lab "Q2")) A (mk B x) (mk B (list xs)) (mk B (list ys))).trans ?_
    rw [names_append]; rfl

theorem names_put_q {ks : List String} {k : String} {o : Bool} :
    ⟪"Names.put" Q1 (mk B (namesT' ks)) Q2 (mk B (Form.name k)) Q1 (mk B (Form.bool o))⟫ = mk B (namesT' (ks.filter (· ≠ k) ++ if o then [k] else [])) := by
  cases o with
  | true =>
    refine (names_put.True (mk B (namesT' ks)) (mk B (Form.name k))).trans ?_
    rw [names_drop_q]
    refine (names_append (ys := [Form.name k])).trans ?_
    simp [namesT']
  | false =>
    refine (names_put.False (mk B (namesT' ks)) (mk B (Form.name k))).trans ?_
    rw [names_drop_q]; simp

-- the change that an edit is
def changeF : Edit → Term
  | .put d o => ctor "Change.put" [Form.defn d, Form.bool o]
  | .before d k o => ctor "Change.before" [Form.defn d, Form.name k, Form.bool o]
  | .drop k => ctor "Change.drop" [Form.name k]

theorem change_q {e : Edit} : ⟪"Instance.change" Q1 (mk B (instF ds hs)) Q1 (mk B (changeF e))⟫ = mk B (instF (e.defs ds) (e.holes hs)) := by
  have c {x x' y y' : Qt B} (h1 : x = x') (h2 : y = y') : qCtor "Instance" [x, y] = qCtor "Instance" [x', y'] := by rw [h1, h2]
  cases e with
  | put d o =>
    exact (change.put (mk B (Form.defs ds)) (mk B (namesT' hs)) (mk B (Form.name d.k)) (mk B (Form.term d.T)) (mk B (Form.term d.v)) (mk B (Form.bool d.o)) (mk B (Form.bool o))).trans
      (c put_q names_put_q)
  | before d k o =>
    refine (change.before (mk B (Form.defs ds)) (mk B (namesT' hs)) (mk B (Form.name d.k)) (mk B (Form.term d.T)) (mk B (Form.term d.v)) (mk B (Form.bool d.o)) (mk B (Form.bool o)) (mk B (Form.name k))).trans ?_
    rw [count_q]
    exact c (insert_q (o := o)) names_put_q
  | drop k => exact (change.drop (mk B (Form.defs ds)) (mk B (namesT' hs)) (mk B (Form.name k))).trans (c drop_q names_drop_q)

end Sound
