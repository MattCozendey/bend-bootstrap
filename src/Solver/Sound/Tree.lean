import Solver.Sound.Live

-- Tree
-- ====
--
-- The rest of the live check: calls and their descent, live terms, and the case trees of the defs.

open Quan Term

set_option linter.unusedSimpArgs false

namespace Sound

variable (nm : Naming) {B : Book} [Code B] {ds : List Def}

-- Arguments
-- ---------

def argsF (xs : List Arg) : Term := list (xs.map fun a => ctor "Arg" [Form.quan a.1, termF nm a.2])

omit [Code B] in
theorem q_args0 : mk B (argsF nm []) = qTup Q1 (mk B (Lab "Nil")) (mk B (Lab "()")) := rfl
omit [Code B] in
theorem q_args : mk B (argsF nm ((q, x) :: xs)) = qTup Q1 (mk B (Lab "Con")) (qTup Q1 (qTup Q1 (mk B (Lab "Arg")) (qTup Q1 (mk B (Form.quan q))
  (qTup Q1 (mk B (termF nm x)) (mk B (Lab "()"))))) (qTup Q1 (mk B (argsF nm xs)) (mk B (Lab "()")))) := rfl

reds! walked_cmp := eachW fun w => cl "Walked.cmp" [(Q1, w)]
reds! pat_cmp ["Pat.walk", "Walked.cmp"] := [("all", cl "Pat.cmp" [(Q1, Var 0), (Q1, Var 1), (Q1, Var 2), (Q1, Var 3), (Q1, Var 4)])]
reds! cols_at := [("Nil", cl "Cols.at" [(Q1, ctor "Nil" []), (Q1, Var 0)]), ("Zero", cl "Cols.at" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Zero" [])]),
  ("Succ", cl "Cols.at" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Succ" [Var 2])])]
reds! cmp_of := ([("None", ctor "None" []), ("False", ctor "Some" [Form.bool false]), ("True", ctor "Some" [Form.bool true])] : List (String × _root_.Term)).flatMap fun c =>
  Forms.bool.map fun b => (c.1 ++ "_" ++ b.1, cl "Arg.cmp.of" [(Q1, c.2), (Q1, ctor b.1 []), (Q1, Var 10)])
reds! arg_cmp ["Arg.cmp.of", "Cols.at", "Quan.live", "Pat.cmp", "Guard.pat"] :=
  [("all", cl "Arg.cmp" [(Q2, gv), (Q2, Var 1), (Q1, ctor "Arg" [Var 2, Var 3])])]
reds! pick_o := each Forms.cmp fun o => cl "Arg.descend.pick" [(Q1, o), (Q1, Var 10)]
reds! descend' ["Arg.descend.pick", "Arg.cmp"] := each Forms.list fun o => cl "Arg.descend" [(Q1, o), (Q2, Var 10), (Q2, Var 11)]
reds! index_if := [("True", cl "Book.index.if" [(Q1, Form.bool true), (Q1, Var 0)]), ("Some", cl "Book.index.if" [(Q1, Form.bool false), (Q1, ctor "Some" [Var 0])]),
  ("None", cl "Book.index.if" [(Q1, Form.bool false), (Q1, ctor "None" [])])]
reds! index' ["Name.is__eq", "Book.index.if"] := [("Nil", cl "Book.index" [(Q1, ctor "Nil" []), (Q2, Var 0)]),
  ("Con", cl "Book.index" [(Q1, ctor "Con" [ctor "Def" [Var 0, Var 1, Var 2, Var 3], Var 4]), (Q2, Var 10)])]
reds! own' ["Cmp.is__lt"] := each Forms.bool fun b => cl "Term.called.own" [(Q1, b), (Q1, Var 10)]
reds! called_at ["Bool.or__else", "Nat.is__lt", "Nat.is__eq", "Term.called.own"] := each Forms.maybe fun b => cl "Term.called.at" [(Q1, b), (Q2, Var 10), (Q1, Var 11)]
reds! called_head ["Term.called.at", "Book.index", "Arg.descend"] := each Forms.term fun t => cl "Term.called.head" [(Q1, t), (Q1, Var 10), (Q2, gv)]
reds! called' ["Term.called.head", "Term.head", "Term.args"] := [("all", cl "Term.called" [(Q1, Var 0), (Q2, Var 1)])]
reds! head' := each Forms.term fun t => cl "Term.head" [(Q1, t)]
reds! args' := each Forms.term fun t => cl "Term.args" [(Q1, t), (Q1, Var 10)]
reds! takes' := each Forms.term fun t => cl "Term.takes" [(Q1, t)]


theorem or_else_q {x : Qt B} : ⟪"Bool.or__else" Q1 (mk B (Form.bool b)) Q1 x⟫ = if b then mk B (Form.bool true) else qApp Q1 x (U B) := by
  cases b
  · exact or_else.False x
  · exact or_else.True x

theorem walked_cmp_q : ⟪"Walked.cmp" Q1 (mk B (wcmpF o))⟫ = mk B (cmpF o) := by
  cases o
  · exact walked_cmp.lt
  · exact walked_cmp.eq
  · exact walked_cmp.gt

theorem pat_cmp_q {g : Guard} : ⟪"Pat.cmp" Q1 (mk B (patF p)) Q1 (mk B (guardF nm ds g)) Q1 (mk B (Form.nat j)) Q1 (mk B (pathF π)) Q1 (mk B (termF nm x))⟫ =
    mk B (cmpF (Pat.cmp g j p π x)) := by
  refine (pat_cmp.all _ _ _ _ _).trans ?_
  exact (congrArg (qApp Q1 _) ((walk_q nm (ds := ds) (g := g) (j := j) p).1 π x)).trans walked_cmp_q

theorem cols_at_q : ∀ {cs : List Bool} {j : Nat}, ⟪"Cols.at" Q1 (mk B (colsF cs)) Q1 (mk B (Form.nat j))⟫ = mk B (Form.maybe Form.bool cs[j]?)
  | [], v => by red [cols_at.Nil]; rfl
  | t :: ts, 0 => by red [cols_at.Zero]; rfl
  | t :: ts, v + 1 => by red [cols_at.Succ, cols_at_q]; rfl

theorem cmp_of_q {x : Qt B} {o : Option Bool} : ⟪"Arg.cmp.of" Q1 (mk B (Form.maybe Form.bool o)) Q1 (mk B (Form.bool l)) Q1 x⟫ =
    if o != some l then mk B (cmpF .gt) else if l then qApp Q1 x (U B) else mk B (cmpF .eq) := by
  rcases o with _ | (_ | _) <;> cases l
  · exact cmp_of.None_False x
  · exact cmp_of.None_True x
  · exact cmp_of.False_False x
  · exact cmp_of.False_True x
  · exact cmp_of.True_False x
  · exact cmp_of.True_True x

theorem arg_cmp_q {g : Guard} : ⟪"Arg.cmp" Q2 (mk B (guardF nm ds g)) Q2 (mk B (Form.nat j)) Q1 (mk B (ctor "Arg" [Form.quan q, termF nm x]))⟫ =
    mk B (cmpF (Arg.cmp g j (q, x))) := by
  refine (arg_cmp.all (mk B (Form.nat j)) (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (defsF nm ds)) (mk B (Form.nat g.self)) (mk B (colsF g.cols))
    (mk B (tagsF g.tags)) (mk B (hitsF nm g.hits))).trans ?_
  rw [cols_at_q, quan_live_q, cmp_of_q, Arg.cmp]
  have h : ⟪"Guard.pat" Q1 (mk B (guardF nm ds g)) Q2 (mk B (Form.nat j))⟫ = mk B (patF (g.pat j)) := gpat_q nm
  have h2 := pat_cmp_q nm (B := B) (ds := ds) (g := g) (j := j) (p := g.pat j) (π := []) (x := x)
  rw [← h] at h2
  split
  · rfl
  · split
    · rw [den_beta]; exact h2
    · rfl

theorem pick_q {x : Qt B} : ⟪"Arg.descend.pick" Q1 (mk B (cmpF o)) Q1 x⟫ = if o = .eq then qApp Q1 x (U B) else mk B (cmpF o) := by
  cases o
  · exact pick_o.LT x
  · exact pick_o.EQ x
  · exact pick_o.GT x

theorem descend_q {g : Guard} : ∀ {xs : List Arg} {j : Nat}, ⟪"Arg.descend" Q1 (mk B (argsF nm xs)) Q2 (mk B (guardF nm ds g)) Q2 (mk B (Form.nat j))⟫ =
    mk B (cmpF (Arg.descend g j xs))
  | [], j => descend'.Nil _ _
  | (q, x) :: xs, j => by
    have ih : ⟪"Arg.descend" Q1 (mk B (argsF nm xs)) Q2 (mk B (guardF nm ds g)) Q2 (mk B (Form.nat (j + 1)))⟫ = _ := descend_q
    refine (descend'.Con (mk B (ctor "Arg" [Form.quan q, termF nm x])) (mk B (argsF nm xs)) (mk B (guardF nm ds g)) (mk B (Form.nat j))).trans ?_
    rw [arg_cmp_q, pick_q, den_beta, Arg.descend]
    cases h : Arg.cmp g j (q, x)
    · rfl
    · exact ih
    · rfl


-- Calls
-- -----

-- the call of a function of terms, reduced by its equations NAME
open Lean in
macro "trw " n:ident : tactic => do
  let ts ← #["Var", "Ref", "Ann", "Let", "Typ", "Min", "All", "Lam", "App", "Sig", "Tup", "Prj", "Enu", "Lab", "Mat", "Efq", "Eql", "Rfl", "Rwt"].mapM fun c =>
    `(tactic| rw [$(mkIdent (.str n.getId ("Term." ++ c))):ident])
  `(tactic| (simp only [termF, ctor, List.foldr, mk_Tup]; first $[| $ts:tactic]*))

theorem index_if_q {o : Option Nat} : ⟪"Book.index.if" Q1 (mk B (Form.bool b)) Q1 (mk B (Form.maybe Form.nat o))⟫ =
    mk B (Form.maybe Form.nat (if b then some 0 else o.map (· + 1))) := by
  cases b
  · cases o
    · exact index_if.None
    · exact index_if.Some (mk B (Form.nat _))
  · exact index_if.True _

theorem index_q : ⟪"Book.index" Q1 (mk B (defsF nm ds)) Q2 (mk B (nameF nm k))⟫ = mk B (Form.maybe Form.nat (Book.index (Book.of ds) k)) := by
  rw [index_find]
  show _ = mk B (Form.maybe Form.nat (ds.findIdx? (·.k == k)))
  induction ds with
  | nil => have := index'.Nil (mk B (nameF nm k)); exact this
  | cons d ds ih =>
    refine (index'.Con (mk B (nameF nm d.k)) (mk B (termF nm d.T)) (mk B (termF nm d.v)) (mk B (Form.bool d.o)) (mk B (defsF nm ds)) (mk B (nameF nm k))).trans ?_
    rw [ih, name_is_eq_q, index_if_q, List.findIdx?_cons]
    by_cases h : d.k = k <;> simp [h]

theorem head_q : ⟪"Term.head" Q1 (mk B (termF nm t))⟫ = mk B (termF nm (Term.unspine t xs).1) := by
  induction t generalizing xs <;> trw head'
  case App ih _ => exact ih
  all_goals rfl

theorem spine_q : ⟪"Term.args" Q1 (mk B (termF nm t)) Q1 (mk B (argsF nm xs))⟫ = mk B (argsF nm (Term.unspine t xs).2) := by
  induction t generalizing xs <;> trw args'
  case App q f x ih _ => exact ih (xs := (q, x) :: xs)
  all_goals rfl

theorem takes_q : ⟪"Term.takes" Q1 (mk B (termF nm t))⟫ = mk B (Form.bool (Term.takes t)) := by
  cases t <;> trw takes' <;> rfl

theorem own_q {x : Qt B} : ⟪"Term.called.own" Q1 (mk B (Form.bool b)) Q1 x⟫ = if b then ⟪"Cmp.is__lt" Q1 (qApp Q1 x (U B))⟫ else mk B (Form.bool false) := by
  cases b
  · exact own'.False x
  · exact own'.True x

theorem called_q {g : Guard} (hg : g.book = Book.of ds) : ⟪"Term.called" Q1 (mk B (guardF nm ds g)) Q2 (mk B (termF nm t))⟫ = mk B (Form.bool (Term.called g t)) := by
  refine (called'.all _ _).trans ?_
  have h2 : ⟪"Term.args" Q1 (mk B (termF nm t)) Q1 (qTup Q1 (mk B (Lab "Nil")) (mk B (Lab "()")))⟫ = _ := spine_q nm (xs := [])
  rw [h2, head_q nm (xs := [])]
  unfold Term.called
  generalize Term.unspine t [] = u
  obtain ⟨h, xs⟩ := u
  cases h
  case Ref k =>
    refine (called_head.«Term.Ref» (mk B (nameF nm k)) (mk B (argsF nm xs)) (mk B (defsF nm ds)) (mk B (Form.nat g.self)) (mk B (colsF g.cols))
      (mk B (tagsF g.tags)) (mk B (hitsF nm g.hits))).trans ?_
    rw [index_q]; simp only [hg]
    generalize Book.index (Book.of ds) k = o
    cases o with
    | none => exact called_at.None (B := B) _ _
    | some i =>
      refine (called_at.Some (mk B (Form.nat i)) (mk B (Form.nat g.self)) _).trans ?_
      rw [nat_lt_q, or_else_q, den_beta]
      have D : ⟪"Arg.descend" Q1 (mk B (argsF nm xs)) Q2 (mk B (guardF nm ds g)) Q2 (mk B (Form.nat 0))⟫ = _ := descend_q nm
      by_cases h : i < g.self
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ite_false, Bool.false_or]
        simp only [den_app, den_tup, den_ref, den_lab, den_zero, den_succ, nat_eq_q, own_q, den_beta]
        by_cases h : i = g.self
        · simp only [h, decide_true, ite_true, beq_self_eq_true, Bool.true_and]
          exact (congrArg (qApp Q1 _) D).trans cmp_is_lt_q
        · simp [h, beq_eq_false_iff_ne.2 h]
  all_goals (rw [q_guard]; trw called_head; rfl)

reds! node1 ["Term.takes", "Term.head"] := each Forms.term fun t => cl "Term.node" [(Q1, ctor "Term.App" [Var 10, Var 11, t])]
reds! node2 ["Term.takes", "Term.head"] := each (Forms.term.filter (·.1 != "Term.App")) fun t => cl "Term.node" [(Q1, t)]

theorem node_q : ⟪"Term.node" Q1 (mk B (termF nm t))⟫ = mk B (Form.bool (Term.node t)) := by
  cases t
  case App q f x =>
    cases x <;> trw node1
    case Var => rw [head_q nm (xs := []), takes_q]; rfl
    all_goals (try red [takes'.«Term.App»]) <;> rfl
  all_goals
    simp only [termF, ctor, List.foldr, mk_Tup]
    first
    | rw [node2.«Term.Var»] | rw [node2.«Term.Ref»] | rw [node2.«Term.Ann»] | rw [node2.«Term.Let»] | rw [node2.«Term.Typ»]
    | rw [node2.«Term.Min»] | rw [node2.«Term.All»] | rw [node2.«Term.Lam»] | rw [node2.«Term.Sig»]
    | rw [node2.«Term.Tup»] | rw [node2.«Term.Prj»] | rw [node2.«Term.Enu»] | rw [node2.«Term.Lab»] | rw [node2.«Term.Mat»]
    | rw [node2.«Term.Efq»] | rw [node2.«Term.Eql»] | rw [node2.«Term.Rfl»] | rw [node2.«Term.Rwt»]
    first
    | rw [takes'.«Term.Var»] | rw [takes'.«Term.Ref»] | rw [takes'.«Term.Ann»] | rw [takes'.«Term.Let»] | rw [takes'.«Term.Typ»]
    | rw [takes'.«Term.Min»] | rw [takes'.«Term.All»] | rw [takes'.«Term.Lam»] | rw [takes'.«Term.Sig»]
    | rw [takes'.«Term.Tup»] | rw [takes'.«Term.Prj»] | rw [takes'.«Term.Enu»] | rw [takes'.«Term.Lab»] | rw [takes'.«Term.Mat»]
    | rw [takes'.«Term.Efq»] | rw [takes'.«Term.Eql»] | rw [takes'.«Term.Rfl»] | rw [takes'.«Term.Rwt»]
    rfl

-- Guards
-- ------

reds! bind' := [("all", cl "Guard.bind" [(Q1, gv), (Q1, Var 0)])]
reds! cols_add := each Forms.list fun t => cl "Cols.add" [(Q1, t), (Q1, Var 10)]
reds! list_len := each Forms.list fun t => cl "List.length" [(Q0, Lab "Q2"), (Q0, Var 11), (Q1, t)]
reds! next' ["List.length", "Cols.add"] := each Forms.list fun t => cl "Guard.next" [(Q1, gv), (Q1, t), (Q1, Var 10)]
reds! field' := [("None", cl "Piece.field" [(Q1, ctor "None" []), (Q1, Var 0)]), ("Some", cl "Piece.field" [(Q1, ctor "Some" [ctor "Piece" [Var 2, Var 3]]), (Q1, Var 0)])]
reds! hit' := [("None", cl "Guard.hit" [(Q1, gv), (Q1, ctor "None" []), (Q1, Var 0)]), ("Some", cl "Guard.hit" [(Q1, gv), (Q1, ctor "Some" [ctor "Piece" [Var 2, Var 3]]), (Q1, Var 0)])]
def nx : _root_.Term := ctor "Next" [Var 0, Var 1, Var 2]
reds! next_ := [("tag", cl "Next.tag" [(Q1, nx)]), ("guard", cl "Next.guard" [(Q1, nx)]), ("rest", cl "Next.rest" [(Q1, nx)]), ("tags", cl "Guard.tags" [(Q1, gv)])]
reds! tree_app := each Forms.bool fun t => cl "Term.tree.app" [(Q1, t), (Q1, Var 10), (Q1, Var 11)]
reds! live' ["Bool.or__else", "Bool.and", "Bool.not", "Quan.live", "Quan.allows", "Guard.bind", "Term.uses", "Term.called"] :=
  each Forms.term fun t => cl "Term.live" [(Q1, t), (Q2, Var 10), (Q1, Var 11)]
reds! tree' ["Bool.and", "Quan.live", "Quan.allows", "Guard.next", "Guard.hit", "Piece.field", "Next.tag", "Next.rest", "Next.guard", "Guard.bind", "Term.uses", "Term.live", "Term.tree.app", "Term.node", "Tags.at", "Guard.tags"] :=
  each (Forms.term.filter (·.1 != "Term.App")) fun t => cl "Term.tree" [(Q1, t), (Q2, Var 10), (Q2, Var 11)]
reds! treeA ["Bool.and", "Quan.live", "Quan.allows", "Guard.next", "Guard.hit", "Piece.field", "Next.tag", "Next.rest", "Next.guard", "Guard.bind", "Term.uses", "Term.live", "Term.tree.app", "Term.node", "Tags.at", "Guard.tags"] :=
  each Forms.term fun t => cl "Term.tree" [(Q1, ctor "Term.App" [Var 12, Var 13, t]), (Q2, Var 10), (Q2, Var 11)]

omit [Code B] in
theorem den_let {l : List (Qt B)} : den l (Let q v f) = den (den l v :: l) f := by
  conv => rhs; rw [den_eq (t := v)]
  rw [den_eq, den_cons, ← env_cons]
  exact mk_eq.2 (pconv (.unlet par_refl par_refl))

def nextF (n : Tag × Guard × List Tag) : Term := ctor "Next" [tagF n.1, guardF nm ds n.2.1, tagsF n.2.2]

theorem bind_q {g : Guard} : ⟪"Guard.bind" Q1 (mk B (guardF nm ds g)) Q1 (mk B (tagF p))⟫ = mk B (guardF nm ds (Guard.bind g p)) :=
  bind'.all (mk B (tagF p)) (mk B (defsF nm ds)) (mk B (Form.nat g.self)) (mk B (colsF g.cols)) (mk B (tagsF g.tags)) (mk B (hitsF nm g.hits))

theorem cols_add_q : ∀ {cs : List Bool}, ⟪"Cols.add" Q1 (mk B (colsF cs)) Q1 (mk B (Form.bool l))⟫ = mk B (colsF (cs ++ [l]))
  | [] => cols_add.Nil (mk B (Form.bool l))
  | c :: cs => (cols_add.Con (mk B (Form.bool c)) (mk B (colsF cs)) (mk B (Form.bool l))).trans
    (congrArg (fun x => qTup Q1 (mk B (Lab "Con")) (qTup Q1 (mk B (Form.bool c)) (qTup Q1 x (mk B (Lab "()"))))) cols_add_q)

theorem cols_len_q {A : Qt B} : ∀ {cs : List Bool}, ⟪"List.length" Q0 (mk B (Lab "Q2")) Q0 A Q1 (mk B (colsF cs))⟫ = mk B (Form.nat cs.length)
  | [] => list_len.Nil A
  | c :: cs => (list_len.Con (mk B (Form.bool c)) (mk B (colsF cs)) A).trans
    (congrArg (fun x => qTup Q1 (mk B (Lab "Succ")) (qTup Q1 x (mk B (Lab "()")))) cols_len_q)

theorem next_q {g : Guard} : ⟪"Guard.next" Q1 (mk B (guardF nm ds g)) Q1 (mk B (tagsF ps)) Q1 (mk B (Form.bool l))⟫ = mk B (nextF nm (ds := ds) (Guard.next g ps l)) := by
  cases ps with
  | nil =>
    refine (next'.Nil (mk B (Form.bool l)) (mk B (defsF nm ds)) (mk B (Form.nat g.self)) (mk B (colsF g.cols)) (mk B (tagsF g.tags)) (mk B (hitsF nm g.hits))).trans ?_
    rw [cols_add_q, cols_len_q]; rfl
  | cons p ps =>
    exact next'.Con (mk B (tagF p)) (mk B (tagsF ps)) (mk B (Form.bool l)) (mk B (defsF nm ds)) (mk B (Form.nat g.self)) (mk B (colsF g.cols)) (mk B (tagsF g.tags)) (mk B (hitsF nm g.hits))

theorem next_tag_q {n} : ⟪"Next.tag" Q1 (mk B (nextF nm (ds := ds) n))⟫ = mk B (tagF n.1) :=
  next_.tag (mk B (tagF n.1)) (mk B (guardF nm ds n.2.1)) (mk B (tagsF n.2.2))
theorem next_guard_q {n} : ⟪"Next.guard" Q1 (mk B (nextF nm (ds := ds) n))⟫ = mk B (guardF nm ds n.2.1) :=
  next_.guard (mk B (tagF n.1)) (mk B (guardF nm ds n.2.1)) (mk B (tagsF n.2.2))
theorem next_rest_q {n} : ⟪"Next.rest" Q1 (mk B (nextF nm (ds := ds) n))⟫ = mk B (tagsF n.2.2) :=
  next_.rest (mk B (tagF n.1)) (mk B (guardF nm ds n.2.1)) (mk B (tagsF n.2.2))
theorem tags_q {g : Guard} : ⟪"Guard.tags" Q1 (mk B (guardF nm ds g))⟫ = mk B (tagsF g.tags) :=
  next_.tags (mk B (defsF nm ds)) (mk B (Form.nat g.self)) (mk B (colsF g.cols)) (mk B (tagsF g.tags)) (mk B (hitsF nm g.hits))

theorem field_q {p : Tag} : ⟪"Piece.field" Q1 (mk B (tagF p)) Q1 (mk B (Form.bool b))⟫ = mk B (tagF (p.map fun (j, π) => (j, b :: π))) := by
  rcases p with _ | ⟨j, π⟩
  · exact field'.None (mk B (Form.bool b))
  · exact field'.Some (mk B (Form.bool b)) (mk B (Form.nat j)) (mk B (pathF π))

def hitG (g : Guard) (p : Tag) (k : String) : Guard := { g with hits := p.toList.map (·, k) ++ g.hits }

theorem hit_q {g : Guard} {p : Tag} : ⟪"Guard.hit" Q1 (mk B (guardF nm ds g)) Q1 (mk B (tagF p)) Q1 (mk B (nameF nm k))⟫ = mk B (guardF nm ds (hitG g p k)) := by
  rcases p with _ | ⟨j, π⟩
  · exact hit'.None (mk B (nameF nm k)) (mk B (defsF nm ds)) (mk B (Form.nat g.self)) (mk B (colsF g.cols)) (mk B (tagsF g.tags)) (mk B (hitsF nm g.hits))
  · exact hit'.Some (mk B (nameF nm k)) (mk B (Form.nat j)) (mk B (pathF π)) (mk B (defsF nm ds)) (mk B (Form.nat g.self)) (mk B (colsF g.cols)) (mk B (tagsF g.tags)) (mk B (hitsF nm g.hits))

theorem next_book : (Guard.next g ps l).2.1.book = g.book := by cases ps <;> rfl

-- Live
-- ----

theorem or_else_d {l : List (Qt B)} {f : Term} (b c : Bool) (h : den (U B :: l) f = mk B (Form.bool c)) :
    ⟪"Bool.or__else" Q1 (mk B (Form.bool b)) Q1 (den l (Lam p f))⟫ = mk B (Form.bool (b || c)) := by
  rw [or_else_q, den_beta, h]; cases b <;> rfl

theorem uses0_q : ⟪"Term.uses" Q1 (mk B (termF nm f)) Q2 (qTup Q1 (mk B (Lab "Zero")) (mk B (Lab "()")))⟫ = mk B (Form.nat (uses f 0)) :=
  uses_q nm (i := 0)
theorem bind0_q {g : Guard} : ⟪"Guard.bind" Q1 (mk B (guardF nm ds g)) Q1 (qTup Q1 (mk B (Lab "None")) (mk B (Lab "()")))⟫ = mk B (guardF nm ds (Guard.bind g none)) :=
  bind_q nm (p := none)

theorem live_q : ∀ {t : Term} {g : Guard} {top : Bool}, g.book = Book.of ds →
    ⟪"Term.live" Q1 (mk B (termF nm t)) Q2 (mk B (guardF nm ds g)) Q1 (mk B (Form.bool top))⟫ = mk B (Form.bool (Term.live g top t))
  | App q f x, g, top, hg => by
    refine (live'.«Term.App» (mk B (Form.quan q)) (mk B (termF nm f)) (mk B (termF nm x)) (mk B (guardF nm ds g)) (mk B (Form.bool top))).trans ?_
    rw [quan_live_q, not_q, not_q, or_else_d (!top) (Term.called g (App q f x)) ?_,
      or_else_d (!q.live) (Term.live g true x) ?_, ← q_false, live_q (t := f) (top := false) hg, and_q, and_q]
    all_goals first | rfl | exact called_q nm hg (t := App q f x) | exact live_q (t := x) (top := true) hg
  | Ref k, g, top, hg => by
    refine (live'.«Term.Ref» (mk B (nameF nm k)) (mk B (guardF nm ds g)) (mk B (Form.bool top))).trans ?_
    rw [not_q, or_else_d (!top) (Term.called g (Ref k)) ?_]
    all_goals first | rfl | exact called_q nm hg (t := Ref k)
  | Ann x T, g, top, hg =>
    (live'.«Term.Ann» (mk B (termF nm x)) (mk B (termF nm T)) (mk B (guardF nm ds g)) (mk B (Form.bool top))).trans (live_q (t := x) (top := true) hg)
  | Let q v f, g, top, hg => by
    refine (live'.«Term.Let» (mk B (Form.quan q)) (mk B (termF nm v)) (mk B (termF nm f)) (mk B (guardF nm ds g)) (mk B (Form.bool top))).trans ?_
    rw [uses0_q, allows_q, quan_live_q, not_q, or_else_d (!q.live) (Term.live g true v) ?_, bind0_q, ← q_true,
      live_q (t := f) (top := true) (g := Guard.bind g none) hg, and_q, and_q]
    all_goals first | rfl | exact live_q (t := v) (top := true) hg
  | Lam q f, g, top, hg => by
    refine (live'.«Term.Lam» (mk B (Form.quan q)) (mk B (termF nm f)) (mk B (guardF nm ds g)) (mk B (Form.bool top))).trans ?_
    rw [uses0_q, allows_q, bind0_q, ← q_true, live_q (t := f) (top := true) (g := Guard.bind g none) hg, and_q]; rfl
  | Tup q a b, g, top, hg => by
    refine (live'.«Term.Tup» (mk B (Form.quan q)) (mk B (termF nm a)) (mk B (termF nm b)) (mk B (guardF nm ds g)) (mk B (Form.bool top))).trans ?_
    rw [quan_live_q, not_q, or_else_d (!q.live) (Term.live g true a) ?_, ← q_true, live_q (t := b) (top := true) hg, and_q]
    all_goals first | rfl | exact live_q (t := a) (top := true) hg
  | Prj h, g, top, hg =>
    (live'.«Term.Prj» (mk B (termF nm h)) (mk B (guardF nm ds g)) (mk B (Form.bool top))).trans (live_q (t := h) (top := true) hg)
  | Mat k h m, g, top, hg => by
    refine (live'.«Term.Mat» (mk B (nameF nm k)) (mk B (termF nm h)) (mk B (termF nm m)) (mk B (guardF nm ds g)) (mk B (Form.bool top))).trans ?_
    rw [← q_true, live_q (t := h) (top := true) hg, live_q (t := m) (top := true) hg, and_q]; rfl
  | Rwt e P f, g, top, hg => by
    refine (live'.«Term.Rwt» (mk B (termF nm e)) (mk B (termF nm P)) (mk B (termF nm f)) (mk B (guardF nm ds g)) (mk B (Form.bool top))).trans ?_
    rw [← q_true, live_q (t := e) (top := true) hg, live_q (t := f) (top := true) hg, and_q]; rfl
  | Term.Min a b, g, top, hg => by
    refine (live'.«Term.Min» (mk B (termF nm a)) (mk B (termF nm b)) (mk B (guardF nm ds g)) (mk B (Form.bool top))).trans ?_
    rw [← q_true, live_q (t := a) (top := true) hg, live_q (t := b) (top := true) hg, and_q]; rfl
  | Var i, g, top, hg => live'.«Term.Var» (mk B (Form.nat i)) (mk B (guardF nm ds g)) (mk B (Form.bool top))
  | Typ a, g, top, hg => live'.«Term.Typ» (mk B (termF nm a)) (mk B (guardF nm ds g)) (mk B (Form.bool top))
  | All q a b, g, top, hg => live'.«Term.All» (mk B (Form.quan q)) (mk B (termF nm a)) (mk B (termF nm b)) (mk B (guardF nm ds g)) (mk B (Form.bool top))
  | Sig q a b, g, top, hg => live'.«Term.Sig» (mk B (Form.quan q)) (mk B (termF nm a)) (mk B (termF nm b)) (mk B (guardF nm ds g)) (mk B (Form.bool top))
  | Enu ks, g, top, hg => live'.«Term.Enu» (mk B (namesF nm ks)) (mk B (guardF nm ds g)) (mk B (Form.bool top))
  | Lab k, g, top, hg => live'.«Term.Lab» (mk B (nameF nm k)) (mk B (guardF nm ds g)) (mk B (Form.bool top))
  | Efq, g, top, hg => live'.«Term.Efq» (mk B (guardF nm ds g)) (mk B (Form.bool top))
  | Eql a b c, g, top, hg => live'.«Term.Eql» (mk B (termF nm a)) (mk B (termF nm b)) (mk B (termF nm c)) (mk B (guardF nm ds g)) (mk B (Form.bool top))
  | Rfl, g, top, hg => live'.«Term.Rfl» (mk B (guardF nm ds g)) (mk B (Form.bool top))

-- Case trees
-- ----------

theorem tree_app_q {x y : Qt B} : ⟪"Term.tree.app" Q1 (mk B (Form.bool b)) Q1 x Q1 y⟫ = if b then qApp Q1 x (U B) else qApp Q1 y (U B) := by
  cases b
  · exact tree_app.False x y
  · exact tree_app.True x y

theorem tree_q : ∀ {t : Term} {g : Guard} {ps : List Tag}, g.book = Book.of ds →
    ⟪"Term.tree" Q1 (mk B (termF nm t)) Q2 (mk B (guardF nm ds g)) Q2 (mk B (tagsF ps))⟫ = mk B (Form.bool (Term.tree g ps t))
  | Lam q f, g, ps, hg => by
    refine (tree'.«Term.Lam» (mk B (Form.quan q)) (mk B (termF nm f)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans ?_
    simp only [den_let, den_app, den_tup, den_ref, den_lab, den_zero, den_succ, quan_live_q, next_q, next_tag_q, next_guard_q, next_rest_q, bind_q, uses0_q, allows_q]
    rw [tree_q (t := f) (g := Guard.bind (Guard.next g ps q.live).2.1 (Guard.next g ps q.live).1) (next_book.trans hg), and_q]; rfl
  | Prj h, g, ps, hg => by
    refine (tree'.«Term.Prj» (mk B (termF nm h)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans ?_
    simp only [den_let, den_app, den_tup, den_ref, den_lab, den_zero, den_succ, ← q_true, ← q_false, next_q, next_tag_q, next_guard_q, next_rest_q, field_q, ← q_tags]
    rw [tree_q (t := h) (g := (Guard.next g ps true).2.1) (next_book.trans hg)]; rfl
  | Mat k h m, g, ps, hg => by
    refine (tree'.«Term.Mat» (mk B (nameF nm k)) (mk B (termF nm h)) (mk B (termF nm m)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans ?_
    simp only [den_let, den_app, den_tup, den_ref, den_lab, den_zero, den_succ, ← q_true, ← q_false, next_q, next_tag_q, next_guard_q, next_rest_q, hit_q, ← q_tags]
    rw [tree_q (t := h) (g := hitG (Guard.next g ps true).2.1 (Guard.next g ps true).1 k) (next_book.trans hg),
      tree_q (t := m) (g := (Guard.next g ps true).2.1) (next_book.trans hg), and_q]; rfl
  | Efq, g, ps, hg => tree'.«Term.Efq» (mk B (guardF nm ds g)) (mk B (tagsF ps))
  | App q f (Var v), g, ps, hg => by
    refine (treeA.«Term.Var» (mk B (Form.nat v)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans ?_
    have N : ⟪"Term.node" Q1 (mk B (termF nm (App q f (Var v))))⟫ = _ := node_q nm
    refine (congrArg (fun y => qApp Q1 (qApp Q1 (qApp Q1 (mk B (Ref "Term.tree.app")) y) _) _) N).trans ?_
    rw [tree_app_q, den_beta, den_beta, Term.tree]
    split
    · simp only [den_app, den_tup, den_ref, den_lab, den_zero, den_succ, tags_q, tag_at_q, ← q_tags]
      exact tree_q (t := f) (ps := g.tags[v]?.join :: ps) hg
    · exact live_q nm (t := App q f (Var v)) (top := true) hg
  | App q f (Ref x), g, ps, hg =>
    (treeA.«Term.Ref» (mk B (nameF nm x)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Ref x)) (top := true) hg)
  | App q f (Ann x y), g, ps, hg =>
    (treeA.«Term.Ann» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Ann x y)) (top := true) hg)
  | App q f (Let x y z), g, ps, hg =>
    (treeA.«Term.Let» (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Let x y z)) (top := true) hg)
  | App q f (Typ x), g, ps, hg =>
    (treeA.«Term.Typ» (mk B (termF nm x)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Typ x)) (top := true) hg)
  | App q f (Term.Min x y), g, ps, hg =>
    (treeA.«Term.Min» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Term.Min x y)) (top := true) hg)
  | App q f (All x y z), g, ps, hg =>
    (treeA.«Term.All» (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (All x y z)) (top := true) hg)
  | App q f (Lam x y), g, ps, hg =>
    (treeA.«Term.Lam» (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Lam x y)) (top := true) hg)
  | App q f (App x y z), g, ps, hg =>
    (treeA.«Term.App» (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (App x y z)) (top := true) hg)
  | App q f (Sig x y z), g, ps, hg =>
    (treeA.«Term.Sig» (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Sig x y z)) (top := true) hg)
  | App q f (Tup x y z), g, ps, hg =>
    (treeA.«Term.Tup» (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Tup x y z)) (top := true) hg)
  | App q f (Prj x), g, ps, hg =>
    (treeA.«Term.Prj» (mk B (termF nm x)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Prj x)) (top := true) hg)
  | App q f (Enu x), g, ps, hg =>
    (treeA.«Term.Enu» (mk B (namesF nm x)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Enu x)) (top := true) hg)
  | App q f (Lab x), g, ps, hg =>
    (treeA.«Term.Lab» (mk B (nameF nm x)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Lab x)) (top := true) hg)
  | App q f (Mat x y z), g, ps, hg =>
    (treeA.«Term.Mat» (mk B (nameF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Mat x y z)) (top := true) hg)
  | App q f Efq, g, ps, hg =>
    (treeA.«Term.Efq»  (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f Efq) (top := true) hg)
  | App q f (Eql x y z), g, ps, hg =>
    (treeA.«Term.Eql» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Eql x y z)) (top := true) hg)
  | App q f Rfl, g, ps, hg =>
    (treeA.«Term.Rfl»  (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f Rfl) (top := true) hg)
  | App q f (Rwt x y z), g, ps, hg =>
    (treeA.«Term.Rwt» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps)) (mk B (Form.quan q)) (mk B (termF nm f))).trans (live_q nm (t := App q f (Rwt x y z)) (top := true) hg)
  | Var x, g, ps, hg =>
    (tree'.«Term.Var» (mk B (Form.nat x)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Var x) (top := true) hg)
  | Ref x, g, ps, hg =>
    (tree'.«Term.Ref» (mk B (nameF nm x)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Ref x) (top := true) hg)
  | Ann x y, g, ps, hg =>
    (tree'.«Term.Ann» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Ann x y) (top := true) hg)
  | Let x y z, g, ps, hg =>
    (tree'.«Term.Let» (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Let x y z) (top := true) hg)
  | Typ x, g, ps, hg =>
    (tree'.«Term.Typ» (mk B (termF nm x)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Typ x) (top := true) hg)
  | Term.Min x y, g, ps, hg =>
    (tree'.«Term.Min» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Term.Min x y) (top := true) hg)
  | All x y z, g, ps, hg =>
    (tree'.«Term.All» (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := All x y z) (top := true) hg)
  | Sig x y z, g, ps, hg =>
    (tree'.«Term.Sig» (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Sig x y z) (top := true) hg)
  | Tup x y z, g, ps, hg =>
    (tree'.«Term.Tup» (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Tup x y z) (top := true) hg)
  | Enu x, g, ps, hg =>
    (tree'.«Term.Enu» (mk B (namesF nm x)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Enu x) (top := true) hg)
  | Lab x, g, ps, hg =>
    (tree'.«Term.Lab» (mk B (nameF nm x)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Lab x) (top := true) hg)
  | Eql x y z, g, ps, hg =>
    (tree'.«Term.Eql» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Eql x y z) (top := true) hg)
  | Rfl, g, ps, hg =>
    (tree'.«Term.Rfl»  (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Rfl) (top := true) hg)
  | Rwt x y z, g, ps, hg =>
    (tree'.«Term.Rwt» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (guardF nm ds g)) (mk B (tagsF ps))).trans (live_q nm (t := Rwt x y z) (top := true) hg)

reds! is_live ["Term.tree"] := [("all", cl "Def.is__live" [(Q2, Var 0), (Q1, Var 1), (Q1, Var 2)])]

theorem is_live_q {i : Nat} {v : Term} : ⟪"Def.is__live" Q2 (mk B (defsF nm ds)) Q1 (mk B (Form.nat i)) Q1 (mk B (termF nm v))⟫ =
    mk B (Form.bool (Term.tree ⟨Book.of ds, i, [], [], []⟩ [] v)) :=
  (is_live.all (mk B (defsF nm ds)) (mk B (Form.nat i)) (mk B (termF nm v))).trans (tree_q nm (g := ⟨Book.of ds, i, [], [], []⟩) (ps := []) rfl)

end Sound
