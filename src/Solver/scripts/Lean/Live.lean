import Solver.scripts.Lean.Typing

-- Live
-- ====
--
-- Def.is_live of the Bend theory gives on data forms what the kernel's live check gives.

open Quan Term

set_option linter.unusedSimpArgs false

namespace Sound

-- Closures
-- --------

theorem den_beta {l : List (Qt B)} {x : Qt B} : qApp q (den l (Lam p f)) x = den (x :: l) f := by
  conv => lhs; rw [← mk_out x, den_eq]
  rw [← mk_App, ← mk_out x, den_cons, mk_out x, ← env_cons]
  exact mk_eq.2 (pconv (.beta par_refl par_refl))

theorem den_app {l : List (Qt B)} : den l (App q f x) = qApp q (den l f) (den l x) := rfl
theorem den_tup {l : List (Qt B)} : den l (Tup q f x) = qTup q (den l f) (den l x) := rfl
theorem den_ref {l : List (Qt B)} : den l (Ref k) = mk B (Ref k) := rfl
theorem den_lab {l : List (Qt B)} : den l (Lab k) = mk B (Lab k) := rfl
theorem den_zero {l : List (Qt B)} : den (x :: l) (Var 0) = x := rfl
theorem den_succ {l : List (Qt B)} : den (x :: l) (Var (i + 1)) = den l (Var i) := by
  simp [den]

-- Forms
-- -----

def pathF (π : List Bool) : Term := list (π.map Form.bool)
def patF : Pat → Term
  | .hole => ctor "Pat.hole" []
  | .pair a b => ctor "Pat.pair" [patF a, patF b]
def pieceF (p : Nat × List Bool) : Term := ctor "Piece" [Form.nat p.1, pathF p.2]
def tagF : Tag → Term
  | none => ctor "None" []
  | some p => ctor "Some" [pieceF p]
def tagsF (ts : List Tag) : Term := list (ts.map tagF)
variable (nm : Naming)
def hitF (h : (Nat × List Bool) × String) : Term := ctor "Hit" [Form.nat h.1.1, pathF h.1.2, nameF nm h.2]
def hitsF (hs : List ((Nat × List Bool) × String)) : Term := list (hs.map (hitF nm))
def colsF (cs : List Bool) : Term := list (cs.map Form.bool)
def guardF (ds : List Def) (g : Guard) : Term := ctor "Guard" [defsF nm ds, Form.nat g.self, colsF g.cols, tagsF g.tags, hitsF nm g.hits]

-- a form, taken apart; and reductions with closures
macro "dens" : tactic => `(tactic| simp only [den_beta, den_app, den_tup, den_ref, den_lab, den_zero, den_succ])
macro "parts" : tactic => `(tactic| simp only [list, List.map, ctor, List.foldr, mk_Tup, Form.bool, Form.nat, Form.quan, ite_true, ite_false, Bool.false_eq_true])

-- the forms of constructors, as pairs of classes
section
variable {B : Book}
theorem q_nil : mk B (list []) = qTup Q1 (mk B (Lab "Nil")) (mk B (Lab "()")) := rfl
theorem q_path0 : mk B (pathF []) = qTup Q1 (mk B (Lab "Nil")) (mk B (Lab "()")) := rfl
theorem q_path : mk B (pathF (b :: π)) = qTup Q1 (mk B (Lab "Con")) (qTup Q1 (mk B (Form.bool b)) (qTup Q1 (mk B (pathF π)) (mk B (Lab "()")))) := rfl
theorem q_hole : mk B (patF .hole) = qTup Q1 (mk B (Lab "Pat.hole")) (mk B (Lab "()")) := rfl
theorem q_pair : mk B (patF (.pair a b)) = qTup Q1 (mk B (Lab "Pat.pair")) (qTup Q1 (mk B (patF a)) (qTup Q1 (mk B (patF b)) (mk B (Lab "()")))) := rfl
theorem q_none : mk B (tagF none) = qTup Q1 (mk B (Lab "None")) (mk B (Lab "()")) := rfl
theorem q_some : mk B (tagF (some (j, π))) = qTup Q1 (mk B (Lab "Some")) (qTup Q1 (qTup Q1 (mk B (Lab "Piece")) (qTup Q1 (mk B (Form.nat j)) (qTup Q1 (mk B (pathF π)) (mk B (Lab "()"))))) (mk B (Lab "()"))) := rfl
theorem q_tags0 : mk B (tagsF []) = qTup Q1 (mk B (Lab "Nil")) (mk B (Lab "()")) := rfl
theorem q_tags : mk B (tagsF (t :: ts)) = qTup Q1 (mk B (Lab "Con")) (qTup Q1 (mk B (tagF t)) (qTup Q1 (mk B (tagsF ts)) (mk B (Lab "()")))) := rfl
theorem q_cols0 : mk B (colsF []) = qTup Q1 (mk B (Lab "Nil")) (mk B (Lab "()")) := rfl
theorem q_cols : mk B (colsF (t :: ts)) = qTup Q1 (mk B (Lab "Con")) (qTup Q1 (mk B (Form.bool t)) (qTup Q1 (mk B (colsF ts)) (mk B (Lab "()")))) := rfl
theorem q_hits0 : mk B (hitsF nm []) = qTup Q1 (mk B (Lab "Nil")) (mk B (Lab "()")) := rfl
theorem q_hits : mk B (hitsF nm (((j, π), k) :: hs)) = qTup Q1 (mk B (Lab "Con")) (qTup Q1 (qTup Q1 (mk B (Lab "Hit")) (qTup Q1 (mk B (Form.nat j)) (qTup Q1 (mk B (pathF π)) (qTup Q1 (mk B (nameF nm k)) (mk B (Lab "()")))))) (qTup Q1 (mk B (hitsF nm hs)) (mk B (Lab "()")))) := rfl
theorem q_guard : mk B (guardF nm ds g) = qTup Q1 (mk B (Lab "Guard")) (qTup Q1 (mk B (defsF nm ds)) (qTup Q1 (mk B (Form.nat g.self)) (qTup Q1 (mk B (colsF g.cols)) (qTup Q1 (mk B (tagsF g.tags)) (qTup Q1 (mk B (hitsF nm g.hits)) (mk B (Lab "()"))))))) := rfl
theorem q_nat0 : mk B (Form.nat 0) = qTup Q1 (mk B (Lab "Zero")) (mk B (Lab "()")) := rfl
theorem q_nat : mk B (Form.nat (n + 1)) = qTup Q1 (mk B (Lab "Succ")) (qTup Q1 (mk B (Form.nat n)) (mk B (Lab "()"))) := rfl
theorem q_false : mk B (Form.bool false) = qTup Q1 (mk B (Lab "False")) (mk B (Lab "()")) := rfl
theorem q_true : mk B (Form.bool true) = qTup Q1 (mk B (Lab "True")) (mk B (Lab "()")) := rfl
end

-- the goal's calls, reduced by t; its constructors stay taken apart
syntax "red " "[" Lean.Parser.Tactic.rwRule,* "]" : tactic
macro_rules | `(tactic| red [$ts,*]) => `(tactic| (
  try simp only [q_path0, q_path, q_hole, q_pair, q_none, q_some, q_tags0, q_tags, q_cols0, q_cols, q_hits0, q_hits, q_guard, q_nat0, q_nat, q_false, q_true]
  rw [$ts,*]))
-- and put together again
macro "back" : tactic => `(tactic| simp only [← q_true, ← q_false, ← q_nat0, ← q_nat, ← q_path0, ← q_path, ← q_none, ← q_some, ← q_pair, ← q_hole])

-- Uses
-- ----

reds! when' := each Forms.bool fun b => cl "Nat.when" [(Q1, b), (Q1, Var 10)]
reds! or_else := each Forms.bool fun b => cl "Bool.or__else" [(Q1, b), (Q1, Var 10)]
reds! uses_var := each Forms.bool fun b => cl "Term.uses.var" [(Q1, b)]
reds! uses' ["Nat.is__eq", "Nat.add", "Nat.when", "Quan.live", "Term.uses.var"] :=
  each Forms.term fun t => cl "Term.uses" [(Q1, t), (Q2, Var 10)]
reds! allows' ["Nat.is__eq", "Nat.is__le"] := each Forms.quan fun t => cl "Quan.allows" [(Q1, t), (Q1, Var 10)]

variable {B : Book} [Code B]

theorem uses_q : ⟪"Term.uses" Q1 (mk B (termF nm t)) Q2 (mk B (Form.nat i))⟫ = mk B (Form.nat (uses t i)) := by
  have W {b : Bool} {x : Qt B} : ⟪"Nat.when" Q1 (mk B (Form.bool b)) Q1 x⟫ = if b then qApp Q1 x (mk B (ctor "Unit" [])) else mk B (Form.nat 0) := by
    cases b
    · exact when'.False _
    · exact when'.True _
  have V {b : Bool} : ⟪"Term.uses.var" Q1 (mk B (Form.bool b))⟫ = mk B (Form.nat (if b then 1 else 0)) := by
    cases b
    · exact uses_var.False
    · exact uses_var.True
  have U1 {i n m : Nat} {c : Bool} : (if c then mk B (Form.nat n) else mk B (Form.nat m)) = mk B (Form.nat (if c then n else m)) := by cases c <;> rfl
  induction t generalizing i <;> simp only [termF, ctor, List.foldr, mk_Tup, uses] <;>
    first
    | rw [uses'.«Term.Var»] | rw [uses'.«Term.Ref»] | rw [uses'.«Term.Ann»] | rw [uses'.«Term.Let»] | rw [uses'.«Term.Typ»]
    | rw [uses'.«Term.Min»] | rw [uses'.«Term.All»] | rw [uses'.«Term.Lam»] | rw [uses'.«Term.App»] | rw [uses'.«Term.Sig»]
    | rw [uses'.«Term.Tup»] | rw [uses'.«Term.Prj»] | rw [uses'.«Term.Enu»] | rw [uses'.«Term.Lab»] | rw [uses'.«Term.Mat»]
    | rw [uses'.«Term.Efq»] | rw [uses'.«Term.Eql»] | rw [uses'.«Term.Rfl»] | rw [uses'.«Term.Rwt»]
  all_goals first
    | rfl
    | (simp only [quan_live_q, W, den_beta, den_app, den_tup, den_ref, den_lab, den_zero, den_succ, nat_succ, nat_add_q, nat_eq_q, V, *, U1 (i := 0)] <;> rfl)

theorem allows_q : ⟪"Quan.allows" Q1 (mk B (Form.quan q)) Q1 (mk B (Form.nat n))⟫ = mk B (Form.bool (Quan.allows q n)) := by
  cases q
  · exact (allows'.«Quan.Q0» _).trans (nat_eq_q (b := 0))
  · exact (allows'.«Quan.Q1» _).trans (nat_le_q (b := 1))
  · exact allows'.«Quan.Q2» _

-- Patterns
-- --------

def pt : List (String × Nat) := [("Pat.hole", 0), ("Pat.pair", 2)]
reds! left' := each pt fun p => cl "Pat.left" [(Q1, p)]
reds! right' := each pt fun p => cl "Pat.right" [(Q1, p)]
reds! ins' ["Pat.left", "Pat.right"] := [("Nil", cl "Pat.ins" [(Q1, ctor "Nil" []), (Q2, Var 1)]),
  ("True", cl "Pat.ins" [(Q1, ctor "Con" [ctor "True" [], Var 0]), (Q2, Var 1)]),
  ("False", cl "Pat.ins" [(Q1, ctor "Con" [ctor "False" [], Var 0]), (Q2, Var 1)])]
reds! rev := each Forms.list fun p => cl "Path.reverse" [(Q1, p), (Q1, Var 10)]
reds! path_if := each2 Forms.bool Forms.bool fun a b => cl "Path.is__eq.if" [(Q1, a), (Q1, b), (Q1, Var 10)]
reds! path_eq ["Path.is__eq.if"] := each2 Forms.list Forms.list fun a b => cl "Path.is__eq" [(Q1, a), (Q1, b)]
reds! ins_if ["Pat.ins", "Path.reverse"] := each Forms.bool fun b => cl "Pat.ins.if" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
reds! of_tags ["Pat.ins.if", "Nat.is__eq"] := [("Nil", cl "Pat.of__tags" [(Q1, ctor "Nil" []), (Q2, Var 1), (Q1, Var 2)]),
  ("None", cl "Pat.of__tags" [(Q1, ctor "Con" [ctor "None" [], Var 0]), (Q2, Var 1), (Q1, Var 2)]),
  ("Some", cl "Pat.of__tags" [(Q1, ctor "Con" [ctor "Some" [ctor "Piece" [Var 3, Var 4]], Var 0]), (Q2, Var 1), (Q1, Var 2)])]
reds! of_hits ["Pat.ins.if", "Nat.is__eq"] := [("Nil", cl "Pat.of__hits" [(Q1, ctor "Nil" []), (Q2, Var 1), (Q1, Var 2)]),
  ("Con", cl "Pat.of__hits" [(Q1, ctor "Con" [ctor "Hit" [Var 3, Var 4, Var 5], Var 0]), (Q2, Var 1), (Q1, Var 2)])]
def gv : Term := ctor "Guard" [Var 20, Var 21, Var 22, Var 23, Var 24]
reds! gpat ["Pat.of__hits", "Pat.of__tags"] := [("all", cl "Guard.pat" [(Q1, gv), (Q2, Var 1)])]

theorem left_q (p : Pat) : ⟪"Pat.left" Q1 (mk B (patF p))⟫ = mk B (patF (match p with | .pair a _ => a | .hole => .hole)) := by
  cases p
  · red [left'.«Pat.hole»]
  · red [left'.«Pat.pair»]
theorem right_q (p : Pat) : ⟪"Pat.right" Q1 (mk B (patF p))⟫ = mk B (patF (match p with | .pair _ a => a | .hole => .hole)) := by
  cases p
  · red [right'.«Pat.hole»]
  · red [right'.«Pat.pair»]

theorem ins_q : ∀ {π : List Bool} {p : Pat}, ⟪"Pat.ins" Q1 (mk B (pathF π)) Q2 (mk B (patF p))⟫ = mk B (patF (Pat.ins π p))
  | [], p => by red [ins'.Nil]; rfl
  | false :: π, p => by
    red [ins'.False, left_q, right_q, ins_q]; cases p <;> rfl
  | true :: π, p => by
    red [ins'.True, left_q, right_q, ins_q]; cases p <;> rfl

theorem rev_q : ∀ {π ρ : List Bool}, ⟪"Path.reverse" Q1 (mk B (pathF π)) Q1 (mk B (pathF ρ))⟫ = mk B (pathF (π.reverse ++ ρ))
  | [], ρ => by red [rev.Nil]; rfl
  | b :: π, ρ => by red [rev.Con, ← q_path, rev_q]; simp

theorem path_eq_q : ∀ {π ρ : List Bool}, ⟪"Path.is__eq" Q1 (mk B (pathF π)) Q1 (mk B (pathF ρ))⟫ = mk B (Form.bool (π == ρ))
  | [], [] => by red [path_eq.Nil_Nil]; rfl
  | [], _ :: _ => by red [path_eq.Nil_Con]; rfl
  | _ :: _, [] => by red [path_eq.Con_Nil]; rfl
  | a :: π, b :: ρ => by
    red [path_eq.Con_Con, path_eq_q, List.cons_beq_cons]
    cases a <;> cases b <;> simp only [q_true, q_false]
    · rw [path_if.False_False]; simp
    · rw [path_if.False_True]; simp [q_false]
    · rw [path_if.True_False]; simp [q_false]
    · rw [path_if.True_True]; simp

theorem ins_if_q {p : Pat} : ⟪"Pat.ins.if" Q1 (mk B (Form.bool b)) Q1 (mk B (pathF π)) Q1 (mk B (patF p))⟫ =
    mk B (patF (if b then Pat.ins π.reverse p else p)) := by
  cases b
  · red [ins_if.False]; rfl
  · red [ins_if.True, ← q_path0, rev_q, List.append_nil, ins_q]; rfl

-- the pieces of the column j among ps, split open in p
def cut (j : Nat) (ps : List (Nat × List Bool)) (p : Pat) : Pat :=
  (ps.filterMap fun (c, π) => if c == j then some π else none).foldl (fun p π => Pat.ins π.reverse p) p

theorem cut_cons : cut j ((c, π) :: ps) p = cut j ps (if decide (c = j) then Pat.ins π.reverse p else p) := by
  unfold cut; by_cases h : c = j <;> simp [List.filterMap_cons, h]

theorem of_tags_q : ∀ {ts : List Tag} {p : Pat}, ⟪"Pat.of__tags" Q1 (mk B (tagsF ts)) Q2 (mk B (Form.nat j)) Q1 (mk B (patF p))⟫ =
    mk B (patF (cut j (ts.filterMap id) p))
  | [], p => by red [of_tags.Nil]; rfl
  | none :: ts, p => by red [of_tags.None, of_tags_q]; rfl
  | some (c, π) :: ts, p => by
    red [of_tags.Some, nat_eq_q, ins_if_q, of_tags_q]; simp only [List.filterMap_cons, id, cut_cons]

theorem of_hits_q : ∀ {hs : List ((Nat × List Bool) × String)} {p : Pat}, ⟪"Pat.of__hits" Q1 (mk B (hitsF nm hs)) Q2 (mk B (Form.nat j)) Q1 (mk B (patF p))⟫ =
    mk B (patF (cut j (hs.map (·.1)) p))
  | [], p => by red [of_hits.Nil]; rfl
  | ((c, π), k) :: hs, p => by
    red [of_hits.Con, nat_eq_q, ins_if_q, of_hits_q]; simp only [List.map_cons, cut_cons]

theorem gpat_q {g : Guard} : ⟪"Guard.pat" Q1 (mk B (guardF nm ds g)) Q2 (mk B (Form.nat j))⟫ = mk B (patF (g.pat j)) := by
  red [gpat.all, ← q_hole, of_tags_q, of_hits_q]
  congr 2
  simp only [cut, Guard.pat, List.filterMap_append, List.foldl_append]

-- Pieces
-- ------

reds! tag_at := [("Nil", cl "Tags.at" [(Q1, ctor "Nil" []), (Q1, Var 0)]), ("Zero", cl "Tags.at" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Zero" [])]),
  ("Succ", cl "Tags.at" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Succ" [Var 2])])]
reds! piece_is ["Nat.is__eq", "Path.is__eq", "Bool.and"] := [("None", cl "Piece.is" [(Q1, ctor "None" []), (Q1, Var 0), (Q1, Var 1)]),
  ("Some", cl "Piece.is" [(Q1, ctor "Some" [ctor "Piece" [Var 2, Var 3]]), (Q1, Var 0), (Q1, Var 1)])]
reds! hits_has ["Nat.is__eq", "Path.is__eq", "Bool.and", "Bool.or", "Name.is__eq"] := [("Nil", cl "Hits.has" [(Q1, ctor "Nil" []), (Q2, Var 0), (Q2, Var 1), (Q2, Var 2)]),
  ("Con", cl "Hits.has" [(Q1, ctor "Con" [ctor "Hit" [Var 3, Var 4, Var 5], Var 6]), (Q2, Var 0), (Q2, Var 1), (Q2, Var 2)])]
reds! guard_at ["Piece.is", "Tags.at", "Hits.has"] := each Forms.term fun t => cl "Guard.at" [(Q1, gv), (Q1, Var 10), (Q1, Var 11), (Q1, t)]

theorem tag_at_q : ∀ {ts : List Tag} {v : Nat}, ⟪"Tags.at" Q1 (mk B (tagsF ts)) Q1 (mk B (Form.nat v))⟫ = mk B (tagF ts[v]?.join)
  | [], v => by red [tag_at.Nil]; rfl
  | t :: ts, 0 => by red [tag_at.Zero]; rfl
  | t :: ts, v + 1 => by red [tag_at.Succ, tag_at_q]; rfl

theorem piece_is_q {t : Tag} : ⟪"Piece.is" Q1 (mk B (tagF t)) Q1 (mk B (Form.nat j)) Q1 (mk B (pathF π))⟫ = mk B (Form.bool (t == some (j, π))) := by
  cases t with
  | none => red [piece_is.None]; rfl
  | some p =>
    obtain ⟨c, ρ⟩ := p
    have e : (some (c, ρ) == some (j, π)) = (decide (c = j) && ρ == π) := by rw [Bool.eq_iff_iff]; simp
    rw [e]; red [piece_is.Some, nat_eq_q, path_eq_q, and_q]

theorem hits_has_q : ∀ {hs : List ((Nat × List Bool) × String)}, ⟪"Hits.has" Q1 (mk B (hitsF nm hs)) Q2 (mk B (Form.nat j)) Q2 (mk B (pathF π)) Q2 (mk B (nameF nm k))⟫ =
    mk B (Form.bool (hs.contains ((j, π), k)))
  | [] => by red [hits_has.Nil]; rfl
  | ((c, ρ), l) :: hs => by
    red [hits_has.Con, hits_has_q, nat_eq_q, path_eq_q, name_is_eq_q]
    simp only [and_q, or_q]; congr 2
    rw [Bool.eq_iff_iff]; simp only [List.contains_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, Prod.mk.injEq]
    grind

theorem guard_at_q {g : Guard} : ⟪"Guard.at" Q1 (mk B (guardF nm ds g)) Q1 (mk B (Form.nat j)) Q1 (mk B (pathF π)) Q1 (mk B (termF nm x))⟫ =
    mk B (Form.bool (g.at j π x)) := by
  cases x <;> simp only [termF, ctor, List.foldr, mk_Tup, Guard.at]
  case Var v => red [guard_at.«Term.Var», tag_at_q, piece_is_q]; congr 2; rw [Bool.eq_iff_iff]; simp [Option.join_eq_some_iff]
  case Lab k => red [guard_at.«Term.Lab», hits_has_q]
  all_goals first
    | red [guard_at.«Term.Ref»] | red [guard_at.«Term.Ann»] | red [guard_at.«Term.Let»] | red [guard_at.«Term.Typ»]
    | red [guard_at.«Term.Min»] | red [guard_at.«Term.All»] | red [guard_at.«Term.Lam»] | red [guard_at.«Term.App»] | red [guard_at.«Term.Sig»]
    | red [guard_at.«Term.Tup»] | red [guard_at.«Term.Prj»] | red [guard_at.«Term.Enu»] | red [guard_at.«Term.Mat»]
    | red [guard_at.«Term.Efq»] | red [guard_at.«Term.Eql»] | red [guard_at.«Term.Rfl»] | red [guard_at.«Term.Rwt»]

-- Descent
-- -------

def fieldsF : Except (List Bool) Ordering → Term
  | .ok o => ctor "Walked.cmp" [cmpF o]
  | .error π => ctor "Walked.bad" [pathF π]
def wcmpF (o : Ordering) : Term := ctor "Walked.cmp" [cmpF o]
def wboolF (b : Bool) : Term := ctor "Walked.bool" [Form.bool b]

def walked : List (String × _root_.Term) := [("lt", wcmpF .lt), ("eq", wcmpF .eq), ("gt", wcmpF .gt), ("bad", ctor "Walked.bad" [Var 0]),
  ("yes", wboolF true), ("no", wboolF false)]
def eachW (a : _root_.Term → _root_.Term) : List (String × _root_.Term) := walked.map fun c => (c.1, a c.2)

reds! then' := each2 Forms.cmp Forms.cmp fun a b => cl "Cmp.then" [(Q1, a), (Q1, b)]
reds! visited' := eachW fun w => cl "Pat.walk.visited" [(Q1, w)]
reds! wcmp ["Pat.walk.visited"] := eachW fun w => cl "Pat.walk.cmp" [(Q1, w), (Q1, Var 10)]
reds! first' := each Forms.bool fun b => cl "Pat.walk.first" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
reds! wpair := eachW fun w => cl "Pat.walk.pair" [(Q1, w), (Q1, Var 10), (Q1, Var 11)]
reds! wthen ["Cmp.then"] := eachW fun w => cl "Pat.walk.then" [(Q1, Var 10), (Q1, w)]
reds! wfields := each Forms.bool fun b => cl "Pat.walk.fields" [(Q1, b), (Q1, Var 10)]
reds! found' := eachW fun w => cl "Pat.walk.found" [(Q1, w), (Q1, Var 10)]
reds! wvisit ["Pat.walk.found"] := each Forms.bool fun b => cl "Pat.walk.visit" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
def walkC (p : _root_.Term) (n : Nat) (m x : _root_.Term) : _root_.Term :=
  cl "Pat.walk" [(Q2, p), (Q1, Form.nat n), (Q1, m), (Q2, Var 10), (Q2, Var 11), (Q2, Var 12), (Q2, x)]
reds! walk_cmp ["Pat.walk.cmp"] := each pt fun p => walkC p 1 (ctor "Walk.cmp" []) (Var 13)
reds! walk_visit ["Pat.walk.visit", "Path.is__eq"] := each pt fun p => walkC p 0 (ctor "Walk.visit" [Var 14]) (Var 13)
reds! walk_hole ["Pat.walk.fields", "Guard.at"] := [("all", walkC (ctor "Pat.hole" []) 0 (ctor "Walk.fields" []) (Var 13))]
reds! walk_fields ["Pat.walk.fields", "Guard.at", "Pat.walk.pair", "Pat.walk.first", "Quan.live", "Pat.walk.then"] :=
  each2 [("Pat.pair", 2)] Forms.term fun p t => walkC p 0 (ctor "Walk.fields" []) t


-- the only value of Unit
abbrev U (B : Book) : Qt B := qTup Q1 (mk B (Lab "Unit")) (mk B (Lab "()"))

theorem w_visited : ⟪"Pat.walk.visited" Q1 (mk B (wboolF b))⟫ = mk B (wcmpF (if b then .lt else .gt)) := by
  cases b
  · exact visited'.no
  · exact visited'.yes

theorem w_cmp {x : Qt B} (r : Except (List Bool) Ordering) : ⟪"Pat.walk.cmp" Q1 (mk B (fieldsF r)) Q1 x⟫ =
    match r with
    | .ok o => mk B (wcmpF o)
    | .error π => ⟪"Pat.walk.visited" Q1 (qApp Q1 x (mk B (pathF π)))⟫ := by
  rcases r with π | (_ | _ | _)
  · exact wcmp.bad (mk B (pathF π)) x
  · exact wcmp.lt x
  · exact wcmp.eq x
  · exact wcmp.gt x

theorem w_first {x y : Qt B} : ⟪"Pat.walk.first" Q1 (mk B (Form.bool b)) Q1 x Q1 y⟫ =
    if b then qApp Q1 x (U B) else qTup Q1 (mk B (Lab "Walked.bool")) (qTup Q1 (qApp Q1 y (U B)) (mk B (Lab "()"))) := by
  cases b
  · exact first'.False x y
  · exact first'.True x y

theorem w_pair {x y : Qt B} (o : Ordering) : ⟪"Pat.walk.pair" Q1 (mk B (wcmpF o)) Q1 x Q1 y⟫ =
    if o = .gt then qTup Q1 (mk B (Lab "Walked.bad")) (qTup Q1 x (mk B (Lab "()"))) else qApp Q1 y (mk B (cmpF o)) := by
  cases o
  · exact wpair.lt x y
  · exact wpair.eq x y
  · exact wpair.gt x y

theorem w_pairb {x y : Qt B} : ⟪"Pat.walk.pair" Q1 (mk B (wboolF b)) Q1 x Q1 y⟫ =
    if b then qApp Q1 y (mk B (cmpF .eq)) else qTup Q1 (mk B (Lab "Walked.bad")) (qTup Q1 x (mk B (Lab "()"))) := by
  cases b
  · exact wpair.no x y
  · exact wpair.yes x y

theorem cmp_then_q : ⟪"Cmp.then" Q1 (mk B (cmpF a)) Q1 (mk B (cmpF b))⟫ = mk B (cmpF (a.then b)) := by
  cases a <;> cases b <;> first
    | exact then'.LT_LT | exact then'.LT_EQ | exact then'.LT_GT | exact then'.EQ_LT | exact then'.EQ_EQ | exact then'.EQ_GT
    | exact then'.GT_LT | exact then'.GT_EQ | exact then'.GT_GT

theorem w_then (r : Except (List Bool) Ordering) : ⟪"Pat.walk.then" Q1 (mk B (cmpF o)) Q1 (mk B (fieldsF r))⟫ = mk B (fieldsF (r.map o.then)) := by
  have h {b} : qTup Q1 (mk B (Lab "Walked.cmp")) (qTup Q1 ⟪"Cmp.then" Q1 (mk B (cmpF o)) Q1 (mk B (cmpF b))⟫ (mk B (Lab "()"))) = mk B (fieldsF (.ok (o.then b))) := by
    rw [cmp_then_q]; rfl
  rcases r with π | (_ | _ | _)
  · exact wthen.bad (mk B (pathF π)) (mk B (cmpF o))
  · exact (wthen.lt (mk B (cmpF o))).trans (h (b := .lt))
  · exact (wthen.eq (mk B (cmpF o))).trans (h (b := .eq))
  · exact (wthen.gt (mk B (cmpF o))).trans (h (b := .gt))

theorem w_fields {x : Qt B} : ⟪"Pat.walk.fields" Q1 (mk B (Form.bool b)) Q1 x⟫ = if b then mk B (fieldsF (.ok .eq)) else qApp Q1 x (U B) := by
  cases b
  · exact wfields.False x
  · exact wfields.True x

theorem w_found {x : Qt B} (o : Ordering) : ⟪"Pat.walk.found" Q1 (mk B (wcmpF o)) Q1 x⟫ = if o = .gt then qApp Q1 x (U B) else mk B (wboolF true) := by
  cases o
  · exact found'.lt x
  · exact found'.eq x
  · exact found'.gt x

theorem w_visit {x y : Qt B} {o : Ordering} (h : qApp Q1 x (U B) = mk B (wcmpF o)) : ⟪"Pat.walk.visit" Q1 (mk B (Form.bool b)) Q1 x Q1 y⟫ =
    if b then qApp Q1 y (U B) else if o = .gt then qApp Q1 y (U B) else mk B (wboolF true) := by
  cases b
  · refine (wvisit.False x y).trans ?_
    rw [h, w_found, den_beta]; rfl
  · exact wvisit.True x y

-- Pat.walk on forms
abbrev walkQ (B : Book) (ds : List Def) (g : Guard) (j : Nat) (p : Pat) (n : Nat) (m : Term) (π : List Bool) (x : Term) : Qt B :=
  ⟪"Pat.walk" Q2 (mk B (patF p)) Q1 (mk B (Form.nat n)) Q1 (mk B m) Q2 (mk B (guardF nm ds g)) Q2 (mk B (Form.nat j)) Q2 (mk B (pathF π)) Q2 (mk B (termF nm x))⟫

theorem walk_q {ds : List Def} {g : Guard} {j : Nat} (p : Pat) :
    (∀ π x, walkQ nm B ds g j p 1 (ctor "Walk.cmp" []) π x = mk B (wcmpF (Pat.cmp g j p π x))) ∧
    (∀ π x, walkQ nm B ds g j p 0 (ctor "Walk.fields" []) π x = mk B (fieldsF (Pat.fields g j p π x))) ∧
    (∀ bad π x, walkQ nm B ds g j p 0 (ctor "Walk.visit" [pathF bad]) π x = mk B (wboolF (Pat.visit g j bad p π x))) := by
  induction p with
  | hole =>
    have F : ∀ π x, walkQ nm B ds g j .hole 0 (ctor "Walk.fields" []) π x = mk B (fieldsF (Pat.fields g j .hole π x)) := by
      intro π x
      refine (walk_hole.all (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π)) (mk B (termF nm x))).trans ?_
      rw [guard_at_q, w_fields, den_beta]
      unfold Pat.fields
      cases g.at j π x <;> rfl
    refine ⟨fun π x => ?_, F, fun bad π x => ?_⟩
    · refine (walk_cmp.«Pat.hole» (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π)) (mk B (termF nm x))).trans ?_
      rw [guard_at_q, w_fields, den_beta]; unfold Pat.cmp Pat.fields
      cases g.at j π x
      · exact (w_cmp (.error π)).trans (by simp only [den_beta]; exact w_visited (b := false))
      · exact w_cmp (.ok .eq)
    · refine (walk_visit.«Pat.hole» (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π)) (mk B (termF nm x)) (mk B (pathF bad))).trans ?_
      rw [Pat.visit]; rfl
  | pair a b iha ihb =>
    obtain ⟨Ca, Fa, Va⟩ := iha
    obtain ⟨Cb, Fb, Vb⟩ := ihb
    have V : ∀ bad π x, walkQ nm B ds g j (.pair a b) 0 (ctor "Walk.visit" [pathF bad]) π x = mk B (wboolF (Pat.visit g j bad (.pair a b) π x)) := by
      intro bad π x
      refine (walk_visit.«Pat.pair» (mk B (patF a)) (mk B (patF b)) (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π)) (mk B (termF nm x)) (mk B (pathF bad))).trans ?_
      rw [← q_false, ← q_path, path_eq_q]
      refine (w_visit (o := Pat.cmp g j a (false :: π) x) (den_beta.trans ?_)).trans ?_
      · exact Ca (false :: π) x
      rw [den_beta]
      unfold Pat.visit
      have h := Vb bad (true :: π) x
      by_cases hb : bad = false :: π
      · simp only [hb, beq_self_eq_true, ite_true, bne_self_eq_false, Bool.false_and, Bool.false_or]; subst hb; exact h
      · have hb1 : (bad == false :: π) = false := beq_eq_false_iff_ne.2 hb
        have hb2 : (bad != false :: π) = true := by simp [hb]
        rw [hb1, hb2]; simp only [Bool.false_eq_true, ite_false, Bool.true_and]
        by_cases hg : Pat.cmp g j a (false :: π) x = .gt
        · simp only [hg, ite_true]; exact h
        · have : (Pat.cmp g j a (false :: π) x != .gt) = true := by simp [hg]
          simp only [hg, ite_false, this, Bool.true_or]
    have F : ∀ π x, walkQ nm B ds g j (.pair a b) 0 (ctor "Walk.fields" []) π x = mk B (fieldsF (Pat.fields g j (.pair a b) π x)) := by
      intro π x
      have go {y : Qt B} (h : g.at j π x = false → qApp Q1 y (U B) = mk B (fieldsF (Pat.fields g j (.pair a b) π x))) :
          ⟪"Pat.walk.fields" Q1 (mk B (Form.bool (g.at j π x))) Q1 y⟫ = mk B (fieldsF (Pat.fields g j (.pair a b) π x)) := by
        rw [w_fields]
        cases hx : g.at j π x
        · exact h hx
        · unfold Pat.fields; rw [ite_eq_left hx]; rfl
      cases x
      case Tup q xa xb =>
        refine (walk_fields.«Pat.pair_Term.Tup» (mk B (patF a)) (mk B (patF b)) (mk B (Form.quan q)) (mk B (termF nm xa)) (mk B (termF nm xb))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Tup q xa xb))).trans ?_
        refine go fun hx => ?_
        have e : Pat.fields g j (.pair a b) π (Tup q xa xb) =
            match (if q.live then Pat.cmp g j a (false :: π) xa else if g.at j (false :: π) xa then .eq else .gt) with
            | .gt => .error (false :: π)
            | o => (Pat.fields g j b (true :: π) xb).map o.then := by
          rw [Pat.fields, hx]; rfl
        have rest (o : Ordering) : den [mk B (cmpF o), U B, mk B (patF a), mk B (patF b), mk B (Form.quan q), mk B (termF nm xa), mk B (termF nm xb),
            mk B (guardF nm ds g), mk B (Form.nat j), mk B (pathF π)]
            (App Q1 (App Q1 (Ref "Pat.walk.then") (Var 0)) (App Q2 (App Q2 (App Q2 (App Q2 (App Q1 (App Q1 (App Q2 (Ref "Pat.walk") (Var 3)) (Form.nat 0))
              (ctor "Walk.fields" [])) (Var 7)) (Var 8)) (ctor "Con" [ctor "True" [], Var 9])) (Var 6))) =
            mk B (fieldsF ((Pat.fields g j b (true :: π) xb).map o.then)) :=
          (congrArg (qApp Q1 _) (Fb (true :: π) xb)).trans (w_then _)
        rw [e]; simp only [den_beta, den_app, den_tup, den_ref, den_lab, den_zero, den_succ, quan_live_q, w_first]
        cases q.live
        · simp only [Bool.false_eq_true, ite_false]
          refine (congrArg (fun y => qApp Q1 (qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.pair")) (qTup Q1 (mk B (Lab "Walked.bool")) (qTup Q1 y (mk B (Lab "()"))))) _) _)
            (guard_at_q nm (ds := ds) (g := g) (j := j) (π := false :: π) (x := xa))).trans ?_
          refine (w_pairb (b := g.at j (false :: π) xa)).trans ?_
          cases g.at j (false :: π) xa
          · rfl
          · simp only [ite_true, den_beta]; exact rest .eq
        · simp only [ite_true]
          refine (congrArg (fun y => qApp Q1 (qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.pair")) y) _) _) (Ca (false :: π) xa)).trans ?_
          refine (w_pair (Pat.cmp g j a (false :: π) xa)).trans ?_
          cases Pat.cmp g j a (false :: π) xa
          · simp only [reduceCtorEq, ite_false, den_beta]; exact rest .lt
          · simp only [reduceCtorEq, ite_false, den_beta]; exact rest .eq
          · rfl
      case Var x =>
        refine (walk_fields.«Pat.pair_Term.Var» (mk B (patF a)) (mk B (patF b)) (mk B (Form.nat x))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Var x))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Ref x =>
        refine (walk_fields.«Pat.pair_Term.Ref» (mk B (patF a)) (mk B (patF b)) (mk B (nameF nm x))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Ref x))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Ann x y =>
        refine (walk_fields.«Pat.pair_Term.Ann» (mk B (patF a)) (mk B (patF b)) (mk B (termF nm x)) (mk B (termF nm y))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Ann x y))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Let x y z =>
        refine (walk_fields.«Pat.pair_Term.Let» (mk B (patF a)) (mk B (patF b)) (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Let x y z))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Typ x =>
        refine (walk_fields.«Pat.pair_Term.Typ» (mk B (patF a)) (mk B (patF b)) (mk B (termF nm x))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Typ x))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Min x y =>
        refine (walk_fields.«Pat.pair_Term.Min» (mk B (patF a)) (mk B (patF b)) (mk B (termF nm x)) (mk B (termF nm y))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Term.Min x y))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case All x y z =>
        refine (walk_fields.«Pat.pair_Term.All» (mk B (patF a)) (mk B (patF b)) (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := All x y z))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Lam x y =>
        refine (walk_fields.«Pat.pair_Term.Lam» (mk B (patF a)) (mk B (patF b)) (mk B (Form.quan x)) (mk B (termF nm y))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Lam x y))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case App x y z =>
        refine (walk_fields.«Pat.pair_Term.App» (mk B (patF a)) (mk B (patF b)) (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := App x y z))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Sig x y z =>
        refine (walk_fields.«Pat.pair_Term.Sig» (mk B (patF a)) (mk B (patF b)) (mk B (Form.quan x)) (mk B (termF nm y)) (mk B (termF nm z))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Sig x y z))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Prj x =>
        refine (walk_fields.«Pat.pair_Term.Prj» (mk B (patF a)) (mk B (patF b)) (mk B (termF nm x))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Prj x))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Enu x =>
        refine (walk_fields.«Pat.pair_Term.Enu» (mk B (patF a)) (mk B (patF b)) (mk B (namesF nm x))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Enu x))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Lab x =>
        refine (walk_fields.«Pat.pair_Term.Lab» (mk B (patF a)) (mk B (patF b)) (mk B (nameF nm x))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Lab x))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Mat x y z =>
        refine (walk_fields.«Pat.pair_Term.Mat» (mk B (patF a)) (mk B (patF b)) (mk B (nameF nm x)) (mk B (termF nm y)) (mk B (termF nm z))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Mat x y z))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Efq =>
        refine (walk_fields.«Pat.pair_Term.Efq» (mk B (patF a)) (mk B (patF b)) 
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Efq))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Eql x y z =>
        refine (walk_fields.«Pat.pair_Term.Eql» (mk B (patF a)) (mk B (patF b)) (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Eql x y z))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Rfl =>
        refine (walk_fields.«Pat.pair_Term.Rfl» (mk B (patF a)) (mk B (patF b)) 
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Rfl))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
      case Rwt x y z =>
        refine (walk_fields.«Pat.pair_Term.Rwt» (mk B (patF a)) (mk B (patF b)) (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z))
          (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π))).trans ?_
        refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.fields")) y) _) (guard_at_q nm (ds := ds) (g := g) (j := j) (π := π) (x := Rwt x y z))).trans ?_
        exact go fun hx => by unfold Pat.fields; rw [hx, den_beta]; rfl
    refine ⟨fun π x => ?_, F, V⟩
    refine (walk_cmp.«Pat.pair» (mk B (patF a)) (mk B (patF b)) (mk B (guardF nm ds g)) (mk B (Form.nat j)) (mk B (pathF π)) (mk B (termF nm x))).trans ?_
    refine (congrArg (fun y => qApp Q1 (qApp Q1 (mk B (Ref "Pat.walk.cmp")) y) _) (F π x)).trans ?_
    rw [w_cmp, Pat.cmp]
    cases Pat.fields g j (.pair a b) π x with
    | ok o => rfl
    | error bad =>
      simp only [den_beta]
      exact (congrArg (qApp Q1 _) (Vb bad (true :: π) x)).trans w_visited

end Sound
