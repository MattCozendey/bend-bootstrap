import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/par.bend as P
import ../../../Theory/proofs/pars.bend as Ps
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../impl.bend as T
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../machine.bend as M
import ../values.bend as V
import ../conv.bend as C
import ./subst.bend as Sp

# Conversion: a yes is a conversion of the theory
# ===============================================
#
# When C.Val.same says yes for two values, the terms of the two values (../values.bend)
# convert in the theory (../../../Theory/impl.bend): same_conv. The proof takes its
# hypotheses as template parameters (~), since it uses each one many times:
# - Sc, an invariant of the values under l binders (what "each variable of the value is
#   below l, and each term of the value has a value for each variable" gives). Without one
#   the theorem is false: see same_wrong;
# - Forces, the evaluator's theorem, with the invariant kept;
# - Parts, what the comparison of two weak heads asks next is enough: Open, at the end.

# Statements
# ----------

def Got.yes(g: C.Got) -> Bool:
  match g:
    case C.Got{C.Ans.yes{}, _}:
      True{}
    case C.Got{C.Ans.no{}, _}:
      False{}
    case C.Got{C.Ans.stop{}, _}:
      False{}

# what M.Val.force gives for the value v under l binders, when its result is w: nothing when
# the fuel ended (stop); else the term of v reduces to the term of w, and the invariant holds
# for w
def Forced.if(~Sc: Nat -> M.Val -> Type, stop: Bool, ds: List<&2, Bk.Def>, ns: Sh.Names, +l: Nat, v: M.Val, +w: M.Val) -> Type:
  match stop:
    case True{}:
      Unit
    case False{}:
      Sigma<Th.Pars<ds, V.Val.back(ns, l, v), V.Val.back(ns, l, w)>, _ => Sc(l, w)>

# the hypothesis on forcing, for the table tb, the book ds and the names ns: what the
# evaluator's theorem gives (force_pars of ./machine.bend, for a table that agrees with the
# book and names that are apart), and that a run keeps the invariant
def Forces(~Sc: Nat -> M.Val -> Type, ds: List<&2, Bk.Def>, ns: Sh.Names, tb: M.Table<T.Tm>) -> Type:
  @m: Nat -> @l: Nat -> @v: M.Val -> @log: List<&2, Nat> -> Sc(l, v) -> Forced.if(Sc, C.Val.is_stop(M.Ran.val(M.Val.force(m, tb, v, log))), ds, ns, l, v, M.Ran.val(M.Val.force(m, tb, v, log)))

# the invariant holds for each value of what is left to compare
def Todo.Scoped(~Sc: Nat -> M.Val -> Type, todo: List<&2, C.Todo>) -> Type:
  match todo:
    case Nil{}:
      Unit
    case Con{C.Todo.pair{+l, a, b}, rest}:
      Sigma<Sc(l, a), _ => Sigma<Sc(l, b), _ => Todo.Scoped(Sc, rest)>>
    case Con{C.Todo.fail{}, rest}:
      Unit
    case Con{C.Todo.stop{}, rest}:
      Unit

# the terms of each pair that is left convert, each pair at its own level. A list with a
# failure or a stop stands for no fact
def Todo.Conv(+ds: List<&2, Bk.Def>, +ns: Sh.Names, todo: List<&2, C.Todo>) -> Type:
  match todo:
    case Nil{}:
      Unit
    case Con{C.Todo.pair{+l, a, b}, rest}:
      Sigma<Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>, _ => Todo.Conv(ds, ns, rest)>
    case Con{C.Todo.fail{}, rest}:
      Empty
    case Con{C.Todo.stop{}, rest}:
      Empty

# the terms of a and b convert under l binders, and so does each pair of rest
def Done(+ds: List<&2, Bk.Def>, +ns: Sh.Names, l: Nat, a: M.Val, b: M.Val, rest: List<&2, C.Todo>) -> Type:
  Sigma<Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>, _ => Todo.Conv(ds, ns, rest)>

# todo is enough for a and b, in front of rest: the invariant holds for todo, and when each
# pair of todo converts, a and b convert, and each pair of rest
def Step(~Sc: Nat -> M.Val -> Type, +ds: List<&2, Bk.Def>, +ns: Sh.Names, l: Nat, a: M.Val, b: M.Val, rest: List<&2, C.Todo>, +todo: List<&2, C.Todo>) -> Type:
  Sigma<Todo.Scoped(Sc, todo), _ => Todo.Conv(ds, ns, todo) -> Done(ds, ns, l, a, b, rest)>

# OPEN as a whole (see the end): the parts that C.Todo.parts gives for two weak heads are
# enough for the two
def Parts(~Sc: Nat -> M.Val -> Type, ds: List<&2, Bk.Def>, ns: Sh.Names) -> Type:
  @l: Nat -> @a: M.Val -> @b: M.Val -> @rest: List<&2, C.Todo> -> Sc(l, a) -> Sc(l, b) -> Todo.Scoped(Sc, rest) -> Step(Sc, ds, ns, l, a, b, rest, C.Todo.parts(l, a, b, rest))

# The invariant is needed
# -----------------------
#
# Without a hypothesis on the values the theorem is FALSE. Under 5 binders, λ.x with x the
# variable of the level 5 (a level that no binder has) and λ.y with y the λ's own variable:
# C.Val.same compares the bodies on the new variable of the level 5, and both are it. The
# terms are λ.Var{1} and λ.Var{0}: two normal forms that differ.
def same_wrong() -> {Got.yes(C.Val.same(9n, M.Table.none{}, 5n, M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{1n}, Con{C.Val.var(5n), Nil{}}}, M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{0n}, Nil{}}, Nil{})) == True{} : Bool}:
  {==}

def same_wrong_a(ns: Sh.Names) -> {V.Val.back(ns, 5n, M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{1n}, Con{C.Val.var(5n), Nil{}}}) == Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Var{1n}} : Bk.Term}:
  {==}

def same_wrong_b(ns: Sh.Names) -> {V.Val.back(ns, 5n, M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{0n}, Nil{}}) == Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Var{0n}} : Bk.Term}:
  {==}

# Congruences
# -----------
#
# Runs of the parts of a term form are a run of the term, and conversions of the parts are a
# conversion of the term: one pair of lemmas for each term form.

def pars_typ(-ds: List<&2, Bk.Def>, +a: Bk.Term, +a2: Bk.Term, pa: Th.Pars<ds, a, a2>) -> Th.Pars<ds, Bk.Term.Typ{a}, Bk.Term.Typ{a2}>:
  Ps.typ_q(ds, a, a2, pa, a, {==})

def conv_typ(-ds: List<&2, Bk.Def>, +ax: Bk.Term, +ay: Bk.Term, ca: Th.Conv<ds, ax, ay>) -> Th.Conv<ds, Bk.Term.Typ{ax}, Bk.Term.Typ{ay}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      Th.Conv{Bk.Term.Typ{am}, pars_typ(ds, ax, am, pax), pars_typ(ds, ay, am, pay)}

def pars_min(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.Min{a, b}, Bk.Term.Min{a2, b2}>:
  P.trans(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a2, b}, Bk.Term.Min{a2, b2}, Ps.min_a(ds, b, a, a2, pa, a, {==}), Ps.min_b(ds, a2, b, b2, pb, b, {==}))

def conv_min(-ds: List<&2, Bk.Def>, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.Min{ax, bx}, Bk.Term.Min{ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.Min{am, bm}, pars_min(ds, ax, bx, am, bm, pax, pbx), pars_min(ds, ay, by, am, bm, pay, pby)}

def pars_all(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.All{q, a, b}, Bk.Term.All{q, a2, b2}>:
  P.trans(ds, Bk.Term.All{q, a, b}, Bk.Term.All{q, a2, b}, Bk.Term.All{q, a2, b2}, Ps.all_A(ds, q, b, a, a2, pa, a, {==}), Ps.all_B(ds, q, a2, b, b2, pb, b, {==}))

def conv_all(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.All{q, ax, bx}, Bk.Term.All{q, ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.All{q, am, bm}, pars_all(ds, q, ax, bx, am, bm, pax, pbx), pars_all(ds, q, ay, by, am, bm, pay, pby)}

def pars_sig(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.Sig{q, a, b}, Bk.Term.Sig{q, a2, b2}>:
  P.trans(ds, Bk.Term.Sig{q, a, b}, Bk.Term.Sig{q, a2, b}, Bk.Term.Sig{q, a2, b2}, Ps.sig_A(ds, q, b, a, a2, pa, a, {==}), Ps.sig_B(ds, q, a2, b, b2, pb, b, {==}))

def conv_sig(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.Sig{q, ax, bx}, Bk.Term.Sig{q, ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.Sig{q, am, bm}, pars_sig(ds, q, ax, bx, am, bm, pax, pbx), pars_sig(ds, q, ay, by, am, bm, pay, pby)}

def pars_tup(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b2}>:
  P.trans(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b}, Bk.Term.Tup{q, a2, b2}, Ps.tup_a(ds, q, b, a, a2, pa, a, {==}), Ps.tup_b(ds, q, a2, b, b2, pb, b, {==}))

def conv_tup(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.Tup{q, ax, bx}, Bk.Term.Tup{q, ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.Tup{q, am, bm}, pars_tup(ds, q, ax, bx, am, bm, pax, pbx), pars_tup(ds, q, ay, by, am, bm, pay, pby)}

def pars_app(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.App{q, a, b}, Bk.Term.App{q, a2, b2}>:
  P.trans(ds, Bk.Term.App{q, a, b}, Bk.Term.App{q, a2, b}, Bk.Term.App{q, a2, b2}, Ps.app_f(ds, q, b, a, a2, pa, a, {==}), Ps.app_x(ds, q, a2, b, b2, pb, b, {==}))

def conv_app(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.App{q, ax, bx}, Bk.Term.App{q, ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.App{q, am, bm}, pars_app(ds, q, ax, bx, am, bm, pax, pbx), pars_app(ds, q, ay, by, am, bm, pay, pby)}

def pars_prj(-ds: List<&2, Bk.Def>, +a: Bk.Term, +a2: Bk.Term, pa: Th.Pars<ds, a, a2>) -> Th.Pars<ds, Bk.Term.Prj{a}, Bk.Term.Prj{a2}>:
  Ps.prj_h(ds, a, a2, pa, a, {==})

def conv_prj(-ds: List<&2, Bk.Def>, +ax: Bk.Term, +ay: Bk.Term, ca: Th.Conv<ds, ax, ay>) -> Th.Conv<ds, Bk.Term.Prj{ax}, Bk.Term.Prj{ay}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      Th.Conv{Bk.Term.Prj{am}, pars_prj(ds, ax, am, pax), pars_prj(ds, ay, am, pay)}

def pars_mat(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>) -> Th.Pars<ds, Bk.Term.Mat{k, a, b}, Bk.Term.Mat{k, a2, b2}>:
  P.trans(ds, Bk.Term.Mat{k, a, b}, Bk.Term.Mat{k, a2, b}, Bk.Term.Mat{k, a2, b2}, Ps.mat_h(ds, k, b, a, a2, pa, a, {==}), Ps.mat_m(ds, k, a2, b, b2, pb, b, {==}))

def conv_mat(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +ax: Bk.Term, +bx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>) -> Th.Conv<ds, Bk.Term.Mat{k, ax, bx}, Bk.Term.Mat{k, ay, by}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          Th.Conv{Bk.Term.Mat{k, am, bm}, pars_mat(ds, k, ax, bx, am, bm, pax, pbx), pars_mat(ds, k, ay, by, am, bm, pay, pby)}

def pars_eql(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +c2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>, pc: Th.Pars<ds, c, c2>) -> Th.Pars<ds, Bk.Term.Eql{a, b, c}, Bk.Term.Eql{a2, b2, c2}>:
  P.trans(ds, Bk.Term.Eql{a, b, c}, Bk.Term.Eql{a2, b, c}, Bk.Term.Eql{a2, b2, c2}, Ps.eql_a(ds, b, c, a, a2, pa, a, {==}), P.trans(ds, Bk.Term.Eql{a2, b, c}, Bk.Term.Eql{a2, b2, c}, Bk.Term.Eql{a2, b2, c2}, Ps.eql_b(ds, a2, c, b, b2, pb, b, {==}), Ps.eql_T(ds, a2, b2, c, c2, pc, c, {==})))

def conv_eql(-ds: List<&2, Bk.Def>, +ax: Bk.Term, +bx: Bk.Term, +cx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, +cy: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>, cc: Th.Conv<ds, cx, cy>) -> Th.Conv<ds, Bk.Term.Eql{ax, bx, cx}, Bk.Term.Eql{ay, by, cy}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          match cc:
            case Th.Conv{+cm, pcx, pcy}:
              Th.Conv{Bk.Term.Eql{am, bm, cm}, pars_eql(ds, ax, bx, cx, am, bm, cm, pax, pbx, pcx), pars_eql(ds, ay, by, cy, am, bm, cm, pay, pby, pcy)}

def pars_rwt(-ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +c2: Bk.Term, pa: Th.Pars<ds, a, a2>, pb: Th.Pars<ds, b, b2>, pc: Th.Pars<ds, c, c2>) -> Th.Pars<ds, Bk.Term.Rwt{a, b, c}, Bk.Term.Rwt{a2, b2, c2}>:
  P.trans(ds, Bk.Term.Rwt{a, b, c}, Bk.Term.Rwt{a2, b, c}, Bk.Term.Rwt{a2, b2, c2}, Ps.rwt_e(ds, b, c, a, a2, pa, a, {==}), P.trans(ds, Bk.Term.Rwt{a2, b, c}, Bk.Term.Rwt{a2, b2, c}, Bk.Term.Rwt{a2, b2, c2}, Ps.rwt_P(ds, a2, c, b, b2, pb, b, {==}), Ps.rwt_f(ds, a2, b2, c, c2, pc, c, {==})))

def conv_rwt(-ds: List<&2, Bk.Def>, +ax: Bk.Term, +bx: Bk.Term, +cx: Bk.Term, +ay: Bk.Term, +by: Bk.Term, +cy: Bk.Term, ca: Th.Conv<ds, ax, ay>, cb: Th.Conv<ds, bx, by>, cc: Th.Conv<ds, cx, cy>) -> Th.Conv<ds, Bk.Term.Rwt{ax, bx, cx}, Bk.Term.Rwt{ay, by, cy}>:
  match ca:
    case Th.Conv{+am, pax, pay}:
      match cb:
        case Th.Conv{+bm, pbx, pby}:
          match cc:
            case Th.Conv{+cm, pcx, pcy}:
              Th.Conv{Bk.Term.Rwt{am, bm, cm}, pars_rwt(ds, ax, bx, cx, am, bm, cm, pax, pbx, pcx), pars_rwt(ds, ay, by, cy, am, bm, cm, pay, pby, pcy)}

def lams_lin(q: Bk.Quan) -> {Th.Quan.lams_as(Th.Quan.lin(q), q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# a λ reduces to the λ of its quantity as conversion sees it
def pars_lam(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +m: Bk.Term, pf: Th.Pars<ds, f, m>) -> Th.Pars<ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{Th.Quan.lin(q), m}>:
  P.trans(ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{q, m}, Bk.Term.Lam{Th.Quan.lin(q), m}, Ps.lam_f(ds, q, f, m, pf, f, {==}), P.one(ds, Bk.Term.Lam{q, m}, Bk.Term.Lam{Th.Quan.lin(q), m}, Th.Par.lam{q, Th.Quan.lin(q), m, m, P.refl(ds, m), lams_lin(q), {==}, {==}}))

# two λs convert when their bodies do and their quantities are one as conversion sees them
def conv_lam(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +p: Bk.Quan, +f: Bk.Term, +g: Bk.Term, e: {Th.Quan.is_eq(Th.Quan.lin(q), Th.Quan.lin(p)) == True{} : Bool}, c: Th.Conv<ds, f, g>) -> Th.Conv<ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{p, g}>:
  match c:
    case Th.Conv{+m, pf, pg}:
      Th.Conv{Bk.Term.Lam{Th.Quan.lin(q), m}, pars_lam(ds, q, f, m, pf), (%Equal.sym(Bk.Quan, Th.Quan.lin(q), Th.Quan.lin(p), Sp.quan_same(Th.Quan.lin(q), Th.Quan.lin(p), e)) : Th.Pars<ds, Bk.Term.Lam{p, g}, Bk.Term.Lam{_, m}>; pars_lam(ds, p, g, m, pg))}

# The cases
# ---------
#
# One lemma for each pair of weak heads of one form: when the pairs that C.Todo.parts gives
# for it convert, the two heads convert. A binder asks ua and ub: its body on the new
# variable, one level up, is its body as its term has it.

def typ_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +x: M.Val, +y: M.Val, -rest: List<&2, C.Todo>, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, y}, rest})) -> Done(ds, ns, l, M.Val.Typ{x}, M.Val.Typ{y}, rest):
  match c:
    case (c1, cr):
      (conv_typ(ds, V.Val.back(ns, l, x), V.Val.back(ns, l, y), c1), cr)

def min_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +x: M.Val, +y: M.Val, +z: M.Val, +w: M.Val, -rest: List<&2, C.Todo>, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, z}, Con{C.Todo.pair{l, y, w}, rest}})) -> Done(ds, ns, l, M.Val.Min{x, y}, M.Val.Min{z, w}, rest):
  match c:
    case (c1, (c2, cr)):
      (conv_min(ds, V.Val.back(ns, l, x), V.Val.back(ns, l, y), V.Val.back(ns, l, z), V.Val.back(ns, l, w), c1, c2), cr)

def tup_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +x: M.Val, +y: M.Val, +p: Bk.Quan, +z: M.Val, +w: M.Val, -rest: List<&2, C.Todo>, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, z}, Con{C.Todo.pair{l, y, w}, rest}})) -> Done(ds, ns, l, M.Val.Tup{q, x, y}, M.Val.Tup{p, z, w}, rest):
  match c:
    case (c1, (c2, cr)):
      %Sp.quan_same(q, p, e) : Done(ds, ns, l, M.Val.Tup{q, x, y}, M.Val.Tup{_, z, w}, rest)
      (conv_tup(ds, q, V.Val.back(ns, l, x), V.Val.back(ns, l, y), V.Val.back(ns, l, z), V.Val.back(ns, l, w), c1, c2), cr)

def eql_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +x: M.Val, +y: M.Val, +u: M.Val, +z: M.Val, +w: M.Val, +v: M.Val, -rest: List<&2, C.Todo>, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, z}, Con{C.Todo.pair{l, y, w}, Con{C.Todo.pair{l, u, v}, rest}}})) -> Done(ds, ns, l, M.Val.Eql{x, y, u}, M.Val.Eql{z, w, v}, rest):
  match c:
    case (c1, (c2, (c3, cr))):
      (conv_eql(ds, V.Val.back(ns, l, x), V.Val.back(ns, l, y), V.Val.back(ns, l, u), V.Val.back(ns, l, z), V.Val.back(ns, l, w), V.Val.back(ns, l, v), c1, c2, c3), cr)

def prj_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +h: T.Tm, +env: List<&2, M.Val>, +g: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, M.Val.Lazy{h, env}, M.Val.Lazy{g, enw}}, rest})) -> Done(ds, ns, l, M.Val.Prj{h, env}, M.Val.Prj{g, enw}, rest):
  match c:
    case (c1, cr):
      (conv_prj(ds, V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, g, enw, 0n), c1), cr)

def mat_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +k: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>, +j: T.Label, +g: T.Tm, +n: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, e: {T.Label.is_eq(k, j) == True{} : Bool}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, M.Val.Lazy{h, env}, M.Val.Lazy{g, enw}}, Con{C.Todo.pair{l, M.Val.Lazy{m, env}, M.Val.Lazy{n, enw}}, rest}})) -> Done(ds, ns, l, M.Val.Mat{k, h, m, env}, M.Val.Mat{j, g, n, enw}, rest):
  match c:
    case (c1, (c2, cr)):
      %Sp.label_same(k, j, e) : Done(ds, ns, l, M.Val.Mat{k, h, m, env}, M.Val.Mat{_, g, n, enw}, rest)
      (conv_mat(ds, Mn.Label.back(ns, k), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n), V.Tm.close(ns, l, g, enw, 0n), V.Tm.close(ns, l, n, enw, 0n), c1, c2), cr)

def lam_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +p: Bk.Quan, +g: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, e: {Th.Quan.is_eq(Th.Quan.lin(q), Th.Quan.lin(p)) == True{} : Bool}, ua: {V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}) == V.Tm.close(ns, l, f, env, 1n) : Bk.Term}, ub: {V.Val.back(ns, 1n+l, M.Val.Lazy{g, Con{C.Val.var(l), enw}}) == V.Tm.close(ns, l, g, enw, 1n) : Bk.Term}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}, M.Val.Lazy{g, Con{C.Val.var(l), enw}}}, rest})) -> Done(ds, ns, l, M.Val.Lam{q, f, env}, M.Val.Lam{p, g, enw}, rest):
  match c:
    case (c1, cr):
      (conv_lam(ds, q, p, V.Tm.close(ns, l, f, env, 1n), V.Tm.close(ns, l, g, enw, 1n), e, (%ua : Th.Conv<ds, _, V.Tm.close(ns, l, g, enw, 1n)>; %ub : Th.Conv<ds, V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}), _>; c1)), cr)

def all_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +x: M.Val, +f: T.Tm, +env: List<&2, M.Val>, +p: Bk.Quan, +y: M.Val, +g: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, ua: {V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}) == V.Tm.close(ns, l, f, env, 1n) : Bk.Term}, ub: {V.Val.back(ns, 1n+l, M.Val.Lazy{g, Con{C.Val.var(l), enw}}) == V.Tm.close(ns, l, g, enw, 1n) : Bk.Term}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, y}, Con{C.Todo.pair{1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}, M.Val.Lazy{g, Con{C.Val.var(l), enw}}}, rest}})) -> Done(ds, ns, l, M.Val.All{q, x, f, env}, M.Val.All{p, y, g, enw}, rest):
  match c:
    case (c1, (c2, cr)):
      %Sp.quan_same(q, p, e) : Done(ds, ns, l, M.Val.All{q, x, f, env}, M.Val.All{_, y, g, enw}, rest)
      (conv_all(ds, q, V.Val.back(ns, l, x), V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, y), V.Tm.close(ns, l, g, enw, 1n), c1, (%ua : Th.Conv<ds, _, V.Tm.close(ns, l, g, enw, 1n)>; %ub : Th.Conv<ds, V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}), _>; c2)), cr)

def sig_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +x: M.Val, +f: T.Tm, +env: List<&2, M.Val>, +p: Bk.Quan, +y: M.Val, +g: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, ua: {V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}) == V.Tm.close(ns, l, f, env, 1n) : Bk.Term}, ub: {V.Val.back(ns, 1n+l, M.Val.Lazy{g, Con{C.Val.var(l), enw}}) == V.Tm.close(ns, l, g, enw, 1n) : Bk.Term}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, y}, Con{C.Todo.pair{1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}, M.Val.Lazy{g, Con{C.Val.var(l), enw}}}, rest}})) -> Done(ds, ns, l, M.Val.Sig{q, x, f, env}, M.Val.Sig{p, y, g, enw}, rest):
  match c:
    case (c1, (c2, cr)):
      %Sp.quan_same(q, p, e) : Done(ds, ns, l, M.Val.Sig{q, x, f, env}, M.Val.Sig{_, y, g, enw}, rest)
      (conv_sig(ds, q, V.Val.back(ns, l, x), V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, y), V.Tm.close(ns, l, g, enw, 1n), c1, (%ua : Th.Conv<ds, _, V.Tm.close(ns, l, g, enw, 1n)>; %ub : Th.Conv<ds, V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}), _>; c2)), cr)

def rwt_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +x: M.Val, +t: T.Tm, +f: T.Tm, +env: List<&2, M.Val>, +y: M.Val, +s: T.Tm, +g: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, ua: {V.Val.back(ns, 2n+l, M.Val.Lazy{t, Con{C.Val.var(1n+l), Con{C.Val.var(l), env}}}) == V.Tm.close(ns, l, t, env, 2n) : Bk.Term}, ub: {V.Val.back(ns, 2n+l, M.Val.Lazy{s, Con{C.Val.var(1n+l), Con{C.Val.var(l), enw}}}) == V.Tm.close(ns, l, s, enw, 2n) : Bk.Term}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, y}, Con{C.Todo.pair{2n+l, M.Val.Lazy{t, Con{C.Val.var(1n+l), Con{C.Val.var(l), env}}}, M.Val.Lazy{s, Con{C.Val.var(1n+l), Con{C.Val.var(l), enw}}}}, Con{C.Todo.pair{l, M.Val.Lazy{f, env}, M.Val.Lazy{g, enw}}, rest}}})) -> Done(ds, ns, l, M.Val.Rigid{M.Head.Rwt{x, t, f, env}, Nil{}}, M.Val.Rigid{M.Head.Rwt{y, s, g, enw}, Nil{}}, rest):
  match c:
    case (c1, (c2, (c3, cr))):
      (conv_rwt(ds, V.Val.back(ns, l, x), V.Tm.close(ns, l, t, env, 2n), V.Tm.close(ns, l, f, env, 0n), V.Val.back(ns, l, y), V.Tm.close(ns, l, s, enw, 2n), V.Tm.close(ns, l, g, enw, 0n), c1, (%ua : Th.Conv<ds, _, V.Tm.close(ns, l, s, enw, 2n)>; %ub : Th.Conv<ds, V.Val.back(ns, 2n+l, M.Val.Lazy{t, Con{C.Val.var(1n+l), Con{C.Val.var(l), env}}}), _>; c2), c3), cr)

def var_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +i: Nat, +j: Nat, +e: {Nat.is_eq(i, j) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Var{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Var{j}, Nil{}})>:
  %K.eq.nat(i, j, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Var{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Var{_}, Nil{}})>
  P.conv_refl(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Var{i}, Nil{}}))

def def_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +i: Nat, +j: Nat, +e: {Nat.is_eq(i, j) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{j}, Nil{}})>:
  %K.eq.nat(i, j, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{_}, Nil{}})>
  P.conv_refl(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{i}, Nil{}}))

def out_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +i: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +e: {Nm.Name.same(i, j) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Out{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Out{j}, Nil{}})>:
  %Sp.name_same(i, j, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Out{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Out{_}, Nil{}})>
  P.conv_refl(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Out{i}, Nil{}}))

def lab_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +i: T.Label, +j: T.Label, +e: {T.Label.is_eq(i, j) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Lab{i}), V.Val.back(ns, l, M.Val.Lab{j})>:
  %Sp.label_same(i, j, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Lab{i}), V.Val.back(ns, l, M.Val.Lab{_})>
  P.conv_refl(ds, V.Val.back(ns, l, M.Val.Lab{i}))

# the term of a call with one argument more
def back_app(-ns: Sh.Names, -l: Nat, g: M.Head, -q: Bk.Quan, -x: M.Val, -xt: List<&2, M.Arg>) -> {V.Val.back(ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}) == Bk.Term.App{q, V.Val.back(ns, l, M.Val.Rigid{g, xt}), V.Val.back(ns, l, x)} : Bk.Term}:
  match g:
    case M.Head.Var{i}:
      {==}
    case M.Head.Def{d}:
      {==}
    case M.Head.Out{k}:
      {==}
    case M.Head.Cut{f}:
      {==}
    case M.Head.Rwt{e, P, f, env}:
      {==}

# an argument more on two calls that stay
def app_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +g: M.Head, +h: M.Head, +q: Bk.Quan, +p: Bk.Quan, +x: M.Val, +y: M.Val, +xt: List<&2, M.Arg>, +yt: List<&2, M.Arg>, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, cx: Th.Conv<ds, V.Val.back(ns, l, x), V.Val.back(ns, l, y)>, cf: Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{g, xt}), V.Val.back(ns, l, M.Val.Rigid{h, yt})>) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}), V.Val.back(ns, l, M.Val.Rigid{h, Con{M.Arg{p, y}, yt}})>:
  %Sp.quan_same(q, p, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}), V.Val.back(ns, l, M.Val.Rigid{h, Con{M.Arg{_, y}, yt}})>
  %Equal.sym(Bk.Term, V.Val.back(ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}), Bk.Term.App{q, V.Val.back(ns, l, M.Val.Rigid{g, xt}), V.Val.back(ns, l, x)}, back_app(ns, l, g, q, x, xt)) : Th.Conv<ds, _, V.Val.back(ns, l, M.Val.Rigid{h, Con{M.Arg{q, y}, yt}})>
  %Equal.sym(Bk.Term, V.Val.back(ns, l, M.Val.Rigid{h, Con{M.Arg{q, y}, yt}}), Bk.Term.App{q, V.Val.back(ns, l, M.Val.Rigid{h, yt}), V.Val.back(ns, l, y)}, back_app(ns, l, h, q, y, yt)) : Th.Conv<ds, Bk.Term.App{q, V.Val.back(ns, l, M.Val.Rigid{g, xt}), V.Val.back(ns, l, x)}, _>
  conv_app(ds, q, V.Val.back(ns, l, M.Val.Rigid{g, xt}), V.Val.back(ns, l, x), V.Val.back(ns, l, M.Val.Rigid{h, yt}), V.Val.back(ns, l, y), cf, cx)

# a value that cannot take its argument is the head of its call
def cut_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +f: M.Val, +g: M.Val, c: Th.Conv<ds, V.Val.back(ns, l, f), V.Val.back(ns, l, g)>) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Cut{f}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Cut{g}, Nil{}})>:
  c

# the pairs of a C.Todo.if convert only when its test passed
def if_conv(-ds: List<&2, Bk.Def>, -ns: Sh.Names, c: Bool, -pairs: List<&2, C.Todo>, -rest: List<&2, C.Todo>, x: Todo.Conv(ds, ns, C.Todo.if(c, pairs, rest))) -> Sigma<{c == True{} : Bool}, _ => Todo.Conv(ds, ns, pairs)>:
  match c:
    case True{}:
      ({==}, x)
    case False{}:
      Empty.absurd(Sigma<{False{} == True{} : Bool}, _ => Todo.Conv(ds, ns, pairs)>, x)

# The loop
# --------

def conv_pre(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -x: Bk.Term, -y: Bk.Term, pa: Th.Pars<ds, a, x>, pb: Th.Pars<ds, b, y>, c: Th.Conv<ds, x, y>) -> Th.Conv<ds, a, b>:
  match c:
    case Th.Conv{m, px, py}:
      Th.Conv{m, P.trans(ds, a, x, m, pa, px), P.trans(ds, b, y, m, pb, py)}

def wrap2(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -a: M.Val, -b: M.Val, -x: M.Val, -y: M.Val, -rest: List<&2, C.Todo>, px: Th.Pars<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, x)>, py: Th.Pars<ds, V.Val.back(ns, l, b), V.Val.back(ns, l, y)>, d: Done(ds, ns, l, x, y, rest)) -> Done(ds, ns, l, a, b, rest):
  match d:
    case (cv, cr):
      (conv_pre(ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b), V.Val.back(ns, l, x), V.Val.back(ns, l, y), px, py, cv), cr)

# what is enough for the weak heads x and y is enough for the values a and b that reduce to them
def wrap(~Sc: Nat -> M.Val -> Type, -ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -a: M.Val, -b: M.Val, -x: M.Val, -y: M.Val, -rest: List<&2, C.Todo>, -todo: List<&2, C.Todo>, px: Th.Pars<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, x)>, py: Th.Pars<ds, V.Val.back(ns, l, b), V.Val.back(ns, l, y)>, st: Step(Sc, ds, ns, l, x, y, rest, todo)) -> Step(Sc, ds, ns, l, a, b, rest, todo):
  match st:
    case (sn, k):
      (sn, c => wrap2(ds, ns, l, a, b, x, y, rest, px, py, k(c)))

# one turn of C.Conv.all: what C.Conv.next gives for the two forced values is enough
def pre(~ds: List<&2, Bk.Def>, ~Sc: Nat -> M.Val -> Type, ~ns: Sh.Names, ~parts: Parts(Sc, ds, ns), s1: Bool, s2: Bool, +l: Nat, -a: M.Val, -b: M.Val, +x: M.Val, +y: M.Val, +rest: List<&2, C.Todo>, fx: Forced.if(Sc, s1, ds, ns, l, a, x), fy: Forced.if(Sc, s2, ds, ns, l, b, y), sr: Todo.Scoped(Sc, rest)) -> Step(Sc, ds, ns, l, a, b, rest, C.Conv.next.if(s1 || s2, l, x, y, rest)):
  match s1 s2:
    case True{} True{}:
      (Unit{}, c => Empty.absurd(Done(ds, ns, l, a, b, rest), c))
    case True{} False{}:
      (Unit{}, c => Empty.absurd(Done(ds, ns, l, a, b, rest), c))
    case False{} True{}:
      (Unit{}, c => Empty.absurd(Done(ds, ns, l, a, b, rest), c))
    case False{} False{}:
      match fx:
        case (px, sx):
          match fy:
            case (py, sy):
              wrap(Sc, ds, ns, l, a, b, x, y, rest, C.Todo.parts(l, x, y, rest), px, py, parts(l, x, y, rest, sx, sy, sr))

def finish(~Sc: Nat -> M.Val -> Type, -ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -a: M.Val, -b: M.Val, -rest: List<&2, C.Todo>, -todo: List<&2, C.Todo>, st: Step(Sc, ds, ns, l, a, b, rest, todo), rec: Todo.Scoped(Sc, todo) -> Todo.Conv(ds, ns, todo)) -> Done(ds, ns, l, a, b, rest):
  match st:
    case (sn, k):
      k(rec(sn))

# when C.Conv.all says yes, each pair of todo converts
def all_conv(~ds: List<&2, Bk.Def>, ~Sc: Nat -> M.Val -> Type, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~forces: Forces(Sc, ds, ns, tb), ~parts: Parts(Sc, ds, ns), n: Nat, +m: Nat, todo: List<&2, C.Todo>, +log: List<&2, Nat>, s: Todo.Scoped(Sc, todo), e: {Got.yes(C.Conv.all(n, m, tb, todo, log)) == True{} : Bool}) -> Todo.Conv(ds, ns, todo):
  match n todo:
    case 0n Nil{}:
      Unit{}
    case 1n+p Nil{}:
      Unit{}
    case 0n Con{C.Todo.fail{}, rest}:
      K.ff(Empty, e)
    case 1n+p Con{C.Todo.fail{}, rest}:
      K.ff(Empty, e)
    case 0n Con{C.Todo.stop{}, rest}:
      K.ff(Empty, e)
    case 1n+p Con{C.Todo.stop{}, rest}:
      K.ff(Empty, e)
    case 0n Con{C.Todo.pair{l, a, b}, rest}:
      K.ff(Done(ds, ns, l, a, b, rest), e)
    case 1n+p Con{C.Todo.pair{+l, +a, +b}, +rest}:
      match s:
        case (sa, (sb, sr)):
          finish(Sc, ds, ns, l, a, b, rest, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), pre(ds, Sc, ns, parts, C.Val.is_stop(M.Ran.val(M.Val.force(m, tb, a, log))), C.Val.is_stop(M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))))), l, a, b, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest, forces(m, l, a, log, sa), forces(m, l, b, M.Ran.log(M.Val.force(m, tb, a, log)), sb), sr), sn => all_conv(ds, Sc, ns, tb, forces, parts, p, m, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), sn, e))

def Done.conv(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -a: M.Val, -b: M.Val, d: Done(ds, ns, l, a, b, Nil{})) -> Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  match d:
    case (c, _):
      c

# THE THEOREM. When C.Val.same says yes for the values a and b under l binders, their terms
# convert in the theory of the book ds
def same_conv(~ds: List<&2, Bk.Def>, ~Sc: Nat -> M.Val -> Type, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~forces: Forces(Sc, ds, ns, tb), ~parts: Parts(Sc, ds, ns), +m: Nat, +l: Nat, +a: M.Val, +b: M.Val, +log: List<&2, Nat>, sa: Sc(l, a), sb: Sc(l, b), e: {Got.yes(C.Val.same(m, tb, l, a, b, log)) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  Done.conv(ds, ns, l, a, b, all_conv(ds, Sc, ns, tb, forces, parts, 4000000000n, m, Con{C.Todo.pair{l, a, b}, Nil{}}, log, (sa, (sb, Unit{})), e))

# Alike
# -----

# the hypothesis on C.Val.peel, as Forces: the term of a value reduces to the term of what
# C.Val.peel gives for it on no argument, and the invariant is kept. OPEN: see the end
def Peels(~Sc: Nat -> M.Val -> Type, ds: List<&2, Bk.Def>, ns: Sh.Names) -> Type:
  @l: Nat -> @v: M.Val -> Sc(l, v) -> Forced.if(Sc, C.Val.is_stop(C.Val.peel(1000n, v, Nil{})), ds, ns, l, v, C.Val.peel(1000n, v, Nil{}))

# when C.Alike.all says yes, each pair of todo converts
def alike_all(~ds: List<&2, Bk.Def>, ~Sc: Nat -> M.Val -> Type, ~ns: Sh.Names, ~peels: Peels(Sc, ds, ns), ~parts: Parts(Sc, ds, ns), n: Nat, todo: List<&2, C.Todo>, s: Todo.Scoped(Sc, todo), e: {C.Alike.all(n, todo) == True{} : Bool}) -> Todo.Conv(ds, ns, todo):
  match n todo:
    case 0n Nil{}:
      Unit{}
    case 1n+p Nil{}:
      Unit{}
    case 0n Con{C.Todo.fail{}, rest}:
      K.ff(Empty, e)
    case 1n+p Con{C.Todo.fail{}, rest}:
      K.ff(Empty, e)
    case 0n Con{C.Todo.stop{}, rest}:
      K.ff(Empty, e)
    case 1n+p Con{C.Todo.stop{}, rest}:
      K.ff(Empty, e)
    case 0n Con{C.Todo.pair{l, a, b}, rest}:
      K.ff(Done(ds, ns, l, a, b, rest), e)
    case 1n+p Con{C.Todo.pair{+l, +a, +b}, +rest}:
      match s:
        case (sa, (sb, sr)):
          finish(Sc, ds, ns, l, a, b, rest, C.Conv.next(l, C.Val.peel(1000n, a, Nil{}), C.Val.peel(1000n, b, Nil{}), rest), pre(ds, Sc, ns, parts, C.Val.is_stop(C.Val.peel(1000n, a, Nil{})), C.Val.is_stop(C.Val.peel(1000n, b, Nil{})), l, a, b, C.Val.peel(1000n, a, Nil{}), C.Val.peel(1000n, b, Nil{}), rest, peels(l, a, sa), peels(l, b, sb), sr), sn => alike_all(ds, Sc, ns, peels, parts, p, C.Conv.next(l, C.Val.peel(1000n, a, Nil{}), C.Val.peel(1000n, b, Nil{}), rest), sn, e))

# when C.Val.alike says yes for the values a and b under l binders, their terms convert in
# the theory of the book ds, with no table of bodies
def alike_conv(~ds: List<&2, Bk.Def>, ~Sc: Nat -> M.Val -> Type, ~ns: Sh.Names, ~peels: Peels(Sc, ds, ns), ~parts: Parts(Sc, ds, ns), +l: Nat, +a: M.Val, +b: M.Val, sa: Sc(l, a), sb: Sc(l, b), e: {C.Val.alike(l, a, b) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  Done.conv(ds, ns, l, a, b, alike_all(ds, Sc, ns, peels, parts, 256n, Con{C.Todo.pair{l, a, b}, Nil{}}, (sa, (sb, Unit{})), e))

# Open
# ----
#
# Not proven. Each statement is as it would be proven, with what blocks it.
#
# Parts (the hypothesis ~parts of same_conv and alike_conv), from a hypothesis on the
# invariant alone:
#
#   def parts_sound(~ds, ~Sc, ~ns, ~keeps: Keeps(Sc, ns), l, a, b, rest,
#     sa: Sc(l, a), sb: Sc(l, b), sr: Todo.Scoped(Sc, rest)
#   ) -> Step(Sc, ds, ns, l, a, b, rest, C.Todo.parts(l, a, b, rest))
#
#   Keeps: Sc(l, w) gives Sc for each part of the weak head w that C.Todo.parts makes a pair
#   of (a body of a binder on C.Val.var(l), at the level 1n+l; the motive of a rewrite on two
#   variables, at 2n+l), and for a binder the equation ua of the case lemmas. The proof is
#   the case lemmas above, put together: one case for each pair of forms of C.Todo.parts (a
#   pair of two forms gives C.Todo.fail, and Todo.Conv of it is Empty); if_conv for each
#   C.Todo.if; app_conv for each pair of arguments of two spines, and var_conv, def_conv,
#   out_conv, cut_conv, rwt_done for the heads; C.Labels.is_eq gives one list (as
#   Sp.labels_same) for two enums. No case is known to fail.
#
#   ua holds for a value whose variables are below l and whose terms have a value for each
#   variable. It needs, for the kernel's terms: subst_inst (e1 of ./machine.bend),
#   {Ev.Term.inst(Ev.Term.shift(t, 1n, 1n), Bk.Term.Var{0n}) == t}, and for the values
#   {V.Val.back(ns, 1n+l, v) == Th.Term.up(V.Val.back(ns, l, v))}.
#
# Forces: force_pars of ./machine.bend gives the run; that a run keeps the invariant is a
# second induction on M.Machine.run.
#
# Peels: an induction on the fuel of C.Val.peel, on a spine of arguments:
#   Th.Pars<ds, Ev.Term.spine(V.Args.back(ns, l, sp), V.Val.back(ns, l, v)),
#     V.Val.back(ns, l, C.Val.peel(n, v, sp))> when the result is no M.Val.Stop{}.
#   Each case is a step lemma of ./machine.bend (unann, unlet, beta) or no step.
#
# fits_fits: when C.Val.fits says yes, Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>;
# suits_fits: the same for C.Val.suits. The loop is all_conv's, with Th.Fits.trans and
# Th.Fits.conv around the two forced values, all_conv for C.Fit.eq, and Th.Fits.all with ua
# and ub for two ∀s. What blocks it is C.Fit.qge. Th.Fits.typ asks, for EACH list of terms e,
# that Th.Conv<ds, subst(h, e), Q2> gives Th.Conv<ds, subst(g, e), Q2>. The leaf of C.Val.qge
# that compares g and h by C.Conv.all gives it only with two lemmas that ../../../Theory/proofs
# does not have: Th.Pars is kept by Ev.Term.subst, and Th.Pars is confluent (Th.Conv is a
# common reduct, so it is not transitive without it). It also needs that the label of a
# quantity has the quantity's name: {Mn.Label.back(ns, T.Label.quan(q)) == Ev.Quan.name(q)}.
