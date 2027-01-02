import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/par.bend as Pr
import ../../../Theory/proofs/meta_conv.bend as MC
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Nq
import ../../../Shared/proofs/nat.bend as Nn
import ../store.bend as S
import ../conv.bend as Cv
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ../../../Shared/proofs/order.bend as Ord
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A3
import ./subst_join.bend as Ssubst_

# Two terms of one kind
# =====================
#
# Their parts are the questions: when these convert, so do the terms.

# Conversion of forms, as Data
# ----------------------------


def cv_tup(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term, +b1: Bk.Term, +b2: Bk.Term, ca: TD.ConvD<ds, a1, a2>, cb: TD.ConvD<ds, b1, b2>) -> TD.ConvD<ds, Bk.Term.Tup{q, a1, b1}, Bk.Term.Tup{q, a2, b2}>:
  TD.ConvD.of(ds, Bk.Term.Tup{q, a1, b1}, Bk.Term.Tup{q, a2, b2}, MC.conv_tup(ds, q, a1, b1, a2, b2, TD.ConvD.th(ds, a1, a2, ca), TD.ConvD.th(ds, b1, b2, cb)))

# conversion takes the quantity of a λ as linear
def cv_lin(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term) -> TD.ConvD<ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{Th.Quan.lin(q), f}>:
  +t1: Bk.Term = Bk.Term.Lam{Th.Quan.lin(q), f}
  TD.ConvD.of(ds, Bk.Term.Lam{q, f}, t1,
    Th.Conv{t1,
      Th.Pars.step{t1, Th.Par.lam{q, Th.Quan.lin(q), f, f, Pr.refl(ds, f), {\{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}} : @q2: Bk.Quan -> K.Yes(Th.Quan.lams_as(Th.Quan.lin(q2), q2))}(q), {==}, {==}}, Th.Pars.refl{{==}}}, Th.Pars.refl{{==}}})

def cv_at(-ds: List<&2, Bk.Def>, -A: Bk.Term, -B: Bk.Term, -A2: Bk.Term, -B2: Bk.Term, ea: {A == A2 : Bk.Term}, eb: {B == B2 : Bk.Term}, x: TD.ConvD<ds, A2, B2>) -> TD.ConvD<ds, A, B>:
  Co.conv_eq(ds, A2, B2, A, B, Equal.sym(Bk.Term, A, A2, ea), Equal.sym(Bk.Term, B, B2, eb), x)

# Parts
# -----
def may_l(-m: St.M, +a: Bool, -b: Bool, h: St.May<m, K.Yes(Bool.and(a, b))>) -> St.May<m, K.Yes(a)>:
  Ssubst_.may_one(m, K.Yes(Bool.and(a, b)), K.Yes(a), x => K.and.l(a, b, x), h)

def may_r(-m: St.M, +a: Bool, -b: Bool, h: St.May<m, K.Yes(Bool.and(a, b))>) -> St.May<m, K.Yes(b)>:
  Ssubst_.may_one(m, K.Yes(Bool.and(a, b)), K.Yes(b), x => K.and.r(a, b, x), h)

def mays_map(-m: St.M, -A: Type, -B: Type, i: Ca.Mays<m, A>, f: A -> B) -> Ca.Mays<m, B>:
  match i:
    case Ca.Mays.dead{_}:
      i
    case Ca.Mays.yes{x}:
      Ca.Mays.yes{f(x)}

def mays_zip(-m: St.M, -A: Type, -B: Type, -D: Type, i: Ca.Mays<m, A>, j: Ca.Mays<m, B>, f: A -> B -> D) -> Ca.Mays<m, D>:
  match i j:
    case Ca.Mays.dead{_} _:
      i
    case Ca.Mays.yes{_} Ca.Mays.dead{_}:
      j
    case Ca.Mays.yes{x} Ca.Mays.yes{y}:
      Ca.Mays.yes{f(x, y)}

# the same number at a higher level
def one_up(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +l: U32, +l2: U32, -a: U32, +A: Bk.Term, h: K.Yes(Nat.is_le(U32.to_nat(l), U32.to_nat(l2))), o: Ca.One<c, w, m, l, a, A>) -> Ca.One<c, w, m, l2, a, A>:
  match o:
    case Ca.One{p, t, b}:
      Ca.One{p, t, Ssubst_.may_one(m, Co.Low(A, l), Co.Low(A, l2), x => Fr.below_up(A, U32.to_nat(l), U32.to_nat(l2), h, x), b)}

# Goals
# -----

def ask_all(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, -Q: Data, +gs: Cv.Goals, +es: List<&2, Ca.Eq>, g: Ca.Goals.Of<c, w, m, l, gs, es>, i: Ca.Mays<m, Ca.Imp(St.Ctx.ds(c), es, Q)>) -> Ca.Asked<c, w, m, Cv.Ask.all{St.st(m), l, gs}, Q>:
  Ca.Asked{w, m, ok, Sl.later_refl(w, m), Ca.Ask.Of.all{l, gs, es, {==}, g, i}}

def ask_when(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, -Q: Data, y: Bool, +gs: Cv.Goals, +es: List<&2, Ca.Eq>, g: Ca.Goals.Of<c, w, m, l, gs, es>, i: K.Yes(y) -> Ca.Mays<m, Ca.Imp(St.Ctx.ds(c), es, Q)>
) -> Ca.Asked<c, w, m, Cv.Ask.when(y, St.st(m), l, gs), Q>:
  match y:
    case True{}:
      ask_all(c, w, m, ok, l, Q, gs, es, g, i({==}))
    case False{}:
      Ca.ask_no(c, w, m, ok, Q)

def goals_nil(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -l: U32) -> Ca.Goals.Of<c, w, m, l, Cv.Goals.nil{}, Nil{}>:
  Ca.Goals.Of.nil{{==}, {==}}

def goals_eq(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, oa: Ca.One<c, w, m, l, a, A>, ob: Ca.One<c, w, m, l, b, B>,
  +rest: Cv.Goals, +more: List<&2, Ca.Eq>, r: Ca.Goals.Of<c, w, m, l, rest, more>
) -> Ca.Goals.Of<c, w, m, l, Cv.Goals.eq{a, b, rest}, Con{Ca.Eq{A, B}, more}>:
  Ca.Goals.Of.eq{a, b, rest, A, B, more, {==}, oa, ob, r, {==}}

def goals_two(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, oa: Ca.One<c, w, m, l, a, A>, ob: Ca.One<c, w, m, l, b, B>,
  +x: U32, +y: U32, +X: Bk.Term, +Y: Bk.Term, ox: Ca.One<c, w, m, l, x, X>, oy: Ca.One<c, w, m, l, y, Y>
) -> Ca.Goals.Of<c, w, m, l, Cv.Goals.eq{a, b, Cv.Ask.one(x, y)}, Con{Ca.Eq{A, B}, Con{Ca.Eq{X, Y}, Nil{}}}>:
  goals_eq(c, w, m, l, a, b, A, B, oa, ob, Cv.Ask.one(x, y), Con{Ca.Eq{X, Y}, Nil{}}, goals_eq(c, w, m, l, x, y, X, Y, ox, oy, Cv.Goals.nil{}, Nil{}, goals_nil(c, w, m, l)))

# The smaller number
# ------------------

def lt_nat(+a: U32, +b: U32, -y: Bool, e: {U32.is_lt(a, b) == y : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == y : Bool}:
  %Nn.lt.to(a, b) : {_ == y : Bool}
  e

def min_to(+a: U32, +b: U32) -> {U32.to_nat(U32.min(a, b)) == Nat.min(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  -t1 = Nat.min(U32.to_nat(a), U32.to_nat(b))
  By.bool.of(U32.is_lt(a, b), y => {U32.to_nat(U32.min(a, b)) == t1 : Nat}, +e => (%Equal.sym(U32, U32.min(a, b), a, Ord.min.lt(a, b, e)) : {U32.to_nat(_) == t1 : Nat}; Equal.sym(Nat, t1, U32.to_nat(a), A3.min.is(U32.to_nat(a), U32.to_nat(b), K.lt.weak(U32.to_nat(a), U32.to_nat(b), lt_nat(a, b, True{}, e))))), +e => (%Equal.sym(U32, U32.min(a, b), b, Ord.min.no(a, b, e)) : {U32.to_nat(_) == t1 : Nat}; Equal.sym(Nat, t1, U32.to_nat(b), K.min.far(U32.to_nat(a), U32.to_nat(b), K.lt.not(U32.to_nat(a), U32.to_nat(b), lt_nat(a, b, False{}, e))))))

# Quantities
# ----------

def quan_eq(+p: U32, +q: U32, h: K.Yes(Cv.Quan.same(p, q))) -> {Mg.Quan.of(p) == Mg.Quan.of(q) : Bk.Quan}:
  Equal.cong(U32, Bk.Quan, x => Mg.Quan.up(U32.to_nat(x)), S.Quan.of(p), S.Quan.of(q), Nq.eq.of(S.Quan.of(p), S.Quan.of(q), h))

def cq_app(-ds: List<&2, Bk.Def>, +p: U32, +q: U32, +f1: Bk.Term, +f2: Bk.Term, +x1: Bk.Term, +x2: Bk.Term, h: K.Yes(Cv.Quan.same(p, q)), x: TD.ConvD<ds, f1, f2>, y: TD.ConvD<ds, x1, x2>) -> TD.ConvD<ds, Mg.App.of(p, f1, x1), Mg.App.of(q, f2, x2)>:
  %quan_eq(p, q, h) : TD.ConvD<ds, Mg.App.of(p, f1, x1), Bk.Term.App{_, f2, x2}>
  TD.ConvD.of(ds, Mg.App.of(p, f1, x1), Mg.App.of(p, f2, x2), MC.conv_app(ds, Mg.Quan.of(p), f1, x1, f2, x2, TD.ConvD.th(ds, f1, f2, x), TD.ConvD.th(ds, x1, x2, y)))

