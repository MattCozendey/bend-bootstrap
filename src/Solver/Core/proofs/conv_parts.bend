import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/par.bend as Pr
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/meta_conv.bend as MC
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Nq
import ../../../Compiler/shared/wasm/sums.bend as Us
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ../../../Compiler/Link/proofs/num_long.bend as Nl
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./array.bend as Ar
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co

# Two terms of one kind
# =====================
#
# Their parts are the questions: when these convert, so do the terms.

# Conversion of forms, as Data
# ----------------------------

def cv_app(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +f1: Bk.Term, +f2: Bk.Term, +x1: Bk.Term, +x2: Bk.Term, cf: TD.ConvD<ds, f1, f2>, cx: TD.ConvD<ds, x1, x2>) -> TD.ConvD<ds, Bk.Term.App{q, f1, x1}, Bk.Term.App{q, f2, x2}>:
  TD.ConvD.of(ds, Bk.Term.App{q, f1, x1}, Bk.Term.App{q, f2, x2}, MC.conv_app(ds, q, f1, x1, f2, x2, TD.ConvD.th(ds, f1, f2, cf), TD.ConvD.th(ds, x1, x2, cx)))

def cv_min(-ds: List<&2, Bk.Def>, +a1: Bk.Term, +a2: Bk.Term, +b1: Bk.Term, +b2: Bk.Term, ca: TD.ConvD<ds, a1, a2>, cb: TD.ConvD<ds, b1, b2>) -> TD.ConvD<ds, Bk.Term.Min{a1, b1}, Bk.Term.Min{a2, b2}>:
  TD.ConvD.of(ds, Bk.Term.Min{a1, b1}, Bk.Term.Min{a2, b2}, MC.conv_min(ds, a1, b1, a2, b2, TD.ConvD.th(ds, a1, a2, ca), TD.ConvD.th(ds, b1, b2, cb)))

def cv_all(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +A1: Bk.Term, +A2: Bk.Term, +B1: Bk.Term, +B2: Bk.Term, cA: TD.ConvD<ds, A1, A2>, cB: TD.ConvD<ds, B1, B2>) -> TD.ConvD<ds, Bk.Term.All{q, A1, B1}, Bk.Term.All{q, A2, B2}>:
  TD.ConvD.of(ds, Bk.Term.All{q, A1, B1}, Bk.Term.All{q, A2, B2}, MC.conv_all(ds, q, A1, B1, A2, B2, TD.ConvD.th(ds, A1, A2, cA), TD.ConvD.th(ds, B1, B2, cB)))

def cv_sig(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +A1: Bk.Term, +A2: Bk.Term, +B1: Bk.Term, +B2: Bk.Term, cA: TD.ConvD<ds, A1, A2>, cB: TD.ConvD<ds, B1, B2>) -> TD.ConvD<ds, Bk.Term.Sig{q, A1, B1}, Bk.Term.Sig{q, A2, B2}>:
  TD.ConvD.of(ds, Bk.Term.Sig{q, A1, B1}, Bk.Term.Sig{q, A2, B2}, MC.conv_sig(ds, q, A1, B1, A2, B2, TD.ConvD.th(ds, A1, A2, cA), TD.ConvD.th(ds, B1, B2, cB)))

def cv_tup(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term, +b1: Bk.Term, +b2: Bk.Term, ca: TD.ConvD<ds, a1, a2>, cb: TD.ConvD<ds, b1, b2>) -> TD.ConvD<ds, Bk.Term.Tup{q, a1, b1}, Bk.Term.Tup{q, a2, b2}>:
  TD.ConvD.of(ds, Bk.Term.Tup{q, a1, b1}, Bk.Term.Tup{q, a2, b2}, MC.conv_tup(ds, q, a1, b1, a2, b2, TD.ConvD.th(ds, a1, a2, ca), TD.ConvD.th(ds, b1, b2, cb)))

def cv_prj(-ds: List<&2, Bk.Def>, +h1: Bk.Term, +h2: Bk.Term, ch: TD.ConvD<ds, h1, h2>) -> TD.ConvD<ds, Bk.Term.Prj{h1}, Bk.Term.Prj{h2}>:
  TD.ConvD.of(ds, Bk.Term.Prj{h1}, Bk.Term.Prj{h2}, MC.conv_prj(ds, h1, h2, TD.ConvD.th(ds, h1, h2, ch)))

def cv_typ(-ds: List<&2, Bk.Def>, +q1: Bk.Term, +q2: Bk.Term, cq: TD.ConvD<ds, q1, q2>) -> TD.ConvD<ds, Bk.Term.Typ{q1}, Bk.Term.Typ{q2}>:
  TD.ConvD.of(ds, Bk.Term.Typ{q1}, Bk.Term.Typ{q2}, MC.conv_typ(ds, q1, q2, TD.ConvD.th(ds, q1, q2, cq)))

def cv_mat(-ds: List<&2, Bk.Def>, +k: Mg.Name, +h1: Bk.Term, +h2: Bk.Term, +m1: Bk.Term, +m2: Bk.Term, ch: TD.ConvD<ds, h1, h2>, cm: TD.ConvD<ds, m1, m2>) -> TD.ConvD<ds, Bk.Term.Mat{k, h1, m1}, Bk.Term.Mat{k, h2, m2}>:
  TD.ConvD.of(ds, Bk.Term.Mat{k, h1, m1}, Bk.Term.Mat{k, h2, m2}, MC.conv_mat(ds, k, h1, m1, h2, m2, TD.ConvD.th(ds, h1, h2, ch), TD.ConvD.th(ds, m1, m2, cm)))

def cv_eql(-ds: List<&2, Bk.Def>, +a1: Bk.Term, +a2: Bk.Term, +b1: Bk.Term, +b2: Bk.Term, +T1: Bk.Term, +T2: Bk.Term, ca: TD.ConvD<ds, a1, a2>, cb: TD.ConvD<ds, b1, b2>, cT: TD.ConvD<ds, T1, T2>) -> TD.ConvD<ds, Bk.Term.Eql{a1, b1, T1}, Bk.Term.Eql{a2, b2, T2}>:
  TD.ConvD.of(ds, Bk.Term.Eql{a1, b1, T1}, Bk.Term.Eql{a2, b2, T2}, MC.conv_eql(ds, a1, b1, T1, a2, b2, T2, TD.ConvD.th(ds, a1, a2, ca), TD.ConvD.th(ds, b1, b2, cb), TD.ConvD.th(ds, T1, T2, cT)))

def cv_rwt(-ds: List<&2, Bk.Def>, +e1: Bk.Term, +e2: Bk.Term, +P1: Bk.Term, +P2: Bk.Term, +f1: Bk.Term, +f2: Bk.Term, ce: TD.ConvD<ds, e1, e2>, cP: TD.ConvD<ds, P1, P2>, cf: TD.ConvD<ds, f1, f2>) -> TD.ConvD<ds, Bk.Term.Rwt{e1, P1, f1}, Bk.Term.Rwt{e2, P2, f2}>:
  TD.ConvD.of(ds, Bk.Term.Rwt{e1, P1, f1}, Bk.Term.Rwt{e2, P2, f2}, MC.conv_rwt(ds, e1, P1, f1, e2, P2, f2, TD.ConvD.th(ds, e1, e2, ce), TD.ConvD.th(ds, P1, P2, cP), TD.ConvD.th(ds, f1, f2, cf)))

def cv_lam(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +f1: Bk.Term, +f2: Bk.Term, cf: TD.ConvD<ds, f1, f2>) -> TD.ConvD<ds, Bk.Term.Lam{q, f1}, Bk.Term.Lam{q, f2}>:
  TD.ConvD.of(ds, Bk.Term.Lam{q, f1}, Bk.Term.Lam{q, f2}, MC.conv_lam(ds, q, f1, f2, TD.ConvD.th(ds, f1, f2, cf)))

def lin_as(q: Bk.Quan) -> {Th.Quan.lams_as(Th.Quan.lin(q), q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# conversion takes the quantity of a λ as linear
def cv_lin(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term) -> TD.ConvD<ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{Th.Quan.lin(q), f}>:
  TD.ConvD.of(ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{Th.Quan.lin(q), f},
    Th.Conv{Bk.Term.Lam{Th.Quan.lin(q), f},
      Th.Pars.step{Bk.Term.Lam{Th.Quan.lin(q), f}, Th.Par.lam{q, Th.Quan.lin(q), f, f, Pr.refl(ds, f), lin_as(q), {==}, {==}}, Th.Pars.refl{{==}}}, Th.Pars.refl{{==}}})

def cv_lams(+ds: List<&2, Bk.Def>, +p: Bk.Quan, +q: Bk.Quan, +f: Bk.Term, +g: Bk.Term, e: {Th.Quan.lin(p) == Th.Quan.lin(q) : Bk.Quan}, x: TD.ConvD<ds, f, g>) -> TD.ConvD<ds, Bk.Term.Lam{p, f}, Bk.Term.Lam{q, g}>:
  +r = Th.Quan.lin(p)
  Ca.cv_trans(ds, Bk.Term.Lam{p, f}, Bk.Term.Lam{r, f}, Bk.Term.Lam{q, g}, cv_lin(ds, p, f),
    Ca.cv_trans(ds, Bk.Term.Lam{r, f}, Bk.Term.Lam{r, g}, Bk.Term.Lam{q, g}, cv_lam(ds, r, f, g, x),
      TD.ConvD.sym(ds, Bk.Term.Lam{q, g}, Bk.Term.Lam{r, g}, (%Equal.sym(Bk.Quan, r, Th.Quan.lin(q), e) : TD.ConvD<ds, Bk.Term.Lam{q, g}, Bk.Term.Lam{_, g}>; cv_lin(ds, q, g)))))

def cv_at(-ds: List<&2, Bk.Def>, -A: Bk.Term, -B: Bk.Term, -A2: Bk.Term, -B2: Bk.Term, ea: {A == A2 : Bk.Term}, eb: {B == B2 : Bk.Term}, x: TD.ConvD<ds, A2, B2>) -> TD.ConvD<ds, A, B>:
  Co.conv_eq(ds, A2, B2, A, B, Equal.sym(Bk.Term, A, A2, ea), Equal.sym(Bk.Term, B, B2, eb), x)

# Parts
# -----

def most_zl(a: Nat, b: Nat, h: {Mg.Most(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a b:
    case 0n b:
      {==}
    case 1n+a 0n:
      h
    case 1n++a 1n++b:
      K.zero.succ({1n+a == 0n : Nat}, Mg.Most(a, b), Equal.sym(Nat, 1n+Mg.Most(a, b), 0n, h))

def most_zr(a: Nat, b: Nat, h: {Mg.Most(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  match a b:
    case 0n b:
      h
    case 1n+a 0n:
      {==}
    case 1n++a 1n++b:
      K.zero.succ({1n+b == 0n : Nat}, Mg.Most(a, b), Equal.sym(Nat, 1n+Mg.Most(a, b), 0n, h))

def sub_le(n: Nat, k: Nat, h: {Nat.sub(n, k) == 0n : Nat}) -> {Nat.is_le(n, k) == True{} : Bool}:
  match n k:
    case 0n +k:
      K.le.of_zero(k)
    case 1n++n 0n:
      K.zero.succ({Nat.is_le(1n+n, 0n) == True{} : Bool}, n, Equal.sym(Nat, 1n+n, 0n, h))
    case 1n+n 1n+k:
      sub_le(n, k, h)

def may_l(-m: St.M, +a: Bool, -b: Bool, h: St.May<m, {Bool.and(a, b) == True{} : Bool}>) -> St.May<m, {a == True{} : Bool}>:
  Ca.may_map(m, {Bool.and(a, b) == True{} : Bool}, {a == True{} : Bool}, h, x => K.and.l(a, b, x))

def may_r(-m: St.M, +a: Bool, -b: Bool, h: St.May<m, {Bool.and(a, b) == True{} : Bool}>) -> St.May<m, {b == True{} : Bool}>:
  Ca.may_map(m, {Bool.and(a, b) == True{} : Bool}, {b == True{} : Bool}, h, x => K.and.r(a, b, x))

def mays_map(-m: St.M, -A: Type, -B: Type, i: Ca.Mays<m, A>, f: A -> B) -> Ca.Mays<m, B>:
  match i:
    case Ca.Mays.dead{e}:
      Ca.Mays.dead{e}
    case Ca.Mays.yes{x}:
      Ca.Mays.yes{f(x)}

def mays_zip(-m: St.M, -A: Type, -B: Type, -D: Type, i: Ca.Mays<m, A>, j: Ca.Mays<m, B>, f: A -> B -> D) -> Ca.Mays<m, D>:
  match i j:
    case Ca.Mays.dead{e} _:
      Ca.Mays.dead{e}
    case Ca.Mays.yes{x} Ca.Mays.dead{e}:
      Ca.Mays.dead{e}
    case Ca.Mays.yes{x} Ca.Mays.yes{y}:
      Ca.Mays.yes{f(x, y)}

# the same number at a higher level
def one_up(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +l: U32, +l2: U32, -a: U32, +A: Bk.Term, h: {Nat.is_le(U32.to_nat(l), U32.to_nat(l2)) == True{} : Bool}, o: Ca.One<c, w, m, l, a, A>) -> Ca.One<c, w, m, l2, a, A>:
  match o:
    case Ca.One{p, t, b}:
      Ca.One{p, t, Ca.may_map(m, Co.Low(A, l), Co.Low(A, l2), b, x => Fr.below_up(A, U32.to_nat(l), U32.to_nat(l2), h, x))}

# Goals
# -----

def ask_all(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, -Q: Data, +gs: Cv.Goals, +es: List<&2, Ca.Eq>, g: Ca.Goals.Of<c, w, m, l, gs, es>, i: Ca.Mays<m, Ca.Imp(St.Ctx.ds(c), es, Q)>) -> Ca.Asked<c, w, m, Cv.Ask.all{St.st(m), l, gs}, Q>:
  Ca.Asked{w, m, ok, Sl.later_refl(w, m), Ca.Ask.Of.all{l, gs, es, {==}, g, i}}

def ask_when(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, -Q: Data, y: Bool, +gs: Cv.Goals, +es: List<&2, Ca.Eq>, g: Ca.Goals.Of<c, w, m, l, gs, es>, i: {y == True{} : Bool} -> Ca.Mays<m, Ca.Imp(St.Ctx.ds(c), es, Q)>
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

def nmin_lt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n b:
      {==}
    case 1n++a 0n:
      K.ff({0n == 1n+a : Nat}, h)
    case 1n++a 1n++b:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.min(a, b), a, nmin_lt(a, b, h))

def nmin_no(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.min(a, b) == b : Nat}:
  match a b:
    case +a 0n:
      Nn.min.zero(a)
    case 0n 1n++b:
      K.ff({0n == 1n+b : Nat}, h)
    case 1n++a 1n++b:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.min(a, b), b, nmin_no(a, b, h))

def lt_nat(+a: U32, +b: U32, -y: Bool, e: {U32.is_lt(a, b) == y : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == y : Bool}:
  %Nn.lt.to(a, b) : {_ == y : Bool}
  e

def min_if(+a: U32, +b: U32, y: Bool, +e: {U32.is_lt(a, b) == y : Bool}) -> {U32.to_nat(U32.min(a, b)) == Nat.min(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match y:
    case True{}:
      %Equal.sym(U32, U32.min(a, b), a, Nl.min.lt(a, b, e)) : {U32.to_nat(_) == Nat.min(U32.to_nat(a), U32.to_nat(b)) : Nat}
      Equal.sym(Nat, Nat.min(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(a), nmin_lt(U32.to_nat(a), U32.to_nat(b), K.lt.weak(U32.to_nat(a), U32.to_nat(b), lt_nat(a, b, True{}, e))))
    case False{}:
      %Equal.sym(U32, U32.min(a, b), b, Nl.min.no(a, b, e)) : {U32.to_nat(_) == Nat.min(U32.to_nat(a), U32.to_nat(b)) : Nat}
      Equal.sym(Nat, Nat.min(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(b), nmin_no(U32.to_nat(a), U32.to_nat(b), K.lt.not(U32.to_nat(a), U32.to_nat(b), lt_nat(a, b, False{}, e))))

def min_to(+a: U32, +b: U32) -> {U32.to_nat(U32.min(a, b)) == Nat.min(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  min_if(a, b, U32.is_lt(a, b), {==})

# Quantities
# ----------

def quan_eq(+p: U32, +q: U32, h: {Cv.Quan.same(p, q) == True{} : Bool}) -> {Mg.Quan.of(p) == Mg.Quan.of(q) : Bk.Quan}:
  Equal.cong(U32, Bk.Quan, x => Mg.Quan.up(U32.to_nat(x)), S.Quan.of(p), S.Quan.of(q), Nq.eq.of(S.Quan.of(p), S.Quan.of(q), h))

def cq_app(-ds: List<&2, Bk.Def>, +p: U32, +q: U32, +f1: Bk.Term, +f2: Bk.Term, +x1: Bk.Term, +x2: Bk.Term, h: {Cv.Quan.same(p, q) == True{} : Bool}, x: TD.ConvD<ds, f1, f2>, y: TD.ConvD<ds, x1, x2>) -> TD.ConvD<ds, Bk.Term.App{Mg.Quan.of(p), f1, x1}, Bk.Term.App{Mg.Quan.of(q), f2, x2}>:
  %quan_eq(p, q, h) : TD.ConvD<ds, Bk.Term.App{Mg.Quan.of(p), f1, x1}, Bk.Term.App{_, f2, x2}>
  cv_app(ds, Mg.Quan.of(p), f1, f2, x1, x2, x, y)

def cq_tup(-ds: List<&2, Bk.Def>, +p: U32, +q: U32, +a1: Bk.Term, +a2: Bk.Term, +b1: Bk.Term, +b2: Bk.Term, h: {Cv.Quan.same(p, q) == True{} : Bool}, x: TD.ConvD<ds, a1, a2>, y: TD.ConvD<ds, b1, b2>) -> TD.ConvD<ds, Bk.Term.Tup{Mg.Quan.of(p), a1, b1}, Bk.Term.Tup{Mg.Quan.of(q), a2, b2}>:
  %quan_eq(p, q, h) : TD.ConvD<ds, Bk.Term.Tup{Mg.Quan.of(p), a1, b1}, Bk.Term.Tup{_, a2, b2}>
  cv_tup(ds, Mg.Quan.of(p), a1, a2, b1, b2, x, y)

def cq_all(-ds: List<&2, Bk.Def>, +p: U32, +q: U32, +A1: Bk.Term, +A2: Bk.Term, +B1: Bk.Term, +B2: Bk.Term, h: {Cv.Quan.same(p, q) == True{} : Bool}, x: TD.ConvD<ds, A1, A2>, y: TD.ConvD<ds, B1, B2>) -> TD.ConvD<ds, Bk.Term.All{Mg.Quan.of(p), A1, B1}, Bk.Term.All{Mg.Quan.of(q), A2, B2}>:
  %quan_eq(p, q, h) : TD.ConvD<ds, Bk.Term.All{Mg.Quan.of(p), A1, B1}, Bk.Term.All{_, A2, B2}>
  cv_all(ds, Mg.Quan.of(p), A1, A2, B1, B2, x, y)

def cq_sig(-ds: List<&2, Bk.Def>, +p: U32, +q: U32, +A1: Bk.Term, +A2: Bk.Term, +B1: Bk.Term, +B2: Bk.Term, h: {Cv.Quan.same(p, q) == True{} : Bool}, x: TD.ConvD<ds, A1, A2>, y: TD.ConvD<ds, B1, B2>) -> TD.ConvD<ds, Bk.Term.Sig{Mg.Quan.of(p), A1, B1}, Bk.Term.Sig{Mg.Quan.of(q), A2, B2}>:
  %quan_eq(p, q, h) : TD.ConvD<ds, Bk.Term.Sig{Mg.Quan.of(p), A1, B1}, Bk.Term.Sig{_, A2, B2}>
  cv_sig(ds, Mg.Quan.of(p), A1, A2, B1, B2, x, y)

