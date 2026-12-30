# Prims: calls that take a function
# =================================
#
# Float.round.if and Float.normalize.if take what comes next as a function of Unit, and an
# argument of a call is a plain term in the other proofs. Their calls are here.

import Base
import ../../../Shared/num/float.bend as Fl
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./ctx.bend as C
import ./call.bend as L
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P
import ./divide.bend as Dv
import ./fl_enc.bend as En

# a plain term t below d binders, after v is put in for the variable d
def down(+t: Bk.Term, +v: Bk.Term, +d: Nat, +h: C.Pl(t)) -> {El.Term.subst(El.Term.shift(t, 1n+d, 0n), [v], d) == El.Term.shift(t, d, 0n) : Bk.Term}:
  %Equal.sym(Bk.Term, El.Term.shift(t, 1n+d, 0n), t, Dv.shift.plain(t, 1n+d, 0n, h)) : {El.Term.subst(_, [v], d) == El.Term.shift(t, d, 0n) : Bk.Term}
  %Equal.sym(Bk.Term, El.Term.shift(t, d, 0n), t, Dv.shift.plain(t, d, 0n, h)) : {El.Term.subst(t, [v], d) == _ : Bk.Term}
  Dv.subst.plain(t, [v], d, h)

def down0(+t: Bk.Term, +v: Bk.Term, +h: C.Pl(t)) -> {El.Term.subst(El.Term.shift(t, 1n, 0n), [v], 0n) == t : Bk.Term}:
  Equal.sym(Bk.Term, t, El.Term.subst(Dv.up(t), [v], 0n), Dv.back(t, v, h))

# a let that does not run
def dead(+ds: List<&2, Bk.Def>, +v: Bk.Term, +f: Bk.Term, +y: E.X, e: {El.Term.inst(f, v) == E.X.tm(y, Bk.Term.Efq{}) : Bk.Term}, h: E.X.ok(ds, y, True{})) -> E.Ev(ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f}, E.X.res(y)):
  K.both(K.Rn(ds, E.X.tm(y, Bk.Term.Efq{}), E.X.res(y)), C.Pl(E.X.res(y)), E.Ev(ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f}, E.X.res(y)), E.ev(y, True{}, ds, h), r => p =>
    (K.rn.step(ds, Bk.Term.Let{Bk.Quan.Q0{}, v, f}, E.X.tm(y, Bk.Term.Efq{}), E.X.res(y), Equal.cong(Bk.Term, Maybe<Bk.Term>, t => Some{t}, El.Term.inst(f, v), E.X.tm(y, Bk.Term.Efq{}), e), r), p))

# The arguments of such a call
# ----------------------------

def on(f: Bk.Term, x: Bk.Term) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, f, x}

def arg(x: Bk.Term) -> El.Arg:
  El.Arg{Bk.Quan.Q1{}, x}

def fn(g: Bk.Term) -> Bk.Term:
  Bk.Term.Lam{Bk.Quan.Q1{}, g}

def Waits(b: Bk.Term, ys: List<&2, El.Arg>) -> Data:
  {El.Eval.walk(b, Nil{}, ys) == Some{None{}} : Maybe<Maybe<Bk.Term>>}

# f0 is the def k with arguments, that waits for x, z and the function g, and then goes on with u
def go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +hb: L.Body(ds, k, b), +f0: Bk.Term, +y0: List<&2, El.Arg>, +s0: L.Sp<ds, k, f0, y0>,
  +X: Bk.Term, +x: Bk.Term, +Z: Bk.Term, +z: Bk.Term, +g: Bk.Term, +u: Bk.Term, -r: Bk.Term, hx: E.Ev(ds, X, x), hz: E.Ev(ds, Z, z),
  w0: Waits(b, y0), w1: Waits(b, L.app(y0, [arg(x)])), w2: Waits(b, L.app(L.app(y0, [arg(x)]), [arg(z)])),
  w3: {El.Eval.walk(b, Nil{}, L.app(L.app(L.app(y0, [arg(x)]), [arg(z)]), [arg(fn(g))])) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, hu: K.Rn(ds, u, r)) ->
  K.Rn(ds, on(on(on(f0, X), Z), fn(g)), r):
  (rx, px) = hx
  (rz, pz) = hz
  +vx = C.pl.vl(x, ds, px)
  +vz = C.pl.vl(z, ds, pz)
  +y1 = L.app(y0, [arg(x)])
  +y2 = L.app(y1, [arg(z)])
  +f1 = on(f0, x)
  +f2 = on(f1, z)
  +v0 = L.sp.val(ds, k, f0, y0, s0, Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, f0), El.Eval.walk(b, Nil{}, y0), Some{None{}}, L.sp.walk(ds, k, b, f0, y0, s0, hb), w0))
  +s1 = L.sp.next(ds, k, f0, y0, s0, v0, Bk.Quan.Q1{}, x, vx)
  +v1 = L.sp.val(ds, k, f1, y1, s1, Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, f1), El.Eval.walk(b, Nil{}, y1), Some{None{}}, L.sp.walk(ds, k, b, f1, y1, s1, hb), w1))
  +s2 = L.sp.next(ds, k, f1, y1, s1, v1, Bk.Quan.Q1{}, z, vz)
  +v2 = L.sp.val(ds, k, f2, y2, s2, Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, f2), El.Eval.walk(b, Nil{}, y2), Some{None{}}, L.sp.walk(ds, k, b, f2, y2, s2, hb), w2))
  +s3 = L.sp.next(ds, k, f2, y2, s2, v2, Bk.Quan.Q1{}, fn(g), ({==}, {==}))
  +y3 = L.app(y2, [arg(fn(g))])
  K.rn.trans(ds, on(on(on(f0, X), Z), fn(g)), on(on(f1, Z), fn(g)), r,
    C.plug.run(C.Cx.fun{Bk.Quan.Q1{}, fn(g)}, ds, on(on(f0, X), Z), on(f1, Z), Unit{}, C.plug.run(C.Cx.fun{Bk.Quan.Q1{}, Z}, ds, on(f0, X), f1, Unit{}, C.plug.run(C.Cx.arg{Bk.Quan.Q1{}, f0}, ds, X, x, ({==}, v0), rx))),
    K.rn.trans(ds, on(on(f1, Z), fn(g)), on(f2, fn(g)), r,
      C.plug.run(C.Cx.fun{Bk.Quan.Q1{}, fn(g)}, ds, on(f1, Z), f2, Unit{}, C.plug.run(C.Cx.arg{Bk.Quan.Q1{}, f1}, ds, Z, z, ({==}, v1), rz)),
      K.rn.step(ds, on(f2, fn(g)), u, r,
        L.sp.step(ds, k, on(f2, fn(g)), y3, u, s3, Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, on(f2, fn(g))), El.Eval.walk(b, Nil{}, y3), Some{Some{u}}, L.sp.walk(ds, k, b, on(f2, fn(g)), y3, s3, hb), w3)), hu)))

# Unit{}, as a term
def nothing() -> Bk.Term:
  Pg.Program.ctor(Pm.Name.base_unit(), [])

# the function g of Unit goes on with y
def beta(+ds: List<&2, Bk.Def>, +g: Bk.Term, +y: E.X, e: {El.Term.inst(g, nothing()) == E.X.tm(y, Bk.Term.Efq{}) : Bk.Term}, h: K.Rn(ds, E.X.tm(y, Bk.Term.Efq{}), E.X.res(y))) -> K.Rn(ds, on(fn(g), nothing()), E.X.res(y)):
  K.rn.step(ds, on(fn(g), nothing()), E.X.tm(y, Bk.Term.Efq{}), E.X.res(y), Equal.cong(Bk.Term, Maybe<Bk.Term>, t => Some{t}, El.Term.inst(g, nothing()), E.X.tm(y, Bk.Term.Efq{}), e), h)

# an X that is right evaluates to its result, which is r
def to(+ds: List<&2, Bk.Def>, +x: E.X, -r: Bk.Term, h: E.X.ok(ds, x, True{}), e: {E.X.res(x) == r : Bk.Term}) -> E.Ev(ds, E.X.tm(x, Bk.Term.Efq{}), r):
  %e : E.Ev(ds, E.X.tm(x, Bk.Term.Efq{}), _)
  E.ev(x, True{}, ds, h)

def ran(-ds: List<&2, Bk.Def>, -t: Bk.Term, -r: Bk.Term, h: E.Ev(ds, t, r)) -> K.Rn(ds, t, r):
  (a, _) = h
  a

def is_plain(-ds: List<&2, Bk.Def>, -t: Bk.Term, -r: Bk.Term, h: E.Ev(ds, t, r)) -> C.Pl(r):
  (_, a) = h
  a

# Float.round.if
def round_if.tm(k: List<&2, Word(8n)>, tm0: Bk.Term, te: Bk.Term, cx: E.X, zx: E.X, g: Bk.Term) -> Bk.Term:
  on(on(on(Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tm0}, te}, E.X.tm(cx, Bk.Term.Efq{})), E.X.tm(zx, Bk.Term.Efq{})), fn(g))

def round_if(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, d: G.Good<ds, Pm.Prim.flt{Pm.Flt.round_if{}}, k>, +tm0: Bk.Term, +te: Bk.Term, +cx: E.X, +zx: E.X, +g: Bk.Term, +yx: E.X, +m: Nat, +e: Nat, c: Bool, +z: Word(Fl.Float.width(m, e)), +y: Word(Fl.Float.width(m, e)),
  +xc: E.X.ok(ds, cx, True{}), +xz: E.X.ok(ds, zx, True{}), +i: {El.Term.inst(g, nothing()) == E.X.tm(yx, Bk.Term.Efq{}) : Bk.Term}, +xy: E.X.ok(ds, yx, True{}),
  +hc: {E.X.res(cx) == Sp.T.bool(c) : Bk.Term}, +hz: {E.X.res(zx) == Sp.T.word(Fl.Float.width(m, e), z) : Bk.Term}, +hy: {E.X.res(yx) == Sp.T.word(Fl.Float.width(m, e), y) : Bk.Term}) ->
  E.Ev(ds, round_if.tm(k, tm0, te, cx, zx, g), Sp.T.word(Fl.Float.width(m, e), Fl.Float.round.if(m, e, c, z, u => y))):
  match d c:
    case G.Good.mk{+ns, +hb, _} True{}:
      +b = G.tm(Pm.Prim.flt{Pm.Flt.round_if{}}, Con{k, ns})
      +s0 = L.sp.next(ds, k, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), L.sp.val(ds, k, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), L.sp.walk(ds, k, b, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), hb)), Bk.Quan.Q0{}, tm0, Unit{})
      +s1 = L.sp.next(ds, k, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tm0}, [El.Arg{Bk.Quan.Q0{}, tm0}], s0, L.sp.val(ds, k, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tm0}, [El.Arg{Bk.Quan.Q0{}, tm0}], s0, L.sp.walk(ds, k, b, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tm0}, [El.Arg{Bk.Quan.Q0{}, tm0}], s0, hb)), Bk.Quan.Q0{}, te, Unit{})
      (go(ds, k, b, hb, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tm0}, te}, [El.Arg{Bk.Quan.Q0{}, tm0}, El.Arg{Bk.Quan.Q0{}, te}], s1, E.X.tm(cx, Bk.Term.Efq{}), Sp.T.bool(True{}), E.X.tm(zx, Bk.Term.Efq{}), Sp.T.word(Fl.Float.width(m, e), z), g, Sp.T.word(Fl.Float.width(m, e), z), Sp.T.word(Fl.Float.width(m, e), z), to(ds, cx, Sp.T.bool(True{}), xc, hc), to(ds, zx, Sp.T.word(Fl.Float.width(m, e), z), xz, hz), {==}, {==}, {==}, {==}, K.rn.refl(ds, Sp.T.word(Fl.Float.width(m, e), z))), is_plain(ds, E.X.tm(zx, Bk.Term.Efq{}), Sp.T.word(Fl.Float.width(m, e), z), to(ds, zx, Sp.T.word(Fl.Float.width(m, e), z), xz, hz)))
    case G.Good.mk{+ns, +hb, _} False{}:
      +b = G.tm(Pm.Prim.flt{Pm.Flt.round_if{}}, Con{k, ns})
      +s0 = L.sp.next(ds, k, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), L.sp.val(ds, k, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), L.sp.walk(ds, k, b, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), hb)), Bk.Quan.Q0{}, tm0, Unit{})
      +s1 = L.sp.next(ds, k, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tm0}, [El.Arg{Bk.Quan.Q0{}, tm0}], s0, L.sp.val(ds, k, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tm0}, [El.Arg{Bk.Quan.Q0{}, tm0}], s0, L.sp.walk(ds, k, b, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tm0}, [El.Arg{Bk.Quan.Q0{}, tm0}], s0, hb)), Bk.Quan.Q0{}, te, Unit{})
      (go(ds, k, b, hb, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tm0}, te}, [El.Arg{Bk.Quan.Q0{}, tm0}, El.Arg{Bk.Quan.Q0{}, te}], s1, E.X.tm(cx, Bk.Term.Efq{}), Sp.T.bool(False{}), E.X.tm(zx, Bk.Term.Efq{}), Sp.T.word(Fl.Float.width(m, e), z), g, on(fn(g), nothing()), Sp.T.word(Fl.Float.width(m, e), y), to(ds, cx, Sp.T.bool(False{}), xc, hc), to(ds, zx, Sp.T.word(Fl.Float.width(m, e), z), xz, hz), {==}, {==}, {==}, {==}, (%hy : K.Rn(ds, on(fn(g), nothing()), _); beta(ds, g, yx, i, ran(ds, E.X.tm(yx, Bk.Term.Efq{}), E.X.res(yx), E.ev(yx, True{}, ds, xy))))), is_plain(ds, E.X.tm(yx, Bk.Term.Efq{}), Sp.T.word(Fl.Float.width(m, e), y), to(ds, yx, Sp.T.word(Fl.Float.width(m, e), y), xy, hy)))

# Float.normalize.if
def normalize_if.tm(k: List<&2, Word(8n)>, tn: Bk.Term, cx: E.X, zx: E.X, g: Bk.Term) -> Bk.Term:
  on(on(on(Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tn}, E.X.tm(cx, Bk.Term.Efq{})), E.X.tm(zx, Bk.Term.Efq{})), fn(g))

def normalize_if(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, d: G.Good<ds, Pm.Prim.flt{Pm.Flt.normalize_if{}}, k>, +tn: Bk.Term, +cx: E.X, +zx: E.X, +g: Bk.Term, +yx: E.X, +n: Nat, c: Bool, +z: Fl.Float.Real<n>, +y: Fl.Float.Real<n>,
  +xc: E.X.ok(ds, cx, True{}), +xz: E.X.ok(ds, zx, True{}), +i: {El.Term.inst(g, nothing()) == E.X.tm(yx, Bk.Term.Efq{}) : Bk.Term}, +xy: E.X.ok(ds, yx, True{}),
  +hc: {E.X.res(cx) == Sp.T.bool(c) : Bk.Term}, +hz: {E.X.res(zx) == En.T.real(n, z) : Bk.Term}, +hy: {E.X.res(yx) == En.T.real(n, y) : Bk.Term}) ->
  E.Ev(ds, normalize_if.tm(k, tn, cx, zx, g), En.T.real(n, Fl.Float.normalize.if(n, c, z, u => y))):
  match d c:
    case G.Good.mk{+ns, +hb, _} True{}:
      +b = G.tm(Pm.Prim.flt{Pm.Flt.normalize_if{}}, Con{k, ns})
      +s0 = L.sp.next(ds, k, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), L.sp.val(ds, k, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), L.sp.walk(ds, k, b, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), hb)), Bk.Quan.Q0{}, tn, Unit{})
      (go(ds, k, b, hb, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tn}, [El.Arg{Bk.Quan.Q0{}, tn}], s0, E.X.tm(cx, Bk.Term.Efq{}), Sp.T.bool(True{}), E.X.tm(zx, Bk.Term.Efq{}), En.T.real(n, z), g, En.T.real(n, z), En.T.real(n, z), to(ds, cx, Sp.T.bool(True{}), xc, hc), to(ds, zx, En.T.real(n, z), xz, hz), {==}, {==}, {==}, {==}, K.rn.refl(ds, En.T.real(n, z))), is_plain(ds, E.X.tm(zx, Bk.Term.Efq{}), En.T.real(n, z), to(ds, zx, En.T.real(n, z), xz, hz)))
    case G.Good.mk{+ns, +hb, _} False{}:
      +b = G.tm(Pm.Prim.flt{Pm.Flt.normalize_if{}}, Con{k, ns})
      +s0 = L.sp.next(ds, k, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), L.sp.val(ds, k, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), L.sp.walk(ds, k, b, Bk.Term.Ref{k}, Nil{}, L.sp.ref(ds, k), hb)), Bk.Quan.Q0{}, tn, Unit{})
      (go(ds, k, b, hb, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{k}, tn}, [El.Arg{Bk.Quan.Q0{}, tn}], s0, E.X.tm(cx, Bk.Term.Efq{}), Sp.T.bool(False{}), E.X.tm(zx, Bk.Term.Efq{}), En.T.real(n, z), g, on(fn(g), nothing()), En.T.real(n, y), to(ds, cx, Sp.T.bool(False{}), xc, hc), to(ds, zx, En.T.real(n, z), xz, hz), {==}, {==}, {==}, {==}, (%hy : K.Rn(ds, on(fn(g), nothing()), _); beta(ds, g, yx, i, ran(ds, E.X.tm(yx, Bk.Term.Efq{}), E.X.res(yx), E.ev(yx, True{}, ds, xy))))), is_plain(ds, E.X.tm(yx, Bk.Term.Efq{}), En.T.real(n, y), to(ds, yx, En.T.real(n, y), xy, hy)))

# U32 literal leaves
# ------------------

def x.bit(b: Bool) -> E.X:
  match b:
    case True{}:
      E.X.tup{E.X.v{Bk.Term.Lab{Pg.Program.name.true()}}, E.X.v{Bk.Term.Lab{Pg.Program.name.unit()}}}
    case False{}:
      E.X.tup{E.X.v{Bk.Term.Lab{Pg.Program.name.false()}}, E.X.v{Bk.Term.Lab{Pg.Program.name.unit()}}}

def p.bit(-ds: List<&2, Bk.Def>, b: Bool) -> E.X.ok(ds, x.bit(b), True{}):
  match b:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def x.word(n: Nat, w: Word(n)) -> E.X:
  match n w:
    case 0n WNil{}:
      E.X.tup{E.X.v{Bk.Term.Lab{Pg.Program.name.wnil()}}, E.X.v{Bk.Term.Lab{Pg.Program.name.unit()}}}
    case 1n+p WCon{b, r}:
      E.X.tup{E.X.v{Bk.Term.Lab{Pg.Program.name.wcon()}}, E.X.tup{x.bit(b), E.X.tup{x.word(p, r), E.X.v{Bk.Term.Lab{Pg.Program.name.unit()}}}}}

def p.word(-ds: List<&2, Bk.Def>, n: Nat, w: Word(n)) -> E.X.ok(ds, x.word(n, w), True{}):
  match n w:
    case 0n WNil{}:
      ({==}, {==})
    case 1n+p WCon{b, r}:
      ({==}, (p.bit(ds, b), (p.word(ds, p, r), {==})))

def x.u32(u: U32) -> E.X:
  match u:
    case U32{w}:
      E.X.tup{E.X.v{Bk.Term.Lab{Pm.Name.u32()}}, E.X.tup{x.word(32n, w), E.X.v{Bk.Term.Lab{Pg.Program.name.unit()}}}}

def p.u32(-ds: List<&2, Bk.Def>, u: U32) -> E.X.ok(ds, x.u32(u), True{}):
  match u:
    case U32{w}:
      ({==}, (p.word(ds, 32n, w), {==}))

# Structural down-substitution over a skeleton
# --------------------------------------------

type Sk is Data:
  Sk.k{t: Bk.Term}
  Sk.p{t: Bk.Term}
  Sk.app{q: Bk.Quan, a: Sk, b: Sk}
  Sk.tup{q: Bk.Quan, a: Sk, b: Sk}
  Sk.let{q: Bk.Quan, a: Sk, b: Sk}
  Sk.ann{a: Sk, T: Bk.Term}

def Sk.p.dst(t: Bk.Term, d: Nat) -> Bk.Term:
  match d:
    case 0n:
      t
    case 1n+p:
      El.Term.shift(t, 1n+p, 0n)

def Sk.src(s: Sk, +d: Nat) -> Bk.Term:
  match s:
    case Sk.k{t}:
      t
    case Sk.p{t}:
      El.Term.shift(t, 1n+d, 0n)
    case Sk.app{q, a, b}:
      Bk.Term.App{q, Sk.src(a, d), Sk.src(b, d)}
    case Sk.tup{q, a, b}:
      Bk.Term.Tup{q, Sk.src(a, d), Sk.src(b, d)}
    case Sk.let{q, a, b}:
      Bk.Term.Let{q, Sk.src(a, d), Sk.src(b, 1n+d)}
    case Sk.ann{a, T}:
      Bk.Term.Ann{Sk.src(a, d), T}

def Sk.dst(s: Sk, +v: Bk.Term, +d: Nat) -> Bk.Term:
  match s:
    case Sk.k{t}:
      El.Term.subst(t, [v], d)
    case Sk.p{t}:
      Sk.p.dst(t, d)
    case Sk.app{q, a, b}:
      Bk.Term.App{q, Sk.dst(a, v, d), Sk.dst(b, v, d)}
    case Sk.tup{q, a, b}:
      Bk.Term.Tup{q, Sk.dst(a, v, d), Sk.dst(b, v, d)}
    case Sk.let{q, a, b}:
      Bk.Term.Let{q, Sk.dst(a, v, d), Sk.dst(b, v, 1n+d)}
    case Sk.ann{a, T}:
      Bk.Term.Ann{Sk.dst(a, v, d), El.Term.subst(T, [v], d)}

def Sk.ok(s: Sk) -> Data:
  match s:
    case Sk.k{_}:
      Unit
    case Sk.p{t}:
      C.Pl(t)
    case Sk.app{_, a, b}:
      K.P2(Sk.ok(a), Sk.ok(b))
    case Sk.tup{_, a, b}:
      K.P2(Sk.ok(a), Sk.ok(b))
    case Sk.let{_, a, b}:
      K.P2(Sk.ok(a), Sk.ok(b))
    case Sk.ann{a, _}:
      Sk.ok(a)

def sk.eq(s: Sk, +v: Bk.Term, +d: Nat, h: Sk.ok(s)) -> {El.Term.subst(Sk.src(s, d), [v], d) == Sk.dst(s, v, d) : Bk.Term}:
  match s:
    case Sk.k{_}:
      {==}
    case Sk.p{+t}:
      match d:
        case 0n:
          down0(t, v, h)
        case 1n+p:
          down(t, v, 1n+p, h)
    case Sk.app{+q, +a, +b}:
      (ha, hb) = h
      %sk.eq(a, v, d, ha) : {Bk.Term.App{q, El.Term.subst(Sk.src(a, d), [v], d), El.Term.subst(Sk.src(b, d), [v], d)} == Bk.Term.App{q, _, Sk.dst(b, v, d)} : Bk.Term}
      %sk.eq(b, v, d, hb) : {Bk.Term.App{q, El.Term.subst(Sk.src(a, d), [v], d), El.Term.subst(Sk.src(b, d), [v], d)} == Bk.Term.App{q, El.Term.subst(Sk.src(a, d), [v], d), _} : Bk.Term}
      {==}
    case Sk.tup{+q, +a, +b}:
      (ha, hb) = h
      %sk.eq(a, v, d, ha) : {Bk.Term.Tup{q, El.Term.subst(Sk.src(a, d), [v], d), El.Term.subst(Sk.src(b, d), [v], d)} == Bk.Term.Tup{q, _, Sk.dst(b, v, d)} : Bk.Term}
      %sk.eq(b, v, d, hb) : {Bk.Term.Tup{q, El.Term.subst(Sk.src(a, d), [v], d), El.Term.subst(Sk.src(b, d), [v], d)} == Bk.Term.Tup{q, El.Term.subst(Sk.src(a, d), [v], d), _} : Bk.Term}
      {==}
    case Sk.let{+q, +a, +b}:
      (ha, hb) = h
      %sk.eq(a, v, d, ha) : {Bk.Term.Let{q, El.Term.subst(Sk.src(a, d), [v], d), El.Term.subst(Sk.src(b, 1n+d), [v], 1n+d)} == Bk.Term.Let{q, _, Sk.dst(b, v, 1n+d)} : Bk.Term}
      %sk.eq(b, v, 1n+d, hb) : {Bk.Term.Let{q, El.Term.subst(Sk.src(a, d), [v], d), El.Term.subst(Sk.src(b, 1n+d), [v], 1n+d)} == Bk.Term.Let{q, El.Term.subst(Sk.src(a, d), [v], d), _} : Bk.Term}
      {==}
    case Sk.ann{+a, +T}:
      %sk.eq(a, v, d, h) : {Bk.Term.Ann{El.Term.subst(Sk.src(a, d), [v], d), El.Term.subst(T, [v], d)} == Bk.Term.Ann{_, El.Term.subst(T, [v], d)} : Bk.Term}
      {==}

def sk.inst(s: Sk, +v: Bk.Term, h: Sk.ok(s)) -> {El.Term.inst(Sk.src(s, 0n), v) == Sk.dst(s, v, 0n) : Bk.Term}:
  sk.eq(s, v, 0n, h)
