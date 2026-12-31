# Drive: a list of symbols in a template
# ======================================

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_abs.bend as A

# Lists of values
# ---------------

def is_nil(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.nil{}:
      True{}
    case _:
      False{}

def val.fst(v: Cd.Val, d: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.con{a, _}:
      a
    case _:
      d

def val.snd(v: Cd.Val, d: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.con{_, b}:
      b
    case _:
      d

def nil.con(-G: Type, -u: Cd.Val, -v: Cd.Val, h: R.Is(Some{Cd.Val.nil{}}, Cd.Val.con{u, v})) -> G:
  K.ft(G, Equal.cong(Cd.Val, Bool, x => is_nil(x), Cd.Val.nil{}, Cd.Val.con{u, v}, K.some.inj(Cd.Val, Cd.Val.nil{}, Cd.Val.con{u, v}, h)))

# a list that is empty has no first value
def con.nil(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -G: Type, h: R.Is(Cd.Atom.vals.con(m, n), Cd.Val.nil{})) -> G:
  match m n:
    case Some{u} Some{v}:
      K.ff(G, Equal.cong(Cd.Val, Bool, x => is_nil(x), Cd.Val.con{u, v}, Cd.Val.nil{}, K.some.inj(Cd.Val, Cd.Val.con{u, v}, Cd.Val.nil{}, h)))
    case Some{_} None{}:
      K.no(G, Cd.Val.nil{}, h)
    case None{} _:
      K.no(G, Cd.Val.nil{}, h)

def cons.at(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -u: Cd.Val, -v: Cd.Val, +h: R.Is(Cd.Atom.vals.con(m, n), Cd.Val.con{u, v})) -> R.P2(R.Is(m, u), R.Is(n, v)):
  match m n:
    case Some{+a} Some{+b}:
      +e = {K.some.inj(Cd.Val, Cd.Val.con{a, b}, Cd.Val.con{u, v}, h) : {Cd.Val.con{a, b} == Cd.Val.con{u, v} : Cd.Val}}
      (Equal.cong(Cd.Val, Maybe<&2, Cd.Val>, x => Some{val.fst(x, a)}, Cd.Val.con{a, b}, Cd.Val.con{u, v}, e), Equal.cong(Cd.Val, Maybe<&2, Cd.Val>, x => Some{val.snd(x, b)}, Cd.Val.con{a, b}, Cd.Val.con{u, v}, e))
    case Some{a} None{}:
      K.no(R.P2(R.Is(Some{a}, u), R.Is(None{}, v)), Cd.Val.con{u, v}, h)
    case None{} n0:
      K.no(R.P2(R.Is(None{}, u), R.Is(n0, v)), Cd.Val.con{u, v}, h)

# Nodes
# -----
#
# A node makes its value from the values of its symbols, in the state and in the template.

# the node nd makes y of the values zs of its symbols
def Makes(-nd: Dr.Node, -kd: List<&2, Cd.Def>, -zs: Cd.Val, -y: Cd.Val) -> Type:
  @+p: D.Rho() -> @+ss: List<&2, Dr.Sym> -> R.Is(D.Syms.den(kd, p, ss), zs) -> R.Is(D.Node.den(kd, p, Dr.Node.with(nd, ss)), y)

# what is known of the symbols of the node nd in the state
def Kids(-nd: Dr.Node, -kd: List<&2, Cd.Def>, -r: D.Rho(), -G: Data, -y: Cd.Val) -> Type:
  @+zs: Cd.Val -> R.Is(D.Syms.den(kd, r, Dr.Node.kids(nd)), zs) -> W.Le(W.cost(zs), W.one(y)) -> Makes(nd, kd, zs, y) -> G

# three symbols do not make two values
def long.no(+l: Maybe<&2, Cd.Val>, +m: Maybe<&2, Cd.Val>, +n: Maybe<&2, Cd.Val>, +o: Maybe<&2, Cd.Val>, -u: Cd.Val, -v: Cd.Val, -G: Type, h: R.Is(Cd.Atom.vals.con(l, Cd.Atom.vals.con(m, Cd.Atom.vals.con(n, o))), Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}})) -> G:
  con.nil(n, o, G, K.snd(R.Is(m, v), R.Is(Cd.Atom.vals.con(n, o), Cd.Val.nil{}), cons.at(m, Cd.Atom.vals.con(n, o), v, Cd.Val.nil{},
    K.snd(R.Is(l, u), R.Is(Cd.Atom.vals.con(m, Cd.Atom.vals.con(n, o)), Cd.Val.con{v, Cd.Val.nil{}}), cons.at(l, Cd.Atom.vals.con(m, Cd.Atom.vals.con(n, o)), u, Cd.Val.con{v, Cd.Val.nil{}}, h)))))

def tup.mk(-q: Bk.Quan, -m: Maybe<&2, Cd.Val>, +n: Maybe<&2, Cd.Val>, -u: Cd.Val, -v: Cd.Val, t: R.True(Bool.and(Ks.Val.is_term(u), Ks.Val.is_term(v))), h: R.P2(R.Is(m, u), R.Is(Cd.Atom.vals.con(n, Some{Cd.Val.nil{}}), Cd.Val.con{v, Cd.Val.nil{}}))) ->
  R.Is(D.Pair.den(q, m, n), Cd.Val.tup{q, u, v}):
  (a, b) = h
  Vk.pair.mk(q, m, n, u, v, a, K.fst(R.Is(n, v), R.Is(Some{Cd.Val.nil{}}, Cd.Val.nil{}), cons.at(n, Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, b)), t)

def row.mk(-m: Maybe<&2, Cd.Val>, -ys: Cd.Val, a: R.Is(m, ys), t: R.True(Ks.Val.are_terms(ys))) -> R.Is(D.Row.den(m), D.K.row(ys)):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{ys}, a) : R.Is(D.Row.den(_), D.K.row(ys))
  %Equal.sym(Bool, Ks.Val.are_terms(ys), True{}, t) : R.Is(D.Maybe.when(_, u => Some{D.K.row(ys)}), D.K.row(ys))
  {==}

def with.tup(ss: List<&2, Dr.Sym>, -q: Bk.Quan, -a: Dr.Sym, -b: Dr.Sym, +kd: List<&2, Cd.Def>, +p: D.Rho(), -u: Cd.Val, -v: Cd.Val, t: R.True(Bool.and(Ks.Val.is_term(u), Ks.Val.is_term(v))),
  h: R.Is(D.Syms.den(kd, p, ss), Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}})) -> R.Is(D.Node.den(kd, p, Dr.Node.with(Dr.Node.tup{q, a, b}, ss)), Cd.Val.tup{q, u, v}):
  match ss:
    case Nil{}:
      nil.con(R.Is(None{}, Cd.Val.tup{q, u, v}), u, Cd.Val.con{v, Cd.Val.nil{}}, h)
    case Con{+c, Nil{}}:
      nil.con(R.Is(None{}, Cd.Val.tup{q, u, v}), v, Cd.Val.nil{}, K.snd(R.Is(D.Sym.den(kd, p, c), u), R.Is(Some{Cd.Val.nil{}}, Cd.Val.con{v, Cd.Val.nil{}}), cons.at(D.Sym.den(kd, p, c), Some{Cd.Val.nil{}}, u, Cd.Val.con{v, Cd.Val.nil{}}, h)))
    case Con{+c, Con{+d, Nil{}}}:
      tup.mk(q, D.Sym.den(kd, p, c), D.Sym.den(kd, p, d), u, v, t, cons.at(D.Sym.den(kd, p, c), Cd.Atom.vals.con(D.Sym.den(kd, p, d), Some{Cd.Val.nil{}}), u, Cd.Val.con{v, Cd.Val.nil{}}, h))
    case Con{+c, Con{+d, Con{+e, +f}}}:
      long.no(D.Sym.den(kd, p, c), D.Sym.den(kd, p, d), D.Sym.den(kd, p, e), D.Syms.den(kd, p, f), u, v, R.Is(None{}, Cd.Val.tup{q, u, v}), h)

def with.pap(ss: List<&2, Dr.Sym>, -k: List<&2, Word(8n)>, -d: Bool, -a: Dr.Sym, +kd: List<&2, Cd.Def>, +p: D.Rho(), +u: Cd.Val, h: R.Is(D.Syms.den(kd, p, ss), Cd.Val.con{u, Cd.Val.nil{}})) ->
  R.Is(D.Node.den(kd, p, Dr.Node.with(Dr.Node.pap{k, d, a}, ss)), Cd.Val.pap{k, d, u}):
  match ss:
    case Nil{}:
      nil.con(R.Is(None{}, Cd.Val.pap{k, d, u}), u, Cd.Val.nil{}, h)
    case Con{+c, Nil{}}:
      %Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, p, c), Some{u}, K.fst(R.Is(D.Sym.den(kd, p, c), u), R.Is(Some{Cd.Val.nil{}}, Cd.Val.nil{}), cons.at(D.Sym.den(kd, p, c), Some{Cd.Val.nil{}}, u, Cd.Val.nil{}, h)))
        : R.Is(D.Val.map(_, xs => Cd.Val.pap{k, d, xs}), Cd.Val.pap{k, d, u})
      {==}
    case Con{+c, Con{+e, +f}}:
      con.nil(D.Sym.den(kd, p, e), D.Syms.den(kd, p, f), R.Is(None{}, Cd.Val.pap{k, d, u}),
        K.snd(R.Is(D.Sym.den(kd, p, c), u), R.Is(D.Syms.den(kd, p, Con{e, f}), Cd.Val.nil{}), cons.at(D.Sym.den(kd, p, c), D.Syms.den(kd, p, Con{e, f}), u, Cd.Val.nil{}, h)))

def with.row(ss: List<&2, Dr.Sym>, -as: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +p: D.Rho(), +u: Cd.Val, +v: Cd.Val, t: R.True(Ks.Val.are_terms(Cd.Val.con{u, v})), h: R.Is(D.Syms.den(kd, p, ss), Cd.Val.con{u, v})) ->
  R.Is(D.Node.den(kd, p, Dr.Node.with(Dr.Node.row{as}, ss)), D.K.row(Cd.Val.con{u, v})):
  match ss:
    case Nil{}:
      nil.con(R.Is(None{}, D.K.row(Cd.Val.con{u, v})), u, v, h)
    case Con{+c, +e}:
      row.mk(D.Syms.den(kd, p, Con{c, e}), Cd.Val.con{u, v}, h, t)

# a value of the values of some symbols, taken apart
def map.use(m: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Val, -G: Cd.Val -> Type, -y: Cd.Val, h: R.Is(D.Val.map(m, f), y), g: @+zs: Cd.Val -> R.Is(m, zs) -> G(f(zs))) -> G(y):
  match m:
    case Some{+zs}:
      %K.some.inj(Cd.Val, f(zs), y, h) : G(_)
      g(zs, {==})
    case None{}:
      K.no(G(y), y, h)

def map.mk(-m: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Val, -zs: Cd.Val, h: R.Is(m, zs)) -> R.Is(D.Val.map(m, f), f(zs)):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{zs}, h) : R.Is(D.Val.map(_, f), f(zs))
  {==}

def row.use(m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -y: Cd.Val, h: R.Is(D.Row.den(m), y), g: @+zs: Cd.Val -> R.Is(m, zs) -> @+t: R.True(Ks.Val.are_terms(zs)) -> G(D.K.row(zs))) -> G(y):
  match m:
    case Some{+zs}:
      Vk.when.use(Ks.Val.are_terms(zs), u => Some{D.K.row(zs)}, G(y), y, h, t => e => (%K.some.inj(Cd.Val, D.K.row(zs), y, e) : G(_); g(zs, {==}, t)))
    case None{}:
      K.no(G(y), y, h)

def row.kids(+kd: List<&2, Cd.Def>, +r: D.Rho(), +a: Dr.Sym, +as: List<&2, Dr.Sym>, -G: Data, +zs: Cd.Val, +i: R.Is(D.Syms.den(kd, r, Con{a, as}), zs), +t: R.True(Ks.Val.are_terms(zs)), f: Kids(Dr.Node.row{Con{a, as}}, kd, r, G, D.K.row(zs))) -> G:
  {N.cons.use(D.Sym.den(kd, r, a), D.Syms.den(kd, r, as), z => R.Is(D.Syms.den(kd, r, Con{a, as}), z) -> R.True(Ks.Val.are_terms(z)) -> Kids(Dr.Node.row{Con{a, as}}, kd, r, G, D.K.row(z)) -> G, zs, i,
    u => v => j => k => l => +t2 => g => g(Cd.Val.con{u, v}, l, W.row.one(Cd.Val.con{u, v}, t2), p => ss => e => with.row(ss, Con{a, as}, kd, p, u, v, t2, e)))
    : R.Is(D.Syms.den(kd, r, Con{a, as}), zs) -> R.True(Ks.Val.are_terms(zs)) -> Kids(Dr.Node.row{Con{a, as}}, kd, r, G, D.K.row(zs)) -> G}(i, t, f)

# the node of a name that stands for y
def node.kids(nd: Dr.Node, +kd: List<&2, Cd.Def>, +r: D.Rho(), -G: Data, +y: Cd.Val, h: R.Is(D.Node.den(kd, r, nd), y), f: Kids(nd, kd, r, G, y)) -> G:
  match nd:
    case Dr.Node.tup{+q, +a, +b}:
      {Vk.pair.use(q, D.Sym.den(kd, r, a), D.Sym.den(kd, r, b), y0 => Kids(Dr.Node.tup{q, a, b}, kd, r, G, y0) -> G, y, h, u => v => i => j => +t =>
        g => g(Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}, Vk.con.mk(D.Sym.den(kd, r, a), Cd.Atom.vals.con(D.Sym.den(kd, r, b), Some{Cd.Val.nil{}}), u, Cd.Val.con{v, Cd.Val.nil{}}, i, Vk.con.mk(D.Sym.den(kd, r, b), Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, j, {==})),
          W.tup.kids(q, u, v), p => ss => e => with.tup(ss, q, a, b, kd, p, u, v, t, e))) : Kids(Dr.Node.tup{q, a, b}, kd, r, G, y) -> G}(f)
    case Dr.Node.row{Con{+a, +as}}:
      {row.use(D.Syms.den(kd, r, Con{a, as}), y0 => Kids(Dr.Node.row{Con{a, as}}, kd, r, G, y0) -> G, y, h, zs => i => +t => row.kids(kd, r, a, as, G, zs, i, t))
        : Kids(Dr.Node.row{Con{a, as}}, kd, r, G, y) -> G}(f)
    case Dr.Node.ctor{+k, +as}:
      {Vk.ctor.use(k, D.Syms.den(kd, r, as), y0 => Kids(Dr.Node.ctor{k, as}, kd, r, G, y0) -> G, y, h, zs => i => +t =>
        g => g(zs, i, W.ctor.one(k, zs, t), p => ss => e => Vk.ctor.mk(k, D.Syms.den(kd, p, ss), zs, e, t))) : Kids(Dr.Node.ctor{k, as}, kd, r, G, y) -> G}(f)
    case Dr.Node.fun{+d, +c, +vs}:
      {map.use(D.Syms.den(kd, r, vs), xs => Cd.Val.fun{d, c, xs}, y0 => Kids(Dr.Node.fun{d, c, vs}, kd, r, G, y0) -> G, y, h, zs => i =>
        g => g(zs, i, W.fun.one(d, c, zs), p => ss => e => map.mk(D.Syms.den(kd, p, ss), xs => Cd.Val.fun{d, c, xs}, zs, e))) : Kids(Dr.Node.fun{d, c, vs}, kd, r, G, y) -> G}(f)
    case Dr.Node.exp{+c, +vs}:
      {map.use(D.Syms.den(kd, r, vs), xs => Cd.Val.exp{c, xs}, y0 => Kids(Dr.Node.exp{c, vs}, kd, r, G, y0) -> G, y, h, zs => i =>
        g => g(zs, i, W.exp.one(c, zs), p => ss => e => map.mk(D.Syms.den(kd, p, ss), xs => Cd.Val.exp{c, xs}, zs, e))) : Kids(Dr.Node.exp{c, vs}, kd, r, G, y) -> G}(f)
    case Dr.Node.pap{+k, +d, +a}:
      {map.use(D.Sym.den(kd, r, a), xs => Cd.Val.pap{k, d, xs}, y0 => Kids(Dr.Node.pap{k, d, a}, kd, r, G, y0) -> G, y, h, zs => i =>
        g => g(Cd.Val.con{zs, Cd.Val.nil{}}, Vk.con.mk(D.Sym.den(kd, r, a), Some{Cd.Val.nil{}}, zs, Cd.Val.nil{}, i, {==}), W.pap.one(k, d, zs), p => ss => e => with.pap(ss, k, d, a, kd, p, zs, e))) : Kids(Dr.Node.pap{k, d, a}, kd, r, G, y) -> G}(f)
    case Dr.Node.any{}:
      K.no(G, y, h)
    case Dr.Node.row{Nil{}}:
      K.no(G, y, h)
    case Dr.Node.norm{_}:
      K.no(G, y, h)
    case Dr.Node.view{_, _}:
      K.no(G, y, h)
    case Dr.Node.two{_, _, _}:
      K.no(G, y, h)
    case Dr.Node.part{_, _, _}:
      K.no(G, y, h)
    case Dr.Node.rest{_, _}:
      K.no(G, y, h)
    case Dr.Node.tail{_, _, _}:
      K.no(G, y, h)
    case Dr.Node.open{_}:
      K.no(G, y, h)
    case Dr.Node.prim{_, _, _}:
      K.no(G, y, h)
    case Dr.Node.pick{_, _, _, _, _}:
      K.no(G, y, h)

# A symbol, then the rest
# -----------------------

# a list from two symbols
def sym.two(+m: Maybe<&2, Cd.Val>, +n: Maybe<&2, Cd.Val>, -u: Cd.Val, -v: Cd.Val, h: R.Is(Cd.Atom.vals.con(m, Cd.Atom.vals.con(n, Some{Cd.Val.nil{}})), Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}})) -> R.Is(Cd.Atom.vals.con(m, n), Cd.Val.con{u, v}):
  +g = {cons.at(m, Cd.Atom.vals.con(n, Some{Cd.Val.nil{}}), u, Cd.Val.con{v, Cd.Val.nil{}}, h) : R.P2(R.Is(m, u), R.Is(Cd.Atom.vals.con(n, Some{Cd.Val.nil{}}), Cd.Val.con{v, Cd.Val.nil{}}))}
  Vk.con.mk(m, n, u, v, K.fst(R.Is(m, u), R.Is(Cd.Atom.vals.con(n, Some{Cd.Val.nil{}}), Cd.Val.con{v, Cd.Val.nil{}}), g),
    K.fst(R.Is(n, v), R.Is(Some{Cd.Val.nil{}}, Cd.Val.nil{}), cons.at(n, Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, K.snd(R.Is(m, u), R.Is(Cd.Atom.vals.con(n, Some{Cd.Val.nil{}}), Cd.Val.con{v, Cd.Val.nil{}}), g))))

# the symbol s, which stands for y, and then what comes after it
def syms.con(res: Dr.AbsSyms, +b: Dr.Abs, +s: Dr.Sym, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, +q: Maybe<&2, D.Rho()>, -w: Nat, -w2: Nat, +y: Cd.Val, +ys: Cd.Val, h: A.Out(b, p => A.Named(s, x, y, p), x, env, r, hole, q, w),
  f: @+q2: Maybe<&2, D.Rho()> -> A.Out(b, p => A.Any(p), x, env, r, hole, q2, w) -> A.SymsOut(res, x, env, r, hole, q2, ys, w2)) -> A.SymsOut(Dr.AbsSyms.con(s, res), x, env, r, hole, q, Cd.Val.con{y, ys}, w2):
  match res:
    case Dr.AbsSyms{+ss, +c}:
      A.then(b, c, p => A.Named(s, x, y, p), p => R.Is(D.Syms.den(R.Cx.defs(x), p, ss), ys), p => R.Is(D.Syms.den(R.Cx.defs(x), p, Con{s, ss}), Cd.Val.con{y, ys}), x, env, r, hole, q, w, w2, h, f,
        p => p2 => l => g => k => Vk.con.mk(D.Sym.den(R.Cx.defs(x), p2, s), D.Syms.den(R.Cx.defs(x), p2, ss), y, ys, L.sym(R.Cx.defs(x), p, p2, l, s, y, g), k))

# a run that can not be: G is false
def syms.skip(res: Dr.AbsSyms, +b: Dr.Abs, -G: D.Rho() -> Data, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, +q: Maybe<&2, D.Rho()>, -w: Nat, -w2: Nat, -xs: Cd.Val, -ys: Cd.Val, h: A.Out(b, G, x, env, r, hole, q, w), z: @+p: D.Rho() -> G(p) -> Empty,
  f: @+q2: Maybe<&2, D.Rho()> -> A.Out(b, p => A.Any(p), x, env, r, hole, q2, w) -> A.SymsOut(res, x, env, r, hole, q2, ys, w2)) -> A.SymsOut(res, x, env, r, hole, q, xs, w2):
  match res:
    case Dr.AbsSyms{+ss, +c}:
      A.then(b, c, G, p => R.Is(D.Syms.den(R.Cx.defs(x), p, ss), ys), p => R.Is(D.Syms.den(R.Cx.defs(x), p, ss), xs), x, env, r, hole, q, w, w2, h, f,
        p => p2 => l => g => k => Empty.absurd(R.Is(D.Syms.den(R.Cx.defs(x), p2, ss), xs), z(p, g)))

# what comes after a symbol
def After(-next: Dr.Abs -> Dr.AbsSyms, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -w: Nat, -w2: Nat, -ys: Cd.Val) -> Type:
  @+b: Dr.Abs -> @+q: Maybe<&2, D.Rho()> -> A.Out(b, p => A.Any(p), x, env, r, hole, q, w) -> A.SymsOut(next(b), x, env, r, hole, q, ys, w2)

# a list, once its parts are visited
def con.end(a: Dr.AbsSyms, next: Dr.Abs -> Dr.AbsSyms, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, +q: Maybe<&2, D.Rho()>, +w1: Nat, +w: Nat, -w2: Nat, +u: Cd.Val, +v: Cd.Val, +ys: Cd.Val, lw: W.Le(w1, w),
  h: A.SymsOut(a, x, env, r, hole, q, Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}, w1), f: After(next, x, env, r, hole, w, w2, ys)) -> A.SymsOut(Dr.Visit.con.end(a, next), x, env, r, hole, q, Cd.Val.con{Cd.Val.con{u, v}, ys}, w2):
  match a:
    case Dr.AbsSyms{Con{+s, Con{+t, Nil{}}}, +b}:
      syms.con(next(b), b, Dr.Sym.con{s, t}, x, env, r, hole, q, w, w2, Cd.Val.con{u, v}, ys,
        A.weak(b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, [s, t]), Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), p => A.Named(Dr.Sym.con{s, t}, x, Cd.Val.con{u, v}, p), x, env, r, hole, q, w1, w, lw, h,
          p => g => sym.two(D.Sym.den(R.Cx.defs(x), p, s), D.Sym.den(R.Cx.defs(x), p, t), u, v, g)),
        q2 => o => f(b, q2, o))
    case Dr.AbsSyms{Nil{}, +b}:
      syms.skip(next(b), b, p => R.Is(Some{Cd.Val.nil{}}, Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), x, env, r, hole, q, w, w2, Cd.Val.con{Cd.Val.con{u, v}, ys}, ys,
        A.weak(b, p => R.Is(Some{Cd.Val.nil{}}, Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), p => R.Is(Some{Cd.Val.nil{}}, Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), x, env, r, hole, q, w1, w, lw, h, p => g => g),
        p => g => nil.con(Empty, u, Cd.Val.con{v, Cd.Val.nil{}}, g), q2 => o => f(b, q2, o))
    case Dr.AbsSyms{Con{+s, Nil{}}, +b}:
      syms.skip(next(b), b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, [s]), Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), x, env, r, hole, q, w, w2, Cd.Val.con{Cd.Val.con{u, v}, ys}, ys,
        A.weak(b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, [s]), Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), p => R.Is(D.Syms.den(R.Cx.defs(x), p, [s]), Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), x, env, r, hole, q, w1, w, lw, h, p => g => g),
        p => g => nil.con(Empty, v, Cd.Val.nil{}, K.snd(R.Is(D.Sym.den(R.Cx.defs(x), p, s), u), R.Is(Some{Cd.Val.nil{}}, Cd.Val.con{v, Cd.Val.nil{}}), cons.at(D.Sym.den(R.Cx.defs(x), p, s), Some{Cd.Val.nil{}}, u, Cd.Val.con{v, Cd.Val.nil{}}, g))),
        q2 => o => f(b, q2, o))
    case Dr.AbsSyms{Con{+s, Con{+t, Con{+c, +d}}}, +b}:
      syms.skip(next(b), b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, Con{s, Con{t, Con{c, d}}}), Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), x, env, r, hole, q, w, w2, Cd.Val.con{Cd.Val.con{u, v}, ys}, ys,
        A.weak(b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, Con{s, Con{t, Con{c, d}}}), Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}), p => R.Is(D.Syms.den(R.Cx.defs(x), p, Con{s, Con{t, Con{c, d}}}), Cd.Val.con{u, Cd.Val.con{v, Cd.Val.nil{}}}),
          x, env, r, hole, q, w1, w, lw, h, p => g => g),
        p => g => long.no(D.Sym.den(R.Cx.defs(x), p, s), D.Sym.den(R.Cx.defs(x), p, t), D.Sym.den(R.Cx.defs(x), p, c), D.Syms.den(R.Cx.defs(x), p, d), u, v, Empty, g), q2 => o => f(b, q2, o))

# a name with a node, once the symbols of the node are visited
def node.end(a: Dr.AbsSyms, next: Dr.Abs -> Dr.AbsSyms, +i: Nat, +nd: Dr.Node, +so: Dr.Sort, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +hole: Bool, +q: Maybe<&2, D.Rho()>, +w1: Nat, +w: Nat, -w2: Nat, +y: Cd.Val, +ys: Cd.Val, +zs: Cd.Val, hy: R.Is(D.Rho.at(r, i), y),
  lw: W.Le(w1, w), h: A.SymsOut(a, x, env, r, hole, q, zs, w1), mk: Makes(nd, R.Cx.defs(x), zs, y), f: After(next, x, env, r, hole, w, w2, ys)) -> A.SymsOut(Dr.Visit.node.end(a, i, nd, so, next), x, env, r, hole, q, Cd.Val.con{y, ys}, w2):
  match a:
    case Dr.AbsSyms{+ss, Dr.Abs{+sn, +as, +t, +ms, +ok}}:
      +b = {Dr.Abs{Con{Dr.Seen{i, Dr.Tab.next(t)}, sn}, as, Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.with(nd, ss), Dr.Node.sort(Dr.Node.with(nd, ss), so, t), None{}}), ms, ok} : Dr.Abs}
      syms.con(next(b), b, Dr.Tab.next(t), x, env, r, hole, q, w, w2, y, ys,
        A.add.ok(sn, as, t, ms, ok, i, Dr.Node.with(nd, ss), so, x, env, r, hole, q, w, y, hy,
          A.weak(Dr.Abs{sn, as, t, ms, ok}, p => R.Is(D.Syms.den(R.Cx.defs(x), p, ss), zs), p => R.Is(D.Node.den(R.Cx.defs(x), p, Dr.Node.with(nd, ss)), y), x, env, r, hole, q, w1, w, lw, h, p => g => mk(p, ss, g))),
        q2 => o => f(b, q2, o))

# All symbols
# -----------

# what the symbols kids(ks, b) of a node or of a list are
def Within(-kids: List<&2, Dr.Sym> -> Dr.Abs -> Dr.AbsSyms, -b: Dr.Abs, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -w: Nat) -> Type:
  @+ks: List<&2, Dr.Sym> -> @+zs: Cd.Val -> R.Is(D.Syms.den(R.Cx.defs(x), r, ks), zs) -> A.SymsOut(kids(ks, b), x, env, r, hole, q, zs, Nat.add(W.cost(zs), w))

# a symbol that stands for y, and what comes after it
def visit.then(v: Dr.Visit, +b: Dr.Abs, kids: List<&2, Dr.Sym> -> Dr.Abs -> Dr.AbsSyms, next: Dr.Abs -> Dr.AbsSyms, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +hole: Bool, +q: Maybe<&2, D.Rho()>, +w: Nat, +w2: Nat, +y: Cd.Val, +ys: Cd.Val,
  k: A.Visits(v, x, env, r, hole, q, w, y), g: Within(kids, b, x, env, r, hole, q, w), f: After(next, x, env, r, hole, Nat.add(W.one(y), w), w2, ys)) ->
  A.SymsOut(Dr.Visit.then(v, b, kids, next), x, env, r, hole, q, Cd.Val.con{y, ys}, w2):
  match v:
    case Dr.Visit.done{+s, +b2}:
      syms.con(next(b2), b2, s, x, env, r, hole, q, Nat.add(W.one(y), w), w2, y, ys, k, q2 => o => f(b2, q2, o))
    case Dr.Visit.con{+a, +c}:
      (+u, (+z, (+e, (da, dc)))) = k
      %Equal.sym(Cd.Val, y, Cd.Val.con{u, z}, e) : A.SymsOut(Dr.Visit.con.end(kids([a, c], b), next), x, env, r, hole, q, Cd.Val.con{_, ys}, w2)
      con.end(kids([a, c], b), next, x, env, r, hole, q, Nat.add(W.cost(Cd.Val.con{u, Cd.Val.con{z, Cd.Val.nil{}}}), w), Nat.add(W.one(y), w), w2, u, z, ys,
        (%Equal.sym(Cd.Val, y, Cd.Val.con{u, z}, e) : W.Le(Nat.add(W.cost(Cd.Val.con{u, Cd.Val.con{z, Cd.Val.nil{}}}), w), Nat.add(W.one(_), w));
          W.le.add(W.cost(Cd.Val.con{u, Cd.Val.con{z, Cd.Val.nil{}}}), W.one(Cd.Val.con{u, z}), w, w, W.con.kids(u, z), W.le.refl(w))),
        g([a, c], Cd.Val.con{u, Cd.Val.con{z, Cd.Val.nil{}}}, Vk.con.mk(D.Sym.den(R.Cx.defs(x), r, a), Cd.Atom.vals.con(D.Sym.den(R.Cx.defs(x), r, c), Some{Cd.Val.nil{}}), u, Cd.Val.con{z, Cd.Val.nil{}}, da,
          Vk.con.mk(D.Sym.den(R.Cx.defs(x), r, c), Some{Cd.Val.nil{}}, z, Cd.Val.nil{}, dc, {==}))), f)
    case Dr.Visit.node{+i, +nd, +so}:
      (hy, dn) = k
      node.kids(nd, R.Cx.defs(x), r, A.SymsOut(Dr.Visit.node.end(kids(Dr.Node.kids(nd), b), i, nd, so, next), x, env, r, hole, q, Cd.Val.con{y, ys}, w2), y, dn,
        zs => e => l => mk => node.end(kids(Dr.Node.kids(nd), b), next, i, nd, so, x, env, r, hole, q, Nat.add(W.cost(zs), w), Nat.add(W.one(y), w), w2, y, ys, zs, hy, W.le.add(W.cost(zs), W.one(y), w, w, l, W.le.refl(w)),
          g(Dr.Node.kids(nd), zs, e), mk, f))

# there are too many symbols
def fail.end(b: Dr.Abs, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, +w: Nat, +xs: Cd.Val, h: A.Out(b, p => A.Any(p), x, env, r, hole, q, w)) ->
  A.SymsOut(Dr.Visit.end(Dr.Abs.fail(b), b2 => Dr.AbsSyms{Nil{}, b2}), x, env, r, hole, q, xs, Nat.add(W.cost(xs), w)):
  match b:
    case Dr.Abs{sn, as, t, ms, ok}:
      (us, (+ys, ((a, (c, l)), _))) = h
      (us, (ys, ((a, (c, W.le.trans(D.Held.size(ys), w, Nat.add(W.cost(xs), w), l, W.le.more(W.cost(xs), w)))), Unit{})))

def none.end(+b: Dr.Abs, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, +w: Nat, -xs: Cd.Val, d: R.Is(Some{Cd.Val.nil{}}, xs), h: A.Out(b, p => A.Any(p), x, env, r, hole, q, w)) ->
  A.SymsOut(Dr.AbsSyms{Nil{}, b}, x, env, r, hole, q, xs, Nat.add(W.cost(xs), w)):
  %K.some.inj(Cd.Val, Cd.Val.nil{}, xs, d) : A.SymsOut(Dr.AbsSyms{Nil{}, b}, x, env, r, hole, q, _, Nat.add(W.cost(_), w))
  A.weak(b, p => A.Any(p), p => R.Is(Some{Cd.Val.nil{}}, Cd.Val.nil{}), x, env, r, hole, q, w, w, W.le.refl(w), h, p => g => {==})

# the symbols of a template for the symbols ss of the state, which stand for xs
def syms.ok(~limits: Cfg.Limits, n: Nat, +t: Dr.Tab, +bd: Bool, ss: List<&2, Dr.Sym>, +b: Dr.Abs, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +hole: Bool, +tk: R.TabOk(t, x, env, r), +q: Maybe<&2, D.Rho()>, +w: Nat, +xs: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), xs),
  +h: A.Out(b, p => A.Any(p), x, env, r, hole, q, w)) -> A.SymsOut(Dr.Abs.syms(~limits, n, t, bd, ss, b), x, env, r, hole, q, xs, Nat.add(W.cost(xs), w)):
  match n ss:
    case 0n Nil{}:
      none.end(b, x, env, r, hole, q, w, xs, d, h)
    case 1n+_ Nil{}:
      none.end(b, x, env, r, hole, q, w, xs, d, h)
    case 0n Con{_, _}:
      fail.end(b, x, env, r, hole, q, w, xs, h)
    case 1n+(+m) Con{+s, +rest}:
      N.cons.use(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, rest), z => A.SymsOut(Dr.Abs.syms(~limits, 1n+m, t, bd, Con{s, rest}, b), x, env, r, hole, q, z, Nat.add(W.cost(z), w)), xs, d,
        y => ys => i => j => (%W.cost.con(y, ys, w) : A.SymsOut(Dr.Abs.syms(~limits, 1n+m, t, bd, Con{s, rest}, b), x, env, r, hole, q, Cd.Val.con{y, ys}, _);
          visit.then(Dr.Abs.visit(~limits, s, t, bd, b), b, ks => b2 => Dr.Abs.syms(~limits, m, t, bd, ks, b2), b2 => Dr.Abs.syms(~limits, m, t, bd, rest, b2), x, env, r, hole, q, w, Nat.add(W.cost(ys), Nat.add(W.one(y), w)), y, ys,
            A.visit.ok(~limits, s, t, bd, b, x, env, r, hole, q, w, y, i, tk, h),
            ks => zs => e => syms.ok(~limits, m, t, bd, ks, b, x, env, r, hole, tk, q, w, zs, e, h),
            b2 => q2 => o => syms.ok(~limits, m, t, bd, rest, b2, x, env, r, hole, tk, q2, Nat.add(W.one(y), w), ys, j, o))))
