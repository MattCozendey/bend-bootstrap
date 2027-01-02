# Drive: a list of symbols in a template
# ======================================

import Base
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
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L1
import ./code_sym.bend as Scode_s
import ../../../Shared/proofs/arith.bend as Ari
import ../../Naive/spec.bend as Spe
import ./terms.bend as Te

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
  K1.ft(G, (%K1.some.inj(Cd.Val, Cd.Val.nil{}, Cd.Val.con{u, v}, h) : {is_nil(Cd.Val.nil{}) == is_nil(_) : Bool}; {==}))

# a list that is empty has no first value
def con.nil(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -G: Type, h: R.Is(Cd.Atom.vals.con(m, n), Cd.Val.nil{})) -> G:
  match m n:
    case Some{u} Some{v}:
      K1.ff(G, (%K1.some.inj(Cd.Val, Cd.Val.con{u, v}, Cd.Val.nil{}, h) : {is_nil(Cd.Val.con{u, v}) == is_nil(_) : Bool}; {==}))
    case Some{_} None{}:
      K.no(G, Cd.Val.nil{}, h)
    case None{} _:
      K.no(G, Cd.Val.nil{}, h)

def cons.at(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -u: Cd.Val, -v: Cd.Val, +h: R.Is(Cd.Atom.vals.con(m, n), Cd.Val.con{u, v})) -> K1.P2(R.Is(m, u), R.Is(n, v)):
  match m n:
    case Some{+a} Some{+b}:
      +e = {K1.some.inj(Cd.Val, Cd.Val.con{a, b}, Cd.Val.con{u, v}, h) : {Cd.Val.con{a, b} == Cd.Val.con{u, v} : Cd.Val}}
      (Equal.cong(Cd.Val, Maybe<&2, Cd.Val>, x => Some{val.fst(x, a)}, Cd.Val.con{a, b}, Cd.Val.con{u, v}, e), (%e : {Some{val.snd(Cd.Val.con{a, b}, b)} == Some{val.snd(_, b)} : Maybe<&2, Cd.Val>}; {==}))
    case Some{_} None{}:
      K.no(K1.P2(R.Is(m, u), R.Is(n, v)), Cd.Val.con{u, v}, h)
    case None{} n0:
      K.no(K1.P2(R.Is(m, u), R.Is(n0, v)), Cd.Val.con{u, v}, h)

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
def long.no(+l: Maybe<&2, Cd.Val>, +m: Maybe<&2, Cd.Val>, +n: Maybe<&2, Cd.Val>, +o: Maybe<&2, Cd.Val>, -u: Cd.Val, -v: Cd.Val, -G: Type, h: R.Is(Cd.Atom.vals.con(l, Cd.Atom.vals.con(m, Cd.Atom.vals.con(n, o))), Te.con.con(u, v))) -> G:
  +t1 = Cd.Atom.vals.con(n, o)
  con.nil(n, o, G, K1.p2.snd(R.Is(m, v), R.Is(t1, Cd.Val.nil{}), cons.at(m, t1, v, Cd.Val.nil{},
    K1.p2.snd(R.Is(l, u), R.Is(Cd.Atom.vals.con(m, t1), Cd.Val.con{v, Cd.Val.nil{}}), cons.at(l, Cd.Atom.vals.con(m, t1), u, Cd.Val.con{v, Cd.Val.nil{}}, h)))))

# a value of the values of some symbols, taken apart
def map.use(m: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Val, -G: Cd.Val -> Type, -y: Cd.Val, h: R.Is(D.Val.map(m, f), y), g: @+zs: Cd.Val -> R.Is(m, zs) -> G(f(zs))) -> G(y):
  match m:
    case Some{+zs}:
      %K1.some.inj(Cd.Val, f(zs), y, h) : G(_)
      g(zs, {==})
    case None{}:
      K.no(G(y), y, h)

def map.mk(-m: Maybe<&2, Cd.Val>, -f: Cd.Val -> Cd.Val, -zs: Cd.Val, h: R.Is(m, zs)) -> R.Is(D.Val.map(m, f), f(zs)):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{zs}, h) : R.Is(D.Val.map(_, f), f(zs))
  {==}

def row.use(m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -y: Cd.Val, h: R.Is(D.Row.den(m), y), g: @+zs: Cd.Val -> R.Is(m, zs) -> @+t: K1.Yes(Ks.Val.are_terms(zs)) -> G(D.K.row(zs))) -> G(y):
  match m:
    case Some{+zs}:
      Vk.when.use(Ks.Val.are_terms(zs), u => Some{D.K.row(zs)}, G(y), y, h, t => e => (%K1.some.inj(Cd.Val, D.K.row(zs), y, e) : G(_); g(zs, {==}, t)))
    case None{}:
      K.no(G(y), y, h)

def row.kids(+kd: List<&2, Cd.Def>, +r: D.Rho(), +a: Dr.Sym, +as: List<&2, Dr.Sym>, -G: Data, +zs: Cd.Val, +i: R.Is(D.Syms.den(kd, r, Con{a, as}), zs), +t: K1.Yes(Ks.Val.are_terms(zs)), f: Kids(Dr.Node.row{Con{a, as}}, kd, r, G, D.K.row(zs))) -> G:
  {N.cons.use(D.Sym.den(kd, r, a), D.Syms.den(kd, r, as), z => R.Is(D.Syms.den(kd, r, Con{a, as}), z) -> K1.Yes(Ks.Val.are_terms(z)) -> Kids(Dr.Node.row{Con{a, as}}, kd, r, G, D.K.row(z)) -> G, zs, i,
    +u => +v => j => k => l => +t2 => g => (+t1: Cd.Val = Cd.Val.con{u, v}; g(t1, l, K1.le.trans(W.cost(t1), W.own(D.K.row(t1)), W.one(D.K.row(t1)), W.row.kids(t1, t2), W.one.le(D.K.row(t1), {\{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{}}}}}}}}}} : @xs2: Cd.Val -> K1.Yes(Ks.Val.is_term(D.K.row(xs2)))}(t1))), p => ss => e => {\{Nil: h2 => nil.con(R.Is(None{}, D.K.row(t1)), u, v, h2); \{Con: c => e2 => h2 => (%Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, p, Con{c, e2}), Some{t1}, h2) : R.Is(D.Row.den(_), D.K.row(t1)); %Equal.sym(Bool, Ks.Val.are_terms(t1), True{}, t2) : R.Is(D.Maybe.when(_, u2 => Some{D.K.row(t1)}), D.K.row(t1)); {==}); \{}}} : @ss2: List<&2, Dr.Sym> -> @h2: R.Is(D.Syms.den(kd, p, ss2), t1) -> R.Is(D.Node.den(kd, p, Dr.Node.with(Dr.Node.row{Con{a, as}}, ss2)), D.K.row(t1))}(ss, e))))
    : R.Is(D.Syms.den(kd, r, Con{a, as}), zs) -> K1.Yes(Ks.Val.are_terms(zs)) -> Kids(Dr.Node.row{Con{a, as}}, kd, r, G, D.K.row(zs)) -> G}(i, t, f)

# the node of a name that stands for y
def node.kids(nd: Dr.Node, +kd: List<&2, Cd.Def>, +r: D.Rho(), -G: Data, +y: Cd.Val, h: R.Is(D.Node.den(kd, r, nd), y), f: Kids(nd, kd, r, G, y)) -> G:
  match nd:
    case Dr.Node.tup{+q, +a, +b}:
      {Vk.pair.use(q, D.Sym.den(kd, r, a), D.Sym.den(kd, r, b), y0 => Kids(nd, kd, r, G, y0) -> G, y, h, u => v => i => j => +t =>
        (-t4 = R.Is(None{}, Cd.Val.tup{q, u, v}); (-t1: Cd.Val = Cd.Val.con{v, Cd.Val.nil{}}; g => g(Te.con.con(u, v), Scode_s.con.mk(D.Sym.den(kd, r, a), Cd.Atom.vals.con(D.Sym.den(kd, r, b), Some{Cd.Val.nil{}}), u, t1, i, Scode_s.con.mk(D.Sym.den(kd, r, b), Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, j, {==})),
          K1.le.trans(W.cost(Te.con.con(u, v)), 2n+Nat.add(W.own(u), W.own(v)), W.one(Cd.Val.tup{q, u, v}), W.two.kids(u, v), Ari.le.to(2n+Nat.add(W.own(u), W.own(v)), 1n+(2n+Nat.add(W.own(u), W.own(v))), W.one(Cd.Val.tup{q, u, v}), K1.le.succ(2n+Nat.add(W.own(u), W.own(v)), 2n+Nat.add(W.own(u), W.own(v)), K1.le.refl(2n+Nat.add(W.own(u), W.own(v)))), Equal.sym(Nat, W.one(Cd.Val.tup{q, u, v}), 1n+W.own(Cd.Val.tup{q, u, v}), W.one.term(Cd.Val.tup{q, u, v}, {==})))), +p => ss => e => {\{Nil: h3 => nil.con(t4, u, t1, h3); \{Con: +c2 => (+t2 = D.Sym.den(kd, p, c2); \{Nil: h3 => nil.con(t4, v, Cd.Val.nil{}, K1.p2.snd(R.Is(t2, u), R.Is(Some{Cd.Val.nil{}}, t1), cons.at(t2, Some{Cd.Val.nil{}}, u, t1, h3))); \{Con: +d2 => (+t3 = D.Sym.den(kd, p, d2); +t5 = Cd.Atom.vals.con(t3, Some{Cd.Val.nil{}}); \{Nil: h3 => {\{Tuple: a2 => b2 => Vk.pair.mk(q, t2, t3, u, v, a2, K1.p2.fst(R.Is(t3, v), R.Is(Some{Cd.Val.nil{}}, Cd.Val.nil{}), cons.at(t3, Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, b2)), t); \{}} : @h2: K1.P2(R.Is(t2, u), R.Is(t5, t1)) -> R.Is(D.Pair.den(q, t2, t3), Cd.Val.tup{q, u, v})}(cons.at(t2, t5, u, t1, h3)); \{Con: e2 => f2 => h3 => long.no(t2, t3, D.Sym.den(kd, p, e2), D.Syms.den(kd, p, f2), u, v, t4, h3); \{}}}); \{}}}); \{}}} : @ss2: List<&2, Dr.Sym> -> @h3: R.Is(D.Syms.den(kd, p, ss2), Te.con.con(u, v)) -> R.Is(D.Node.den(kd, p, Dr.Node.with(Dr.Node.tup{q, a, b}, ss2)), Cd.Val.tup{q, u, v})}(ss, e))))) : Kids(nd, kd, r, G, y) -> G}(f)
    case Dr.Node.row{Con{+a, +as}}:
      {row.use(D.Syms.den(kd, r, Con{a, as}), y0 => Kids(nd, kd, r, G, y0) -> G, y, h, zs => i => t => row.kids(kd, r, a, as, G, zs, i, t))
        : Kids(nd, kd, r, G, y) -> G}(f)
    case Dr.Node.ctor{+k, +as}:
      {Vk.ctor.use(k, D.Syms.den(kd, r, as), y0 => Kids(nd, kd, r, G, y0) -> G, y, h, zs => i => +t =>
        g => g(zs, i, K1.le.trans(W.cost(zs), W.own(D.K.row(zs)), W.one(D.K.ctor(k, zs)), W.row.kids(zs, t), K1.le.trans(W.own(D.K.row(zs)), 2n+W.own(D.K.row(zs)), W.one(D.K.ctor(k, zs)), L1.le.up(2n, W.own(D.K.row(zs))), W.one.le(D.K.ctor(k, zs), {==}))), p => ss => e => Vk.ctor.mk(k, D.Syms.den(kd, p, ss), zs, e, t))) : Kids(nd, kd, r, G, y) -> G}(f)
    case Dr.Node.fun{+d, +c, +vs}:
      {map.use(D.Syms.den(kd, r, vs), xs => Cd.Val.fun{d, c, xs}, y0 => Kids(nd, kd, r, G, y0) -> G, y, h, zs => i =>
        g => g(zs, i, K1.le.trans(W.cost(zs), W.own(Cd.Val.fun{d, c, zs}), W.one(Cd.Val.fun{d, c, zs}), W.cell.le(W.cost(zs)), W.one.le(Cd.Val.fun{d, c, zs}, {==})), p => ss => e => map.mk(D.Syms.den(kd, p, ss), xs => Cd.Val.fun{d, c, xs}, zs, e))) : Kids(nd, kd, r, G, y) -> G}(f)
    case Dr.Node.exp{+c, +vs}:
      {map.use(D.Syms.den(kd, r, vs), xs => Cd.Val.exp{c, xs}, y0 => Kids(nd, kd, r, G, y0) -> G, y, h, zs => i =>
        g => g(zs, i, K1.le.trans(W.cost(zs), W.own(Cd.Val.exp{c, zs}), W.one(Cd.Val.exp{c, zs}), W.cell.le(W.cost(zs)), W.one.le(Cd.Val.exp{c, zs}, {==})), p => ss => e => map.mk(D.Syms.den(kd, p, ss), xs => Cd.Val.exp{c, xs}, zs, e))) : Kids(nd, kd, r, G, y) -> G}(f)
    case Dr.Node.pap{+k, +d, +a}:
      {map.use(D.Sym.den(kd, r, a), xs => Cd.Val.pap{k, d, xs}, y0 => Kids(nd, kd, r, G, y0) -> G, y, h, +zs => i =>
        (+t6: Cd.Val = Cd.Val.pap{k, d, zs}; g => g(Cd.Val.con{zs, Cd.Val.nil{}}, Scode_s.con.mk(D.Sym.den(kd, r, a), Some{Cd.Val.nil{}}, zs, Cd.Val.nil{}, i, {==}), K1.le.trans(W.one(zs), Spe.Cell.words(W.one(zs)), W.one(t6), W.cell.le(W.one(zs)), K1.le.trans(Spe.Cell.words(W.one(zs)), W.own(t6), W.one(t6), W.pap.cell(k, d, zs), W.one.le(t6, {==}))), +p => ss => e => {\{Nil: h4 => nil.con(R.Is(None{}, t6), zs, Cd.Val.nil{}, h4); \{Con: +c3 => (+t7 = D.Sym.den(kd, p, c3); \{Nil: h4 => (%Equal.sym(Maybe<&2, Cd.Val>, t7, Some{zs}, K1.p2.fst(R.Is(t7, zs), R.Is(Some{Cd.Val.nil{}}, Cd.Val.nil{}), cons.at(t7, Some{Cd.Val.nil{}}, zs, Cd.Val.nil{}, h4))) : R.Is(D.Val.map(_, xs2 => Cd.Val.pap{k, d, xs2}), t6); {==}); \{Con: +e3 => +f3 => h4 => con.nil(D.Sym.den(kd, p, e3), D.Syms.den(kd, p, f3), R.Is(None{}, t6), K1.p2.snd(R.Is(t7, zs), R.Is(D.Syms.den(kd, p, Con{e3, f3}), Cd.Val.nil{}), cons.at(t7, D.Syms.den(kd, p, Con{e3, f3}), zs, Cd.Val.nil{}, h4))); \{}}}); \{}}} : @ss3: List<&2, Dr.Sym> -> @h4: R.Is(D.Syms.den(kd, p, ss3), Cd.Val.con{zs, Cd.Val.nil{}}) -> R.Is(D.Node.den(kd, p, Dr.Node.with(Dr.Node.pap{k, d, a}, ss3)), t6)}(ss, e)))) : Kids(nd, kd, r, G, y) -> G}(f)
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

# the symbol s, which stands for y, and then what comes after it
def syms.con(res: Dr.AbsSyms, +b: Dr.Abs, +s: Dr.Sym, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, +q: Maybe<&2, D.Rho()>, -w: Nat, -w2: Nat, +y: Cd.Val, +ys: Cd.Val, h: A.Out(b, p => A.Named(s, x, y, p), x, env, r, hole, q, w),
  f: @+q2: Maybe<&2, D.Rho()> -> A.Out(b, p => A.Any(p), x, env, r, hole, q2, w) -> A.SymsOut(res, x, env, r, hole, q2, ys, w2)) -> A.SymsOut(Dr.AbsSyms.con(s, res), x, env, r, hole, q, Cd.Val.con{y, ys}, w2):
  match res:
    case Dr.AbsSyms{+ss, +c}:
      A.then(b, c, p => A.Named(s, x, y, p), p => R.is.defs2(x, p, ss, ys), p => R.Is(D.Syms.den(R.Cx.defs(x), p, Con{s, ss}), Cd.Val.con{y, ys}), x, env, r, hole, q, w, w2, h, f,
        p => p2 => l => g => k => Scode_s.con.mk(D.Sym.den(R.Cx.defs(x), p2, s), R.den.defs(x, p2, ss), y, ys, L.sym(R.Cx.defs(x), p, p2, l, s, y, g), k))

# a run that can not be: G is false
def syms.skip(res: Dr.AbsSyms, +b: Dr.Abs, -G: D.Rho() -> Data, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, +q: Maybe<&2, D.Rho()>, -w: Nat, -w2: Nat, -xs: Cd.Val, -ys: Cd.Val, h: A.Out(b, G, x, env, r, hole, q, w), z: @+p: D.Rho() -> G(p) -> Empty,
  f: @+q2: Maybe<&2, D.Rho()> -> A.Out(b, p => A.Any(p), x, env, r, hole, q2, w) -> A.SymsOut(res, x, env, r, hole, q2, ys, w2)) -> A.SymsOut(res, x, env, r, hole, q, xs, w2):
  match res:
    case Dr.AbsSyms{+ss, +c}:
      A.then(b, c, G, p => R.is.defs2(x, p, ss, ys), p => R.is.defs2(x, p, ss, xs), x, env, r, hole, q, w, w2, h, f,
        p => p2 => l => g => k => Empty.absurd(R.is.defs2(x, p2, ss, xs), z(p, g)))

# what comes after a symbol
def After(-next: Dr.Abs -> Dr.AbsSyms, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -w: Nat, -w2: Nat, -ys: Cd.Val) -> Type:
  @+b: Dr.Abs -> @+q: Maybe<&2, D.Rho()> -> A.Out(b, p => A.Any(p), x, env, r, hole, q, w) -> A.SymsOut(next(b), x, env, r, hole, q, ys, w2)

# a list, once its parts are visited
def con.end(a: Dr.AbsSyms, next: Dr.Abs -> Dr.AbsSyms, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, +q: Maybe<&2, D.Rho()>, +w1: Nat, +w: Nat, -w2: Nat, +u: Cd.Val, +v: Cd.Val, +ys: Cd.Val, lw: W.Le(w1, w),
  h: A.SymsOut(a, x, env, r, hole, q, Te.con.con(u, v), w1), f: After(next, x, env, r, hole, w, w2, ys)) -> A.SymsOut(Dr.Visit.con.end(a, next), x, env, r, hole, q, Cd.Val.con{Cd.Val.con{u, v}, ys}, w2):
  match a:
    case Dr.AbsSyms{Con{+s, Con{+t, Nil{}}}, +b}:
      syms.con(next(b), b, Dr.Sym.con{s, t}, x, env, r, hole, q, w, w2, Cd.Val.con{u, v}, ys,
        A.weak(b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, [s, t]), Te.con.con(u, v)), p => A.Named(Dr.Sym.con{s, t}, x, Cd.Val.con{u, v}, p), x, env, r, hole, q, w1, w, lw, h,
          +p => g => (-t4 = R.is.defs(x, p, s, u); (+t2 = D.Sym.den(R.Cx.defs(x), p, t); +t3 = Cd.Atom.vals.con(t2, Some{Cd.Val.nil{}}); (-t1 = R.Is(t3, Cd.Val.con{v, Cd.Val.nil{}}); (+g2 = {cons.at(D.Sym.den(R.Cx.defs(x), p, s), t3, u, Cd.Val.con{v, Cd.Val.nil{}}, g) : K1.P2(t4, t1)}; Scode_s.con.mk(D.Sym.den(R.Cx.defs(x), p, s), t2, u, v, K1.p2.fst(t4, t1, g2), K1.p2.fst(R.is.defs(x, p, t, v), R.Is(Some{Cd.Val.nil{}}, Cd.Val.nil{}), cons.at(t2, Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, K1.p2.snd(t4, t1, g2))))))))),
        q2 => o => f(b, q2, o))
    case Dr.AbsSyms{Nil{}, +b}:
      -t5 = R.Is(Some{Cd.Val.nil{}}, Te.con.con(u, v))
      syms.skip(next(b), b, p => t5, x, env, r, hole, q, w, w2, Cd.Val.con{Cd.Val.con{u, v}, ys}, ys,
        A.weak(b, p => t5, p => t5, x, env, r, hole, q, w1, w, lw, h, p => g => g),
        p => g => nil.con(Empty, u, Cd.Val.con{v, Cd.Val.nil{}}, g), q2 => o => f(b, q2, o))
    case Dr.AbsSyms{Con{+s, Nil{}}, +b}:
      syms.skip(next(b), b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, [s]), Te.con.con(u, v)), x, env, r, hole, q, w, w2, Cd.Val.con{Cd.Val.con{u, v}, ys}, ys,
        A.weak(b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, [s]), Te.con.con(u, v)), p => R.Is(D.Syms.den(R.Cx.defs(x), p, [s]), Te.con.con(u, v)), x, env, r, hole, q, w1, w, lw, h, p => g => g),
        p => g => nil.con(Empty, v, Cd.Val.nil{}, K1.p2.snd(R.is.defs(x, p, s, u), R.Is(Some{Cd.Val.nil{}}, Cd.Val.con{v, Cd.Val.nil{}}), cons.at(D.Sym.den(R.Cx.defs(x), p, s), Some{Cd.Val.nil{}}, u, Cd.Val.con{v, Cd.Val.nil{}}, g))),
        q2 => o => f(b, q2, o))
    case Dr.AbsSyms{Con{+s, Con{+t, Con{+c, +d}}}, +b}:
      syms.skip(next(b), b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, Con{s, Con{t, Con{c, d}}}), Te.con.con(u, v)), x, env, r, hole, q, w, w2, Cd.Val.con{Cd.Val.con{u, v}, ys}, ys,
        A.weak(b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, Con{s, Con{t, Con{c, d}}}), Te.con.con(u, v)), p => R.Is(D.Syms.den(R.Cx.defs(x), p, Con{s, Con{t, Con{c, d}}}), Te.con.con(u, v)),
          x, env, r, hole, q, w1, w, lw, h, p => g => g),
        p => g => long.no(D.Sym.den(R.Cx.defs(x), p, s), D.Sym.den(R.Cx.defs(x), p, t), D.Sym.den(R.Cx.defs(x), p, c), R.den.defs(x, p, d), u, v, Empty, g), q2 => o => f(b, q2, o))

# All symbols
# -----------

# what the symbols kids(ks, b) of a node or of a list are
def Within(-kids: List<&2, Dr.Sym> -> Dr.Abs -> Dr.AbsSyms, -b: Dr.Abs, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -w: Nat) -> Type:
  @+ks: List<&2, Dr.Sym> -> @+zs: Cd.Val -> R.is.defs2(x, r, ks, zs) -> A.SymsOut(kids(ks, b), x, env, r, hole, q, zs, Nat.add(W.cost(zs), w))

# a symbol that stands for y, and what comes after it
def visit.then(v: Dr.Visit, +b: Dr.Abs, kids: List<&2, Dr.Sym> -> Dr.Abs -> Dr.AbsSyms, next: Dr.Abs -> Dr.AbsSyms, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +hole: Bool, +q: Maybe<&2, D.Rho()>, +w: Nat, +w2: Nat, +y: Cd.Val, +ys: Cd.Val,
  k: A.Visits(v, x, env, r, hole, q, w, y), g: Within(kids, b, x, env, r, hole, q, w), f: After(next, x, env, r, hole, Nat.add(W.one(y), w), w2, ys)) ->
  A.SymsOut(Dr.Visit.then(v, b, kids, next), x, env, r, hole, q, Cd.Val.con{y, ys}, w2):
  match v:
    case Dr.Visit.done{+s, +b2}:
      syms.con(next(b2), b2, s, x, env, r, hole, q, Nat.add(W.one(y), w), w2, y, ys, k, q2 => o => f(b2, q2, o))
    case Dr.Visit.con{+a, +c}:
      (+u, (+z, (+e, (da, dc)))) = k
      +t1 = Te.con.con(u, z)
      %Equal.sym(Cd.Val, y, Cd.Val.con{u, z}, e) : A.SymsOut(Dr.Visit.con.end(kids([a, c], b), next), x, env, r, hole, q, Cd.Val.con{_, ys}, w2)
      con.end(kids([a, c], b), next, x, env, r, hole, q, Nat.add(W.cost(t1), w), Nat.add(W.one(y), w), w2, u, z, ys,
        (%Equal.sym(Cd.Val, y, Cd.Val.con{u, z}, e) : W.Le(Nat.add(W.cost(t1), w), Nat.add(W.one(_), w));
          L1.le.sum(W.cost(t1), W.one(Cd.Val.con{u, z}), w, w, W.con.kids(u, z), K1.le.refl(w))),
        g([a, c], t1, Scode_s.con.mk(D.Sym.den(R.Cx.defs(x), r, a), Cd.Atom.vals.con(D.Sym.den(R.Cx.defs(x), r, c), Some{Cd.Val.nil{}}), u, Cd.Val.con{z, Cd.Val.nil{}}, da, Scode_s.con.mk(D.Sym.den(R.Cx.defs(x), r, c), Some{Cd.Val.nil{}}, z, Cd.Val.nil{}, dc, {==}))), f)
    case Dr.Visit.node{+i, +nd, +so}:
      (hy, dn) = k
      node.kids(nd, R.Cx.defs(x), r, A.SymsOut(Dr.Visit.node.end(kids(Dr.Node.kids(nd), b), i, nd, so, next), x, env, r, hole, q, Cd.Val.con{y, ys}, w2), y, dn,
        zs => e => l => mk => {\{Dr.AbsSyms: +ss => (+t2 = Dr.Node.with(nd, ss); \{Dr.Abs: +sn => +as => +t => +ms => +ok => h2 => (+b3 = {Dr.Abs{Con{Dr.Seen{i, Dr.Tab.next(t)}, sn}, as, Dr.Tab.add(t, Dr.Ent{None{}, t2, Dr.Node.sort(t2, so, t), None{}}), ms, ok} : Dr.Abs}; syms.con(next(b3), b3, Dr.Tab.next(t), x, env, r, hole, q, Nat.add(W.one(y), w), w2, y, ys, A.add.ok(sn, as, t, ms, ok, i, t2, so, x, env, r, hole, q, Nat.add(W.one(y), w), y, hy, A.weak(Dr.Abs{sn, as, t, ms, ok}, p => R.is.defs2(x, p, ss, zs), p => R.Is(D.Node.den(R.Cx.defs(x), p, t2), y), x, env, r, hole, q, Nat.add(W.cost(zs), w), Nat.add(W.one(y), w), L1.le.sum(W.cost(zs), W.one(y), w, w, l, K1.le.refl(w)), h2, p => g2 => mk(p, ss, g2))), q22 => o2 => f(b3, q22, o2))); \{}}); \{}} : @a2: Dr.AbsSyms -> @h2: A.SymsOut(a2, x, env, r, hole, q, zs, Nat.add(W.cost(zs), w)) -> A.SymsOut(Dr.Visit.node.end(a2, i, nd, so, next), x, env, r, hole, q, Cd.Val.con{y, ys}, w2)}(kids(Dr.Node.kids(nd), b), g(Dr.Node.kids(nd), zs, e)))

# there are too many symbols
def fail.end(b: Dr.Abs, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, +w: Nat, +xs: Cd.Val, h: A.Out(b, p => A.Any(p), x, env, r, hole, q, w)) ->
  A.SymsOut(Dr.Visit.end(Dr.Abs.fail(b), b2 => Dr.AbsSyms{Nil{}, b2}), x, env, r, hole, q, xs, Nat.add(W.cost(xs), w)):
  match b:
    case Dr.Abs{_, _, _, _, _}:
      (us, (+ys, ((a, (c, l)), _))) = h
      (us, (ys, ((a, (c, K1.le.trans(D.Held.size(ys), w, Nat.add(W.cost(xs), w), l, L1.le.up(W.cost(xs), w)))), Unit{})))

# the symbols of a template for the symbols ss of the state, which stand for xs
def syms.ok(n: Nat, +t: Dr.Tab, +bd: Bool, ss: List<&2, Dr.Sym>, +b: Dr.Abs, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +hole: Bool, +tk: R.TabOk(t, x, env, r), +q: Maybe<&2, D.Rho()>, +w: Nat, +xs: Cd.Val, d: R.is.defs2(x, r, ss, xs),
  +h: A.Out(b, p => A.Any(p), x, env, r, hole, q, w)) -> A.SymsOut(Dr.Abs.syms(n, t, bd, ss, b), x, env, r, hole, q, xs, Nat.add(W.cost(xs), w)):
  match n ss:
    case _ Nil{}:
      %K1.some.inj(Cd.Val, Cd.Val.nil{}, xs, d) : A.SymsOut(Dr.AbsSyms{Nil{}, b}, x, env, r, hole, q, _, Nat.add(W.cost(_), w))
      A.weak(b, p => A.Any(p), p => R.Is(Some{Cd.Val.nil{}}, Cd.Val.nil{}), x, env, r, hole, q, w, w, K1.le.refl(w), h, p => g => {==})
    case 0n Con{_, _}:
      fail.end(b, x, env, r, hole, q, w, xs, h)
    case 1n+(+m) Con{+s, +rest}:
      N.cons.use(D.Sym.den(R.Cx.defs(x), r, s), R.den.defs(x, r, rest), z => A.SymsOut(Dr.Abs.syms(1n+m, t, bd, ss, b), x, env, r, hole, q, z, Nat.add(W.cost(z), w)), xs, d,
        y => ys => i => j => (%W.cost.con(y, ys, w) : A.SymsOut(Dr.Abs.syms(1n+m, t, bd, ss, b), x, env, r, hole, q, Cd.Val.con{y, ys}, _);
          visit.then(Dr.Abs.visit(s, t, bd, b), b, ks => b2 => Dr.Abs.syms(m, t, bd, ks, b2), b2 => Dr.Abs.syms(m, t, bd, rest, b2), x, env, r, hole, q, w, Nat.add(W.cost(ys), Nat.add(W.one(y), w)), y, ys,
            A.visit.ok(s, t, bd, b, x, env, r, hole, q, w, y, i, tk, h),
            ks => zs => e => syms.ok(m, t, bd, ks, b, x, env, r, hole, tk, q, w, zs, e, h),
            b2 => q2 => o => syms.ok(m, t, bd, rest, b2, x, env, r, hole, tk, q2, Nat.add(W.one(y), w), ys, j, o))))
