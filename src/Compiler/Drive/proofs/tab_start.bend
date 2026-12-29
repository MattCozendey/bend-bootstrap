# Drive: where a function, a thunk and a frame start
# ==================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_syms.bend as S
import ./tab_known.bend as Kn
import ./tab_first.bend as Fi

# Lengths
# -------

def of.term(ys: Cd.Val, h: R.True(Ks.Val.is_term(ys))) -> {D.Rho.of(ys) == Nil{} : D.Rho()}:
  match ys:
    case Cd.Val.con{a, b}:
      K.ff({Con{Some{a}, D.Rho.of(b)} == Nil{} : D.Rho()}, h)
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def length.term(+vs: Fl.Val, +E: D.Env, +ys: Cd.Val, d: R.Is(D.Val.den(E, vs), ys), t: R.True(Fl.Val.is_term(vs))) -> {0n == D.Rho.length(D.Rho.of(ys)) : Nat}:
  %Equal.sym(D.Rho(), D.Rho.of(ys), Nil{}, of.term(ys, (%V.val.term(E, vs, ys, d) : R.True(_); t))) : {0n == D.Rho.length(_) : Nat}
  {==}

# a list of values has as many values in K
def den.length(vs: Fl.Val, +E: D.Env, +ys: Cd.Val, d: R.Is(D.Val.den(E, vs), ys)) -> {Fl.Val.length(vs) == D.Rho.length(D.Rho.of(ys)) : Nat}:
  match vs:
    case Fl.Val.con{+a, +b}:
      N.cons.use(D.Val.den(E, a), D.Val.den(E, b), z => {1n+Fl.Val.length(b) == D.Rho.length(D.Rho.of(z)) : Nat}, ys, d, y => zs => i => j => Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(b), D.Rho.length(D.Rho.of(zs)), den.length(b, E, zs, j)))
    case Fl.Val.nil{}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, ys, d) : {0n == D.Rho.length(D.Rho.of(_)) : Nat}
      {==}
    case Fl.Val.odd{k}:
      K.no({0n == D.Rho.length(D.Rho.of(ys)) : Nat}, ys, d)
    case Fl.Val.lab{+k}:
      length.term(Fl.Val.lab{k}, E, ys, d, {==})
    case Fl.Val.rfl{}:
      length.term(Fl.Val.rfl{}, E, ys, d, {==})
    case Fl.Val.opq{}:
      length.term(Fl.Val.opq{}, E, ys, d, {==})
    case Fl.Val.tup{+q, +a, +b}:
      length.term(Fl.Val.tup{q, a, b}, E, ys, d, {==})
    case Fl.Val.ctor{+k, +vs}:
      length.term(Fl.Val.ctor{k, vs}, E, ys, d, {==})
    case Fl.Val.nat{+n}:
      length.term(Fl.Val.nat{n}, E, ys, d, {==})
    case Fl.Val.u32{+z}:
      length.term(Fl.Val.u32{z}, E, ys, d, {==})
    case Fl.Val.word{+n, +w}:
      length.term(Fl.Val.word{n, w}, E, ys, d, {==})
    case Fl.Val.fun{+f, +vs}:
      length.term(Fl.Val.fun{f, vs}, E, ys, d, {==})
    case Fl.Val.exp{+f, +vs}:
      length.term(Fl.Val.exp{f, vs}, E, ys, d, {==})

# What a block gets
# -----------------

def fit.con(+v: Cd.Val, +ys: Cd.Val, h: R.True(Ks.Val.are_terms(ys)), w: R.True(Ks.Val.is_term(v))) -> R.True(Ks.Val.are_terms(Cd.Val.con{v, ys})):
  K.and.i(Ks.Val.is_term(v), Ks.Val.are_terms(ys), w, h)

# all values of a function, a frame and a thunk, from those that they captured
def fit.fun(l: D.Fit, -d: Bool, +v: Cd.Val, +ys: Cd.Val, h: R.True(D.Vals.fit(l, ys)), w: R.True(Ks.Val.is_term(v))) -> R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.fun{d}), Cd.Val.con{v, ys})):
  match l:
    case D.Fit.terms{}:
      fit.con(v, ys, h, w)
    case D.Fit.of{_, +ns}:
      K.and.i(Ks.Val.is_term(v), D.Vals.fit.of(ns, ys), w, h)

def fit.frame(l: D.Fit, +v: Cd.Val, +ys: Cd.Val, h: R.True(D.Vals.fit(l, ys)), w: R.True(D.Val.fits(D.Fit.sort(D.Fit.waits(l)), v))) -> R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Cd.Val.con{v, ys})):
  match l:
    case D.Fit.terms{}:
      fit.con(v, ys, h, w)
    case D.Fit.of{+q, +ns}:
      K.and.i(D.Val.fits(D.Fit.sort(q), v), D.Vals.fit.of(ns, ys), w, h)

def fit.exp(l: D.Fit, -ys: Cd.Val, h: R.True(D.Vals.fit(l, ys))) -> R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.exp{}), ys)):
  match l:
    case D.Fit.terms{}:
      h
    case D.Fit.of{_, _}:
      h

def den.con(-E: D.Env, -a: Fl.Val, -vs: Fl.Val, -v: Cd.Val, -ys: Cd.Val, h: R.Is(D.Val.den(E, a), v), g: R.Is(D.Val.den(E, vs), ys)) -> R.Is(D.Val.den(E, Fl.Val.con{a, vs}), Cd.Val.con{v, ys}):
  Vk.con.mk(D.Val.den(E, a), D.Val.den(E, vs), v, ys, h, g)

# one value more, and what the others need
def gives.le(+v: Cd.Val, +ys: Cd.Val, +c: Nat, +n: Nat, h: W.Le(D.Held.size(ys), c)) -> W.Le(Nat.add(W.cost(Cd.Val.con{v, ys}), n), 1n+Nat.add(Nat.add(W.own(v), c), n)):
  W.le.add(W.cost(Cd.Val.con{v, ys}), 1n+Nat.add(W.own(v), c), n, n,
    W.le.trans(W.cost(Cd.Val.con{v, ys}), 1n+Nat.add(W.own(v), W.cost(ys)), 1n+Nat.add(W.own(v), c), W.entry.le(v, W.own(v), W.cost(ys)),
      W.le.add(W.own(v), W.own(v), W.cost(ys), c, W.le.refl(W.own(v)), W.le.trans(W.cost(ys), D.Held.size(ys), c, Kn.cost.size(ys), h))),
    W.le.refl(n))

# Thunks
# ------

def Eval(-o: Maybe<&2, Dr.Tpl>, -l: D.Fit, -E: D.Env, -vs: Fl.Val, -u: Cd.Val, -kf: List<&2, Cd.Frame>) -> Type:
  &t: Dr.Tpl -> R.P5({o == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.exp{} : Fl.Way}, {Fl.Val.length(vs) == Dr.Tpl.count(t) : Nat},
    {D.Tpl.pos.if(l, t, E, vs, kf) == Some{Cd.Step.eval(u, kf)} : Maybe<&2, Cd.Step>}, T.Fits(t, E, vs, kf, R.Hands(u, kf)))

def fit.n(-hole: Bool, -es: Tr.Tree<Maybe<&2, Dr.Ent>>, -m: Nat, -n: Nat, -env: Fl.Val, h: Kn.Fit(hole, es, m, n, env)) -> {n == Fl.Val.length(env) : Nat}:
  (_, (_, (e, _))) = h
  e

def fit.right(-hole: Bool, -es: Tr.Tree<Maybe<&2, Dr.Ent>>, -m: Nat, -n: Nat, -env: Fl.Val, h: Kn.Fit(hole, es, m, n, env)) -> R.True(D.Ents.are_right(es, m, n)):
  (_, (e, _)) = h
  e

def count.of(t: Dr.Tab, +hole: Bool, +env: Fl.Val, h: R.True(D.Tab.fits(hole, t, env))) -> {Fl.Val.length(env) == Dr.Tab.vals(t) : Nat}:
  match t:
    case Dr.Tab{+es, +m, +n}:
      Equal.sym(Nat, n, Fl.Val.length(env), fit.n(hole, es, m, n, env, Kn.fit.parts(hole, es, m, n, env, h)))

# the words of the names of the first values, for a list of all values
def few.words(-kd: List<&2, Cd.Def>, -p: D.Rho(), -ss: List<&2, Dr.Sym>, +w: Nat, +w2: Nat, h: Fi.Few(kd, p, ss, w), l: W.Le(w, w2)) -> W.Le(D.Maybe.words(D.Syms.den(kd, p, ss), True{}), w2):
  (+zs, (d, m)) = h
  %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, p, ss), Some{zs}, d) : W.Le(D.Maybe.words(_, True{}), w2)
  W.le.trans(W.cost(zs), w, w2, m, l)

def first.exp(t: Dr.Tab, +k: Nat, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, d: R.Is(D.Val.den(E, vs), ys), +g: R.True(D.Tab.fits(False{}, t, vs))) -> Fi.Few(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), Dr.Tab.first(t, Fl.Way.exp{}, k), W.cost(ys)):
  match t:
    case Dr.Tab{+es, +m, +n}:
      Fi.first.zero(es, m, n, k, D.Env.defs(E), ys, fit.right(False{}, es, m, n, vs, Kn.fit.parts(False{}, es, m, n, vs, g)),
        Equal.trans(Nat, n, Fl.Val.length(vs), D.Rho.length(D.Rho.of(ys)), fit.n(False{}, es, m, n, vs, Kn.fit.parts(False{}, es, m, n, vs, g)), den.length(vs, E, ys, d)))

# the words of captured values are at most those of what holds them
def cost.cell(+ys: Cd.Val, +n: Nat, h: W.Le(Sp.Cell.words(D.Held.size(ys)), n)) -> W.Le(W.cost(ys), n):
  W.le.trans(W.cost(ys), D.Held.size(ys), n, Kn.cost.size(ys), W.le.trans(D.Held.size(ys), Sp.Cell.words(D.Held.size(ys)), n, W.cell.le(D.Held.size(ys)), h))

def eval.go(+c: Cd.Code, +e: List<&2, Dr.Sym>, +k: Nat, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +kf: List<&2, Cd.Frame>, +xs: Cd.Val, +d: R.Is(D.Val.den(E, vs), ys), v: R.True(D.Vals.fit(l, ys)), +g: R.True(D.Tab.fits(False{}, t, vs)),
  i: R.Is(D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), e), xs), +m: W.Le(Sp.Cell.words(D.Held.size(ys)), W.own(Cd.Val.exp{c, xs}))) ->
  Eval(Some{Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{c, e, Nil{}, k}, t, sl}}, l, E, vs, Cd.Val.exp{c, xs}, kf):
  (Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{c, e, Nil{}, k}, t, sl}, ({==}, ({==}, (count.of(t, False{}, vs, g),
    (Kn.pos.mk(l, Fl.Way.exp{}, Dr.Body.go{c, e, Nil{}, k}, t, sl, E, vs, ys, kf, Cd.Step.next{Cd.State{c, xs, kf}}, d, fit.exp(l, ys, v), g,
        (%Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), e), Some{xs}, i) : L.StepIs(D.Step.map(_, z => Cd.Step.next{Cd.State{c, z, kf}}), Cd.Step.next{Cd.State{c, xs, kf}}); {==})),
      Kn.fits.mk(Fl.Way.exp{}, Dr.Body.go{c, e, Nil{}, k}, t, sl, E, vs, ys, kf, R.Hands(Cd.Val.exp{c, xs}, kf), d,
        W.le.add(D.Maybe.words(D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), Dr.Tab.first(t, Fl.Way.exp{}, k)), True{}), W.own(Cd.Val.exp{c, xs}), Sp.Frames.words(kf), Sp.Frames.words(kf),
          few.words(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), Dr.Tab.first(t, Fl.Way.exp{}, k), W.cost(ys), W.own(Cd.Val.exp{c, xs}), first.exp(t, k, E, vs, ys, d, g), cost.cell(ys, W.own(Cd.Val.exp{c, xs}), m)), W.le.refl(Sp.Frames.words(kf))),
        W.le.s(Nat.add(W.cost(ys), Sp.Frames.words(kf)), R.Hands(Cd.Val.exp{c, xs}, kf), W.le.add(W.cost(ys), W.own(Cd.Val.exp{c, xs}), Sp.Frames.words(kf), Sp.Frames.words(kf), cost.cell(ys, W.own(Cd.Val.exp{c, xs}), m), W.le.refl(Sp.Frames.words(kf))))))))))

def eval.body(b: Dr.Body, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +kf: List<&2, Cd.Frame>, -u: Cd.Val, +d: R.Is(D.Val.den(E, vs), ys), v: R.True(D.Vals.fit(l, ys)), +g: R.True(D.Tab.fits(False{}, t, vs)),
  h: R.Is(D.Exp.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys))), u), m: Vk.Room(ys, u)) -> Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf):
  match b:
    case Dr.Body.go{+c, +e, Nil{}, +k}:
      {S.map.use(D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), e), z => Cd.Val.exp{c, z}, u0 => Vk.Room(ys, u0) -> Eval(Some{Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{c, e, Nil{}, k}, t, sl}}, l, E, vs, u0, kf), u, h,
        xs => i => m0 => eval.go(c, e, k, t, sl, l, E, vs, ys, kf, xs, d, v, g, i, m0)) : Vk.Room(ys, u) -> Eval(Some{Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{c, e, Nil{}, k}, t, sl}}, l, E, vs, u, kf)}(m)
    case Dr.Body.go{c, e, Con{f, fs}, k}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{c, e, Con{f, fs}, k}, t, sl}}, l, E, vs, u, kf), u, h)
    case Dr.Body.fun{f, e}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, Dr.Body.fun{f, e}, t, sl}}, l, E, vs, u, kf), u, h)
    case Dr.Body.pap{k, e, p}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, Dr.Body.pap{k, e, p}, t, sl}}, l, E, vs, u, kf), u, h)
    case Dr.Body.args{k, p}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, Dr.Body.args{k, p}, t, sl}}, l, E, vs, u, kf), u, h)
    case Dr.Body.frs{fs}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, Dr.Body.frs{fs}, t, sl}}, l, E, vs, u, kf), u, h)

def eval.of(o: Maybe<&2, Dr.Tpl>, m: Maybe<&2, Cd.Val>, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +kf: List<&2, Cd.Frame>, -u: Cd.Val, d: {D.Val.den(E, vs) == m : Maybe<&2, Cd.Val>}, h: R.Is(D.Exp.den(o, D.Env.defs(E), l, vs, m), u)) -> Eval(o, l, E, vs, u, kf):
  match o m:
    case Some{Dr.Tpl{Fl.Way.exp{}, +b, +t, +sl}} Some{+ys}:
      Vk.when.use(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(False{}, t, vs)), z => D.Holds.den(D.Exp.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys))), ys), Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf), u, h,
        +a => e => Vk.holds.use(D.Exp.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys))), ys, Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf), u, e,
          i => j => eval.body(b, t, sl, l, E, vs, ys, kf, u, d, K.and.l(D.Vals.fit(l, ys), D.Tab.fits(False{}, t, vs), a), K.and.r(D.Vals.fit(l, ys), D.Tab.fits(False{}, t, vs), a), i, j)))
    case Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}} None{}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.run{}, b, t, sl}} m0:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.run{}, b, t, sl}}, l, E, vs, u, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}} m0:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}}, l, E, vs, u, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.fun{d0}, b, t, sl}} m0:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.fun{d0}, b, t, sl}}, l, E, vs, u, kf), u, h)
    case None{} m0:
      K.no(Eval(None{}, l, E, vs, u, kf), u, h)

def T.eval.starts(E, f, vs, u, h, kf):
  eval.of(D.Spec.at(E, f), D.Val.den(E, vs), D.Fn.gets(E, f), E, vs, kf, u, {==}, h)

# Frames
# ------

def Ret(-o: Maybe<&2, Dr.Tpl>, -l: D.Fit, -E: D.Env, -vs: Fl.Val, -a: Fl.Val, -v: Cd.Val, -m: Maybe<&2, List<&2, Cd.Frame>>, -hs: List<&2, Cd.Frame>) -> Type:
  &t: Dr.Tpl -> &kf: List<&2, Cd.Frame> -> R.P3({o == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.frame{} : Fl.Way},
    R.P4({Fl.Val.length(Fl.Val.con{a, vs}) == Dr.Tpl.count(t) : Nat}, {m == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>},
      {D.Tpl.pos.if(l, t, E, Fl.Val.con{a, vs}, kf) == Some{Cd.Step.ret(v, hs)} : Maybe<&2, Cd.Step>}, T.Fits(t, E, Fl.Val.con{a, vs}, kf, R.Hands(v, hs))))

# the words of a value, and of what the frames hold
def ret.gives(+v: Cd.Val, +ys: Cd.Val, +n: Nat, +c: Nat, h: W.Le(2n+Nat.add(D.Held.size(ys), n), c)) -> W.Le(Nat.add(W.cost(Cd.Val.con{v, ys}), n), 1n+Nat.add(W.own(v), c)):
  W.le.trans(Nat.add(W.cost(Cd.Val.con{v, ys}), n), 1n+Nat.add(Nat.add(W.own(v), D.Held.size(ys)), n), 1n+Nat.add(W.own(v), c), gives.le(v, ys, D.Held.size(ys), n, W.le.refl(D.Held.size(ys))),
    W.le.from(Nat.add(Nat.add(W.own(v), D.Held.size(ys)), n), Nat.add(W.own(v), Nat.add(D.Held.size(ys), n)), Nat.add(W.own(v), c), W.add.assoc(W.own(v), D.Held.size(ys), n),
      W.le.add(W.own(v), W.own(v), Nat.add(D.Held.size(ys), n), c, W.le.refl(W.own(v)), W.le.trans(Nat.add(D.Held.size(ys), n), 2n+Nat.add(D.Held.size(ys), n), c, W.le.more(2n, Nat.add(D.Held.size(ys), n)), h))))

# the frames of a block are the frames hs, and the block gets the value v
def ret.at(+fs: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, -p: D.Rho(), -kf: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, -v: Cd.Val, h: L.FramesAre(D.Frs.den(kd, p, fs, kf), hs), g: R.Is(D.Rho.at(p, 0n), v)) ->
  L.StepIs(D.Frames.then(D.Frs.den(kd, p, fs, kf), gs => D.Step.map(D.Rho.at(p, 0n), x => Cd.Step.ret(x, gs))), Cd.Step.ret(v, hs)):
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Frs.den(kd, p, fs, kf), Some{hs}, h) : L.StepIs(D.Frames.then(_, gs => D.Step.map(D.Rho.at(p, 0n), x => Cd.Step.ret(x, gs))), Cd.Step.ret(v, hs))
  %Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(p, 0n), Some{v}, g) : L.StepIs(D.Step.map(_, x => Cd.Step.ret(x, hs)), Cd.Step.ret(v, hs))
  {==}

def ret.words(-fs: List<&2, Dr.Fr>, -kd: List<&2, Cd.Def>, -p: D.Rho(), -kf: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +v: Cd.Val, h: L.FramesAre(D.Frs.den(kd, p, fs, kf), hs), g: R.Is(D.Rho.at(p, 0n), v)) ->
  W.Le(Nat.add(D.Maybe.words(D.Rho.at(p, 0n), False{}), D.Frames.words(D.Frs.den(kd, p, fs, kf))), R.Hands(v, hs)):
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Frs.den(kd, p, fs, kf), Some{hs}, h) : W.Le(Nat.add(D.Maybe.words(D.Rho.at(p, 0n), False{}), D.Frames.words(_)), R.Hands(v, hs))
  %Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(p, 0n), Some{v}, g) : W.Le(Nat.add(D.Maybe.words(_, False{}), Sp.Frames.words(hs)), R.Hands(v, hs))
  W.le.refl(R.Hands(v, hs))

# what the first name stands for, once the block gets v
def first.is(+t: Dr.Tab, +kd: List<&2, Cd.Def>, +vs: Fl.Val, +ys: Cd.Val, +v: Cd.Val, g: R.True(D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs}))) -> R.Is(D.Rho.at(D.Tab.eval(kd, t, D.Rho.of(Cd.Val.con{v, ys})), 0n), v):
  Kn.first.at(t, kd, Con{Some{v}, D.Rho.of(ys)}, Fl.Val.con{Fl.Val.nil{}, vs}, g)

def ret.go(+f: Dr.Fr, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +a: Fl.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, d: R.Is(D.Val.den(E, vs), ys), k: R.Is(D.Val.den(E, a), v), w: R.True(D.Val.fits(D.Fit.sort(D.Fit.waits(l)), v)),
  c: R.True(D.Vals.fit(l, ys)), +g: R.True(D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), +h: L.FramesAre(D.Frs.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), Con{f, fs}, kf), hs),
  m: W.Le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(hs))) -> Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{Con{f, fs}}, t, sl}}, l, E, vs, a, v, Some{kf}, hs):
  +e = {den.con(E, a, vs, v, ys, k, d) : R.Is(D.Val.den(E, Fl.Val.con{a, vs}), Cd.Val.con{v, ys})}
  +i = {L.frs(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), D.Tab.eval(D.Env.defs(E), t, Con{Some{v}, D.Rho.of(ys)}), Kn.known.less(t, D.Env.defs(E), v, ys), Con{f, fs}, kf, hs, h)
    : L.FramesAre(D.Frs.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), Con{f, fs}, kf), hs)}
  +j = {first.is(t, D.Env.defs(E), vs, ys, v, g) : R.Is(D.Rho.at(D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), 0n), v)}
  (Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{Con{f, fs}}, t, sl}, (kf, ({==}, ({==}, (count.of(t, True{}, Fl.Val.con{Fl.Val.nil{}, vs}, g), ({==},
    (Kn.pos.mk(l, Fl.Way.frame{}, Dr.Body.frs{Con{f, fs}}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, Cd.Step.ret(v, hs), e, fit.frame(l, v, ys, c, w), Kn.fits.fill(t, a, vs, g),
        ret.at(Con{f, fs}, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), kf, hs, v, i, j)),
      Kn.fits.mk(Fl.Way.frame{}, Dr.Body.frs{Con{f, fs}}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, R.Hands(v, hs), e,
        ret.words(Con{f, fs}, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), kf, hs, v, i, j), ret.gives(v, ys, Sp.Frames.words(kf), Sp.Frames.words(hs), m)))))))))

def when.frames(ok: Bool, -z: Unit -> Maybe<&2, List<&2, Cd.Frame>>, -G: Type, -hs: List<&2, Cd.Frame>, h: L.FramesAre(D.Frame.when(ok, z), hs), f: @+a: R.True(ok) -> L.FramesAre(z(Unit{}), hs) -> G) -> G:
  match ok:
    case True{}:
      f({==}, h)
    case False{}:
      K.none.some(List<&2, Cd.Frame>, G, hs, h)

def holds.frames(m: Maybe<&2, List<&2, Cd.Frame>>, +ys: Cd.Val, +kf: List<&2, Cd.Frame>, -G: Type, -hs: List<&2, Cd.Frame>, h: L.FramesAre(D.Holds.frames(m, ys, kf), hs),
  f: L.FramesAre(m, hs) -> W.Le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(hs)) -> G) -> G:
  match m:
    case Some{+gs}:
      when.frames(Nat.is_le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(gs)), u => Some{gs}, G, hs, h,
        t => +e => f(e, (%K.some.inj(List<&2, Cd.Frame>, gs, hs, e) : W.Le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(_)); t)))
    case None{}:
      K.none.some(List<&2, Cd.Frame>, G, hs, h)

def le.no(+n: Nat, -G: Type, h: W.Le(1n+n, n)) -> G:
  match n:
    case 0n:
      K.ff(G, h)
    case 1n+m:
      le.no(m, G, h)

# a block of no frames holds more than its frames do
def ret.none(+a: Nat, +kf: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, -G: Type, h: {Some{kf} == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, m: W.Le(2n+Nat.add(a, Sp.Frames.words(kf)), Sp.Frames.words(hs))) -> G:
  le.no(Sp.Frames.words(kf), G, W.le.trans(1n+Sp.Frames.words(kf), 2n+Nat.add(a, Sp.Frames.words(kf)), Sp.Frames.words(kf),
    W.le.s(Sp.Frames.words(kf), Nat.add(a, Sp.Frames.words(kf)), W.le.more(a, Sp.Frames.words(kf))),
    (%Equal.sym(List<&2, Cd.Frame>, kf, hs, K.some.inj(List<&2, Cd.Frame>, kf, hs, h)) : W.Le(2n+Nat.add(a, Sp.Frames.words(kf)), Sp.Frames.words(_)); m)))

def ret.body(b: Dr.Body, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +a: Fl.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, d: R.Is(D.Val.den(E, vs), ys), k: R.Is(D.Val.den(E, a), v), w: R.True(D.Val.fits(D.Fit.sort(D.Fit.waits(l)), v)),
  c: R.True(D.Vals.fit(l, ys)), g: R.True(D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), h: L.FramesAre(D.Frame.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), kf), hs),
  m: W.Le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(hs))) -> Ret(Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}}, l, E, vs, a, v, Some{kf}, hs):
  match b:
    case Dr.Body.frs{Con{+f, +fs}}:
      ret.go(f, fs, t, sl, l, E, vs, ys, a, v, kf, hs, d, k, w, c, g, h, m)
    case Dr.Body.frs{Nil{}}:
      ret.none(D.Held.size(ys), kf, hs, Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{Nil{}}, t, sl}}, l, E, vs, a, v, Some{kf}, hs), h, m)
    case Dr.Body.go{c0, e, fs, n}:
      K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.go{c0, e, fs, n}, t, sl}}, l, E, vs, a, v, Some{kf}, hs), hs, h)
    case Dr.Body.fun{f, e}:
      K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.fun{f, e}, t, sl}}, l, E, vs, a, v, Some{kf}, hs), hs, h)
    case Dr.Body.pap{k0, e, p}:
      K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.pap{k0, e, p}, t, sl}}, l, E, vs, a, v, Some{kf}, hs), hs, h)
    case Dr.Body.args{k0, p}:
      K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.args{k0, p}, t, sl}}, l, E, vs, a, v, Some{kf}, hs), hs, h)

def ret.of(o: Maybe<&2, Dr.Tpl>, m: Maybe<&2, Cd.Val>, n: Maybe<&2, List<&2, Cd.Frame>>, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +a: Fl.Val, +v: Cd.Val, +hs: List<&2, Cd.Frame>, d: {D.Val.den(E, vs) == m : Maybe<&2, Cd.Val>}, k: R.Is(D.Val.den(E, a), v), w: R.True(D.Val.fits(D.Fit.sort(D.Fit.waits(l)), v)),
  h: L.FramesAre(D.Frame.den(o, D.Env.defs(E), l, vs, m, n), hs)) -> Ret(o, l, E, vs, a, v, n, hs):
  match o m n:
    case Some{Dr.Tpl{Fl.Way.frame{}, +b, +t, +sl}} Some{+ys} Some{+kf}:
      when.frames(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), z => D.Holds.frames(D.Frame.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), kf), ys, kf),
        Ret(Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}}, l, E, vs, a, v, Some{kf}, hs), hs, h,
        +c => e => holds.frames(D.Frame.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), kf), ys, kf, Ret(Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}}, l, E, vs, a, v, Some{kf}, hs), hs, e,
          i => j => ret.body(b, t, sl, l, E, vs, ys, a, v, kf, hs, d, k, w, K.and.l(D.Vals.fit(l, ys), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs}), c), K.and.r(D.Vals.fit(l, ys), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs}), c), i, j)))
    case Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}} Some{ys} None{}:
      K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}}, l, E, vs, a, v, None{}, hs), hs, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}} None{} n0:
      K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}}, l, E, vs, a, v, n0, hs), hs, h)
    case Some{Dr.Tpl{Fl.Way.run{}, b, t, sl}} m0 n0:
      K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.run{}, b, t, sl}}, l, E, vs, a, v, n0, hs), hs, h)
    case Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}} m0 n0:
      K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, a, v, n0, hs), hs, h)
    case Some{Dr.Tpl{Fl.Way.fun{d0}, b, t, sl}} m0 n0:
      K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.fun{d0}, b, t, sl}}, l, E, vs, a, v, n0, hs), hs, h)
    case None{} m0 n0:
      K.none.some(List<&2, Cd.Frame>, Ret(None{}, l, E, vs, a, v, n0, hs), hs, h)

def T.ret.starts(E, f, vs, fs, hs, h, a, v, k, w):
  ret.of(D.Spec.at(E, f), D.Val.den(E, vs), D.Stack.den(E, fs), D.Fn.gets(E, f), E, vs, a, v, hs, {==}, k, w, h)
