# Drive: where a function, a thunk and a frame start
# ==================================================

import Base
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
import ../../../Shared/proofs/split.bend as By

# Lengths
# -------

def length.term(+vs: Fl.Val, +E: D.Env, +ys: Cd.Val, d: R.Is(D.Val.den(E, vs), ys), t: R.True(Fl.Val.is_term(vs))) -> {0n == D.Rho.length(D.Rho.of(ys)) : Nat}:
  %Equal.sym(D.Rho(), D.Rho.of(ys), Nil{}, {\{Cd.Val.con: a => b => h2 => K.ff({Con{Some{a}, D.Rho.of(b)} == Nil{} : D.Rho()}, h2); \{Cd.Val.nil: h2 => {==}; \{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{}}}}}}}}}} : @ys2: Cd.Val -> @h2: R.True(Ks.Val.is_term(ys2)) -> {D.Rho.of(ys2) == Nil{} : D.Rho()}}(ys, (%V.val.term(E, vs, ys, d) : R.True(_); t))) : {0n == D.Rho.length(_) : Nat}
  {==}

# a list of values has as many values in K
def den.length(vs: Fl.Val, +E: D.Env, +ys: Cd.Val, d: R.Is(D.Val.den(E, vs), ys)) -> {Fl.Val.length(vs) == D.Rho.length(D.Rho.of(ys)) : Nat}:
  match vs:
    case Fl.Val.con{+a, +b}:
      N.cons.use(D.Val.den(E, a), D.Val.den(E, b), z => {1n+Fl.Val.length(b) == D.Rho.length(D.Rho.of(z)) : Nat}, ys, d, y => zs => i => j => Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(b), D.Rho.length(D.Rho.of(zs)), den.length(b, E, zs, j)))
    case Fl.Val.nil{}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, ys, d) : {0n == D.Rho.length(D.Rho.of(_)) : Nat}
      {==}
    case Fl.Val.odd{_}:
      K.no({0n == D.Rho.length(D.Rho.of(ys)) : Nat}, ys, d)
    case Fl.Val.lab{+k}:
      length.term(vs, E, ys, d, {==})
    case Fl.Val.rfl{}:
      length.term(vs, E, ys, d, {==})
    case Fl.Val.opq{}:
      length.term(vs, E, ys, d, {==})
    case Fl.Val.tup{+q, +a, +b}:
      length.term(vs, E, ys, d, {==})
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

def fit.n(-hole: Bool, -es: Dr.Ix, -m: Nat, -n: Nat, -env: Fl.Val, h: Kn.Fit(hole, es, m, n, env)) -> {n == Fl.Val.length(env) : Nat}:
  (_, (_, (e, _))) = h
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

# the words of captured values are at most those of what holds them
def cost.cell(+ys: Cd.Val, +n: Nat, h: W.Le(Sp.Cell.words(D.Held.size(ys)), n)) -> W.Le(W.cost(ys), n):
  W.le.trans(W.cost(ys), D.Held.size(ys), n, Kn.cost.size(ys), W.le.trans(D.Held.size(ys), Sp.Cell.words(D.Held.size(ys)), n, W.cell.le(D.Held.size(ys)), h))

def eval.body(b: Dr.Body, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +kf: List<&2, Cd.Frame>, -u: Cd.Val, +d: R.Is(D.Val.den(E, vs), ys), v: R.True(D.Vals.fit(l, ys)), +g: R.True(D.Tab.fits(False{}, t, vs)),
  h: R.Is(D.Exp.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys))), u), m: Vk.Room(ys, u)) -> Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf):
  match b:
    case Dr.Body.go{+c, +e, Nil{}, +k}:
      {S.map.use(D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), e), z => Cd.Val.exp{c, z}, u0 => Vk.Room(ys, u0) -> Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u0, kf), u, h,
        +xs => i => +m0 => (Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{c, e, Nil{}, k}, t, sl}, ({==}, ({==}, (count.of(t, False{}, vs, g), (Kn.pos.mk(l, Fl.Way.exp{}, Dr.Body.go{c, e, Nil{}, k}, t, sl, E, vs, ys, kf, Cd.Step.next{Cd.State{c, xs, kf}}, d, {\{D.Fit.terms: h2 => h2; \{D.Fit.of: _ => _ => h2 => h2; \{}}} : @l2: D.Fit -> @h2: R.True(D.Vals.fit(l2, ys)) -> R.True(D.Vals.fit(D.Fit.start(l2, Fl.Way.exp{}), ys))}(l, v), g, (%Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), e), Some{xs}, i) : L.StepIs(D.Step.map(_, z2 => Cd.Step.next{Cd.State{c, z2, kf}}), Cd.Step.next{Cd.State{c, xs, kf}}); {==})), Kn.fits.mk(Fl.Way.exp{}, Dr.Body.go{c, e, Nil{}, k}, t, sl, E, vs, ys, kf, R.Hands(Cd.Val.exp{c, xs}, kf), d, W.le.add(D.Maybe.words(D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), Dr.Tab.first(t, Fl.Way.exp{}, k)), True{}), W.own(Cd.Val.exp{c, xs}), Sp.Frames.words(kf), Sp.Frames.words(kf), few.words(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), Dr.Tab.first(t, Fl.Way.exp{}, k), W.cost(ys), W.own(Cd.Val.exp{c, xs}), {\{Dr.Tab: +es => +m2 => +n => +g2 => Fi.first.zero(es, m2, n, k, D.Env.defs(E), ys, {\{Tuple: _ => \{Tuple: e2 => _ => e2; \{}}; \{}} : @h22: Kn.Fit(False{}, es, m2, n, vs) -> R.True(D.Ents.are_right(es, m2, n))}(Kn.fit.parts(False{}, es, m2, n, vs, g2)), Equal.trans(Nat, n, Fl.Val.length(vs), D.Rho.length(D.Rho.of(ys)), fit.n(False{}, es, m2, n, vs, Kn.fit.parts(False{}, es, m2, n, vs, g2)), den.length(vs, E, ys, d))); \{}} : @t2: Dr.Tab -> @+g2: R.True(D.Tab.fits(False{}, t2, vs)) -> Fi.Few(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t2, D.Rho.of(ys)), Dr.Tab.first(t2, Fl.Way.exp{}, k), W.cost(ys))}(t, g), cost.cell(ys, W.own(Cd.Val.exp{c, xs}), m0)), W.le.refl(Sp.Frames.words(kf))), W.le.s(Nat.add(W.cost(ys), Sp.Frames.words(kf)), R.Hands(Cd.Val.exp{c, xs}, kf), W.le.add(W.cost(ys), W.own(Cd.Val.exp{c, xs}), Sp.Frames.words(kf), Sp.Frames.words(kf), cost.cell(ys, W.own(Cd.Val.exp{c, xs}), m0), W.le.refl(Sp.Frames.words(kf))))))))))) : Vk.Room(ys, u) -> Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf)}(m)
    case Dr.Body.go{_, _, Con{_, _}, _}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf), u, h)
    case Dr.Body.fun{_, _}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf), u, h)
    case Dr.Body.pap{_, _, _}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf), u, h)
    case Dr.Body.args{_, _}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf), u, h)
    case Dr.Body.frs{_}:
      K.no(Eval(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, kf), u, h)

def eval.of(o: Maybe<&2, Dr.Tpl>, m: Maybe<&2, Cd.Val>, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +kf: List<&2, Cd.Frame>, -u: Cd.Val, d: {D.Val.den(E, vs) == m : Maybe<&2, Cd.Val>}, h: R.Is(D.Exp.den(o, D.Env.defs(E), l, vs, m), u)) -> Eval(o, l, E, vs, u, kf):
  match o m:
    case Some{Dr.Tpl{Fl.Way.exp{}, +b, +t, +sl}} Some{+ys}:
      Vk.when.use(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(False{}, t, vs)), z => D.Holds.den(D.Exp.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys))), ys), Eval(o, l, E, vs, u, kf), u, h,
        +a => e => Vk.holds.use(D.Exp.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys))), ys, Eval(o, l, E, vs, u, kf), u, e,
          i => j => eval.body(b, t, sl, l, E, vs, ys, kf, u, d, K.and.l(D.Vals.fit(l, ys), D.Tab.fits(False{}, t, vs), a), K.and.r(D.Vals.fit(l, ys), D.Tab.fits(False{}, t, vs), a), i, j)))
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}} None{}:
      K.no(Eval(o, l, E, vs, u, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.run{}, _, _, _}} m0:
      K.no(Eval(o, l, E, vs, u, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} m0:
      K.no(Eval(o, l, E, vs, u, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}} m0:
      K.no(Eval(o, l, E, vs, u, kf), u, h)
    case None{} m0:
      K.no(Eval(o, l, E, vs, u, kf), u, h)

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

def when.frames(ok: Bool, -z: Unit -> Maybe<&2, List<&2, Cd.Frame>>, -G: Type, -hs: List<&2, Cd.Frame>, h: L.FramesAre(D.Frame.when(ok, z), hs), f: @+a: R.True(ok) -> L.FramesAre(z(Unit{}), hs) -> G) -> G:
  match ok:
    case True{}:
      f({==}, h)
    case False{}:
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

def ret.of(+o: Maybe<&2, Dr.Tpl>, m: Maybe<&2, Cd.Val>, +n: Maybe<&2, List<&2, Cd.Frame>>, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +a: Fl.Val, +v: Cd.Val, +hs: List<&2, Cd.Frame>, d: {D.Val.den(E, vs) == m : Maybe<&2, Cd.Val>}, k: R.Is(D.Val.den(E, a), v), w: R.True(D.Val.fits(D.Fit.sort(D.Fit.waits(l)), v)),
  h: L.FramesAre(D.Frame.den(o, D.Env.defs(E), l, vs, m, n), hs)) -> Ret(o, l, E, vs, a, v, n, hs):
  match o m n:
    case Some{Dr.Tpl{Fl.Way.frame{}, +b, +t, +sl}} Some{+ys} Some{+kf}:
      when.frames(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), z => D.Holds.frames(D.Frame.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), kf), ys, kf),
        Ret(o, l, E, vs, a, v, n, hs), hs, h,
        +c => e => By.maybe(List<&2, Cd.Frame>, D.Frame.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), kf), m2 => @h2: L.FramesAre(D.Holds.frames(m2, ys, kf), hs) -> @f: (L.FramesAre(m2, hs) -> W.Le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(hs)) -> Ret(o, l, E, vs, a, v, n, hs)) -> Ret(o, l, E, vs, a, v, n, hs), h2 => f => K.none.some(List<&2, Cd.Frame>, Ret(o, l, E, vs, a, v, n, hs), hs, h2), +gs => h2 => f => when.frames(Nat.is_le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(gs)), u => Some{gs}, Ret(o, l, E, vs, a, v, n, hs), hs, h2, t2 => +e2 => f(e2, (%K.some.inj(List<&2, Cd.Frame>, gs, hs, e2) : W.Le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(_)); t2))))(e)(i => j => {\{Dr.Body.frs: \{Con: +f2 => +fs => h3 => (+e3 = {den.con(E, a, vs, v, ys, k, d) : R.Is(D.Val.den(E, Fl.Val.con{a, vs}), Cd.Val.con{v, ys})}; +i2 = {L.frs(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), D.Tab.eval(D.Env.defs(E), t, Con{Some{v}, D.Rho.of(ys)}), Kn.known.less(t, D.Env.defs(E), v, ys), Con{f2, fs}, kf, hs, h3) : L.FramesAre(D.Frs.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), Con{f2, fs}, kf), hs)}; +j2 = {first.is(t, D.Env.defs(E), vs, ys, v, K.and.r(D.Vals.fit(l, ys), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs}), c)) : R.Is(D.Rho.at(D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), 0n), v)}; (Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{Con{f2, fs}}, t, sl}, (kf, ({==}, ({==}, (count.of(t, True{}, Fl.Val.con{Fl.Val.nil{}, vs}, K.and.r(D.Vals.fit(l, ys), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs}), c)), ({==}, (Kn.pos.mk(l, Fl.Way.frame{}, Dr.Body.frs{Con{f2, fs}}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, Cd.Step.ret(v, hs), e3, {\{D.Fit.terms: h22 => w2 => fit.con(v, ys, h22, w2); \{D.Fit.of: +q => +ns => h22 => w2 => K.and.i(D.Val.fits(D.Fit.sort(q), v), D.Vals.fit.of(ns, ys), w2, h22); \{}}} : @l2: D.Fit -> @h22: R.True(D.Vals.fit(l2, ys)) -> @w2: R.True(D.Val.fits(D.Fit.sort(D.Fit.waits(l2)), v)) -> R.True(D.Vals.fit(D.Fit.start(l2, Fl.Way.frame{}), Cd.Val.con{v, ys}))}(l, K.and.l(D.Vals.fit(l, ys), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs}), c), w), Kn.fits.fill(t, a, vs, K.and.r(D.Vals.fit(l, ys), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs}), c)), ret.at(Con{f2, fs}, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), kf, hs, v, i2, j2)), Kn.fits.mk(Fl.Way.frame{}, Dr.Body.frs{Con{f2, fs}}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, R.Hands(v, hs), e3, ret.words(Con{f2, fs}, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), kf, hs, v, i2, j2), ret.gives(v, ys, Sp.Frames.words(kf), Sp.Frames.words(hs), j)))))))))); \{Nil: h3 => ret.none(D.Held.size(ys), kf, hs, Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{Nil{}}, t, sl}}, l, E, vs, a, v, Some{kf}, hs), h3, j); \{}}}; \{Dr.Body.go: +w906 => +w907 => +w908 => +w909 => h3 => K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.go{w906, w907, w908, w909}, t, sl}}, l, E, vs, a, v, Some{kf}, hs), hs, h3); \{Dr.Body.fun: +w910 => +w911 => h3 => K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.fun{w910, w911}, t, sl}}, l, E, vs, a, v, Some{kf}, hs), hs, h3); \{Dr.Body.pap: +w912 => +w913 => +w914 => h3 => K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.pap{w912, w913, w914}, t, sl}}, l, E, vs, a, v, Some{kf}, hs), hs, h3); \{Dr.Body.args: +w915 => +w916 => h3 => K.none.some(List<&2, Cd.Frame>, Ret(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.args{w915, w916}, t, sl}}, l, E, vs, a, v, Some{kf}, hs), hs, h3); \{}}}}}} : @b2: Dr.Body -> @h3: L.FramesAre(D.Frame.den.body(b2, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), kf), hs) -> Ret(Some{Dr.Tpl{Fl.Way.frame{}, b2, t, sl}}, l, E, vs, a, v, Some{kf}, hs)}(b, i)))
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} Some{_} None{}:
      K.none.some(List<&2, Cd.Frame>, Ret(o, l, E, vs, a, v, n, hs), hs, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} None{} n0:
      K.none.some(List<&2, Cd.Frame>, Ret(o, l, E, vs, a, v, n0, hs), hs, h)
    case Some{Dr.Tpl{Fl.Way.run{}, _, _, _}} m0 n0:
      K.none.some(List<&2, Cd.Frame>, Ret(o, l, E, vs, a, v, n0, hs), hs, h)
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}} m0 n0:
      K.none.some(List<&2, Cd.Frame>, Ret(o, l, E, vs, a, v, n0, hs), hs, h)
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}} m0 n0:
      K.none.some(List<&2, Cd.Frame>, Ret(o, l, E, vs, a, v, n0, hs), hs, h)
    case None{} m0 n0:
      K.none.some(List<&2, Cd.Frame>, Ret(o, l, E, vs, a, v, n0, hs), hs, h)

def T.ret.starts(E, f, vs, fs, hs, h, a, v, k, w):
  ret.of(D.Spec.at(E, f), D.Val.den(E, vs), D.Stack.den(E, fs), D.Fn.gets(E, f), E, vs, a, v, hs, {==}, k, w, h)
