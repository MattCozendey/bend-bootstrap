# Drive: where a call of a function starts
# ========================================

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_syms.bend as S
import ./tab_known.bend as Kn
import ./tab_start.bend as St

# One value more
# --------------

def syms.snoc(e: List<&2, Dr.Sym>, +s: Dr.Sym, +kd: List<&2, Cd.Def>, +p: D.Rho(), +xs: Cd.Val, -v: Cd.Val, h: R.Is(D.Syms.den(kd, p, e), xs), +g: R.Is(D.Sym.den(kd, p, s), v)) -> R.Is(D.Syms.den(kd, p, Dr.Syms.snoc(e, s)), Cd.Val.snoc(xs, v)):
  match e:
    case Nil{}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, xs, h) : R.Is(D.Syms.den(kd, p, [s]), Cd.Val.snoc(_, v))
      Vk.con.mk(D.Sym.den(kd, p, s), Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, g, {==})
    case Con{+c, +rest}:
      N.cons.use(D.Sym.den(kd, p, c), D.Syms.den(kd, p, rest), z => R.Is(D.Syms.den(kd, p, Con{c, Dr.Syms.snoc(rest, s)}), Cd.Val.snoc(z, v)), xs, h,
        y => zs => i => j => Vk.con.mk(D.Sym.den(kd, p, c), D.Syms.den(kd, p, Dr.Syms.snoc(rest, s)), y, Cd.Val.snoc(zs, v), i, syms.snoc(rest, s, kd, p, zs, v, j, g)))

def cost.snoc(xs: Cd.Val, +v: Cd.Val) -> W.Le(W.cost(Cd.Val.snoc(xs, v)), Nat.add(W.one(v), W.cost(xs))):
  match xs:
    case Cd.Val.con{+a, +b}:
      %Equal.sym(Nat, W.cost(Cd.Val.con{a, Cd.Val.snoc(b, v)}), Nat.add(W.one(a), W.cost(Cd.Val.snoc(b, v))), W.entry.add(a, W.own(a), W.cost(Cd.Val.snoc(b, v)))) : W.Le(_, Nat.add(W.one(v), W.cost(Cd.Val.con{a, b})))
      %Equal.sym(Nat, W.cost(Cd.Val.con{a, b}), Nat.add(W.one(a), W.cost(b)), W.entry.add(a, W.own(a), W.cost(b))) : W.Le(Nat.add(W.one(a), W.cost(Cd.Val.snoc(b, v))), Nat.add(W.one(v), _))
      W.le.to(Nat.add(W.one(a), W.cost(Cd.Val.snoc(b, v))), Nat.add(W.one(a), Nat.add(W.one(v), W.cost(b))), Nat.add(W.one(v), Nat.add(W.one(a), W.cost(b))),
        W.le.add(W.one(a), W.one(a), W.cost(Cd.Val.snoc(b, v)), Nat.add(W.one(v), W.cost(b)), W.le.refl(W.one(a)), cost.snoc(b, v)), W.add.swap(W.one(a), W.one(v), W.cost(b)))
    case Cd.Val.nil{}:
      W.le.from(W.one(v), Nat.add(W.one(v), 0n), Nat.add(W.one(v), W.cost(Cd.Val.nil{})), Equal.sym(Nat, Nat.add(W.one(v), 0n), W.one(v), W.add.zero(W.one(v))), W.le.add(W.one(v), W.one(v), 0n, W.cost(Cd.Val.nil{}), W.le.refl(W.one(v)), W.le.zero(W.cost(Cd.Val.nil{}))))
    case Cd.Val.lab{+k}:
      W.le.from(W.one(v), Nat.add(W.one(v), 0n), Nat.add(W.one(v), W.cost(Cd.Val.lab{k})), Equal.sym(Nat, Nat.add(W.one(v), 0n), W.one(v), W.add.zero(W.one(v))), W.le.add(W.one(v), W.one(v), 0n, W.cost(Cd.Val.lab{k}), W.le.refl(W.one(v)), W.le.zero(W.cost(Cd.Val.lab{k}))))
    case Cd.Val.rfl{}:
      W.le.from(W.one(v), Nat.add(W.one(v), 0n), Nat.add(W.one(v), W.cost(Cd.Val.rfl{})), Equal.sym(Nat, Nat.add(W.one(v), 0n), W.one(v), W.add.zero(W.one(v))), W.le.add(W.one(v), W.one(v), 0n, W.cost(Cd.Val.rfl{}), W.le.refl(W.one(v)), W.le.zero(W.cost(Cd.Val.rfl{}))))
    case Cd.Val.opq{}:
      W.le.from(W.one(v), Nat.add(W.one(v), 0n), Nat.add(W.one(v), W.cost(Cd.Val.opq{})), Equal.sym(Nat, Nat.add(W.one(v), 0n), W.one(v), W.add.zero(W.one(v))), W.le.add(W.one(v), W.one(v), 0n, W.cost(Cd.Val.opq{}), W.le.refl(W.one(v)), W.le.zero(W.cost(Cd.Val.opq{}))))
    case Cd.Val.tup{+q, +a, +b}:
      W.le.from(W.one(v), Nat.add(W.one(v), 0n), Nat.add(W.one(v), W.cost(Cd.Val.tup{q, a, b})), Equal.sym(Nat, Nat.add(W.one(v), 0n), W.one(v), W.add.zero(W.one(v))), W.le.add(W.one(v), W.one(v), 0n, W.cost(Cd.Val.tup{q, a, b}), W.le.refl(W.one(v)), W.le.zero(W.cost(Cd.Val.tup{q, a, b}))))
    case Cd.Val.fun{+d, +f, +vs}:
      W.le.from(W.one(v), Nat.add(W.one(v), 0n), Nat.add(W.one(v), W.cost(Cd.Val.fun{d, f, vs})), Equal.sym(Nat, Nat.add(W.one(v), 0n), W.one(v), W.add.zero(W.one(v))), W.le.add(W.one(v), W.one(v), 0n, W.cost(Cd.Val.fun{d, f, vs}), W.le.refl(W.one(v)), W.le.zero(W.cost(Cd.Val.fun{d, f, vs}))))
    case Cd.Val.exp{+f, +vs}:
      W.le.from(W.one(v), Nat.add(W.one(v), 0n), Nat.add(W.one(v), W.cost(Cd.Val.exp{f, vs})), Equal.sym(Nat, Nat.add(W.one(v), 0n), W.one(v), W.add.zero(W.one(v))), W.le.add(W.one(v), W.one(v), 0n, W.cost(Cd.Val.exp{f, vs}), W.le.refl(W.one(v)), W.le.zero(W.cost(Cd.Val.exp{f, vs}))))
    case Cd.Val.pap{+k, +d, +vs}:
      W.le.from(W.one(v), Nat.add(W.one(v), 0n), Nat.add(W.one(v), W.cost(Cd.Val.pap{k, d, vs})), Equal.sym(Nat, Nat.add(W.one(v), 0n), W.one(v), W.add.zero(W.one(v))), W.le.add(W.one(v), W.one(v), 0n, W.cost(Cd.Val.pap{k, d, vs}), W.le.refl(W.one(v)), W.le.zero(W.cost(Cd.Val.pap{k, d, vs}))))

# The words of a call
# -------------------

# (v + u) + n is u + (v + n)

def turn(+v: Nat, +u: Nat, +n: Nat) -> {Nat.add(Nat.add(v, u), n) == Nat.add(u, Nat.add(v, n)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(v, u), n), Nat.add(v, Nat.add(u, n)), Nat.add(u, Nat.add(v, n)), W.add.assoc(v, u, n), W.add.swap(v, u, n))

# what a call of u with v may take, on frames of n words

def Most(u: Cd.Val, v: Cd.Val, kf: List<&2, Cd.Frame>) -> Nat:
  4n+Nat.add(W.own(u), R.Hands(v, kf))

def most.le(+c: Nat, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: W.Le(c, 4n+Nat.add(W.own(v), W.own(u)))) -> W.Le(Nat.add(c, Sp.Frames.words(kf)), Most(u, v, kf)):
  W.le.to(Nat.add(c, Sp.Frames.words(kf)), 4n+Nat.add(Nat.add(W.own(v), W.own(u)), Sp.Frames.words(kf)), Most(u, v, kf), W.le.add(c, 4n+Nat.add(W.own(v), W.own(u)), Sp.Frames.words(kf), Sp.Frames.words(kf), h, W.le.refl(Sp.Frames.words(kf))),
    Equal.cong(Nat, Nat, i => 4n+i, Nat.add(Nat.add(W.own(v), W.own(u)), Sp.Frames.words(kf)), Nat.add(W.own(u), Nat.add(W.own(v), Sp.Frames.words(kf))), turn(W.own(v), W.own(u), Sp.Frames.words(kf))))

def most.gives(+ys: Cd.Val, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, m: Vk.Room(ys, u)) -> W.Le(R.Gives(Cd.Val.con{v, ys}, kf), 1n+Most(u, v, kf)):
  W.le.trans(R.Gives(Cd.Val.con{v, ys}, kf), 1n+Nat.add(Nat.add(W.own(v), W.own(u)), Sp.Frames.words(kf)), 1n+Most(u, v, kf),
    St.gives.le(v, ys, W.own(u), Sp.Frames.words(kf), W.le.trans(D.Held.size(ys), Sp.Cell.words(D.Held.size(ys)), W.own(u), W.cell.le(D.Held.size(ys)), m)),
    W.le.from(Nat.add(Nat.add(W.own(v), W.own(u)), Sp.Frames.words(kf)), Nat.add(W.own(u), Nat.add(W.own(v), Sp.Frames.words(kf))), Most(u, v, kf), turn(W.own(v), W.own(u), Sp.Frames.words(kf)), W.le.more(4n, Nat.add(W.own(u), Nat.add(W.own(v), Sp.Frames.words(kf))))))

def one.le(+v: Cd.Val) -> W.Le(W.one(v), 1n+W.own(v)):
  W.le.to(W.one(v), 1n+Nat.add(W.own(v), 0n), 1n+W.own(v), W.entry.le(v, W.own(v), 0n), Equal.cong(Nat, Nat, i => 1n+i, Nat.add(W.own(v), 0n), W.own(v), W.add.zero(W.own(v))))

def Calls(-o: Maybe<&2, Dr.Tpl>, -l: D.Fit, -E: D.Env, -vs: Fl.Val, -u: Cd.Val, -a: Fl.Val, -v: Cd.Val, -kf: List<&2, Cd.Frame>) -> Type:
  &t: Dr.Tpl -> &d: Bool -> R.P3({o == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way},
    R.P4({Fl.Val.length(Fl.Val.con{a, vs}) == Dr.Tpl.count(t) : Nat},
      {D.Tpl.pos.if(l, t, E, Fl.Val.con{a, vs}, kf) == Some{Cd.Step.app(D.Env.defs(E), d, u, v, kf)} : Maybe<&2, Cd.Step>},
      {Cd.Step.app(D.Env.defs(E), Bool.not(d), u, v, kf) == Cd.Step.stuck{} : Cd.Step},
      T.Fits(t, E, Fl.Val.con{a, vs}, kf, 4n+Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))))

# Functions
# ---------

def step2.mk(-F: Cd.Val -> Cd.Val -> Cd.Step, -m: Maybe<&2, Cd.Val>, -n: Maybe<&2, Cd.Val>, -y: Cd.Val, -z: Cd.Val, a: R.Is(m, y), b: R.Is(n, z)) -> L.StepIs(D.Step.map2(m, n, F), F(y, z)):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{y}, a) : L.StepIs(D.Step.map2(_, n, F), F(y, z))
  %Equal.sym(Maybe<&2, Cd.Val>, n, Some{z}, b) : L.StepIs(D.Step.map2(Some{y}, _, F), F(y, z))
  {==}

def call.same(d: Bool, -kd: List<&2, Cd.Def>, -c: Cd.Code, -xs: Cd.Val, -v: Cd.Val, -kf: List<&2, Cd.Frame>) -> {Cd.Step.next{Cd.State{c, Cd.Val.snoc(xs, v), kf}} == Cd.Step.app(kd, d, Cd.Val.fun{d, c, xs}, v, kf) : Cd.Step}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def call.not(d: Bool, -kd: List<&2, Cd.Def>, -c: Cd.Code, -xs: Cd.Val, -v: Cd.Val, -kf: List<&2, Cd.Frame>) -> {Cd.Step.app(kd, Bool.not(d), Cd.Val.fun{d, c, xs}, v, kf) == Cd.Step.stuck{} : Cd.Step}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def app.fun(+d: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +a: Fl.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +xs: Cd.Val, i: R.Is(D.Val.den(E, vs), ys), k: R.Is(D.Val.den(E, a), v), w: R.True(Ks.Val.is_term(v)),
  f: R.True(D.Vals.fit(l, ys)), +g: R.True(D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), h: R.Is(D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), e), xs), m: Vk.Room(ys, Cd.Val.fun{d, c, xs})) ->
  Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl}}, l, E, vs, Cd.Val.fun{d, c, xs}, a, v, kf):
  +kd = D.Env.defs(E)
  +p = D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys}))
  +n = {St.den.con(E, a, vs, v, ys, k, i) : R.Is(D.Val.den(E, Fl.Val.con{a, vs}), Cd.Val.con{v, ys})}
  +o = {L.syms(kd, D.Tab.eval(kd, t, Con{None{}, D.Rho.of(ys)}), p, Kn.known.less(t, kd, v, ys), e, xs, h) : R.Is(D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), e), xs)}
  +j = {St.first.is(t, kd, vs, ys, v, g) : R.Is(D.Rho.at(D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), 0n), v)}
  (Dr.Tpl{Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl}, (d, ({==}, ({==}, (St.count.of(t, True{}, Fl.Val.con{Fl.Val.nil{}, vs}, g),
    ((%call.same(d, kd, c, xs, v, kf) : L.StepIs(D.Tpl.pos.if(l, Dr.Tpl{Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl}, E, Fl.Val.con{a, vs}, kf), _);
        Kn.pos.mk(l, Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, Cd.Step.next{Cd.State{c, Cd.Val.snoc(xs, v), kf}}, n, St.fit.fun(l, d, v, ys, f, w), Kn.fits.fill(t, a, vs, g),
          step2.mk(y => z => Cd.Step.next{Cd.State{c, Cd.Val.snoc(y, z), kf}}, D.Syms.den(kd, p, e), D.Rho.at(p, 0n), xs, v, o, j))),
      (call.not(d, kd, c, xs, v, kf),
        Kn.fits.mk(Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, Most(Cd.Val.fun{d, c, xs}, v, kf), n,
          (%Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, p, Dr.Syms.snoc(e, Dr.Sym.nam{0n})), Some{Cd.Val.snoc(xs, v)}, syms.snoc(e, Dr.Sym.nam{0n}, kd, p, xs, v, o, j)) : W.Le(Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(kf)), Most(Cd.Val.fun{d, c, xs}, v, kf));
            most.le(W.cost(Cd.Val.snoc(xs, v)), Cd.Val.fun{d, c, xs}, v, kf, W.le.trans(W.cost(Cd.Val.snoc(xs, v)), Nat.add(W.one(v), W.cost(xs)), 4n+Nat.add(W.own(v), W.own(Cd.Val.fun{d, c, xs})), cost.snoc(xs, v),
              W.le.trans(Nat.add(W.one(v), W.cost(xs)), Nat.add(1n+W.own(v), W.own(Cd.Val.fun{d, c, xs})), 4n+Nat.add(W.own(v), W.own(Cd.Val.fun{d, c, xs})),
                W.le.add(W.one(v), 1n+W.own(v), W.cost(xs), W.own(Cd.Val.fun{d, c, xs}), one.le(v), W.cell.le(W.cost(xs))), W.le.more(3n, 1n+Nat.add(W.own(v), W.own(Cd.Val.fun{d, c, xs}))))))),
          most.gives(ys, Cd.Val.fun{d, c, xs}, v, kf, m)))))))))

# A def with some of its arguments
# --------------------------------

def words.con(z: Cd.Val, -n: Nat, -r: Nat, h: {S.is_nil(z) == False{} : Bool}) -> {Sp.List.words(z, n, r) == 2n+Nat.add(n, r) : Nat}:
  match z:
    case Cd.Val.nil{}:
      K.ft({Sp.List.words(Cd.Val.nil{}, n, r) == 2n+Nat.add(n, r) : Nat}, h)
    case Cd.Val.con{_, _}:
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

# the words of a def on the arguments xs

def args(+xs: Cd.Val) -> Nat:
  Sp.List.words(xs, 0n, W.own(xs))

def two.in(+a: Nat, +b: Nat) -> {2n+Nat.add(a, b) == Nat.add(a, 2n+b) : Nat}:
  Equal.sym(Nat, Nat.add(a, 2n+b), 2n+Nat.add(a, b), Equal.trans(Nat, Nat.add(a, 2n+b), 1n+Nat.add(a, 1n+b), 2n+Nat.add(a, b), W.add.succ(a, 1n+b), Equal.cong(Nat, Nat, i => 1n+i, Nat.add(a, 1n+b), 1n+Nat.add(a, b), W.add.succ(a, b))))

def args.con(+a: Cd.Val, b: Cd.Val) -> {args(Cd.Val.con{a, b}) == 2n+Nat.add(W.own(a), args(b)) : Nat}:
  match b:
    case Cd.Val.nil{}:
      Equal.cong(Nat, Nat, i => 2n+i, W.own(a), Nat.add(W.own(a), 0n), Equal.sym(Nat, Nat.add(W.own(a), 0n), W.own(a), W.add.zero(W.own(a))))
    case Cd.Val.con{+x, +y}:
      Equal.cong(Nat, Nat, i => 2n+i, 2n+Nat.add(W.own(a), W.own(Cd.Val.con{x, y})), Nat.add(W.own(a), 2n+W.own(Cd.Val.con{x, y})), two.in(W.own(a), W.own(Cd.Val.con{x, y})))
    case Cd.Val.lab{+k}:
      Equal.cong(Nat, Nat, i => 2n+i, 2n+Nat.add(W.own(a), W.own(Cd.Val.lab{k})), Nat.add(W.own(a), 2n+W.own(Cd.Val.lab{k})), two.in(W.own(a), W.own(Cd.Val.lab{k})))
    case Cd.Val.rfl{}:
      Equal.cong(Nat, Nat, i => 2n+i, 2n+Nat.add(W.own(a), W.own(Cd.Val.rfl{})), Nat.add(W.own(a), 2n+W.own(Cd.Val.rfl{})), two.in(W.own(a), W.own(Cd.Val.rfl{})))
    case Cd.Val.opq{}:
      Equal.cong(Nat, Nat, i => 2n+i, 2n+Nat.add(W.own(a), W.own(Cd.Val.opq{})), Nat.add(W.own(a), 2n+W.own(Cd.Val.opq{})), two.in(W.own(a), W.own(Cd.Val.opq{})))
    case Cd.Val.tup{+q, +x, +y}:
      Equal.cong(Nat, Nat, i => 2n+i, 2n+Nat.add(W.own(a), W.own(Cd.Val.tup{q, x, y})), Nat.add(W.own(a), 2n+W.own(Cd.Val.tup{q, x, y})), two.in(W.own(a), W.own(Cd.Val.tup{q, x, y})))
    case Cd.Val.fun{+d, +f, +vs}:
      Equal.cong(Nat, Nat, i => 2n+i, 2n+Nat.add(W.own(a), W.own(Cd.Val.fun{d, f, vs})), Nat.add(W.own(a), 2n+W.own(Cd.Val.fun{d, f, vs})), two.in(W.own(a), W.own(Cd.Val.fun{d, f, vs})))
    case Cd.Val.exp{+f, +vs}:
      Equal.cong(Nat, Nat, i => 2n+i, 2n+Nat.add(W.own(a), W.own(Cd.Val.exp{f, vs})), Nat.add(W.own(a), 2n+W.own(Cd.Val.exp{f, vs})), two.in(W.own(a), W.own(Cd.Val.exp{f, vs})))
    case Cd.Val.pap{+k, +d, +vs}:
      Equal.cong(Nat, Nat, i => 2n+i, 2n+Nat.add(W.own(a), W.own(Cd.Val.pap{k, d, vs})), Nat.add(W.own(a), 2n+W.own(Cd.Val.pap{k, d, vs})), two.in(W.own(a), W.own(Cd.Val.pap{k, d, vs})))

# the list xs of arguments, and then v: not much more words than the def on xs and v have

def Snoc(-s: Dr.Sym, -kd: List<&2, Cd.Def>, -p: D.Rho(), -xs: Cd.Val, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, z => R.P3(R.Is(D.Sym.den(kd, p, s), z), {S.is_nil(z) == False{} : Bool}, W.Le(W.own(z), 2n+Nat.add(W.own(v), args(xs))))>

def snoc.end(+d: Bool, -kd: List<&2, Cd.Def>, -p: D.Rho(), +xs: Cd.Val, +v: Cd.Val, h: R.Is(D.Rho.at(p, 0n), v)) -> Snoc(Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{Dr.Sym.nam{0n}, Dr.Sym.nil()}}, kd, p, xs, v):
  (Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}},
    ((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(p, 0n), Some{v}, h) : R.Is(Cd.Atom.vals.con(Some{Cd.Val.lab{Cd.Name.quan(d)}}, Cd.Atom.vals.con(_, Some{Cd.Val.nil{}})), Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}}); {==}),
      ({==}, W.le.from(W.own(v), Nat.add(W.own(v), 0n), Nat.add(W.own(v), args(xs)), Equal.sym(Nat, Nat.add(W.own(v), 0n), W.own(v), W.add.zero(W.own(v))), W.le.add(W.own(v), W.own(v), 0n, args(xs), W.le.refl(W.own(v)), W.le.zero(args(xs)))))))

def snoc.con(-s: Dr.Sym, -t: Dr.Sym, -kd: List<&2, Cd.Def>, -p: D.Rho(), +a: Cd.Val, +b: Cd.Val, +v: Cd.Val, i: R.Is(D.Sym.den(kd, p, s), a), h: Snoc(t, kd, p, b, v)) -> Snoc(Dr.Sym.con{s, t}, kd, p, Cd.Val.con{a, b}, v):
  (+z, (e, (n, l))) = h
  (Cd.Val.con{a, z}, (Vk.con.mk(D.Sym.den(kd, p, s), D.Sym.den(kd, p, t), a, z, i, e), ({==},
    (%Equal.sym(Nat, W.own(Cd.Val.con{a, z}), 2n+Nat.add(W.own(a), W.own(z)), words.con(z, W.own(a), W.own(z), n)) : W.Le(_, 2n+Nat.add(W.own(v), args(Cd.Val.con{a, b})));
      (%Equal.sym(Nat, args(Cd.Val.con{a, b}), 2n+Nat.add(W.own(a), args(b)), args.con(a, b)) : W.Le(2n+Nat.add(W.own(a), W.own(z)), 2n+Nat.add(W.own(v), _));
        W.le.trans(Nat.add(W.own(a), W.own(z)), Nat.add(W.own(a), 2n+Nat.add(W.own(v), args(b))), Nat.add(W.own(v), 2n+Nat.add(W.own(a), args(b))),
          W.le.add(W.own(a), W.own(a), W.own(z), 2n+Nat.add(W.own(v), args(b)), W.le.refl(W.own(a)), l),
          W.le.eq(Nat.add(W.own(a), 2n+Nat.add(W.own(v), args(b))), Nat.add(W.own(v), 2n+Nat.add(W.own(a), args(b))),
            Equal.trans(Nat, Nat.add(W.own(a), 2n+Nat.add(W.own(v), args(b))), 2n+Nat.add(W.own(a), Nat.add(W.own(v), args(b))), Nat.add(W.own(v), 2n+Nat.add(W.own(a), args(b))),
              Equal.sym(Nat, 2n+Nat.add(W.own(a), Nat.add(W.own(v), args(b))), Nat.add(W.own(a), 2n+Nat.add(W.own(v), args(b))), two.in(W.own(a), Nat.add(W.own(v), args(b)))),
              Equal.trans(Nat, 2n+Nat.add(W.own(a), Nat.add(W.own(v), args(b))), 2n+Nat.add(W.own(v), Nat.add(W.own(a), args(b))), Nat.add(W.own(v), 2n+Nat.add(W.own(a), args(b))),
                Equal.cong(Nat, Nat, i => 2n+i, Nat.add(W.own(a), Nat.add(W.own(v), args(b))), Nat.add(W.own(v), Nat.add(W.own(a), args(b))), W.add.swap(W.own(a), W.own(v), args(b))),
                two.in(W.own(v), Nat.add(W.own(a), args(b))))))))))))

def args.snoc(e: Dr.Sym, +d: Bool, +kd: List<&2, Cd.Def>, +p: D.Rho(), +xs: Cd.Val, +v: Cd.Val, h: R.Is(D.Sym.den(kd, p, e), xs), +g: R.Is(D.Rho.at(p, 0n), v)) -> Snoc(Dr.Args.snoc(e, d, Dr.Sym.nam{0n}), kd, p, xs, v):
  match e:
    case Dr.Sym.nam{_}:
      snoc.end(d, kd, p, xs, v, g)
    case Dr.Sym.imm{_}:
      snoc.end(d, kd, p, xs, v, g)
    case Dr.Sym.con{+s, +t}:
      N.cons.use(D.Sym.den(kd, p, s), D.Sym.den(kd, p, t), z => Snoc(Dr.Sym.con{s, Dr.Args.snoc(t, d, Dr.Sym.nam{0n})}, kd, p, z, v), xs, h,
        a => b => i => j => snoc.con(s, Dr.Args.snoc(t, d, Dr.Sym.nam{0n}), kd, p, a, b, v, i, args.snoc(t, d, kd, p, b, v, j, g)))

def pap.same(d: Bool, +kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -xs: Cd.Val, -v: Cd.Val, -kf: List<&2, Cd.Frame>) ->
  {Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}}), kf) == Cd.Step.app(kd, d, Cd.Val.pap{k, d, xs}, v, kf) : Cd.Step}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def pap.not(d: Bool, -kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -xs: Cd.Val, -v: Cd.Val, -kf: List<&2, Cd.Frame>) -> {Cd.Step.app(kd, Bool.not(d), Cd.Val.pap{k, d, xs}, v, kf) == Cd.Step.stuck{} : Cd.Step}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def pap.words(-s: Dr.Sym, -kd: List<&2, Cd.Def>, -p: D.Rho(), +k: List<&2, Word(8n)>, +d: Bool, +xs: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: Snoc(s, kd, p, xs, v)) ->
  W.Le(Nat.add(D.Maybe.words(D.Syms.den(kd, p, [s]), True{}), Sp.Frames.words(kf)), Most(Cd.Val.pap{k, d, xs}, v, kf)):
  (+z, (e, (_, l))) = h
  %Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, p, s), Some{z}, e) : W.Le(Nat.add(D.Maybe.words(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), True{}), Sp.Frames.words(kf)), Most(Cd.Val.pap{k, d, xs}, v, kf))
  most.le(W.one(z), Cd.Val.pap{k, d, xs}, v, kf, W.le.trans(W.one(z), 1n+W.own(z), 4n+Nat.add(W.own(v), args(xs)), one.le(z),
    W.le.trans(W.own(z), 2n+Nat.add(W.own(v), args(xs)), 3n+Nat.add(W.own(v), args(xs)), l, W.le.more(1n, 2n+Nat.add(W.own(v), args(xs))))))

def app.pap(+d: Bool, +c: List<&2, Word(8n)>, +e: Dr.Sym, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +a: Fl.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +xs: Cd.Val, i: R.Is(D.Val.den(E, vs), ys), k: R.Is(D.Val.den(E, a), v), w: R.True(Ks.Val.is_term(v)),
  f: R.True(D.Vals.fit(l, ys)), +g: R.True(D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), h: R.Is(D.Sym.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), e), xs), m: Vk.Room(ys, Cd.Val.pap{c, d, xs})) ->
  Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{c, d, e}, t, sl}}, l, E, vs, Cd.Val.pap{c, d, xs}, a, v, kf):
  +kd = D.Env.defs(E)
  +p = D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys}))
  +n = {St.den.con(E, a, vs, v, ys, k, i) : R.Is(D.Val.den(E, Fl.Val.con{a, vs}), Cd.Val.con{v, ys})}
  +o = {L.sym(kd, D.Tab.eval(kd, t, Con{None{}, D.Rho.of(ys)}), p, Kn.known.less(t, kd, v, ys), e, xs, h) : R.Is(D.Sym.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), e), xs)}
  +j = {St.first.is(t, kd, vs, ys, v, g) : R.Is(D.Rho.at(D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys})), 0n), v)}
  (Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{c, d, e}, t, sl}, (d, ({==}, ({==}, (St.count.of(t, True{}, Fl.Val.con{Fl.Val.nil{}, vs}, g),
    ((%pap.same(d, kd, c, xs, v, kf) : L.StepIs(D.Tpl.pos.if(l, Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{c, d, e}, t, sl}, E, Fl.Val.con{a, vs}, kf), _);
        Kn.pos.mk(l, Fl.Way.fun{d}, Dr.Body.pap{c, d, e}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, Cd.Step.call(Cd.Def.find(kd, c), Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}}), kf), n,
          St.fit.fun(l, d, v, ys, f, w), Kn.fits.fill(t, a, vs, g),
          step2.mk(y => z => Cd.Step.call(Cd.Def.find(kd, c), Cd.Val.append(y, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{z, Cd.Val.nil{}}}), kf), D.Sym.den(kd, p, e), D.Rho.at(p, 0n), xs, v, o, j))),
      (pap.not(d, kd, c, xs, v, kf),
        Kn.fits.mk(Fl.Way.fun{d}, Dr.Body.pap{c, d, e}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, Most(Cd.Val.pap{c, d, xs}, v, kf), n,
          pap.words(Dr.Args.snoc(e, d, Dr.Sym.nam{0n}), kd, p, c, d, xs, v, kf, args.snoc(e, d, kd, p, xs, v, o, j)), most.gives(ys, Cd.Val.pap{c, d, xs}, v, kf, m)))))))))

# All functions
# -------------

def bool.eq(a: Bool, b: Bool, h: R.True(Nt.Bool.is_eq(a, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

# d2: the dead flag that the body says, which is that of the block
def app.def(+d2: Bool, +d: Bool, +e2: {d2 == d : Bool}, +c: List<&2, Word(8n)>, +e: Dr.Sym, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +a: Fl.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, -u: Cd.Val, i: R.Is(D.Val.den(E, vs), ys), k: R.Is(D.Val.den(E, a), v),
  w: R.True(Ks.Val.is_term(v)), f: R.True(D.Vals.fit(l, ys)), g: R.True(D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), h: R.Is(D.Val.map(D.Sym.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), e), z => Cd.Val.pap{c, d2, z}), u), m: Vk.Room(ys, u)) ->
  Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{c, d2, e}, t, sl}}, l, E, vs, u, a, v, kf):
  %Equal.sym(Bool, d2, d, e2) : Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{c, _, e}, t, sl}}, l, E, vs, u, a, v, kf)
  {S.map.use(D.Sym.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), e), z => Cd.Val.pap{c, d, z}, u => Vk.Room(ys, u) -> Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{c, d, e}, t, sl}}, l, E, vs, u, a, v, kf), u, (%e2 : R.Is(D.Val.map(D.Sym.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), e), z => Cd.Val.pap{c, _, z}), u); h),
    xs => j => n => app.pap(d, c, e, t, sl, l, E, vs, ys, a, v, kf, xs, i, k, w, f, g, j, n)) : Vk.Room(ys, u) -> Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{c, d, e}, t, sl}}, l, E, vs, u, a, v, kf)}(m)

def app.body(b: Dr.Body, +d: Bool, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +a: Fl.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, -u: Cd.Val, i: R.Is(D.Val.den(E, vs), ys), k: R.Is(D.Val.den(E, a), v), w: R.True(Ks.Val.is_term(v)),
  f: R.True(D.Vals.fit(l, ys)), o: R.True(D.Body.takes(b, d)), g: R.True(D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), h: R.Is(D.Fun.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), d), u), m: Vk.Room(ys, u)) -> Calls(Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}}, l, E, vs, u, a, v, kf):
  match b:
    case Dr.Body.fun{+c, +e}:
      {S.map.use(D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), e), z => Cd.Val.fun{d, c, z}, u => Vk.Room(ys, u) -> Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl}}, l, E, vs, u, a, v, kf), u, h,
        xs => j => n => app.fun(d, c, e, t, sl, l, E, vs, ys, a, v, kf, xs, i, k, w, f, g, j, n)) : Vk.Room(ys, u) -> Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl}}, l, E, vs, u, a, v, kf)}(m)
    case Dr.Body.pap{+c, +d2, +e}:
      app.def(d2, d, bool.eq(d2, d, o), c, e, t, sl, l, E, vs, ys, a, v, kf, u, i, k, w, f, g, h, m)
    case Dr.Body.args{c, e}:
      K.no(Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.args{c, e}, t, sl}}, l, E, vs, u, a, v, kf), u, h)
    case Dr.Body.frs{fs}:
      K.no(Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.frs{fs}, t, sl}}, l, E, vs, u, a, v, kf), u, h)
    case Dr.Body.go{c, e, fs, n}:
      K.no(Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.go{c, e, fs, n}, t, sl}}, l, E, vs, u, a, v, kf), u, h)

def app.of(o: Maybe<&2, Dr.Tpl>, m: Maybe<&2, Cd.Val>, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +a: Fl.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, -u: Cd.Val, i: {D.Val.den(E, vs) == m : Maybe<&2, Cd.Val>}, k: R.Is(D.Val.den(E, a), v), w: R.True(Ks.Val.is_term(v)),
  h: R.Is(D.Fun.den(o, D.Env.defs(E), l, vs, m), u)) -> Calls(o, l, E, vs, u, a, v, kf):
  match o m:
    case Some{Dr.Tpl{Fl.Way.fun{+d}, +b, +t, +sl}} Some{+ys}:
      Vk.when.use(Bool.and(D.Vals.fit(l, ys), Bool.and(D.Body.takes(b, d), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs}))), z => D.Holds.den(D.Fun.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), d), ys),
        Calls(Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}}, l, E, vs, u, a, v, kf), u, h,
        +c => e => Vk.holds.use(D.Fun.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), d), ys, Calls(Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}}, l, E, vs, u, a, v, kf), u, e,
          j => n => app.body(b, d, t, sl, l, E, vs, ys, a, v, kf, u, i, k, w, K.and.l(D.Vals.fit(l, ys), Bool.and(D.Body.takes(b, d), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), c),
            K.and.l(D.Body.takes(b, d), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs}), K.and.r(D.Vals.fit(l, ys), Bool.and(D.Body.takes(b, d), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), c)),
            K.and.r(D.Body.takes(b, d), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs}), K.and.r(D.Vals.fit(l, ys), Bool.and(D.Body.takes(b, d), D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, vs})), c)), j, n)))
    case Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}} None{}:
      K.no(Calls(Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}}, l, E, vs, u, a, v, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.run{}, b, t, sl}} m0:
      K.no(Calls(Some{Dr.Tpl{Fl.Way.run{}, b, t, sl}}, l, E, vs, u, a, v, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}} m0:
      K.no(Calls(Some{Dr.Tpl{Fl.Way.exp{}, b, t, sl}}, l, E, vs, u, a, v, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}} m0:
      K.no(Calls(Some{Dr.Tpl{Fl.Way.frame{}, b, t, sl}}, l, E, vs, u, a, v, kf), u, h)
    case None{} m0:
      K.no(Calls(None{}, l, E, vs, u, a, v, kf), u, h)

def T.app.starts(E, f, vs, u, h, a, v, k, w, kf):
  app.of(D.Spec.at(E, f), D.Val.den(E, vs), D.Fn.gets(E, f), E, vs, a, v, kf, u, {==}, k, w, h)
