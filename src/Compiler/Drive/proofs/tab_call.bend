# Drive: where a call of a function starts
# ========================================

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A
import ../../../Shared/proofs/lin.bend as L1
import ../../../Shared/shared.bend as Sd
import ./code_sym.bend as Scode_s
import ./terms.bend as Te

# One value more
# --------------

def from.one(+v: Cd.Val, +xs: Cd.Val) -> W.Le(W.one(v), ( Nat.add(W.one(v), W.cost(xs)))):
  W.le.from(W.one(v), Nat.add(W.one(v), 0n), Nat.add(W.one(v), W.cost(xs)), Equal.sym(Nat, Nat.add(W.one(v), 0n), W.one(v), K1.add.zero(W.one(v))), L1.le.sum(W.one(v), W.one(v), 0n, W.cost(xs), K1.le.refl(W.one(v)), K1.le.of_zero(W.cost(xs))))

def syms.snoc(e: List<&2, Dr.Sym>, +s: Dr.Sym, +kd: List<&2, Cd.Def>, +p: D.Rho(), +xs: Cd.Val, -v: Cd.Val, h: R.Is(D.Syms.den(kd, p, e), xs), +g: R.Is(D.Sym.den(kd, p, s), v)) -> R.Is(D.Syms.den(kd, p, Dr.Syms.snoc(e, s)), Cd.Val.snoc(xs, v)):
  match e:
    case Nil{}:
      %K1.some.inj(Cd.Val, Cd.Val.nil{}, xs, h) : R.Is(D.Syms.den(kd, p, [s]), Cd.Val.snoc(_, v))
      Scode_s.con.mk(D.Sym.den(kd, p, s), Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, g, {==})
    case Con{+c, +rest}:
      N.cons.use(D.Sym.den(kd, p, c), D.Syms.den(kd, p, rest), z => R.Is(D.Syms.den(kd, p, Con{c, Dr.Syms.snoc(rest, s)}), Cd.Val.snoc(z, v)), xs, h,
        y => zs => i => j => Scode_s.con.mk(D.Sym.den(kd, p, c), D.Syms.den(kd, p, Dr.Syms.snoc(rest, s)), y, Cd.Val.snoc(zs, v), i, syms.snoc(rest, s, kd, p, zs, v, j, g)))

def cost.snoc(xs: Cd.Val, +v: Cd.Val) -> W.Le(W.cost(Cd.Val.snoc(xs, v)), Nat.add(W.one(v), W.cost(xs))):
  match xs:
    case Cd.Val.con{+a, +b}:
      +t2 = Cd.Val.snoc(b, v)
      -t1 = Nat.add(W.one(a), W.cost(t2))
      %Equal.sym(Nat, W.cost(Cd.Val.con{a, t2}), t1, W.entry.add(a, W.own(a), W.cost(t2))) : W.Le(_, Nat.add(W.one(v), W.cost(xs)))
      %Equal.sym(Nat, W.cost(xs), Nat.add(W.one(a), W.cost(b)), W.entry.add(a, W.own(a), W.cost(b))) : W.Le(t1, Nat.add(W.one(v), _))
      A.le.to(t1, Nat.add(W.one(a), Nat.add(W.one(v), W.cost(b))), Nat.add(W.one(v), Nat.add(W.one(a), W.cost(b))), L1.le.sum(W.one(a), W.one(a), W.cost(t2), Nat.add(W.one(v), W.cost(b)), K1.le.refl(W.one(a)), cost.snoc(b, v)), K1.add.swap(W.one(v), W.one(a), W.cost(b)))
    case Cd.Val.nil{}:
      from.one(v, xs)
    case Cd.Val.lab{+k}:
      from.one(v, xs)
    case Cd.Val.rfl{}:
      from.one(v, xs)
    case Cd.Val.opq{}:
      from.one(v, xs)
    case Cd.Val.tup{+q, +a, +b}:
      from.one(v, xs)
    case Cd.Val.fun{+d, +f, +vs}:
      from.one(v, xs)
    case Cd.Val.exp{+f, +vs}:
      from.one(v, xs)
    case Cd.Val.pap{+k, +d, +vs}:
      from.one(v, xs)

# The words of a call
# -------------------

# (v + u) + n is u + (v + n)

# what a call of u with v may take, on frames of n words

def Most(u: Cd.Val, v: Cd.Val, kf: List<&2, Cd.Frame>) -> Nat:
  4n+Nat.add(W.own(u), R.Hands(v, kf))

def most.le(+c: Nat, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: W.Le(c, 4n+Nat.add(W.own(v), W.own(u)))) -> W.Le(Nat.add(c, Sp.Frames.words(kf)), Most(u, v, kf)):
  -t1 = Nat.add(Nat.add(W.own(v), W.own(u)), Sp.Frames.words(kf))
  A.le.to(Nat.add(c, Sp.Frames.words(kf)), 4n+t1, Most(u, v, kf), L1.le.sum(c, 4n+Nat.add(W.own(v), W.own(u)), Sp.Frames.words(kf), Sp.Frames.words(kf), h, K1.le.refl(Sp.Frames.words(kf))), (%A.add.turn(W.own(v), W.own(u), Sp.Frames.words(kf)) : {4n+t1 == 4n+_ : Nat}; {==}))

def most.gives(+ys: Cd.Val, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, m: Vk.Room(ys, u)) -> W.Le(R.Gives(Cd.Val.con{v, ys}, kf), 1n+Most(u, v, kf)):
  K1.le.trans(R.Gives(Cd.Val.con{v, ys}, kf), 1n+Nat.add(Nat.add(W.own(v), W.own(u)), Sp.Frames.words(kf)), 1n+Most(u, v, kf), St.gives.le(v, ys, W.own(u), Sp.Frames.words(kf), K1.le.trans(D.Held.size(ys), Sp.Cell.words(D.Held.size(ys)), W.own(u), W.cell.le(D.Held.size(ys)), m)), W.le.from(Nat.add(Nat.add(W.own(v), W.own(u)), Sp.Frames.words(kf)), Nat.add(W.own(u), Nat.add(W.own(v), Sp.Frames.words(kf))), Most(u, v, kf), A.add.turn(W.own(v), W.own(u), Sp.Frames.words(kf)), L1.le.up(4n, Nat.add(W.own(u), Nat.add(W.own(v), Sp.Frames.words(kf))))))

def one.le(+v: Cd.Val) -> W.Le(W.one(v), 1n+W.own(v)):
  A.le.to(W.one(v), 1n+Nat.add(W.own(v), 0n), 1n+W.own(v), W.entry.le(v, W.own(v), 0n), (%K1.add.zero(W.own(v)) : {1n+Nat.add(W.own(v), 0n) == 1n+_ : Nat}; {==}))

def Calls(-o: Maybe<&2, Dr.Tpl>, -l: D.Fit, -E: D.Env, -vs: Fl.Val, -u: Cd.Val, -a: Fl.Val, -v: Cd.Val, -kf: List<&2, Cd.Frame>) -> Type:
  &t: Dr.Tpl -> &d: Bool -> K1.P3({o == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way}, K1.P4({Fl.Val.length(Fl.Val.con{a, vs}) == Dr.Tpl.count(t) : Nat}, {D.Tpl.pos.if(l, t, E, Fl.Val.con{a, vs}, kf) == Some{Cd.Step.app(D.Env.defs(E), d, u, v, kf)} : Maybe<&2, Cd.Step>}, {Cd.Step.app(D.Env.defs(E), Bool.not(d), u, v, kf) == Cd.Step.stuck{} : Cd.Step}, T.Fits(t, E, Fl.Val.con{a, vs}, kf, 4n+R.add.Hands(u, v, kf))))

# Functions
# ---------

def step2.mk(-F: Cd.Val -> Cd.Val -> Cd.Step, -m: Maybe<&2, Cd.Val>, -n: Maybe<&2, Cd.Val>, -y: Cd.Val, -z: Cd.Val, a: R.Is(m, y), b: R.Is(n, z)) -> L.StepIs(D.Step.map2(m, n, F), F(y, z)):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{y}, a) : L.StepIs(D.Step.map2(_, n, F), F(y, z))
  %Equal.sym(Maybe<&2, Cd.Val>, n, Some{z}, b) : L.StepIs(D.Step.map2(Some{y}, _, F), F(y, z))
  {==}

# the words of a def on the arguments xs

def args(+xs: Cd.Val) -> Nat:
  Sp.List.words(xs, 0n, W.own(xs))

def args.con(+a: Cd.Val, b: Cd.Val) -> {args(Cd.Val.con{a, b}) == 2n+Nat.add(W.own(a), args(b)) : Nat}:
  match b:
    case Cd.Val.nil{}:
      %Equal.sym(Nat, Nat.add(W.own(a), 0n), W.own(a), K1.add.zero(W.own(a))) : {2n+W.own(a) == 2n+_ : Nat}
      {==}
    case Cd.Val.con{+x, +y}:
      %Equal.sym(Nat, Nat.add(W.own(a), 2n+W.own(b)), 2n+Nat.add(W.own(a), W.own(b)), K1.add.swap(2n, W.own(a), W.own(b))) : {2n+2n+Nat.add(W.own(a), W.own(b)) == 2n+_ : Nat}
      {==}
    case Cd.Val.lab{+k}:
      %Equal.sym(Nat, Nat.add(W.own(a), 2n+W.own(b)), 2n+Nat.add(W.own(a), W.own(b)), K1.add.swap(2n, W.own(a), W.own(b))) : {2n+2n+Nat.add(W.own(a), W.own(b)) == 2n+_ : Nat}
      {==}
    case Cd.Val.rfl{}:
      %Equal.sym(Nat, Nat.add(W.own(a), 2n+W.own(b)), 2n+Nat.add(W.own(a), W.own(b)), K1.add.swap(2n, W.own(a), W.own(b))) : {2n+2n+Nat.add(W.own(a), W.own(b)) == 2n+_ : Nat}
      {==}
    case Cd.Val.opq{}:
      %Equal.sym(Nat, Nat.add(W.own(a), 2n+W.own(b)), 2n+Nat.add(W.own(a), W.own(b)), K1.add.swap(2n, W.own(a), W.own(b))) : {2n+2n+Nat.add(W.own(a), W.own(b)) == 2n+_ : Nat}
      {==}
    case Cd.Val.tup{+q, +x, +y}:
      %Equal.sym(Nat, Nat.add(W.own(a), 2n+W.own(b)), 2n+Nat.add(W.own(a), W.own(b)), K1.add.swap(2n, W.own(a), W.own(b))) : {2n+2n+Nat.add(W.own(a), W.own(b)) == 2n+_ : Nat}
      {==}
    case Cd.Val.fun{+d, +f, +vs}:
      %Equal.sym(Nat, Nat.add(W.own(a), 2n+W.own(b)), 2n+Nat.add(W.own(a), W.own(b)), K1.add.swap(2n, W.own(a), W.own(b))) : {2n+2n+Nat.add(W.own(a), W.own(b)) == 2n+_ : Nat}
      {==}
    case Cd.Val.exp{+f, +vs}:
      %Equal.sym(Nat, Nat.add(W.own(a), 2n+W.own(b)), 2n+Nat.add(W.own(a), W.own(b)), K1.add.swap(2n, W.own(a), W.own(b))) : {2n+2n+Nat.add(W.own(a), W.own(b)) == 2n+_ : Nat}
      {==}
    case Cd.Val.pap{+k, +d, +vs}:
      %Equal.sym(Nat, Nat.add(W.own(a), 2n+W.own(b)), 2n+Nat.add(W.own(a), W.own(b)), K1.add.swap(2n, W.own(a), W.own(b))) : {2n+2n+Nat.add(W.own(a), W.own(b)) == 2n+_ : Nat}
      {==}

# the list xs of arguments, and then v: not much more words than the def on xs and v have

def Snoc(-s: Dr.Sym, -kd: List<&2, Cd.Def>, -p: D.Rho(), -xs: Cd.Val, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, z => K1.P3(R.Is(D.Sym.den(kd, p, s), z), K1.No(S.is_nil(z)), W.Le(W.own(z), 2n+Nat.add(W.own(v), args(xs))))>

def snoc.end(+d: Bool, -kd: List<&2, Cd.Def>, -p: D.Rho(), +xs: Cd.Val, +v: Cd.Val, h: R.Is(D.Rho.at(p, 0n), v)) -> Snoc(Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{Dr.Sym.nam{0n}, Dr.Sym.nil()}}, kd, p, xs, v):
  (Te.con.lab(d, v),
    ((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(p, 0n), Some{v}, h) : R.Is(Cd.Atom.vals.con(Some{Cd.Val.lab{Cd.Name.quan(d)}}, Cd.Atom.vals.con(_, Some{Cd.Val.nil{}})), Te.con.lab(d, v)); {==}),
      ({==}, W.le.from(W.own(v), Nat.add(W.own(v), 0n), Nat.add(W.own(v), args(xs)), Equal.sym(Nat, Nat.add(W.own(v), 0n), W.own(v), K1.add.zero(W.own(v))), L1.le.sum(W.own(v), W.own(v), 0n, args(xs), K1.le.refl(W.own(v)), K1.le.of_zero(args(xs)))))))

def args.snoc(e: Dr.Sym, +d: Bool, +kd: List<&2, Cd.Def>, +p: D.Rho(), +xs: Cd.Val, +v: Cd.Val, h: R.Is(D.Sym.den(kd, p, e), xs), +g: R.Is(D.Rho.at(p, 0n), v)) -> Snoc(Te.snoc.nam(e, d), kd, p, xs, v):
  match e:
    case Dr.Sym.nam{_}:
      snoc.end(d, kd, p, xs, v, g)
    case Dr.Sym.imm{_}:
      snoc.end(d, kd, p, xs, v, g)
    case Dr.Sym.con{+s, +t}:
      -t2 = Te.snoc.nam(t, d)
      N.cons.use(D.Sym.den(kd, p, s), D.Sym.den(kd, p, t), z => Snoc(Dr.Sym.con{s, t2}, kd, p, z, v), xs, h,
        +a => +b => i => j => (-t1 = Nat.add(W.own(a), Nat.add(W.own(v), args(b))); {\{Tuple: +z3 => \{Tuple: e2 => \{Tuple: n => l => (Cd.Val.con{a, z3}, (Scode_s.con.mk(D.Sym.den(kd, p, s), D.Sym.den(kd, p, t2), a, z3, i, e2), ({==}, (%Equal.sym(Nat, W.own(Cd.Val.con{a, z3}), 2n+Nat.add(W.own(a), W.own(z3)), {\{Cd.Val.nil: h2 => K1.ft({Sp.List.words(Cd.Val.nil{}, W.own(a), W.own(z3)) == 2n+Nat.add(W.own(a), W.own(z3)) : Nat}, h2); \{Cd.Val.con: _ => _ => h2 => {==}; \{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{}}}}}}}}}} : @z2: Cd.Val -> @h2: K1.No(S.is_nil(z2)) -> {Sp.List.words(z2, W.own(a), W.own(z3)) == 2n+Nat.add(W.own(a), W.own(z3)) : Nat}}(z3, n)) : W.Le(_, 2n+Nat.add(W.own(v), args(Cd.Val.con{a, b}))); (%Equal.sym(Nat, args(Cd.Val.con{a, b}), 2n+Nat.add(W.own(a), args(b)), args.con(a, b)) : W.Le(2n+Nat.add(W.own(a), W.own(z3)), 2n+Nat.add(W.own(v), _)); K1.le.trans(Nat.add(W.own(a), W.own(z3)), Nat.add(W.own(a), 2n+Nat.add(W.own(v), args(b))), Nat.add(W.own(v), 2n+Nat.add(W.own(a), args(b))), L1.le.sum(W.own(a), W.own(a), W.own(z3), 2n+Nat.add(W.own(v), args(b)), K1.le.refl(W.own(a)), l), L1.eq.le(Nat.add(W.own(a), 2n+Nat.add(W.own(v), args(b))), Nat.add(W.own(v), 2n+Nat.add(W.own(a), args(b))), (%Equal.sym(Nat, Nat.add(W.own(a), 2n+Nat.add(W.own(v), args(b))), 2n+t1, K1.add.swap(2n, W.own(a), Nat.add(W.own(v), args(b)))) : {_ == Nat.add(W.own(v), 2n+Nat.add(W.own(a), args(b))) : Nat}; %Equal.sym(Nat, Nat.add(W.own(v), 2n+Nat.add(W.own(a), args(b))), 2n+Nat.add(W.own(v), Nat.add(W.own(a), args(b))), K1.add.swap(2n, W.own(v), Nat.add(W.own(a), args(b)))) : {2n+t1 == _ : Nat}; %K1.add.swap(W.own(v), W.own(a), args(b)) : {2n+t1 == 2n+_ : Nat}; {==})))))))); \{}}; \{}}; \{}} : @h3: Snoc(t2, kd, p, b, v) -> Snoc(Dr.Sym.con{s, t2}, kd, p, Cd.Val.con{a, b}, v)}(args.snoc(t, d, kd, p, b, v, j, g))))

# d2: the dead flag that the body says, which is that of the block
def app.def(+d2: Bool, +d: Bool, +e2: {d2 == d : Bool}, +c: List<&2, Word(8n)>, +e: Dr.Sym, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +a: Fl.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, -u: Cd.Val, i: R.Is(D.Val.den(E, vs), ys), k: R.Is(D.Val.den(E, a), v),
  w: K1.Yes(Ks.Val.is_term(v)), f: K1.Yes(D.Vals.fit(l, ys)), +g: K1.Yes(D.fits.con(t, vs)), h: R.Is(D.Val.map(D.Sym.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), e), z => Cd.Val.pap{c, d2, z}), u), m: Vk.Room(ys, u)) ->
  Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{c, d2, e}, t, sl}}, l, E, vs, u, a, v, kf):
  +t3 = D.Sym.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), e)
  +t2 = D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys}))
  +t1: Dr.Tpl = Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{c, d, e}, t, sl}
  %Equal.sym(Bool, d2, d, e2) : Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{c, _, e}, t, sl}}, l, E, vs, u, a, v, kf)
  {S.map.use(t3, z => Cd.Val.pap{c, d, z}, u => Vk.Room(ys, u) -> Calls(Some{t1}, l, E, vs, u, a, v, kf), u, (%e2 : R.Is(D.Val.map(t3, z => Cd.Val.pap{c, _, z}), u); h),
    +xs => j => n => (+t4: Cd.Val = Cd.Val.pap{c, d, xs}; (+kd = D.Env.defs(E); +p = t2; +n2 = {St.den.con(E, a, vs, v, ys, k, i) : R.Is(D.Val.den(E, Fl.Val.con{a, vs}), Cd.Val.con{v, ys})}; +o = {L.sym(kd, D.Tab.eval(kd, t, Con{None{}, D.Rho.of(ys)}), p, Kn.known.less(t, kd, v, ys), e, xs, j) : R.Is(D.Sym.den(D.Env.defs(E), t2, e), xs)}; +j2 = {St.first.is(t, kd, vs, ys, v, g) : R.Is(D.Rho.at(t2, 0n), v)}; (t1, (d, ({==}, ({==}, (St.count.of(t, True{}, Fl.Val.con{Fl.Val.nil{}, vs}, g), ((%By.bool(d, d22 => {Cd.Step.call(Cd.Def.find(kd, c), Cd.Val.append(xs, Te.con.lab(d22, v)), kf) == Cd.Step.app(kd, d22, Cd.Val.pap{c, d22, xs}, v, kf) : Cd.Step}, {==}, {==}) : L.StepIs(D.Tpl.pos.if(l, t1, E, Fl.Val.con{a, vs}, kf), _); Kn.pos.mk(l, Fl.Way.fun{d}, Dr.Body.pap{c, d, e}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, Cd.Step.call(Cd.Def.find(kd, c), Cd.Val.append(xs, Te.con.lab(d, v)), kf), n2, St.fit.fun(l, d, v, ys, f, w), Kn.fits.fill(t, a, vs, g), step2.mk(y => z3 => Cd.Step.call(Cd.Def.find(kd, c), Cd.Val.append(y, Te.con.lab(d, z3)), kf), D.Sym.den(kd, p, e), D.Rho.at(p, 0n), xs, v, o, j2))), (By.bool(d, d3 => {Cd.Step.app(kd, Bool.not(d3), Cd.Val.pap{c, d3, xs}, v, kf) == Cd.Step.stuck{} : Cd.Step}, {==}, {==}), Kn.fits.mk(Fl.Way.fun{d}, Dr.Body.pap{c, d, e}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, Most(t4, v, kf), n2, {\{Tuple: +z2 => \{Tuple: e22 => \{Tuple: _ => l2 => (%Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, p, Te.snoc.nam(e, d)), Some{z2}, e22) : W.Le(Nat.add(D.Maybe.words(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), True{}), Sp.Frames.words(kf)), Most(t4, v, kf)); most.le(W.one(z2), t4, v, kf, K1.le.trans(W.one(z2), 1n+W.own(z2), 4n+Nat.add(W.own(v), args(xs)), one.le(z2), K1.le.trans(W.own(z2), 2n+Nat.add(W.own(v), args(xs)), 3n+Nat.add(W.own(v), args(xs)), l2, L1.le.up(1n, 2n+Nat.add(W.own(v), args(xs))))))); \{}}; \{}}; \{}} : @h2: Snoc(Te.snoc.nam(e, d), kd, p, xs, v) -> W.Le(Nat.add(D.Maybe.words(D.Syms.den(kd, p, [Te.snoc.nam(e, d)]), True{}), Sp.Frames.words(kf)), Most(t4, v, kf))}(args.snoc(e, d, kd, p, xs, v, o, j2)), most.gives(ys, t4, v, kf, n)))))))))))) : Vk.Room(ys, u) -> Calls(Some{t1}, l, E, vs, u, a, v, kf)}(m)

def app.body(b: Dr.Body, +d: Bool, +t: Dr.Tab, +sl: Bool, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +ys: Cd.Val, +a: Fl.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, -u: Cd.Val, i: R.Is(D.Val.den(E, vs), ys), k: R.Is(D.Val.den(E, a), v), w: K1.Yes(Ks.Val.is_term(v)),
  f: K1.Yes(D.Vals.fit(l, ys)), o: K1.Yes(D.Body.takes(b, d)), +g: K1.Yes(D.fits.con(t, vs)), h: R.Is(D.Fun.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), d), u), m: Vk.Room(ys, u)) -> Calls(Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}}, l, E, vs, u, a, v, kf):
  match b:
    case Dr.Body.fun{+c, +e}:
      +t2 = D.Tab.eval(D.Env.defs(E), t, D.Rho.of(Cd.Val.con{v, ys}))
      {S.map.use(D.Syms.den(D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), e), z => Cd.Val.fun{d, c, z}, u => Vk.Room(ys, u) -> Calls(Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}}, l, E, vs, u, a, v, kf), u, h,
        +xs => j => n => (+t1: Cd.Val = Cd.Val.fun{d, c, xs}; (+kd = D.Env.defs(E); +p = t2; +n2 = {St.den.con(E, a, vs, v, ys, k, i) : R.Is(D.Val.den(E, Fl.Val.con{a, vs}), Cd.Val.con{v, ys})}; +o2 = {L.syms(kd, D.Tab.eval(kd, t, Con{None{}, D.Rho.of(ys)}), p, Kn.known.less(t, kd, v, ys), e, xs, j) : R.Is(D.Syms.den(D.Env.defs(E), t2, e), xs)}; +j2 = {St.first.is(t, kd, vs, ys, v, g) : R.Is(D.Rho.at(t2, 0n), v)}; (Dr.Tpl{Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl}, (d, ({==}, ({==}, (St.count.of(t, True{}, Fl.Val.con{Fl.Val.nil{}, vs}, g), ((%By.bool(d, d22 => {Te.next.snoc(c, xs, v, kf) == Cd.Step.app(kd, d22, Cd.Val.fun{d22, c, xs}, v, kf) : Cd.Step}, {==}, {==}) : L.StepIs(D.Tpl.pos.if(l, Dr.Tpl{Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl}, E, Fl.Val.con{a, vs}, kf), _); Kn.pos.mk(l, Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, Te.next.snoc(c, xs, v, kf), n2, St.fit.fun(l, d, v, ys, f, w), Kn.fits.fill(t, a, vs, g), step2.mk(y => z2 => Te.next.snoc(c, y, z2, kf), D.Syms.den(kd, p, e), D.Rho.at(p, 0n), xs, v, o2, j2))), (By.bool(d, d3 => {Cd.Step.app(kd, Bool.not(d3), Cd.Val.fun{d3, c, xs}, v, kf) == Cd.Step.stuck{} : Cd.Step}, {==}, {==}), Kn.fits.mk(Fl.Way.fun{d}, Dr.Body.fun{c, e}, t, sl, E, Fl.Val.con{a, vs}, Cd.Val.con{v, ys}, kf, Most(t1, v, kf), n2, (%Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, p, Dr.Syms.snoc(e, Dr.Sym.nam{0n})), Some{Cd.Val.snoc(xs, v)}, syms.snoc(e, Dr.Sym.nam{0n}, kd, p, xs, v, o2, j2)) : W.Le(Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(kf)), Most(t1, v, kf)); most.le(W.cost(Cd.Val.snoc(xs, v)), t1, v, kf, K1.le.trans(W.cost(Cd.Val.snoc(xs, v)), Nat.add(W.one(v), W.cost(xs)), 4n+Nat.add(W.own(v), W.own(t1)), cost.snoc(xs, v), K1.le.trans(Nat.add(W.one(v), W.cost(xs)), Nat.add(1n+W.own(v), W.own(t1)), 4n+Nat.add(W.own(v), W.own(t1)), L1.le.sum(W.one(v), 1n+W.own(v), W.cost(xs), W.own(t1), one.le(v), W.cell.le(W.cost(xs))), L1.le.up(3n, 1n+Nat.add(W.own(v), W.own(t1))))))), most.gives(ys, t1, v, kf, n)))))))))))) : Vk.Room(ys, u) -> Calls(Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}}, l, E, vs, u, a, v, kf)}(m)
    case Dr.Body.pap{+c, +d2, +e}:
      app.def(d2, d, {\{True: \{True: h2 => {==}; \{False: h2 => K1.ff(K1.No(True{}), h2); \{}}}; \{False: \{False: h2 => {==}; \{True: h2 => K1.ff(K1.Yes(False{}), h2); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @h2: K1.Yes(Sd.Bool.is_eq(a2, b2)) -> {a2 == b2 : Bool}}(d2, d, o), c, e, t, sl, l, E, vs, ys, a, v, kf, u, i, k, w, f, g, h, m)
    case Dr.Body.args{_, _}:
      K.no(Calls(Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}}, l, E, vs, u, a, v, kf), u, h)
    case Dr.Body.frs{_}:
      K.no(Calls(Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}}, l, E, vs, u, a, v, kf), u, h)
    case Dr.Body.go{c, e, fs, n}:
      K.no(Calls(Some{Dr.Tpl{Fl.Way.fun{d}, Dr.Body.go{c, e, fs, n}, t, sl}}, l, E, vs, u, a, v, kf), u, h)

def app.of(o: Maybe<&2, Dr.Tpl>, m: Maybe<&2, Cd.Val>, +l: D.Fit, +E: D.Env, +vs: Fl.Val, +a: Fl.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, -u: Cd.Val, i: {D.Val.den(E, vs) == m : Maybe<&2, Cd.Val>}, k: R.Is(D.Val.den(E, a), v), w: K1.Yes(Ks.Val.is_term(v)),
  h: R.Is(D.Fun.den(o, D.Env.defs(E), l, vs, m), u)) -> Calls(o, l, E, vs, u, a, v, kf):
  match o m:
    case Some{Dr.Tpl{Fl.Way.fun{+d}, +b, +t, +sl}} Some{+ys}:
      +t4 = D.fits.con(t, vs)
      +t3 = D.Body.takes(b, d)
      +t1 = D.Fun.den.body(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, Con{None{}, D.Rho.of(ys)}), d)
      Vk.when.use(Bool.and(D.Vals.fit(l, ys), Bool.and(t3, t4)), z => D.Holds.den(t1, ys),
        Calls(o, l, E, vs, u, a, v, kf), u, h,
        +c => e => (+t2 = K1.and.r(D.Vals.fit(l, ys), Bool.and(t3, t4), c); Vk.holds.use(t1, ys, Calls(o, l, E, vs, u, a, v, kf), u, e,
          j => n => app.body(b, d, t, sl, l, E, vs, ys, a, v, kf, u, i, k, w, K1.and.l(D.Vals.fit(l, ys), Bool.and(t3, t4), c),
            K1.and.l(t3, t4, t2),
            K1.and.r(t3, t4, t2), j, n))))
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}} None{}:
      K.no(Calls(o, l, E, vs, u, a, v, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.run{}, _, _, _}} m0:
      K.no(Calls(o, l, E, vs, u, a, v, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}} m0:
      K.no(Calls(o, l, E, vs, u, a, v, kf), u, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} m0:
      K.no(Calls(o, l, E, vs, u, a, v, kf), u, h)
    case None{} m0:
      K.no(Calls(o, l, E, vs, u, a, v, kf), u, h)

def T.app.starts(E, f, vs, u, h, a, v, k, w, kf):
  app.of(D.Spec.at(E, f), D.Val.den(E, vs), D.Fn.gets(E, f), E, vs, a, v, kf, u, {==}, k, w, h)
