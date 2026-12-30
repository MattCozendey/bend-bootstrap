# Drive, codes: a pair of the components of a pair that the optimizer knows
# =======================================================================
#
# tup of the quantity Q1 of the first component of a pair and of its second one: the program
# makes the pair of the quantity Q1 of the components of that pair.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Sp
import ./code_name.bend as Na
import ./code_act.bend as Ac
import ./code_look.bend as Lo
import ./code_two.bend as Tw
import ./test_ent.bend as En
# the laws of other packages that the proofs use are filled in these files

# The value
# ---------

# v, of the quantity p when it is a pair
def Requan(p: Bk.Quan, v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{_, a, b}:
      Cd.Val.tup{p, a, b}
    case v0:
      v0

def when.requan(c: Bool, +p: Bk.Quan, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val) ->
  {D.Maybe.when(c, u => Some{Cd.Val.tup{p, a, b}}) == D.Val.map(D.Maybe.when(c, u => Some{Cd.Val.tup{q, a, b}}), w => Requan(p, w)) : Maybe<&2, Cd.Val>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# a pair of the quantity p is the one of the quantity q, of the quantity p
def pair.requan(+p: Bk.Quan, +q: Bk.Quan, x: Maybe<&2, Cd.Val>, y: Maybe<&2, Cd.Val>) -> {D.Pair.den(p, x, y) == D.Val.map(D.Pair.den(q, x, y), w => Requan(p, w)) : Maybe<&2, Cd.Val>}:
  match x y:
    case Some{+a} Some{+b}:
      when.requan(Bool.and(Ks.Val.is_term(a), Ks.Val.is_term(b)), p, q, a, b)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def quan.of(v: Cd.Val) -> Bk.Quan:
  match v:
    case Cd.Val.tup{q, _, _}:
      q
    case _:
      Bk.Quan.Q0{}

def tup.quan(-q: Bk.Quan, -y: Cd.Val, -z: Cd.Val, -p: Bk.Quan, -y2: Cd.Val, -z2: Cd.Val, e: {Cd.Val.tup{q, y, z} == Cd.Val.tup{p, y2, z2} : Cd.Val}) -> {q == p : Bk.Quan}:
  Equal.cong(Cd.Val, Bk.Quan, v => quan.of(v), Cd.Val.tup{q, y, z}, Cd.Val.tup{p, y2, z2}, e)

# a value of Flow that is no pair but stands for one stands for a pair of the quantity Q1
def view.q1(w: Maybe<&2, Fl.View>, -E: D.Env, -q: Bk.Quan, -y: Cd.Val, -z: Cd.Val, h: V.Two.is(Fl.View.two(w), E, Cd.Val.tup{q, y, z})) -> {q == Bk.Quan.Q1{} : Bk.Quan}:
  match w:
    case Some{Fl.View{+k, +vs}}:
      (+y2, h1) = h
      (+z2, h2) = h1
      (_, h3) = h2
      (_, e) = h3
      tup.quan(q, y, z, Bk.Quan.Q1{}, y2, z2, e)
    case None{}:
      K.ft({q == Bk.Quan.Q1{} : Bk.Quan}, h)

def other.q1(+v: Fl.Val, +E: D.Env, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, h: V.Two.is(Fl.View.two(Fl.Val.view(v)), E, Cd.Val.tup{q, y, z}), d: V.Is(E, v, Cd.Val.tup{q, y, z})) -> V.Is(E, v, Cd.Val.tup{Bk.Quan.Q1{}, y, z}):
  %view.q1(Fl.Val.view(v), E, q, y, z, h) : V.Is(E, v, Cd.Val.tup{_, y, z})
  d

# the pair of a pair that is no pair of the quantity Q0 stands for its pair of the quantity Q1
def requan.q1(+E: D.Env, +p: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, d: V.Is(E, Fl.Val.tup{p, a, b}, Cd.Val.tup{q, y, z})) -> V.Is(E, Fl.Val.tup{Bk.Quan.Q1{}, a, b}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}):
  %Equal.sym(Maybe<&2, Cd.Val>, D.Pair.den(Bk.Quan.Q1{}, D.Val.den(E, a), D.Val.den(E, b)), D.Val.map(D.Pair.den(p, D.Val.den(E, a), D.Val.den(E, b)), w => Requan(Bk.Quan.Q1{}, w)), pair.requan(Bk.Quan.Q1{}, p, D.Val.den(E, a), D.Val.den(E, b))) :
    {_ == Some{Cd.Val.tup{Bk.Quan.Q1{}, y, z}} : Maybe<&2, Cd.Val>}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Pair.den(p, D.Val.den(E, a), D.Val.den(E, b)), Some{Cd.Val.tup{q, y, z}}, d) : {D.Val.map(_, w => Requan(Bk.Quan.Q1{}, w)) == Some{Cd.Val.tup{Bk.Quan.Q1{}, y, z}} : Maybe<&2, Cd.Val>}
  {==}

def dead.of(+E: D.Env, +a: Fl.Val, +b: Fl.Val, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, h: V.Two.is(Some{Fl.Two{Bk.Quan.Q0{}, a, b}}, E, Cd.Val.tup{q, y, z}), live: {Cd.Quan.is_dead(q) == False{} : Bool}) -> V.Is(E, Fl.Val.tup{Bk.Quan.Q0{}, a, b}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}):
  (+y2, h1) = h
  (+z2, h2) = h1
  (_, h3) = h2
  (_, e) = h3
  K.ft(V.Is(E, Fl.Val.tup{Bk.Quan.Q0{}, a, b}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}), (%tup.quan(q, y, z, Bk.Quan.Q0{}, y2, z2, e) : {Cd.Quan.is_dead(_) == False{} : Bool}; live))

def dead.q0(+E: D.Env, +a: Fl.Val, +b: Fl.Val, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, d: V.Is(E, Fl.Val.tup{Bk.Quan.Q0{}, a, b}, Cd.Val.tup{q, y, z}), live: {Cd.Quan.is_dead(q) == False{} : Bool}) -> V.Is(E, Fl.Val.tup{Bk.Quan.Q0{}, a, b}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}):
  dead.of(E, a, b, q, y, z, V.val.two(E, Fl.Val.tup{Bk.Quan.Q0{}, a, b}, Cd.Val.tup{q, y, z}, d), live)

# what Flow's whole of a value of the pair of the quantity q of y and z stands for
def whole.den(v: Fl.Val, +E: D.Env, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, +d: V.Is(E, v, Cd.Val.tup{q, y, z}), live: {Cd.Quan.is_dead(q) == False{} : Bool}) -> V.Is(E, Fl.Val.whole(v), Cd.Val.tup{Bk.Quan.Q1{}, y, z}):
  match v:
    case Fl.Val.tup{Bk.Quan.Q2{}, +a, +b}:
      requan.q1(E, Bk.Quan.Q2{}, a, b, q, y, z, d)
    case Fl.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      requan.q1(E, Bk.Quan.Q1{}, a, b, q, y, z, d)
    case Fl.Val.tup{Bk.Quan.Q0{}, +a, +b}:
      dead.q0(E, a, b, q, y, z, d, live)
    case Fl.Val.lab{+k}:
      other.q1(Fl.Val.lab{k}, E, q, y, z, V.val.two(E, Fl.Val.lab{k}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.rfl{}:
      other.q1(Fl.Val.rfl{}, E, q, y, z, V.val.two(E, Fl.Val.rfl{}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.opq{}:
      other.q1(Fl.Val.opq{}, E, q, y, z, V.val.two(E, Fl.Val.opq{}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.ctor{+k, +vs}:
      other.q1(Fl.Val.ctor{k, vs}, E, q, y, z, V.val.two(E, Fl.Val.ctor{k, vs}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.nat{+n}:
      other.q1(Fl.Val.nat{n}, E, q, y, z, V.val.two(E, Fl.Val.nat{n}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.u32{+x}:
      other.q1(Fl.Val.u32{x}, E, q, y, z, V.val.two(E, Fl.Val.u32{x}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.word{+n, +w}:
      other.q1(Fl.Val.word{n, w}, E, q, y, z, V.val.two(E, Fl.Val.word{n, w}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.odd{+k}:
      other.q1(Fl.Val.odd{k}, E, q, y, z, V.val.two(E, Fl.Val.odd{k}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.fun{+f, +vs}:
      other.q1(Fl.Val.fun{f, vs}, E, q, y, z, V.val.two(E, Fl.Val.fun{f, vs}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.exp{+f, +vs}:
      other.q1(Fl.Val.exp{f, vs}, E, q, y, z, V.val.two(E, Fl.Val.exp{f, vs}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.nil{}:
      other.q1(Fl.Val.nil{}, E, q, y, z, V.val.two(E, Fl.Val.nil{}, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.con{+a, +b}:
      other.q1(Fl.Val.con{a, b}, E, q, y, z, V.val.two(E, Fl.Val.con{a, b}, Cd.Val.tup{q, y, z}, d), d)

# The step
# --------

def ran.whole(+a: Fl.Atom, +env: Fl.Val, +u: Fl.Val, +p: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {R.Ran.ok{Fl.Val.snoc(env, Fl.Val.whole(u))} == R.Bind.ran(Dr.Bind.op{Fl.Op.whole{a}}, env) : R.Ran}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Lo.atom.fine(env, a, u, p, t)) : {R.Ran.ok{Fl.Val.snoc(env, Fl.Val.whole(u))} == R.Ran.step(Fl.State.step.if(_, Nil{}, Fl.State{Fl.Code.op{Fl.Op.whole{a}, Fl.Code.stuck{}}, env, Nil{}})) : R.Ran}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, p) :
    {R.Ran.ok{Fl.Val.snoc(env, Fl.Val.whole(u))} == R.Ran.step(Fl.Step.with(Maybe.map(&2, Fl.Val, Fl.Val, v => Fl.Val.whole(v), _), v => Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, v), Nil{}}})) : R.Ran}
  {==}

# the program binds the pair of the quantity Q1 of the components of F
def tup.bind(+x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +q: Bk.Quan, live: {Cd.Quan.is_dead(q) == False{} : Bool}, +cl: R.True(Ks.Val.is_clean(Cd.Val.tup{q, u, v})), +a0: Fl.Atom, +F: Fl.Val,
  +pF: {Fl.Atom.val(env, a0) == Some{F} : Maybe<&2, Fl.Val>}, dF: V.Is(R.Cx.env(x), F, Cd.Val.tup{q, u, v}), tF: R.True(Fl.Val.is_term(F))) -> R.Act.is(Dr.Act.bind{Dr.Bind.op{Fl.Op.whole{a0}}, Dr.St.go(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{}))}, x, env):
  +tb = St.tab.of(Dr.Run.code{Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e}, fs, t, o, x, env, r, n, h)
  +w = {Cd.Val.tup{Bk.Quan.Q1{}, u, v} : Cd.Val}
  +rw = D.Rho.snoc(r, Some{w})
  +g = Na.grown.snoc(r, Some{w})
  ((%ran.whole(a0, env, F, pF, tF) : R.Ran.is(_, x, Dr.St.go(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{})));
    St.go.next(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{}), Fl.Val.snoc(env, Fl.Val.whole(F)), rw, g,
      Tw.new.ok(t, x, env, r, tb, Dr.Sort.any{}, Fl.Val.whole(F), w, whole.den(F, R.Cx.env(x), q, u, v, dF, live), cl, Unit{}), gs, p, Cd.Val.snoc(xs, w),
      Sy.syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}, R.Cx.defs(x), rw, xs, w, T.syms.grow(R.Cx.defs(x), r, rw, g, e, xs, l), Tw.new.den(t, x, env, r, tb, w)), k)),
   Ru.ever.none(x))

# the name i stands for the pair of the quantity q of u and v
def tup.hit(~limits: Cfg.Limits, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +i: Nat, +q: Bk.Quan, +mi: R.Is(D.Rho.at(r, i), Cd.Val.tup{q, u, v}), +live: {Cd.Quan.is_dead(q) == False{} : Bool}) ->
  R.Act.is(Dr.St.use(~limits, Dr.Tab.at(t, i), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), i, a0 => Dr.Act.bind{Dr.Bind.op{Fl.Op.whole{a0}}, Dr.St.go(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{}))}), x, env):
  +tb = St.tab.of(Dr.Run.code{Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e}, fs, t, o, x, env, r, n, h)
  +en = T.tab.at(t, x, env, r, tb, i, Cd.Val.tup{q, u, v}, mi)
  +cl = En.ent.clean(Dr.Tab.at(t, i), x, i, env, r, Cd.Val.tup{q, u, v}, en)
  Ac.use.ok(~limits, Dr.Tab.at(t, i), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), i, a0 => Dr.Act.bind{Dr.Bind.op{Fl.Op.whole{a0}}, Dr.St.go(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{}))}, x, env, r, n, h, (Cd.Val.tup{q, u, v}, mi),
    a0 => q0 => Lo.place.use(Dr.Tab.at(t, i), a0, x, i, env, r, Cd.Val.tup{q, u, v}, R.Act.is(Dr.Act.bind{Dr.Bind.op{Fl.Op.whole{a0}}, Dr.St.go(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{}))}, x, env), en, q0,
      F => pF => dF => tF => tup.bind(x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, q, live, cl, a0, F, pF, dF, tF)))

def some.eq(-a: Cd.Val, -b: Cd.Val, e: {Some{a} == Some{b} : Maybe<&2, Cd.Val>}) -> {a == b : Cd.Val}:
  %e : {a == Maybe.default(&2, Cd.Val, _, Cd.Val.nil{}) : Cd.Val}
  {==}

# what the optimizer knows of the name of a: the first component of the pair that the name i
# stands for, whose second component is the name j
def known.of(~limits: Cfg.Limits, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +i: Nat, +j: Nat, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, mi: R.Is(D.Rho.at(r, i), Cd.Val.tup{q, y, z}), +live: {Cd.Quan.is_dead(q) == False{} : Bool},
  eu: {u == y : Cd.Val}, oth: R.Is(D.Rho.at(r, j), z), s2: R.Is(D.Rho.at(r, j), v)) -> R.Act.is(Dr.St.use(~limits, Dr.Tab.at(t, i), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), i, a0 => Dr.Act.bind{Dr.Bind.op{Fl.Op.whole{a0}}, Dr.St.go(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{}))}), x, env):
  +zv = some.eq(z, v, Equal.trans(Maybe<&2, Cd.Val>, Some{z}, D.Rho.at(r, j), Some{v}, Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(r, j), Some{z}, oth), s2))
  tup.hit(~limits, x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, i, q, (%zv : R.Is(D.Rho.at(r, i), Cd.Val.tup{q, u, _}); (%Equal.sym(Cd.Val, u, y, eu) : R.Is(D.Rho.at(r, i), Cd.Val.tup{q, _, z}); mi)), live)

def known.use(~limits: Cfg.Limits, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +i: Nat, +j: Nat, +kb: Nat, ej: {j == kb : Nat}, kn: R.Known(Dr.Node.part{Dr.Sym.nam{i}, True{}, Some{j}}, R.Cx.env(x), env, r, u), s2: R.Is(D.Rho.at(r, kb), v)) ->
  R.Act.is(Dr.St.tup(~limits, Some{Dr.Sym.nam{i}}, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  (+q, k1) = kn
  (+y, k2) = k1
  (+z, k3) = k2
  (mi, k4) = k3
  (live, k5) = k4
  (eu, oth) = k5
  known.of(~limits, x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, i, j, q, y, z, mi, live, eu, oth, (%Equal.sym(Nat, j, kb, ej) : R.Is(D.Rho.at(r, _), v); s2))

# the name s0 of the pair, when the optimizer knows the name of a as the first component of it
def tup.src(~limits: Cfg.Limits, s0: Dr.Sym, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +ia: Nat, +at0: Maybe<&2, Fl.Atom>, +j: Nat, +so: Dr.Sort, +up: Maybe<&2, Nat>, +kb: Nat, ej: {j == kb : Nat},
  li: T.Look.is(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, True{}, Some{j}}, so, up}}, Dr.Atom.sym(e, a), x, env, r, u), s2: R.Is(D.Rho.at(r, kb), v), old: R.Right(Dr.St.named(~limits, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(Bk.Quan.Q1{}, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) ->
  R.Act.is(Dr.St.tup(~limits, Some{s0}, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  match s0:
    case Dr.Sym.nam{+i}:
      (_, l1) = li
      (_, en) = l1
      (_, n1) = en
      (_, n2) = n1
      (kn, _) = n2
      known.use(~limits, x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, i, j, kb, ej, kn, s2)
    case Dr.Sym.imm{+w}:
      old
    case Dr.Sym.con{+y1, +y2}:
      old

def tup.same(~limits: Cfg.Limits, c: Bool, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +ia: Nat, +at0: Maybe<&2, Fl.Atom>, +s0: Dr.Sym, +j: Nat, +so: Dr.Sort, +up: Maybe<&2, Nat>, +kb: Nat, ec: {Nat.is_eq(j, kb) == c : Bool},
  li: T.Look.is(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, True{}, Some{j}}, so, up}}, Dr.Atom.sym(e, a), x, env, r, u), s2: R.Is(D.Rho.at(r, kb), v), old: R.Right(Dr.St.named(~limits, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(Bk.Quan.Q1{}, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) ->
  R.Act.is(Dr.St.tup(~limits, Dr.Pair.whole.if(c, s0), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  match c:
    case True{}:
      tup.src(~limits, s0, x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, ia, at0, j, so, up, kb, Kt.eq.nat(j, kb, ec), li, s2, old)
    case False{}:
      old

# the symbol y of b
def tup.sym(~limits: Cfg.Limits, y: Dr.Sym, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +ia: Nat, +at0: Maybe<&2, Fl.Atom>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s0: Dr.Sym, +j: Nat, li: T.Look.is(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, True{}, Some{j}}, so, up}}, Dr.Atom.sym(e, a), x, env, r, u), s2: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), old: R.Right(Dr.St.named(~limits, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(Bk.Quan.Q1{}, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) ->
  R.Act.is(Dr.St.tup(~limits, Dr.Pair.whole(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, True{}, Some{j}}, so, up}}, y), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  match y:
    case Dr.Sym.nam{+kb}:
      tup.same(~limits, Nat.is_eq(j, kb), x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, ia, at0, s0, j, so, up, kb, {==}, li, s2, old)
    case Dr.Sym.imm{+w}:
      old
    case Dr.Sym.con{+y1, +y2}:
      old

def tup.other(~limits: Cfg.Limits, m: Maybe<&2, Nat>, +y: Dr.Sym, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +ia: Nat, +at0: Maybe<&2, Fl.Atom>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s0: Dr.Sym, li: T.Look.is(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, True{}, m}, so, up}}, Dr.Atom.sym(e, a), x, env, r, u), s2: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), old: R.Right(Dr.St.named(~limits, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(Bk.Quan.Q1{}, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) ->
  R.Act.is(Dr.St.tup(~limits, Dr.Pair.whole(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, True{}, m}, so, up}}, y), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  match m:
    case Some{+j}:
      tup.sym(~limits, y, x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, ia, at0, so, up, s0, j, li, s2, old)
    case None{}:
      old

def tup.first(~limits: Cfg.Limits, fst: Bool, +y: Dr.Sym, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +ia: Nat, +at0: Maybe<&2, Fl.Atom>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s0: Dr.Sym, +m: Maybe<&2, Nat>, li: T.Look.is(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, fst, m}, so, up}}, Dr.Atom.sym(e, a), x, env, r, u), s2: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), old: R.Right(Dr.St.named(~limits, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(Bk.Quan.Q1{}, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) ->
  R.Act.is(Dr.St.tup(~limits, Dr.Pair.whole(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, fst, m}, so, up}}, y), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  match fst:
    case True{}:
      tup.other(~limits, m, y, x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, ia, at0, so, up, s0, li, s2, old)
    case False{}:
      old

def tup.node(~limits: Cfg.Limits, nd: Dr.Node, +y: Dr.Sym, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +ia: Nat, +at0: Maybe<&2, Fl.Atom>, +so: Dr.Sort, +up: Maybe<&2, Nat>, li: T.Look.is(Dr.Look.nam{ia, Dr.Ent{at0, nd, so, up}}, Dr.Atom.sym(e, a), x, env, r, u), s2: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), old: R.Right(Dr.St.named(~limits, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(Bk.Quan.Q1{}, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) -> R.Act.is(Dr.St.tup(~limits, Dr.Pair.whole(Dr.Look.nam{ia, Dr.Ent{at0, nd, so, up}}, y), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  match nd:
    case Dr.Node.part{+s0, +fst, +m}:
      tup.first(~limits, fst, y, x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, ia, at0, so, up, s0, m, li, s2, old)
    case Dr.Node.any{}:
      old
    case Dr.Node.tup{+q0, +a1, +b1}:
      old
    case Dr.Node.row{+as}:
      old
    case Dr.Node.ctor{+k0, +as}:
      old
    case Dr.Node.norm{+a1}:
      old
    case Dr.Node.view{+k0, +as}:
      old
    case Dr.Node.two{+l1, +a1, +b1}:
      old
    case Dr.Node.fun{+d0, +f0, +vs}:
      old
    case Dr.Node.pap{+k0, +d0, +p0}:
      old
    case Dr.Node.exp{+f0, +vs}:
      old
    case Dr.Node.rest{+x0, +i0}:
      old
    case Dr.Node.tail{+x0, +i0, +as}:
      old
    case Dr.Node.open{+i0}:
      old
    case Dr.Node.prim{+p0, +a1, +b1}:
      old
    case Dr.Node.pick{+r0, +a1, +b1, +x0, +y0}:
      old

def tup.ent(~limits: Cfg.Limits, en: Dr.Ent, +ia: Nat, +y: Dr.Sym, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, li: T.Look.is(Dr.Look.nam{ia, en}, Dr.Atom.sym(e, a), x, env, r, u), s2: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), old: R.Right(Dr.St.named(~limits, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(Bk.Quan.Q1{}, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) ->
  R.Act.is(Dr.St.tup(~limits, Dr.Pair.whole(Dr.Look.nam{ia, en}, y), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  match en:
    case Dr.Ent{+at0, +nd, +so, +up}:
      tup.node(~limits, nd, y, x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, ia, at0, so, up, li, s2, old)

# what the optimizer knows of a and b: the look l0 of a, and the symbol y of b
def tup.look(~limits: Cfg.Limits, l0: Dr.Look, +y: Dr.Sym, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, li: T.Look.is(l0, Dr.Atom.sym(e, a), x, env, r, u), s2: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), old: R.Right(Dr.St.named(~limits, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(Bk.Quan.Q1{}, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) ->
  R.Act.is(Dr.St.tup(~limits, Dr.Pair.whole(l0, y), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  match l0:
    case Dr.Look.nam{+ia, +en}:
      tup.ent(~limits, en, ia, y, x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, li, s2, old)
    case Dr.Look.imm{+w}:
      old
    case Dr.Look.con{+a1, +b1}:
      old

# the tup of the quantity q of a and b
def tup.act(~limits: Cfg.Limits, q: Bk.Quan, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{q, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{q, u, v}), gs}} : Cd.Step}, s1: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), u), s2: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, b)), v),
  old: R.Right(Dr.St.named(~limits, Sp.at(Cd.Code.tup{q, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(q, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) -> A.Code.right(~limits, Cd.Code.tup{q, a, b, c2}, e, fs, t, o, cx, x, env):
  match q:
    case Bk.Quan.Q1{}:
      tup.look(~limits, Dr.Tab.look(t, Dr.Atom.sym(e, a)), Dr.Atom.sym(e, b), x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k,
        T.look.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), u, s1), s2, old)
    case Bk.Quan.Q0{}:
      old
    case Bk.Quan.Q2{}:
      old
