# Drive, codes: a pair of the components of a pair that the optimizer knows
# =======================================================================
#
# tup of the quantity Q1 of the first component of a pair and of its second one: the program
# makes the pair of the quantity Q1 of the components of that pair.

import Base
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
import ./val_view.bend as Vv
import ../../../Shared/proofs/split.bend as By

# The value
# ---------

# v, of the quantity p when it is a pair
def Requan(p: Bk.Quan, v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{_, a, b}:
      Cd.Val.tup{p, a, b}
    case v0:
      v0

# a pair of the quantity p is the one of the quantity q, of the quantity p
def pair.requan(+p: Bk.Quan, +q: Bk.Quan, x: Maybe<&2, Cd.Val>, y: Maybe<&2, Cd.Val>) -> {D.Pair.den(p, x, y) == D.Val.map(D.Pair.den(q, x, y), w => Requan(p, w)) : Maybe<&2, Cd.Val>}:
  match x y:
    case Some{+a} Some{+b}:
      By.bool(Bool.and(Ks.Val.is_term(a), Ks.Val.is_term(b)), c => {D.Maybe.when(c, u => Some{Cd.Val.tup{p, a, b}}) == D.Val.map(D.Maybe.when(c, u => Some{Cd.Val.tup{q, a, b}}), w2 => Requan(p, w2)) : Maybe<&2, Cd.Val>}, {==}, {==})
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

def other.q1(+v: Fl.Val, +E: D.Env, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, h: V.Two.is(Fl.View.two(Fl.Val.view(v)), E, Cd.Val.tup{q, y, z}), d: V.Is(E, v, Cd.Val.tup{q, y, z})) -> V.Is(E, v, Cd.Val.tup{Bk.Quan.Q1{}, y, z}):
  %{\{Some: \{Fl.View: _ => _ => \{Tuple: +y2 => \{Tuple: +z2 => \{Tuple: _ => \{Tuple: _ => e => tup.quan(q, y, z, Bk.Quan.Q1{}, y2, z2, e); \{}}; \{}}; \{}}; \{}}; \{}}; \{None: h4 => K.ft({q == Bk.Quan.Q1{} : Bk.Quan}, h4); \{}}} : @w2: Maybe<&2, Fl.View> -> @h4: V.Two.is(Fl.View.two(w2), E, Cd.Val.tup{q, y, z}) -> {q == Bk.Quan.Q1{} : Bk.Quan}}(Fl.Val.view(v), h) : V.Is(E, v, Cd.Val.tup{_, y, z})
  d

# the pair of a pair that is no pair of the quantity Q0 stands for its pair of the quantity Q1
def requan.q1(+E: D.Env, +p: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, d: V.Is(E, Fl.Val.tup{p, a, b}, Cd.Val.tup{q, y, z})) -> V.Is(E, Fl.Val.tup{Bk.Quan.Q1{}, a, b}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}):
  %Equal.sym(Maybe<&2, Cd.Val>, D.Pair.den(Bk.Quan.Q1{}, D.Val.den(E, a), D.Val.den(E, b)), D.Val.map(D.Pair.den(p, D.Val.den(E, a), D.Val.den(E, b)), w => Requan(Bk.Quan.Q1{}, w)), pair.requan(Bk.Quan.Q1{}, p, D.Val.den(E, a), D.Val.den(E, b))) :
    {_ == Some{Cd.Val.tup{Bk.Quan.Q1{}, y, z}} : Maybe<&2, Cd.Val>}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Pair.den(p, D.Val.den(E, a), D.Val.den(E, b)), Some{Cd.Val.tup{q, y, z}}, d) : {D.Val.map(_, w => Requan(Bk.Quan.Q1{}, w)) == Some{Cd.Val.tup{Bk.Quan.Q1{}, y, z}} : Maybe<&2, Cd.Val>}
  {==}

# what Flow's whole of a value of the pair of the quantity q of y and z stands for
def whole.den(v: Fl.Val, +E: D.Env, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, +d: V.Is(E, v, Cd.Val.tup{q, y, z}), live: {Cd.Quan.is_dead(q) == False{} : Bool}) -> V.Is(E, Fl.Val.whole(v), Cd.Val.tup{Bk.Quan.Q1{}, y, z}):
  match v:
    case Fl.Val.tup{Bk.Quan.Q2{}, +a, +b}:
      requan.q1(E, Bk.Quan.Q2{}, a, b, q, y, z, d)
    case Fl.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      requan.q1(E, Bk.Quan.Q1{}, a, b, q, y, z, d)
    case Fl.Val.tup{Bk.Quan.Q0{}, +a, +b}:
      {\{Tuple: +y2 => \{Tuple: +z2 => \{Tuple: _ => \{Tuple: _ => e => K.ft(V.Is(E, Fl.Val.tup{Bk.Quan.Q0{}, a, b}, Cd.Val.tup{Bk.Quan.Q1{}, y, z}), (%tup.quan(q, y, z, Bk.Quan.Q0{}, y2, z2, e) : {Cd.Quan.is_dead(_) == False{} : Bool}; live)); \{}}; \{}}; \{}}; \{}} : @h4: V.Two.is(Some{Fl.Two{Bk.Quan.Q0{}, a, b}}, E, Cd.Val.tup{q, y, z}) -> V.Is(E, Fl.Val.tup{Bk.Quan.Q0{}, a, b}, Cd.Val.tup{Bk.Quan.Q1{}, y, z})}(V.val.two(E, Fl.Val.tup{Bk.Quan.Q0{}, a, b}, Cd.Val.tup{q, y, z}, d))
    case Fl.Val.lab{+k}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.rfl{}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.opq{}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.ctor{+k, +vs}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.nat{+n}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.u32{+x}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.word{+n, +w}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.odd{+k}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.fun{+f, +vs}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.exp{+f, +vs}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.nil{}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)
    case Fl.Val.con{+a, +b}:
      other.q1(v, E, q, y, z, V.val.two(E, v, Cd.Val.tup{q, y, z}, d), d)

def nat.eq(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 1n+(+a1) 1n+(+b1):
      Equal.cong(Nat, Nat, z => 1n+z, a1, b1, nat.eq(a1, b1, h))
    case 0n 1n+(+b1):
      K.ff({0n == 1n+b1 : Nat}, h)
    case 1n+(+a1) 0n:
      K.ff({1n+a1 == 0n : Nat}, h)

# the name s0 of the pair, when the optimizer knows the name of a as the first component of it
def tup.src(s0: Dr.Sym, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, +ia: Nat, +at0: Maybe<&2, Fl.Atom>, +j: Nat, +so: Dr.Sort, +up: Maybe<&2, Nat>, +kb: Nat, ej: {j == kb : Nat},
  li: T.Look.is(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, True{}, Some{j}}, so, up}}, Dr.Atom.sym(e, a), x, env, r, u), s2: R.Is(D.Rho.at(r, kb), v), old: R.Right(Dr.St.named(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(Bk.Quan.Q1{}, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) ->
  R.Act.is(Dr.St.tup(Some{s0}, Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  match s0:
    case Dr.Sym.nam{+i}:
      (_, l1) = li
      (_, en) = l1
      (_, n1) = en
      (_, n2) = n1
      (kn, _) = n2
      (+q, k1) = kn
      (+y, k2) = k1
      (+z, k3) = k2
      (+mi, k4) = k3
      (live, k5) = k4
      (+eu, oth) = k5
      +zv = {(%Equal.trans(Maybe<&2, Cd.Val>, Some{z}, D.Rho.at(r, j), Some{v}, Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(r, j), Some{z}, oth), (%Equal.sym(Nat, j, kb, ej) : R.Is(D.Rho.at(r, _), v); s2)) : {z == Maybe.default(&2, Cd.Val, _, Cd.Val.nil{}) : Cd.Val}; {==}) : {z == v : Cd.Val}}
      +tb = St.tab.of(Dr.Run.code{Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e}, fs, t, o, x, env, r, n, h)
      +en2 = T.tab.at(t, x, env, r, tb, i, Cd.Val.tup{q, u, v}, (%zv : R.Is(D.Rho.at(r, i), Cd.Val.tup{q, u, _}); (%Equal.sym(Cd.Val, u, y, eu) : R.Is(D.Rho.at(r, i), Cd.Val.tup{q, _, z}); mi)))
      +cl = En.ent.clean(Dr.Tab.at(t, i), x, i, env, r, Cd.Val.tup{q, u, v}, en2)
      Ac.use.ok(Dr.Tab.at(t, i), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), i, a02 => Dr.Act.bind{Dr.Bind.op{Fl.Op.whole{a02}}, Dr.St.go(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{}))}, x, env, r, n, h, (Cd.Val.tup{q, u, v}, (%zv : R.Is(D.Rho.at(r, i), Cd.Val.tup{q, u, _}); (%Equal.sym(Cd.Val, u, y, eu) : R.Is(D.Rho.at(r, i), Cd.Val.tup{q, _, z}); mi))), +a02 => q0 => Lo.place.use(Dr.Tab.at(t, i), a02, x, i, env, r, Cd.Val.tup{q, u, v}, R.Act.is(Dr.Act.bind{Dr.Bind.op{Fl.Op.whole{a02}}, Dr.St.go(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{}))}, x, env), en2, q0, F => +pF => dF => tF => (+tb2 = St.tab.of(Dr.Run.code{Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e}, fs, t, o, x, env, r, n, h); +w = {Cd.Val.tup{Bk.Quan.Q1{}, u, v} : Cd.Val}; +rw = D.Rho.snoc(r, Some{w}); +g = Na.grown.snoc(r, Some{w}); ((%{(%Equal.sym(Bool, Fl.Atom.is_term(env, a02), True{}, Lo.atom.fine(env, a02, F, pF, tF)) : {R.Ran.ok{Fl.Val.snoc(env, Fl.Val.whole(F))} == R.Ran.step(Fl.State.step.if(_, Nil{}, Fl.State{Fl.Code.op{Fl.Op.whole{a02}, Fl.Code.stuck{}}, env, Nil{}})) : R.Ran}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a02), Some{F}, pF) : {R.Ran.ok{Fl.Val.snoc(env, Fl.Val.whole(F))} == R.Ran.step(Fl.Step.with(Maybe.map(&2, Fl.Val, Fl.Val, v2 => Fl.Val.whole(v2), _), v2 => Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, v2), Nil{}}})) : R.Ran}; {==}) : {R.Ran.ok{Fl.Val.snoc(env, Fl.Val.whole(F))} == R.Bind.ran(Dr.Bind.op{Fl.Op.whole{a02}}, env) : R.Ran}} : R.Ran.is(_, x, Dr.St.go(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{}))); St.go.next(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}), Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.any{}, None{}), Fl.Val.snoc(env, Fl.Val.whole(F)), rw, g, Tw.new.ok(t, x, env, r, tb2, Dr.Sort.any{}, Fl.Val.whole(F), w, whole.den(F, R.Cx.env(x), q, u, v, dF, live), cl, Unit{}), gs, p, Cd.Val.snoc(xs, w), Sy.syms.snoc(e, Dr.Sym.nam{Dr.Tab.names(t)}, R.Cx.defs(x), rw, xs, w, T.syms.grow(R.Cx.defs(x), r, rw, g, e, xs, l), Tw.new.den(t, x, env, r, tb2, w)), k)), Ru.ever.none(x)))))
    case Dr.Sym.imm{_}:
      old
    case Dr.Sym.con{_, _}:
      old

# what the optimizer knows of a and b: the look l0 of a, and the symbol y of b
def tup.look(l0: Dr.Look, +y: Dr.Sym, +x: R.Cx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{Bk.Quan.Q1{}, u, v}), gs}} : Cd.Step}, li: T.Look.is(l0, Dr.Atom.sym(e, a), x, env, r, u), s2: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), +old: R.Right(Dr.St.named(Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(Bk.Quan.Q1{}, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) ->
  R.Act.is(Dr.St.tup(Dr.Pair.whole(l0, y), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env):
  match l0:
    case Dr.Look.nam{+ia, +en}:
      match en:
        case Dr.Ent{+at0, +nd, +so, +up}:
          match nd:
            case Dr.Node.part{+s0, +fst, +m}:
              By.bool(fst, fst2 => @li3: T.Look.is(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, fst2, m}, so, up}}, Dr.Atom.sym(e, a), x, env, r, u) -> R.Act.is(Dr.St.tup(Dr.Pair.whole(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, fst2, m}, so, up}}, y), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env), li3 => By.maybe(Nat, m, m2 => @li2: T.Look.is(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, True{}, m2}, so, up}}, Dr.Atom.sym(e, a), x, env, r, u) -> R.Act.is(Dr.St.tup(Dr.Pair.whole(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, True{}, m2}, so, up}}, y), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env), li2 => old, +j => li2 => {\{Dr.Sym.nam: +kb => s22 => By.bool.of(Nat.is_eq(j, kb), c => R.Act.is(Dr.St.tup(Dr.Pair.whole.if(c, s0), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env), ec => tup.src(s0, x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, ia, at0, j, so, up, kb, nat.eq(j, kb, ec), li2, s22, old), ec => old); \{Dr.Sym.imm: _ => s22 => old; \{Dr.Sym.con: _ => _ => s22 => old; \{}}}} : @y2: Dr.Sym -> @s22: R.Is(D.Sym.den(R.Cx.defs(x), r, y2), v) -> R.Act.is(Dr.St.tup(Dr.Pair.whole(Dr.Look.nam{ia, Dr.Ent{at0, Dr.Node.part{s0, True{}, Some{j}}, so, up}}, y2), Sp.at(Cd.Code.tup{Bk.Quan.Q1{}, a, b, c2}, e, fs, t, o), a, b, c2, e), x, env)}(y, s2))(li3), li3 => old)(li)
            case Dr.Node.any{}:
              old
            case Dr.Node.tup{_, _, _}:
              old
            case Dr.Node.row{_}:
              old
            case Dr.Node.ctor{_, _}:
              old
            case Dr.Node.norm{_}:
              old
            case Dr.Node.view{_, _}:
              old
            case Dr.Node.two{_, _, _}:
              old
            case Dr.Node.fun{_, _, _}:
              old
            case Dr.Node.pap{_, _, _}:
              old
            case Dr.Node.exp{_, _}:
              old
            case Dr.Node.rest{_, _}:
              old
            case Dr.Node.tail{_, _, _}:
              old
            case Dr.Node.open{_}:
              old
            case Dr.Node.prim{_, _, _}:
              old
            case Dr.Node.pick{_, _, _, _, _}:
              old
    case Dr.Look.imm{_}:
      old
    case Dr.Look.con{_, _}:
      old

# the tup of the quantity q of a and b
def tup.act(q: Bk.Quan, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{q, a, b, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +l: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +u: Cd.Val, +v: Cd.Val,
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{q, u, v}), gs}} : Cd.Step}, s1: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), u), s2: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, b)), v),
  old: R.Right(Dr.St.named(Sp.at(Cd.Code.tup{q, a, b, c2}, e, fs, t, o), c2, e, Dr.Pair.named(q, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b))), x, env)) -> A.Code.right(Cd.Code.tup{q, a, b, c2}, e, fs, t, o, cx, x, env):
  match q:
    case Bk.Quan.Q1{}:
      tup.look(Dr.Tab.look(t, Dr.Atom.sym(e, a)), Dr.Atom.sym(e, b), x, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k,
        T.look.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.tup{q, a, b, c2}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), u, s1), s2, old)
    case Bk.Quan.Q0{}:
      old
    case Bk.Quan.Q2{}:
      old
