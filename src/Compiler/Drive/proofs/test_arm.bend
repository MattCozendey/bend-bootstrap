# Drive, tests: the case of a normal form
# =======================================
#
# The code has bound the value as a constructor, and asks for its label and for the number
# of its fields.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./code_sym.bend as Sy
import ./code_step.bend as Sp
import ./code_act.bend as Ac
import ./test_fields.bend as Fd
import ./test_ent.bend as En
import ./test_mark.bend as Mk
import ./test_hit.bend as Hi
import ./test_spot.bend as Pl
import ./test_step.bend as Ts
import ./test_known.bend as Kn
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../Select/proofs/terms.bend as Te

# the values of a constructor are terms
def view.terms(+v: Cd.Val, -k: List<&2, Word(8n)>, +l: Nat, +ys: Cd.Val, w: R.View(v, k, l, ys), c: K1.Yes(Ks.Val.is_clean(v))) -> K1.Yes(Ks.Val.are_terms(ys)):
  Fd.Each.terms(ys, Dr.Sort.any{}, Fd.view.each(v, k, l, ys, Dr.Sort.any{}, w, c, Unit{}))

# the constructor y at the place j0 of the code
def norm.at(+env: Fl.Val, +j0: Nat, +y: Fl.Val, +E: D.Env, +v: Cd.Val, +k: List<&2, Word(8n)>, +vs: Fl.Val, +ys: Cd.Val, p: {Fl.Val.at(env, j0) == Some{y} : Maybe<&2, Fl.Val>}, e1: {Fl.Val.view(y) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}, d: S.Is(E, vs, ys),
  w: R.View(v, k, Fl.Val.length(vs), ys), c: K1.Yes(Ks.Val.is_clean(v))) -> R.Is(D.Vals.den(Fl.Val.at(env, j0), E), D.K.ctor(k, ys)):
  Hi.vals.den(Fl.Val.at(env, j0), y, E, D.K.ctor(k, ys), p, S.view.val(E, y, k, vs, ys, e1, d, view.terms(v, k, Fl.Val.length(vs), ys, w, c)))

# a constructor of more fields than Flow counts has not the few fields that the case takes
def fields.far(r: Maybe<&2, Cd.Val>, +l: Nat, +t0: Cd.Val, few: K1.Yes(Nat.is_lt(l, 16n)), b: {R.K.count(15n, t0) == None{} : Maybe<&2, Nat>}, e: {Cd.Val.fields(l, t0) == r : Maybe<&2, Cd.Val>}) -> {r == None{} : Maybe<&2, Cd.Val>}:
  match r:
    case None{}:
      {==}
    case Some{+zs}:
      K1.some.none(Nat, {r == None{} : Maybe<&2, Cd.Val>}, l, (%S.fields.count(l, 15n, t0, zs, e, K1.lt.le(l, 16n, few)) : {_ == None{} : Maybe<&2, Nat>}; b))

def arm.view(+y: Fl.Val, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: R.no.is_closure(e0), +g: R.Is(D.Rho.at(r, i), v), +j0: Nat, +p: {Fl.Val.at(env, j0) == Some{y} : Maybe<&2, Fl.Val>},
  +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs),
  ny: Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, ys => K1.P3({Fl.Val.view(y) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, R.is.den(x, vs, ys), R.View(v, j, Fl.Val.length(vs), ys))>>>) ->
  R.Way.is(R.Way.view(Fl.Val.view(y), k, l, env), x, env, Dr.St.mark.if(one, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, l)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  (+j, q) = ny
  (+vs, q2) = q
  (+ys, q3) = q2
  (+e1, q4) = q3
  (+d, w_c) = q4
  +t13: Fl.Atom = Fl.Atom.loc{j0}
  -t12 = R.Cx.at(x, 1n+n)
  +t7 = Hi.Hit.rho(r, j, ys)
  +t6 = Sp.at(c, e, fs, t, o)
  +t5 = Fl.Val.append(env, vs)
  +t4 = Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp)
  +t3 = Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))
  +t9 = Dr.Tab.hit.of(Fl.Val.length(vs), t, t13, i, j, e0, t3)
  +t2 = Dr.St.go(t6, m1, e, t)
  -t11 = Dr.St.mark.if(one, t2)
  +t1 = Dr.St.hit(t6, h1, e, t13, i, e0, k, l)
  -t10 = Dr.St.mark.if(one, t1)
  +w = {w_c : Sigma<&2, &2, Cd.Val, t => Sigma<&2, &2, {R.K.view(v) == Some{R.Ctor{j, t}} : Maybe<&2, R.Ctor>}, _ => {Cd.Val.fields(Fl.Val.length(vs), t) == Some{ys} : Maybe<&2, Cd.Val>}>>}
  %Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(y), Some{Fl.View{j, vs}}, e1) : R.Way.is(R.Way.view(_, k, l, env), x, env, t10, t11)
  By.bool.of(Sd.Name.is_eq(j, k), same => R.Way.is(R.Way.hit(same, Te.is_eq.of2(l, vs), env, vs), x, env, t10, t11), +es => By.bool.of(Te.is_eq.of2(l, vs), full => R.Way.is(R.Way.hit(True{}, full, env, vs), x, env, t10, t11), +ef => Mk.mark.ok(one, t1, x, t5, (%Equal.sym(Nat, l, Fl.Val.length(vs), K1.eq.nat(l, Fl.Val.length(vs), ef)) : R.Right(Dr.St.hit(t6, h1, e, t13, i, e0, k, _), x, t5); (%K.name.eq(j, k, es) : R.Right(Dr.St.hit(t6, h1, e, t13, i, e0, _, Fl.Val.length(vs)), x, t5); K1.both(R.TabOk(t9, x, t5, t7), R.Is(D.Syms.den(R.Cx.defs(x), t7, t3), ys), R.Right(Dr.St.hit(t6, h1, e, t13, i, e0, j, Fl.Val.length(vs)), x, t5), Hi.hit.tab(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, v, g, e0, ke, cl, j0, j, vs, ys, d, w, norm.at(env, j0, y, R.Cx.env(x), v, j, vs, ys, p, e1, d, w, En.ent.clean(e0, x, i, env, r, v, ke))), tb => ss => Pl.go(c, e, fs, t, o, x, env, r, n, xs, gs, sp, h1, Dr.Syms.append(e, t3), t9, t5, t7, Hi.hit.grown(r, j, ys), tb, Cd.Val.append(xs, ys), Sy.syms.append(e, t3, R.Cx.defs(x), t7, xs, ys, T.syms.grow(R.Cx.defs(x), r, t7, Hi.hit.grown(r, j, ys), e, xs, t4), ss), (%Ts.step.hit(v, j, Fl.Val.length(vs), ys, j, h1, m1, xs, gs, w, (%Equal.sym(List<&2, Word(8n)>, j, k, K.name.eq(j, k, es)) : K1.Yes(Sd.Name.is_eq(j, _)); es)) : {t12 == _ : Cd.Step}; (%Equal.sym(List<&2, Word(8n)>, j, k, K.name.eq(j, k, es)) : Kn.Casing(x, n, v, _, Fl.Val.length(vs), h1, m1, xs, gs); (%K1.eq.nat(l, Fl.Val.length(vs), ef) : Kn.Casing(x, n, v, k, _, h1, m1, xs, gs); kk)))))))), ef => (1n+n, (%Ts.step.other(v, j, Fl.Val.length(vs), ys, k, l, h1, m1, xs, gs, w, es, K1.not.eq(l, Fl.Val.length(vs), ef)) : {t12 == _ : Cd.Step}; kk))), +es => (+t8 = Ts.step.miss(v, j, Fl.Val.length(vs), ys, k, l, h1, m1, xs, gs, w, es); By.bool.of(Te.is_eq.of2(l, vs), full => R.Way.is(R.Way.hit(False{}, full, env, vs), x, env, t10, t11), ef => Mk.mark.ok(one, t2, x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, t4, (%t8 : {t12 == _ : Cd.Step}; kk))), ef => Mk.mark.ok(one, t2, x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, t4, (%t8 : {t12 == _ : Cd.Step}; kk))))))

def arm.way(+y: Fl.Val, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: R.no.is_closure(e0), +g: R.Is(D.Rho.at(r, i), v), +j0: Nat, +p: {Fl.Val.at(env, j0) == Some{y} : Maybe<&2, Fl.Val>},
  +k: List<&2, Word(8n)>, +l: Nat, +few: K1.Yes(Nat.is_lt(l, 16n)), +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs), ny: R.Norm(y, R.Cx.env(x), v)) ->
  R.Way.is(R.Way.arm(Some{y}, k, l, env), x, env, Dr.St.mark.if(one, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, l)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  match y:
    case Fl.Val.odd{+j}:
      (+t0, q) = ny
      (+a, b) = q
      -t2 = R.Cx.at(x, 1n+n)
      +t1 = Ts.case.view(v, j, t0, k, l, h1, m1, xs, gs, a)
      By.bool.of(Sd.Name.is_eq(j, k), same => R.Way.is(R.Way.hit(same, False{}, env, Fl.Val.nil{}), x, env, Dr.St.mark.if(one, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, l)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))), +es => (1n+n, (%Ts.case.other(Sd.Name.is_eq(j, k), Cd.Val.fields(l, t0), h1, m1, xs, gs, es, fields.far(Cd.Val.fields(l, t0), l, t0, few, b, {==})) : {t2 == _ : Cd.Step}; %t1 : {t2 == _ : Cd.Step}; kk)), es => Mk.mark.ok(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), (%Ts.case.miss(Sd.Name.is_eq(j, k), Cd.Val.fields(l, t0), h1, m1, xs, gs, es) : {t2 == _ : Cd.Step}; %t1 : {t2 == _ : Cd.Step}; kk))))
    case Fl.Val.lab{_}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.rfl{}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.opq{}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.tup{_, _, _}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.ctor{_, _}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.nat{_}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.u32{_}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.word{_, _}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.fun{_, _}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.exp{_, _}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.nil{}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)
    case Fl.Val.con{_, _}:
      arm.view(y, one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, p, k, l, h1, m1, kk, ny)

# ask the normal form at the atom a, which the entry of the name i knows
def arm.ok(+a: Fl.Atom, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +at: Maybe<&2, Fl.Atom>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, Dr.Node.norm{a}, so, up}, x, i, env, r, v), +g: R.Is(D.Rho.at(r, i), v), +k: List<&2, Word(8n)>, +l: Nat, +few: K1.Yes(Nat.is_lt(l, 16n)),
  +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.emit(Sp.at(c, e, fs, t, o), u => Dr.Act.test(Dr.Fork.arm{a, k, l}, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, a, i, Dr.Ent{at, Dr.Node.norm{a}, so, up}, k, l), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), m1)), x, env):
  +t1 = Sp.at(c, e, fs, t, o)
  -t2 = Dr.St.go(t1, m1, e, t)
  Ac.emit.ok(t1, u => Dr.Act.test(Dr.Fork.arm{a, k, l}, Dr.St.hit(t1, h1, e, a, i, Dr.Ent{at, Dr.Node.norm{a}, so, up}, k, l), t2, m1), x, env, Pl.right(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
    {\{Fl.Atom.imm: +w405 => ke2 => q3 => Empty.absurd(R.Act.is(Dr.Act.test(Dr.Fork.arm{Fl.Atom.imm{w405}, k, l}, Dr.St.hit(t1, h1, e, Fl.Atom.imm{w405}, i, Dr.Ent{at, Dr.Node.norm{Fl.Atom.imm{w405}}, so, up}, k, l), t2, m1), x, env), q3); \{Fl.Atom.loc: +j0 => ke2 => \{Tuple: +y => \{Tuple: +p => ny => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, j0), Some{y}, p) : R.Way.is(R.Way.arm(_, k, l, env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.hit(t1, h1, e, Fl.Atom.loc{j0}, i, Dr.Ent{at, Dr.Node.norm{Fl.Atom.loc{j0}}, so, up}, k, l)), Sp.if.is_stuck(m1, c, e, fs, t, o)); arm.way(y, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, Dr.Ent{at, Dr.Node.norm{Fl.Atom.loc{j0}}, so, up}, ke2, {==}, g, j0, p, k, l, few, h1, m1, kk, ny)); \{}}; \{}}; \{}}} : @a2: Fl.Atom -> @+ke2: R.EntOk(Dr.Ent{at, Dr.Node.norm{a2}, so, up}, x, i, env, r, v) -> @q3: R.Known(Dr.Node.norm{a2}, R.Cx.env(x), env, r, v) -> R.Act.is(Dr.Act.test(Dr.Fork.arm{a2, k, l}, Dr.St.hit(t1, h1, e, a2, i, Dr.Ent{at, Dr.Node.norm{a2}, so, up}, k, l), t2, m1), x, env)}(a, ke, En.ent.known(Dr.Ent{at, Dr.Node.norm{a}, so, up}, x, i, env, r, v, ke)))
