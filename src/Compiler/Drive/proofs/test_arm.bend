# Drive, tests: the case of a normal form
# =======================================
#
# The code has bound the value as a constructor, and asks for its label and for the number
# of its fields.

import Base
import ../../shared.bend as Cfg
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
import ./val_num.bend as Nu
import ./code_kit.bend as Ki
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
import ../../../Shared/proofs/nums.bend as Nms

# the values of a constructor are terms
def view.terms(+v: Cd.Val, -k: List<&2, Word(8n)>, +l: Nat, +ys: Cd.Val, w: R.View(v, k, l, ys), c: R.True(Ks.Val.is_clean(v))) -> R.True(Ks.Val.are_terms(ys)):
  Fd.Each.terms(ys, Dr.Sort.any{}, Fd.view.each(v, k, l, ys, Dr.Sort.any{}, w, c, Unit{}))

# the constructor y at the place j0 of the code
def norm.at(+env: Fl.Val, +j0: Nat, +y: Fl.Val, +E: D.Env, +v: Cd.Val, +k: List<&2, Word(8n)>, +vs: Fl.Val, +ys: Cd.Val, p: {Fl.Val.at(env, j0) == Some{y} : Maybe<&2, Fl.Val>}, e1: {Fl.Val.view(y) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}, d: S.Is(E, vs, ys),
  w: R.View(v, k, Fl.Val.length(vs), ys), c: R.True(Ks.Val.is_clean(v))) -> R.Is(D.Vals.den(Fl.Val.at(env, j0), E), D.K.ctor(k, ys)):
  Hi.vals.den(Fl.Val.at(env, j0), y, E, D.K.ctor(k, ys), p, S.view.val(E, y, k, vs, ys, e1, d, view.terms(v, k, Fl.Val.length(vs), ys, w, c)))

# the test finds the label k with as many fields as the case takes
def arm.hit(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +g: R.Is(D.Rho.at(r, i), v), +j0: Nat, +y: Fl.Val, +p: {Fl.Val.at(env, j0) == Some{y} : Maybe<&2, Fl.Val>},
  +k: List<&2, Word(8n)>, +vs: Fl.Val, +ys: Cd.Val, +e1: {Fl.Val.view(y) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}, +d: S.Is(R.Cx.env(x), vs, ys), +w: R.View(v, k, Fl.Val.length(vs), ys), +h1: Cd.Code, +m1: Cd.Code, +es: R.True(Sd.Name.is_eq(k, k)),
  +kk: Kn.Casing(x, n, v, k, Fl.Val.length(vs), h1, m1, xs, gs)) -> R.Right(Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, Fl.Val.length(vs)), x, Fl.Val.append(env, vs)):
  Ki.p2.use(R.TabOk(Dr.Tab.hit.of(Fl.Val.length(vs), t, Fl.Atom.loc{j0}, i, k, e0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), x, Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys)),
    R.Is(D.Syms.den(R.Cx.defs(x), Hi.Hit.rho(r, k, ys), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), ys),
    R.Right(Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, Fl.Val.length(vs)), x, Fl.Val.append(env, vs)),
    Hi.hit.tab(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, v, g, e0, ke, cl, j0, k, vs, ys, d, w, norm.at(env, j0, y, R.Cx.env(x), v, k, vs, ys, p, e1, d, w, En.ent.clean(e0, x, i, env, r, v, ke))),
    tb => ss => Pl.go(c, e, fs, t, o, x, env, r, n, xs, gs, sp, h1, Dr.Syms.append(e, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), Dr.Tab.hit.of(Fl.Val.length(vs), t, Fl.Atom.loc{j0}, i, k, e0, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), Fl.Val.append(env, vs), Hi.Hit.rho(r, k, ys), Hi.hit.grown(r, k, ys), tb,
      Cd.Val.append(xs, ys), Sy.syms.append(e, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t)), R.Cx.defs(x), Hi.Hit.rho(r, k, ys), xs, ys, T.syms.grow(R.Cx.defs(x), r, Hi.Hit.rho(r, k, ys), Hi.hit.grown(r, k, ys), e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp)), ss),
      Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, Fl.Val.length(vs), h1, m1, xs, gs), Cd.Step.next{Cd.State{h1, Cd.Val.append(xs, ys), gs}}, kk, Ts.step.hit(v, k, Fl.Val.length(vs), ys, k, h1, m1, xs, gs, w, es))))

# The three ways of the test
# --------------------------

# the label that K looks for is that of the constructor
def same.casing(+x: R.Cx, +n: Nat, +v: Cd.Val, +k: List<&2, Word(8n)>, +l: Nat, +l2: Nat, +h1: Cd.Code, +m1: Cd.Code, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, e: R.True(Nat.is_eq(l, l2)), kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) -> Kn.Casing(x, n, v, k, l2, h1, m1, xs, gs):
  %Nu.eq.nat(l, l2, e) : Kn.Casing(x, n, v, k, _, h1, m1, xs, gs)
  kk

def not.eq(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a1 1n+b1:
      not.eq(a1, b1, h)

# one: only one of the ways goes on. e0 is the entry of the name i, whose value v is the constructor y with the label j
def arm.if(same: Bool, full: Bool, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +g: R.Is(D.Rho.at(r, i), v), +j0: Nat, +y: Fl.Val,
  +p: {Fl.Val.at(env, j0) == Some{y} : Maybe<&2, Fl.Val>}, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +l: Nat, +vs: Fl.Val, +ys: Cd.Val, +e1: {Fl.Val.view(y) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, +d: S.Is(R.Cx.env(x), vs, ys),
  +w: R.View(v, j, Fl.Val.length(vs), ys), +h1: Cd.Code, +m1: Cd.Code, +es: {Sd.Name.is_eq(j, k) == same : Bool}, +ef: {Nat.is_eq(l, Fl.Val.length(vs)) == full : Bool}, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Way.is(R.Way.hit(same, full, env, vs), x, env, Dr.St.mark.if(one, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, l)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  match same full:
    case True{} True{}:
      Mk.mark.ok(one, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, l), x, Fl.Val.append(env, vs),
        (%Equal.sym(Nat, l, Fl.Val.length(vs), Nu.eq.nat(l, Fl.Val.length(vs), ef)) : R.Right(Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, _), x, Fl.Val.append(env, vs));
          (%K.name.eq(j, k, es) : R.Right(Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, _, Fl.Val.length(vs)), x, Fl.Val.append(env, vs));
            arm.hit(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, y, p, j, vs, ys, e1, d, w, h1, m1, (%Equal.sym(List<&2, Word(8n)>, j, k, K.name.eq(j, k, es)) : R.True(Sd.Name.is_eq(j, _)); es),
              (%Equal.sym(List<&2, Word(8n)>, j, k, K.name.eq(j, k, es)) : Kn.Casing(x, n, v, _, Fl.Val.length(vs), h1, m1, xs, gs); same.casing(x, n, v, k, l, Fl.Val.length(vs), h1, m1, xs, gs, ef, kk))))))
    case True{} False{}:
      (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.step.other(v, j, Fl.Val.length(vs), ys, k, l, h1, m1, xs, gs, w, es, not.eq(l, Fl.Val.length(vs), ef))))
    case False{} _:
      Mk.mark.ok(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
        Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.step.miss(v, j, Fl.Val.length(vs), ys, k, l, h1, m1, xs, gs, w, es))))

# a constructor of more fields than Flow counts has not the few fields that the case takes
def fields.far(r: Maybe<&2, Cd.Val>, +l: Nat, +t0: Cd.Val, few: R.True(Nat.is_lt(l, Nms.n16())), b: {R.K.count(15n, t0) == None{} : Maybe<&2, Nat>}, e: {Cd.Val.fields(l, t0) == r : Maybe<&2, Cd.Val>}) -> {r == None{} : Maybe<&2, Cd.Val>}:
  match r:
    case None{}:
      {==}
    case Some{+zs}:
      K.some.none(Nat, {Some{zs} == None{} : Maybe<&2, Cd.Val>}, l, Equal.trans(Maybe<&2, Nat>, Some{l}, R.K.count(15n, t0), None{}, Equal.sym(Maybe<&2, Nat>, R.K.count(15n, t0), Some{l}, S.fields.count(l, 15n, t0, zs, e, Ki.lt.le(l, Nms.n16(), few))), b))

def arm.odd(same: Bool, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +l: Nat, +t0: Cd.Val, +few: R.True(Nat.is_lt(l, Nms.n16())), +a: {R.K.view(v) == Some{R.Ctor{j, t0}} : Maybe<&2, R.Ctor>},
  +b: {R.K.count(15n, t0) == None{} : Maybe<&2, Nat>}, +h1: Cd.Code, +m1: Cd.Code, -hh: Dr.St, +es: {Sd.Name.is_eq(j, k) == same : Bool}, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Way.is(R.Way.hit(same, False{}, env, Fl.Val.nil{}), x, env, hh, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  match same:
    case True{}:
      (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.stuck{}, kk,
        Equal.trans(Cd.Step, Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(l, t0), h1, m1, xs, gs), Cd.Step.stuck{}, Ts.case.view(v, j, t0, k, l, h1, m1, xs, gs, a),
          Ts.case.other(Sd.Name.is_eq(j, k), Cd.Val.fields(l, t0), h1, m1, xs, gs, es, fields.far(Cd.Val.fields(l, t0), l, t0, few, b, {==})))))
    case False{}:
      Mk.mark.ok(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
        Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk,
          Equal.trans(Cd.Step, Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(l, t0), h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, Ts.case.view(v, j, t0, k, l, h1, m1, xs, gs, a),
            Ts.case.miss(Sd.Name.is_eq(j, k), Cd.Val.fields(l, t0), h1, m1, xs, gs, es)))))

def arm.view(+y: Fl.Val, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +g: R.Is(D.Rho.at(r, i), v), +j0: Nat, +p: {Fl.Val.at(env, j0) == Some{y} : Maybe<&2, Fl.Val>},
  +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs),
  ny: Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, ys => R.P3({Fl.Val.view(y) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, R.Is(D.Val.den(R.Cx.env(x), vs), ys), R.View(v, j, Fl.Val.length(vs), ys))>>>) ->
  R.Way.is(R.Way.view(Fl.Val.view(y), k, l, env), x, env, Dr.St.mark.if(one, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, l)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  (+j, q) = ny
  (+vs, q2) = q
  (+ys, q3) = q2
  (+e1, q4) = q3
  (d, w) = q4
  %Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(y), Some{Fl.View{j, vs}}, e1) : R.Way.is(R.Way.view(_, k, l, env), x, env, Dr.St.mark.if(one, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, l)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)))
  arm.if(Sd.Name.is_eq(j, k), Nat.is_eq(l, Fl.Val.length(vs)), one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, e0, ke, cl, g, j0, y, p, j, k, l, vs, ys, e1, d, w, h1, m1, {==}, {==}, kk)

def arm.way(+y: Fl.Val, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +g: R.Is(D.Rho.at(r, i), v), +j0: Nat, +p: {Fl.Val.at(env, j0) == Some{y} : Maybe<&2, Fl.Val>},
  +k: List<&2, Word(8n)>, +l: Nat, +few: R.True(Nat.is_lt(l, Nms.n16())), +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs), ny: R.Norm(y, R.Cx.env(x), v)) ->
  R.Way.is(R.Way.arm(Some{y}, k, l, env), x, env, Dr.St.mark.if(one, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, l)), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  match y:
    case Fl.Val.odd{+j}:
      (+t0, q) = ny
      (a, b) = q
      arm.odd(Sd.Name.is_eq(j, k), one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, k, l, t0, few, a, b, h1, m1, Dr.St.mark.if(one, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, e0, k, l)), {==}, kk)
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

# The act
# -------

def arm.act(a: Fl.Atom, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +at: Maybe<&2, Fl.Atom>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, Dr.Node.norm{a}, so, up}, x, i, env, r, v), +g: R.Is(D.Rho.at(r, i), v), +k: List<&2, Word(8n)>, +l: Nat, +few: R.True(Nat.is_lt(l, Nms.n16())),
  +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs), q: R.Known(Dr.Node.norm{a}, R.Cx.env(x), env, r, v)) ->
  R.Act.is(Dr.Act.test(Dr.Fork.arm{a, k, l}, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, a, i, Dr.Ent{at, Dr.Node.norm{a}, so, up}, k, l), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), m1), x, env):
  match a:
    case Fl.Atom.imm{+u}:
      Empty.absurd(R.Act.is(Dr.Act.test(Dr.Fork.arm{Fl.Atom.imm{u}, k, l}, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.imm{u}, i, Dr.Ent{at, Dr.Node.norm{Fl.Atom.imm{u}}, so, up}, k, l), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), m1), x, env), q)
    case Fl.Atom.loc{+j0}:
      (+y, q2) = q
      (+p, ny) = q2
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, j0), Some{y}, p) : R.Way.is(R.Way.arm(_, k, l, env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, Fl.Atom.loc{j0}, i, Dr.Ent{at, Dr.Node.norm{Fl.Atom.loc{j0}}, so, up}, k, l)),
        Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)))
      arm.way(y, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, Dr.Ent{at, Dr.Node.norm{Fl.Atom.loc{j0}}, so, up}, ke, {==}, g, j0, p, k, l, few, h1, m1, kk, ny)

# ask the normal form at the atom a, which the entry of the name i knows
def arm.ok(~limits: Cfg.Limits, +a: Fl.Atom, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +at: Maybe<&2, Fl.Atom>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, Dr.Node.norm{a}, so, up}, x, i, env, r, v), +g: R.Is(D.Rho.at(r, i), v), +k: List<&2, Word(8n)>, +l: Nat, +few: R.True(Nat.is_lt(l, Nms.n16())),
  +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.emit(~limits, Sp.at(c, e, fs, t, o), u => Dr.Act.test(Dr.Fork.arm{a, k, l}, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, a, i, Dr.Ent{at, Dr.Node.norm{a}, so, up}, k, l), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), m1)), x, env):
  Ac.emit.ok(~limits, Sp.at(c, e, fs, t, o), u => Dr.Act.test(Dr.Fork.arm{a, k, l}, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, a, i, Dr.Ent{at, Dr.Node.norm{a}, so, up}, k, l), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), m1), x, env, Pl.right(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
    arm.act(a, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, at, so, up, ke, g, k, l, few, h1, m1, kk, En.ent.known(Dr.Ent{at, Dr.Node.norm{a}, so, up}, x, i, env, r, v, ke)))
