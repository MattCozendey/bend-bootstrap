# Drive, tests: a case of a constructor that is known
# ===================================================
#
# The table says which constructor the value is, and what its fields are. No code is needed.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./val_num.bend as Nu
import ./val_fields.bend as F
import ./val_den.bend as Vd
import ./val_imm.bend as Vi
import ./code_sym.bend as Sy
import ./code_step.bend as Sp
import ./code_act.bend as Ac
import ./test_spot.bend as Pl
import ./test_step.bend as Ts
import ../../../Shared/proofs/split.bend as By

# K is at the case of the value v
def Casing(-x: R.Cx, -n: Nat, -v: Cd.Val, -k: List<&2, Word(8n)>, -l: Nat, -h1: Cd.Code, -m1: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>) -> Data:
  {R.Cx.at(x, 1n+n) == Cd.Step.case(v, k, l, h1, m1, xs, gs) : Cd.Step}

def known.ok(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +j: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +ys: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys),
  +w: R.View(v, j, List.length(&2, Dr.Sym, as), ys), +kk: Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.case.known(Sp.at(c, e, fs, t, o), j, as, k, l, h1, m1, e, t), x, env):
  By.bool.of(Sd.Name.is_eq(j, k), same => R.Act.is(Dr.St.case.if(same, Nat.is_eq(List.length(&2, Dr.Sym, as), l), Sp.at(c, e, fs, t, o), h1, m1, e, as, t), x, env), +es => By.bool.of(Nat.is_eq(List.length(&2, Dr.Sym, as), l), full => R.Act.is(Dr.St.case.if(True{}, full, Sp.at(c, e, fs, t, o), h1, m1, e, as, t), x, env), +ef => Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, h1, Dr.Syms.append(e, as), Cd.Val.append(xs, ys), Sy.syms.append(e, as, R.Cx.defs(x), r, xs, ys, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), d), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.next{Cd.State{h1, Cd.Val.append(xs, ys), gs}}, kk, (%Nu.eq.nat(List.length(&2, Dr.Sym, as), l, ef) : {Cd.Step.case(v, k, _, h1, m1, xs, gs) == Cd.Step.next{Cd.State{h1, Cd.Val.append(xs, ys), gs}} : Cd.Step}; Ts.step.hit(v, j, List.length(&2, Dr.Sym, as), ys, k, h1, m1, xs, gs, w, es)))), +ef => Ac.stuck.act(x, env, 1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.step.other(v, j, List.length(&2, Dr.Sym, as), ys, k, l, h1, m1, xs, gs, w, es, ef)))), +es => By.bool.of(Nat.is_eq(List.length(&2, Dr.Sym, as), l), full => R.Act.is(Dr.St.case.if(False{}, full, Sp.at(c, e, fs, t, o), h1, m1, e, as, t), x, env), +ef => Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.step.miss(v, j, List.length(&2, Dr.Sym, as), ys, k, l, h1, m1, xs, gs, w, es))), +ef => Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.step.miss(v, j, List.length(&2, Dr.Sym, as), ys, k, l, h1, m1, xs, gs, w, es)))))

# v is no constructor
def none.ok(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Casing(x, n, v, k, l, h1, m1, xs, gs), +w: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}) -> R.Act.is(Dr.Act.stuck(), x, env):
  Ac.stuck.act(x, env, 1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.case.none(v, k, l, h1, m1, xs, gs, w)))

# The nodes that say what the constructor is
# ------------------------------------------

def syms.length(ss: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -ys: Cd.Val, h: R.Is(D.Syms.den(kd, r, ss), ys)) -> {F.Val.length(ys) == List.length(&2, Dr.Sym, ss) : Nat}:
  match ss:
    case Nil{}:
      K.is.use(Cd.Val.nil{}, z => {F.Val.length(z) == 0n : Nat}, ys, h, {==})
    case Con{+s, +rest}:
      K.con.use(D.Sym.den(kd, r, s), D.Syms.den(kd, r, rest), z => {F.Val.length(z) == 1n+List.length(&2, Dr.Sym, rest) : Nat}, ys, h,
        y => z => a => b => Equal.cong(Nat, Nat, i => 1n+i, F.Val.length(z), List.length(&2, Dr.Sym, rest), syms.length(rest, kd, r, z, b)))

# the constructor j of K with the fields ys, which the symbols as stand for
def view.ctor(+j: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +ys: Cd.Val, d: R.Is(D.Syms.den(kd, r, as), ys), +a: R.True(Ks.Val.are_terms(ys))) -> R.View(D.K.ctor(j, ys), j, List.length(&2, Dr.Sym, as), ys):
  (D.K.row(ys), ({==}, (%syms.length(as, kd, r, ys, d) : R.Is(Cd.Val.fields(_, D.K.row(ys)), ys); F.row.fields(ys, a))))

def ctor.ok(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +j: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, q: R.Is(D.Ctor.den(j, D.Syms.den(R.Cx.defs(x), r, as)), v), kk: Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.case.known(Sp.at(c, e, fs, t, o), j, as, k, l, h1, m1, e, t), x, env):
  K.ctor.use(j, D.Syms.den(R.Cx.defs(x), r, as), w => Casing(x, n, w, k, l, h1, m1, xs, gs) -> R.Act.is(Dr.St.case.known(Sp.at(c, e, fs, t, o), j, as, k, l, h1, m1, e, t), x, env), v, q,
    ys => d => a => +kk => known.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, D.K.ctor(j, ys), j, as, k, l, h1, m1, ys, d, view.ctor(j, as, R.Cx.defs(x), r, ys, d, a), kk))(kk)

def view.ok(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +j: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, q: R.Known(Dr.Node.view{j, as}, R.Cx.env(x), env, r, v), +kk: Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.case.known(Sp.at(c, e, fs, t, o), j, as, k, l, h1, m1, e, t), x, env):
  (+ys, (d, w)) = q
  known.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, ys, d, w, kk)

# a row whose first symbol is a label
def row.use(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -v: Cd.Val, h: R.Is(D.Row.den(Cd.Atom.vals.con(m, n)), v),
  f: @+u: Cd.Val -> @+zs: Cd.Val -> @+a: R.Is(m, u) -> @+b: R.Is(n, zs) -> @+c: R.True(Bool.and(Ks.Val.is_term(u), Ks.Val.are_terms(zs))) -> G(Cd.Val.tup{Bk.Quan.Q1{}, u, D.K.row(zs)})) -> G(v):
  match m n:
    case Some{+u} Some{+zs}:
      K.when.use(Ks.Val.are_terms(Cd.Val.con{u, zs}), _ => Some{D.K.row(Cd.Val.con{u, zs})}, G(v), v, h, c => b => K.is.use(D.K.row(Cd.Val.con{u, zs}), G, v, b, f(u, zs, {==}, {==}, c)))
    case Some{_} None{}:
      K.no.use(G(v), v, h)
    case None{} _:
      K.no.use(G(v), v, h)

def row.ok(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +a: Dr.Sym, +j: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, q: R.Is(D.Row.den(D.Syms.den(R.Cx.defs(x), r, Con{a, as})), v),
  +lb: {Dr.Look.label(Dr.Tab.look(t, a)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, kk: Casing(x, n, v, k, l, h1, m1, xs, gs)) -> R.Act.is(Dr.St.case.known(Sp.at(c, e, fs, t, o), j, as, k, l, h1, m1, e, t), x, env):
  row.use(D.Sym.den(R.Cx.defs(x), r, a), D.Syms.den(R.Cx.defs(x), r, as), w => Casing(x, n, w, k, l, h1, m1, xs, gs) -> R.Act.is(Dr.St.case.known(Sp.at(c, e, fs, t, o), j, as, k, l, h1, m1, e, t), x, env), v, q,
    u => ys => p => d => tt => +kk => known.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, D.K.ctor(j, ys), j, as, k, l, h1, m1, ys, d, view.ctor(j, as, R.Cx.defs(x), r, ys, d, K.and.r(Ks.Val.is_term(u), Ks.Val.are_terms(ys), tt)),
      (%{\{Dr.Look.imm: \{Fl.Val.lab: +k2 => h2 => e2 => K.is.use(Cd.Val.lab{k2}, w2 => {w2 == Cd.Val.lab{j} : Cd.Val}, u, h2, Equal.cong(List<&2, Word(8n)>, Cd.Val, i => Cd.Val.lab{i}, k2, j, K.some.inj(List<&2, Word(8n)>, k2, j, e2))); \{Fl.Val.rfl: h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.opq: h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.tup: _ => _ => _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.ctor: _ => _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.nat: _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.u32: _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.word: _ => _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.odd: _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.fun: _ => _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.exp: _ => _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.nil: h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Fl.Val.con: _ => _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{}}}}}}}}}}}}}}; \{Dr.Look.nam: _ => _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{Dr.Look.con: _ => _ => h2 => e2 => K.none.some(List<&2, Word(8n)>, {u == Cd.Val.lab{j} : Cd.Val}, j, e2); \{}}}} : @l2: Dr.Look -> @h2: T.Look.is(l2, a, x, env, r, u) -> @e2: {Dr.Look.label(l2) == Some{j} : Maybe<&2, List<&2, Word(8n)>>} -> {u == Cd.Val.lab{j} : Cd.Val}}(Dr.Tab.look(t, a), T.look.ok(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), a, u, p), lb) : Casing(x, n, Cd.Val.tup{Bk.Quan.Q1{}, _, D.K.row(ys)}, k, l, h1, m1, xs, gs); kk)))(kk)

# Constants
# ---------

def const.of(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +j: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, hd: R.Is(Some{D.K.ctor(j, ys)}, v), +d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys),
  +a: R.True(Ks.Val.are_terms(ys)), kk: Casing(x, n, v, k, l, h1, m1, xs, gs)) -> R.Act.is(Dr.St.case.known(Sp.at(c, e, fs, t, o), j, as, k, l, h1, m1, e, t), x, env):
  K.is.use(D.K.ctor(j, ys), w => Casing(x, n, w, k, l, h1, m1, xs, gs) -> R.Act.is(Dr.St.case.known(Sp.at(c, e, fs, t, o), j, as, k, l, h1, m1, e, t), x, env), v, hd,
    +kk => known.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, D.K.ctor(j, ys), j, as, k, l, h1, m1, ys, d, view.ctor(j, as, R.Cx.defs(x), r, ys, d, a), kk))(kk)

# the constant u is the value v
def const.ok(+u: Fl.Val, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, hd: R.Is(D.Imm.den(R.Cx.defs(x), u), v), +kk: Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env):
  match u:
    case Fl.Val.ctor{+j, Fl.Val.nil{}}:
      const.of(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, Nil{}, Cd.Val.nil{}, k, l, h1, m1, hd, {==}, {==}, kk)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      K.no.use(R.Act.is(Dr.St.case.view(Fl.Val.view(u), Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env), v, hd)
    case Fl.Val.nat{0n}:
      const.of(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, Nt.Name.zero(), Nil{}, Cd.Val.nil{}, k, l, h1, m1, hd, {==}, {==}, kk)
    case Fl.Val.nat{1n+(+p)}:
      const.of(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, Nt.Name.succ(), [Dr.Sym.imm{Fl.Val.nat{p}}], D.K.one(D.K.nat(p)), k, l, h1, m1, hd, {==}, K.and.i(Ks.Val.is_term(D.K.nat(p)), True{}, Vd.nat.term(p), {==}), kk)
    case Fl.Val.u32{U32{+w}}:
      const.of(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, Nt.Name.u32(), [Dr.Sym.imm{Fl.Val.word{32n, w}}], D.K.one(D.K.word(32n, w)), k, l, h1, m1, hd, {==}, K.and.i(Ks.Val.is_term(D.K.word(32n, w)), True{}, Vd.word.term(32n, w), {==}), kk)
    case Fl.Val.word{0n, _}:
      const.of(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, Pg.Program.name.wnil(), Nil{}, Cd.Val.nil{}, k, l, h1, m1, hd, {==}, {==}, kk)
    case Fl.Val.word{1n+(+p), WCon{+b, +w}}:
      const.of(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, Pg.Program.name.wcon(), [Dr.Sym.imm{Fl.Val.bool(b)}, Dr.Sym.imm{Fl.Val.word{p, w}}], Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(p, w))}, k, l, h1, m1, hd, {==},
        K.and.i(Ks.Val.is_term(D.K.word(p, w)), True{}, Vd.word.term(p, w), {==}), kk)
    case Fl.Val.tup{_, _, _}:
      K.no.use(R.Act.is(Dr.Act.stuck(), x, env), v, hd)
    case Fl.Val.odd{_}:
      K.no.use(R.Act.is(Dr.Act.stuck(), x, env), v, hd)
    case Fl.Val.con{_, _}:
      K.no.use(R.Act.is(Dr.Act.stuck(), x, env), v, hd)
    case Fl.Val.lab{+j}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, S.val.norm(R.Cx.env(x), u, v, S.val.imm(R.Cx.env(x), u, v, hd)))
    case Fl.Val.rfl{}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, S.val.norm(R.Cx.env(x), u, v, S.val.imm(R.Cx.env(x), u, v, hd)))
    case Fl.Val.opq{}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, S.val.norm(R.Cx.env(x), u, v, S.val.imm(R.Cx.env(x), u, v, hd)))
    case Fl.Val.nil{}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, S.val.norm(R.Cx.env(x), u, v, S.val.imm(R.Cx.env(x), u, v, hd)))
    case Fl.Val.fun{+f, +vs}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, S.val.norm(R.Cx.env(x), u, v, S.val.imm(R.Cx.env(x), u, v, hd)))
    case Fl.Val.exp{+f, +vs}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, S.val.norm(R.Cx.env(x), u, v, S.val.imm(R.Cx.env(x), u, v, hd)))
