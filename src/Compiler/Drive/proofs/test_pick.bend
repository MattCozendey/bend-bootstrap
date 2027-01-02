# Drive, tests: the case of a pick
# ================================
#
# The value is one of two, and a test of two numbers says which. The code asks this test
# again, and each way knows the value.

import Base
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./name_num.bend as Nn
import ./name_ops.bend as No
import ./code_kit.bend as K2
import ./code_sym.bend as Sy
import ./code_step.bend as Sp
import ./code_act.bend as Ac
import ./test_ent.bend as En
import ./test_mark.bend as Mk
import ./test_spot.bend as Pl
import ../../../Shared/proofs/split.bend as By

# The numbers of the test
# -----------------------

# the first two of the atoms as have the numbers y and z
def Two(as: List<&2, Fl.Atom>, -env: Fl.Val, -y: Nt.Number, -z: Nt.Number) -> Data:
  match as:
    case Con{a, Con{b, _}}:
      R.P2(No.Num.at(a, env, y), No.Num.at(b, env, z))
    case _:
      Unit

# the number that a symbol stands for is at its atom
def num.stored(+s: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +y: Nt.Number, e: R.Is(D.Sym.den(R.Cx.defs(x), r, s), D.K.num(y)), b: R.True(Dr.Look.is_num(Dr.Tab.look(t, s))), -a: Fl.Atom, g: {Dr.Look.atom(Dr.Tab.look(t, s)) == Dr.Got.ok{[a]} : Dr.Got}) ->
  No.Num.at(a, env, y):
  {\{Tuple: +z => \{Tuple: e2 => g2 => (%Equal.sym(Nt.Number, y, z, S.num.one(y, z, e2)) : No.Num.at(a, env, _); g2); \{}}; \{}} : @h2: Nn.Stored(a, env, D.K.num(y)) -> No.Num.at(a, env, y)}(Nn.look.stored(Dr.Tab.look(t, s), s, x, env, r, D.K.num(y), T.look.ok(t, x, env, r, h, s, D.K.num(y), e), b, a, g))

# the table where the value v of the name i is that of the symbol y
def as.tab(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +d: R.True(Cd.Val.is_data(v)), +y: Dr.Sym, q: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v)) ->
  R.TabOk(Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y))), x, env, r):
  T.tab.set(t, x, env, r, h, i, Dr.Ent.as(e0, Dr.Tab.look(t, y)), v, g, {\{Dr.Look.imm: +u => h2 => En.known.ok(e0, u, x, i, env, r, v, ke, h2, d); \{Dr.Look.nam: _ => \{Dr.Ent: _ => _ => _ => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: c => \{Tuple: b => \{Tuple: k => \{Tuple: _ => \{Tuple: _ => w => (c, (b, (k, (d, (Unit{}, w))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Dr.Look.con: _ => _ => h2 => ke; \{}}}} : @l2: Dr.Look -> @h2: T.Look.is(l2, y, x, env, r, v) -> R.EntOk(Dr.Ent.as(e0, l2), x, i, env, r, v)}(Dr.Tab.look(t, y), T.look.ok(t, x, env, r, h, y, v, q)))

# the test o of the numbers y1 and z1, which are at the atoms of the look gt, says b
def got.ok(gt: Dr.Got, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +rl: Nt.Rel, +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +d: R.True(Cd.Val.is_data(v)), +y: Dr.Sym, +z: Dr.Sym, +m1: Cd.Code, +y1: Nt.Number, +z1: Nt.Number, +b: Bool,
  eb: {Nt.Rel.run(rl, y1, z1) == Some{b} : Maybe<&2, Bool>}, q: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(b, y, z)), v), -ws: Cd.Val, w: T.Got.is(gt, x, env, r, ws), f: @-as: List<&2, Fl.Atom> -> {gt == Dr.Got.ok{as} : Dr.Got} -> Two(as, env, y1, z1)) ->
  R.Act.is(Dr.St.case.pick.got(gt, rl, y, z, Sp.at(c, e, fs, t, o), i, e0, m1), x, env):
  match gt:
    case Dr.Got.ok{Nil{}}:
      Unit{}
    case Dr.Got.ok{[_]}:
      Unit{}
    case Dr.Got.ok{Con{+a, Con{+b0, +as}}}:
      K2.p2.use(No.Num.at(a, env, y1), No.Num.at(b0, env, z1), R.Act.is(Dr.St.case.pick.got(gt, rl, y, z, Sp.at(c, e, fs, t, o), i, e0, m1), x, env), f(Con{a, Con{b0, as}}, {==}),
        ha => +hb => (%Equal.sym(Bool, Fl.Second.is_fine(Nt.Rel.is_two(rl), env, b0), True{}, No.second.fine(Nt.Rel.is_two(rl), env, b0, z1, hb)) : R.Way.is(R.Way.if(_, R.Way.test(Fl.Rel.maybe(rl, Fl.Atom.val(env, a), Fl.Atom.val(env, b0)), env)), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y))))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z)))))); %Equal.sym(Maybe<&2, Bool>, Fl.Rel.maybe(rl, Fl.Atom.val(env, a), Fl.Atom.val(env, b0)), Some{b}, No.rel.is(rl, a, b0, env, y1, z1, b, ha, hb, eb)) : R.Way.is(R.Way.test(_, env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y))))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z)))))); By.bool(b, b2 => @q2: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(b2, y, z)), v) -> R.Way.is(R.Way.pick(b2, env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y))))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z)))))), q2 => Mk.mark.ok(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y)))), x, env, Pl.names.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y))), env, as.tab(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, v, g, e0, ke, d, y, q2))), q2 => Mk.mark.ok(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z)))), x, env, Pl.names.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z))), env, as.tab(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, v, g, e0, ke, d, z, q2))))(q)))
    case Dr.Got.miss{+j}:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), j, w)
    case Dr.Got.no{}:
      Unit{}

# look into the value v, which is one of y and z, and Data
def pick.ok(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +at: Maybe<&2, Fl.Atom>, +a: Dr.Sym, +b0: Dr.Sym, +rl: Nt.Rel, +y: Dr.Sym, +z: Dr.Sym, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, x, i, env, r, v), +m1: Cd.Code) ->
  R.Act.is(Dr.St.emit(Sp.at(c, e, fs, t, o), u => Dr.St.build.num([a, b0], Sp.at(c, e, fs, t, o), w => Dr.St.case.pick.got(Dr.Tab.atoms(t, [a, b0]), rl, y, z, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, m1))), x, env):
  Ac.emit.ok(Sp.at(c, e, fs, t, o), u => Dr.St.build.num([a, b0], Sp.at(c, e, fs, t, o), w => Dr.St.case.pick.got(Dr.Tab.atoms(t, [a, b0]), rl, y, z, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, m1)), x, env, Pl.right(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
    {\{Tuple: +y1 => \{Tuple: +z1 => \{Tuple: +b => \{Tuple: +ea => \{Tuple: +eb => \{Tuple: +er => \{Tuple: +ev => _ => By.bool(Bool.and(Dr.Syms.are_nums([a, b0], t), Dr.Tab.is_short(t)), ok => @f: ({ok == True{} : Bool} -> R.Act.is(Dr.St.case.pick.got(Dr.Tab.atoms(t, [a, b0]), rl, y, z, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, m1), x, env)) -> R.Act.is(Dr.St.build.if(ok, u2 => Dr.St.case.pick.got(Dr.Tab.atoms(t, [a, b0]), rl, y, z, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, m1)), x, env), f => f({==}), f => Unit{})(+nn => got.ok(Dr.Tab.atoms(t, [a, b0]), c, e, fs, t, o, x, env, r, n, xs, gs, sp, rl, i, v, g, Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, ke, En.ent.sorted(Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, x, i, env, r, v, ke), y, z, m1, y1, z1, b, er, ev, Cd.Val.con{D.K.num(y1), Cd.Val.con{D.K.num(z1), Cd.Val.nil{}}}, T.atoms.ok(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), [a, b0], Cd.Val.con{D.K.num(y1), Cd.Val.con{D.K.num(z1), Cd.Val.nil{}}}, Sy.syms.two(a, b0, R.Cx.defs(x), r, D.K.num(y1), D.K.num(z1), ea, eb)), as => e2 => {\{Tuple: +a1 => \{Tuple: +bs => \{Tuple: e3 => \{Tuple: g4 => g2 => (%Equal.sym(List<&2, Fl.Atom>, as, Con{a1, bs}, e3) : Two(_, env, y1, z1); {\{Tuple: +b1 => \{Tuple: +cs => \{Tuple: e22 => \{Tuple: g3 => _ => (%Equal.sym(List<&2, Fl.Atom>, bs, Con{b1, cs}, e22) : Two(Con{a1, _}, env, y1, z1); (num.stored(a, t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y1, ea, K.and.l(Dr.Look.is_num(Dr.Tab.look(t, a)), Dr.Syms.are_nums([b0], t), K.and.l(Dr.Syms.are_nums([a, b0], t), Dr.Tab.is_short(t), nn)), a1, g4), num.stored(b0, t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), z1, eb, K.and.l(Dr.Look.is_num(Dr.Tab.look(t, b0)), True{}, K.and.r(Dr.Look.is_num(Dr.Tab.look(t, a)), Dr.Syms.are_nums([b0], t), K.and.l(Dr.Syms.are_nums([a, b0], t), Dr.Tab.is_short(t), nn))), b1, g3))); \{}}; \{}}; \{}}; \{}} : @q4: Nn.Split(Dr.Tab.look(t, b0), Dr.Tab.atoms(t, Nil{}), bs) -> Two(Con{a1, bs}, env, y1, z1)}(Nn.atoms.split(b0, Nil{}, t, bs, g2))); \{}}; \{}}; \{}}; \{}} : @q5: Nn.Split(Dr.Tab.look(t, a), Dr.Tab.atoms(t, [b0]), as) -> Two(as, env, y1, z1)}(Nn.atoms.split(a, [b0], t, as, e2)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: R.Known(Dr.Node.pick{rl, a, b0, y, z}, R.Cx.env(x), env, r, v) -> R.Act.is(Dr.St.build.num([a, b0], Sp.at(c, e, fs, t, o), u3 => Dr.St.case.pick.got(Dr.Tab.atoms(t, [a, b0]), rl, y, z, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, m1)), x, env)}(En.ent.known(Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, x, i, env, r, v, ke)))
