# Drive, tests: the case of a pick
# ================================
#
# The value is one of two, and a test of two numbers says which. The code asks this test
# again, and each way knows the value.

import Base
import ../../shared.bend as Cfg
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

# The numbers of the test
# -----------------------

# the first two of the atoms as have the numbers y and z
def Two(as: List<&2, Fl.Atom>, -env: Fl.Val, -y: Nt.Number, -z: Nt.Number) -> Data:
  match as:
    case Con{a, Con{b, _}}:
      R.P2(No.Num.at(a, env, y), No.Num.at(b, env, z))
    case _:
      Unit

def num.same(+y: Nt.Number, -a: Fl.Atom, -env: Fl.Val, h: Nn.Stored(a, env, D.K.num(y))) -> No.Num.at(a, env, y):
  (+z, q) = h
  (e, g) = q
  %Equal.sym(Nt.Number, y, z, S.num.one(y, z, e)) : No.Num.at(a, env, _)
  g

# the number that a symbol stands for is at its atom
def num.stored(+s: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +y: Nt.Number, e: R.Is(D.Sym.den(R.Cx.defs(x), r, s), D.K.num(y)), b: R.True(Dr.Look.is_num(Dr.Tab.look(t, s))), -a: Fl.Atom, g: {Dr.Look.atom(Dr.Tab.look(t, s)) == Dr.Got.ok{[a]} : Dr.Got}) ->
  No.Num.at(a, env, y):
  num.same(y, a, env, Nn.look.stored(Dr.Tab.look(t, s), s, x, env, r, D.K.num(y), T.look.ok(t, x, env, r, h, s, D.K.num(y), e), b, a, g))

def two.second(+b: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +y: Nt.Number, +z: Nt.Number, eb: R.Is(D.Sym.den(R.Cx.defs(x), r, b), D.K.num(z)), nb: R.True(Dr.Look.is_num(Dr.Tab.look(t, b))),
  -a1: Fl.Atom, fa: No.Num.at(a1, env, y), -bs: List<&2, Fl.Atom>, q: Nn.Split(Dr.Tab.look(t, b), Dr.Tab.atoms(t, Nil{}), bs)) -> Two(Con{a1, bs}, env, y, z):
  (+b1, q1) = q
  (+cs, q2) = q1
  (e, q3) = q2
  (g, _) = q3
  %Equal.sym(List<&2, Fl.Atom>, bs, Con{b1, cs}, e) : Two(Con{a1, _}, env, y, z)
  (fa, num.stored(b, t, x, env, r, h, z, eb, nb, b1, g))

def two.first(+a: Dr.Sym, +b: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +y: Nt.Number, +z: Nt.Number, ea: R.Is(D.Sym.den(R.Cx.defs(x), r, a), D.K.num(y)), eb: R.Is(D.Sym.den(R.Cx.defs(x), r, b), D.K.num(z)),
  +n: R.True(Dr.Syms.are_nums([a, b], t)), -as: List<&2, Fl.Atom>, q: Nn.Split(Dr.Tab.look(t, a), Dr.Tab.atoms(t, [b]), as)) -> Two(as, env, y, z):
  (+a1, q1) = q
  (+bs, q2) = q1
  (e, q3) = q2
  (g, g2) = q3
  %Equal.sym(List<&2, Fl.Atom>, as, Con{a1, bs}, e) : Two(_, env, y, z)
  two.second(b, t, x, env, r, h, y, z, eb, K.and.l(Dr.Look.is_num(Dr.Tab.look(t, b)), True{}, K.and.r(Dr.Look.is_num(Dr.Tab.look(t, a)), Dr.Syms.are_nums([b], t), n)), a1,
    num.stored(a, t, x, env, r, h, y, ea, K.and.l(Dr.Look.is_num(Dr.Tab.look(t, a)), Dr.Syms.are_nums([b], t), n), a1, g), bs, Nn.atoms.split(b, Nil{}, t, bs, g2))

# the numbers of the test are at the atoms that the table gives
def two.stored(+a: Dr.Sym, +b: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +y: Nt.Number, +z: Nt.Number, ea: R.Is(D.Sym.den(R.Cx.defs(x), r, a), D.K.num(y)), eb: R.Is(D.Sym.den(R.Cx.defs(x), r, b), D.K.num(z)),
  +n: R.True(Dr.Syms.are_nums([a, b], t)), -as: List<&2, Fl.Atom>, g: {Dr.Tab.atoms(t, [a, b]) == Dr.Got.ok{as} : Dr.Got}) -> Two(as, env, y, z):
  two.first(a, b, t, x, env, r, h, y, z, ea, eb, n, as, Nn.atoms.split(a, [b], t, as, g))

# The value is known
# ------------------

# the entry e of the value v, which the symbol of the look l stands for too
def as.ok(l: Dr.Look, -s: Dr.Sym, +e: Dr.Ent, +x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: T.Look.is(l, s, x, env, r, v), ke: R.EntOk(e, x, i, env, r, v), d: R.True(Cd.Val.is_data(v))) -> R.EntOk(Dr.Ent.as(e, l), x, i, env, r, v):
  match l:
    case Dr.Look.imm{+u}:
      En.known.ok(e, u, x, i, env, r, v, ke, h, d)
    case Dr.Look.nam{_, Dr.Ent{_, _, _, _}}:
      match h:
        case (_, (_, (c, (b, (k, (_, (_, w))))))):
          (c, (b, (k, (d, (Unit{}, w)))))
    case Dr.Look.con{_, _}:
      ke

# the table where the value v of the name i is that of the symbol y
def as.tab(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +d: R.True(Cd.Val.is_data(v)), +y: Dr.Sym, q: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v)) ->
  R.TabOk(Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y))), x, env, r):
  T.tab.set(t, x, env, r, h, i, Dr.Ent.as(e0, Dr.Tab.look(t, y)), v, g, as.ok(Dr.Tab.look(t, y), y, e0, x, i, env, r, v, T.look.ok(t, x, env, r, h, y, v, q), ke, d))

def pick.way(b: Bool, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +d: R.True(Cd.Val.is_data(v)), +y: Dr.Sym, +z: Dr.Sym, q: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(b, y, z)), v)) ->
  R.Way.is(R.Way.pick(b, env), x, env, Dr.St.mark.if(one, Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y))))), Dr.St.mark.if(one, Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z)))))):
  match b:
    case True{}:
      Mk.mark.ok(one, Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y)))), x, env, Pl.names.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y))), env, as.tab(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, v, g, e0, ke, d, y, q)))
    case False{}:
      Mk.mark.ok(one, Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z)))), x, env, Pl.names.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z))), env, as.tab(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, v, g, e0, ke, d, z, q)))

# The act
# -------

def got.two(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +a: Fl.Atom, +b0: Fl.Atom, +rl: Nt.Rel, +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +d: R.True(Cd.Val.is_data(v)), +y: Dr.Sym, +z: Dr.Sym, +m1: Cd.Code, +y1: Nt.Number, +z1: Nt.Number, +b: Bool,
  eb: {Nt.Rel.run(rl, y1, z1) == Some{b} : Maybe<&2, Bool>}, q: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(b, y, z)), v), ha: No.Num.at(a, env, y1), +hb: No.Num.at(b0, env, z1)) ->
  R.Act.is(Dr.Act.test(Dr.Fork.test{rl, a, b0}, Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y)))), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z)))), m1), x, env):
  %Equal.sym(Bool, Fl.Second.is_fine(Nt.Rel.is_two(rl), env, b0), True{}, No.second.fine(Nt.Rel.is_two(rl), env, b0, z1, hb)) :
    R.Way.is(R.Way.if(_, R.Way.test(Fl.Rel.maybe(rl, Fl.Atom.val(env, a), Fl.Atom.val(env, b0)), env)), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y))))),
      Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z))))))
  %Equal.sym(Maybe<&2, Bool>, Fl.Rel.maybe(rl, Fl.Atom.val(env, a), Fl.Atom.val(env, b0)), Some{b}, No.rel.is(rl, a, b0, env, y1, z1, b, ha, hb, eb)) :
    R.Way.is(R.Way.test(_, env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, y))))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.names(Sp.at(c, e, fs, t, o), Dr.Tab.set(t, i, Dr.Ent.as(e0, Dr.Tab.look(t, z))))))
  pick.way(b, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, d, y, z, q)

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
      K2.p2.use(No.Num.at(a, env, y1), No.Num.at(b0, env, z1), R.Act.is(Dr.St.case.pick.got(Dr.Got.ok{Con{a, Con{b0, as}}}, rl, y, z, Sp.at(c, e, fs, t, o), i, e0, m1), x, env), f(Con{a, Con{b0, as}}, {==}),
        ha => hb => got.two(c, e, fs, t, o, x, env, r, n, xs, gs, sp, a, b0, rl, i, v, g, e0, ke, d, y, z, m1, y1, z1, b, eb, q, ha, hb))
    case Dr.Got.miss{+j}:
      Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), j, w)
    case Dr.Got.no{}:
      Unit{}

def build.if(ok: Bool, -act: Unit -> Dr.Act, -x: R.Cx, +env: Fl.Val, f: {ok == True{} : Bool} -> R.Act.is(act(Unit{}), x, env)) -> R.Act.is(Dr.St.build.if(ok, act), x, env):
  match ok:
    case True{}:
      f({==})
    case False{}:
      Unit{}

def pick.known(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +a: Dr.Sym, +b0: Dr.Sym, +rl: Nt.Rel, +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +d: R.True(Cd.Val.is_data(v)), +y: Dr.Sym, +z: Dr.Sym, +m1: Cd.Code, h: R.Known(Dr.Node.pick{rl, a, b0, y, z}, R.Cx.env(x), env, r, v)) ->
  R.Act.is(Dr.St.build.num([a, b0], Sp.at(c, e, fs, t, o), u => Dr.St.case.pick.got(Dr.Tab.atoms(t, [a, b0]), rl, y, z, Sp.at(c, e, fs, t, o), i, e0, m1)), x, env):
  match h:
    case (+y1, (+z1, (+b, (+ea, (+eb, (+er, (+ev, _))))))):
      build.if(Bool.and(Dr.Syms.are_nums([a, b0], t), Dr.Tab.is_short(t)), u => Dr.St.case.pick.got(Dr.Tab.atoms(t, [a, b0]), rl, y, z, Sp.at(c, e, fs, t, o), i, e0, m1), x, env,
        +nn => got.ok(Dr.Tab.atoms(t, [a, b0]), c, e, fs, t, o, x, env, r, n, xs, gs, sp, rl, i, v, g, e0, ke, d, y, z, m1, y1, z1, b, er, ev, Cd.Val.con{D.K.num(y1), Cd.Val.con{D.K.num(z1), Cd.Val.nil{}}},
          T.atoms.ok(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), [a, b0], Cd.Val.con{D.K.num(y1), Cd.Val.con{D.K.num(z1), Cd.Val.nil{}}}, Sy.syms.two(a, b0, R.Cx.defs(x), r, D.K.num(y1), D.K.num(z1), ea, eb)),
          as => e2 => two.stored(a, b0, t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), y1, z1, ea, eb, K.and.l(Dr.Syms.are_nums([a, b0], t), Dr.Tab.is_short(t), nn), as, e2)))

# look into the value v, which is one of y and z, and Data
def pick.ok(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +at: Maybe<&2, Fl.Atom>, +a: Dr.Sym, +b0: Dr.Sym, +rl: Nt.Rel, +y: Dr.Sym, +z: Dr.Sym, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, x, i, env, r, v), +m1: Cd.Code) ->
  R.Act.is(Dr.St.emit(~limits, Sp.at(c, e, fs, t, o), u => Dr.St.build.num([a, b0], Sp.at(c, e, fs, t, o), w => Dr.St.case.pick.got(Dr.Tab.atoms(t, [a, b0]), rl, y, z, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, m1))), x, env):
  Ac.emit.ok(~limits, Sp.at(c, e, fs, t, o), u => Dr.St.build.num([a, b0], Sp.at(c, e, fs, t, o), w => Dr.St.case.pick.got(Dr.Tab.atoms(t, [a, b0]), rl, y, z, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, m1)), x, env, Pl.right(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
    pick.known(c, e, fs, t, o, x, env, r, n, xs, gs, sp, a, b0, rl, i, v, g, Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, ke, En.ent.sorted(Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, x, i, env, r, v, ke), y, z, m1,
      En.ent.known(Dr.Ent{at, Dr.Node.pick{rl, a, b0, y, z}, Dr.Sort.data{}, up}, x, i, env, r, v, ke)))
