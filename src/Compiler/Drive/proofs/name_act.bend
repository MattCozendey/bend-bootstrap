# Drive: building a name
# ======================
#
# A name has an entry that says how to make its value. Each step of Dr.St.build is one of
# the cases of the other files name_*.bend.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_pack.bend as P
import ./test_ent.bend as En
import ./name_pair.bend as N
import ./name_op.bend as O
import ./name_num.bend as Nu
import ./name_build.bend as Bu
import ./name_half.bend as Ha
import ./name_rest.bend as Re
import ./name_hold.bend as Ho

# a constructor that is a number for sure
def ctor.num(+k: List<&2, Word(8n)>, +ss: List<&2, Dr.Sym>, +t0: Nt.Num, +ns: {Nu.is_nat_one(t0, ss) == False{} : Bool}, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.ctor{k, ss}, Dr.Sort.num{t0}, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.ctor{k, ss}, Dr.Sort.num{t0}, up}, x, i, env, r, v), +c: R.Is(D.Ctor.den(k, D.Syms.den(R.Cx.defs(x), r, ss)), v)) ->
  R.Act.is(Dr.St.build.if(Dr.Sort.is_eq(Dr.Sort.num{t0}, Dr.Ctor.sort(Nt.Special.of(k), ss, Dr.St.tab(s))), u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), ss), s, i, Dr.Node.ctor{k, ss}, bs => Fl.Op.ctor{k, bs})), x, env):
  +t = Dr.St.tab(s)
  Bu.if.ok(Dr.Sort.is_eq(Dr.Sort.num{t0}, Dr.Ctor.sort(Nt.Special.of(k), ss, t)), u => Dr.St.build.got(Dr.Tab.atoms(t, ss), s, i, Dr.Node.ctor{k, ss}, bs => Fl.Op.ctor{k, bs}), x, env,
    +b => Bu.ctor.ok(k, ss, Dr.Sort.num{t0}, up, s, x, env, r, n, h, i, v, hi, e, he, c,
      ys => d => as => ea => vs => ev => Nu.ctor.stores(Nt.Special.of(k), ss, t0, t, x, env, r, O.tab.of(s, x, env, r, n, h), k, P.special.named(k), ns, ys, d, as, ea, vs, ev, b)))

def tail.ok(+p: Dr.Sym, +m: Nat, +a: Dr.Sym, +as: List<&2, Dr.Sym>, +so: Dr.Sort, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: R.True(Ks.Val.is_clean(v)), g: R.Sorted(so, None{}, x, i, env, v),
  k: R.Known(Dr.Node.tail{p, m, Con{a, as}}, R.Cx.env(x), env, r, v)) -> R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Tab.rest(Dr.St.tab(s), i, p, m, so))}, x, env):
  match k:
    case (d, _):
      Re.rest.ok(p, m, so, s, x, env, r, n, h, i, v, hi, c, g, d)

# e: the entry of the name i, which stands for v
def build.ent(~limits: Cfg.Limits, e: Dr.Ent, +cx: Dr.Ctx, +s: Dr.St, +x: R.Cx, f: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +q: {Dr.Tab.at(Dr.St.tab(s), i) == e : Dr.Ent}, +he: R.EntOk(e, x, i, env, r, v)) -> R.Act.is(Dr.St.build(~limits, e, cx, s, i), x, env):
  match e:
    case Dr.Ent{Some{_}, _, _, _}:
      (r, (n, O.done.ok(s, x, env, r, n, h, Dr.St.tab(s), env, r, N.grown.refl(r), O.tab.of(s, x, env, r, n, h))))
    case Dr.Ent{None{}, Dr.Node.tup{_, _, _}, Dr.Sort.num{_}, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.tup{+qn, +a, +b}, Dr.Sort.any{}, +up}:
      Bu.tup.ok(qn, a, b, Dr.Sort.any{}, y => w => Unit{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.tup{qn, a, b}, Dr.Sort.any{}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.tup{+qn, +a, +b}, Dr.Sort.free{}, +up}:
      Bu.tup.ok(qn, a, b, Dr.Sort.free{}, y => w => Unit{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.tup{qn, a, b}, Dr.Sort.free{}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.tup{+qn, +a, +b}, Dr.Sort.data{}, +up}:
      Bu.tup.ok(qn, a, b, Dr.Sort.data{}, y => w => Unit{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.tup{qn, a, b}, Dr.Sort.data{}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.num{Nt.Num.nat{}}, +up}:
      ctor.num(k, Nil{}, Nt.Num.nat{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Nil{}}, Dr.Sort.num{Nt.Num.nat{}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.num{Nt.Num.u32{}}, +up}:
      ctor.num(k, Nil{}, Nt.Num.u32{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Nil{}}, Dr.Sort.num{Nt.Num.u32{}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.num{Nt.Num.word{+w}}, +up}:
      ctor.num(k, Nil{}, Nt.Num.word{w}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Nil{}}, Dr.Sort.num{Nt.Num.word{w}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.any{}, +up}:
      Bu.ctor.ok(k, Nil{}, Dr.Sort.any{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Nil{}}, Dr.Sort.any{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.free{}, +up}:
      Bu.ctor.ok(k, Nil{}, Dr.Sort.free{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Nil{}}, Dr.Sort.free{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Nil{}}, Dr.Sort.data{}, +up}:
      Bu.ctor.ok(k, Nil{}, Dr.Sort.data{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Nil{}}, Dr.Sort.data{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.num{Nt.Num.nat{}}, +up}:
      Bu.succ.ok(k, p, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.nat{}}, up}, x, i, env, r, v, he), En.ent.sorted(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.nat{}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.num{Nt.Num.u32{}}, +up}:
      ctor.num(k, [p], Nt.Num.u32{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.u32{}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.num{Nt.Num.word{+w}}, +up}:
      ctor.num(k, [p], Nt.Num.word{w}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.num{Nt.Num.word{w}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.any{}, +up}:
      Bu.ctor.ok(k, [p], Dr.Sort.any{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.any{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.free{}, +up}:
      Bu.ctor.ok(k, [p], Dr.Sort.free{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.free{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Nil{}}}, Dr.Sort.data{}, +up}:
      Bu.ctor.ok(k, [p], Dr.Sort.data{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, [p]}, Dr.Sort.data{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.num{Nt.Num.nat{}}, +up}:
      ctor.num(k, Con{p, Con{p2, rest}}, Nt.Num.nat{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Con{p, Con{p2, rest}}}, Dr.Sort.num{Nt.Num.nat{}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.num{Nt.Num.u32{}}, +up}:
      ctor.num(k, Con{p, Con{p2, rest}}, Nt.Num.u32{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Con{p, Con{p2, rest}}}, Dr.Sort.num{Nt.Num.u32{}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.num{Nt.Num.word{+w}}, +up}:
      ctor.num(k, Con{p, Con{p2, rest}}, Nt.Num.word{w}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Con{p, Con{p2, rest}}}, Dr.Sort.num{Nt.Num.word{w}}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.any{}, +up}:
      Bu.ctor.ok(k, Con{p, Con{p2, rest}}, Dr.Sort.any{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Con{p, Con{p2, rest}}}, Dr.Sort.any{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.free{}, +up}:
      Bu.ctor.ok(k, Con{p, Con{p2, rest}}, Dr.Sort.free{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Con{p, Con{p2, rest}}}, Dr.Sort.free{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.ctor{+k, Con{+p, Con{+p2, +rest}}}, Dr.Sort.data{}, +up}:
      Bu.ctor.ok(k, Con{p, Con{p2, rest}}, Dr.Sort.data{}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{k, Con{p, Con{p2, rest}}}, Dr.Sort.data{}, up}, x, i, env, r, v, he), ys => d => as => ea => vs => ev => Unit{})
    case Dr.Ent{None{}, Dr.Node.part{+p, +fst, +j}, +so, +up}:
      Ha.part.ok(p, fst, j, s, x, env, r, n, h, i, v, hi, En.ent.known(Dr.Ent{None{}, Dr.Node.part{p, fst, j}, so, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.rest{+p, +m}, +so, +up}:
      Re.rest.ok(p, m, so, s, x, env, r, n, h, i, v, hi, En.ent.clean(Dr.Ent{None{}, Dr.Node.rest{p, m}, so, up}, x, i, env, r, v, he), En.ent.sorted(Dr.Ent{None{}, Dr.Node.rest{p, m}, so, up}, x, i, env, r, v, he), En.ent.known(Dr.Ent{None{}, Dr.Node.rest{p, m}, so, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.tail{+p, +m, Con{+a, +as}}, +so, +up}:
      tail.ok(p, m, a, as, so, s, x, env, r, n, h, i, v, hi, En.ent.clean(Dr.Ent{None{}, Dr.Node.tail{p, m, Con{a, as}}, so, up}, x, i, env, r, v, he), En.ent.sorted(Dr.Ent{None{}, Dr.Node.tail{p, m, Con{a, as}}, so, up}, x, i, env, r, v, he), En.ent.known(Dr.Ent{None{}, Dr.Node.tail{p, m, Con{a, as}}, so, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.tail{+p, +m, Nil{}}, +so, +up}:
      Empty.absurd(R.Act.is(Dr.St.build(~limits, Dr.Ent{None{}, Dr.Node.tail{p, m, Nil{}}, so, up}, cx, s, i), x, env), En.ent.known(Dr.Ent{None{}, Dr.Node.tail{p, m, Nil{}}, so, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.prim{+p, +a, +b}, Dr.Sort.num{+t0}, +up}:
      Bu.prim.ok(p, a, b, t0, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.prim{p, a, b}, Dr.Sort.num{t0}, up}, x, i, env, r, v, he), En.ent.sorted(Dr.Ent{None{}, Dr.Node.prim{p, a, b}, Dr.Sort.num{t0}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.prim{_, _, _}, Dr.Sort.any{}, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.prim{_, _, _}, Dr.Sort.free{}, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.prim{_, _, _}, Dr.Sort.data{}, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.pick{+o, +a, +b, +s1, +s2}, Dr.Sort.num{+t0}, +up}:
      Bu.pick.num(o, a, b, s1, s2, t0, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, Dr.Sort.num{t0}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.pick{+o, +a, +b, +s1, +s2}, Dr.Sort.any{}, +up}:
      Bu.pick.ok(o, a, b, s1, s2, Dr.Sort.any{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, Dr.Sort.any{}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.pick{+o, +a, +b, +s1, +s2}, Dr.Sort.free{}, +up}:
      Bu.pick.ok(o, a, b, s1, s2, Dr.Sort.free{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, Dr.Sort.free{}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.pick{+o, +a, +b, +s1, +s2}, Dr.Sort.data{}, +up}:
      Bu.pick.ok(o, a, b, s1, s2, Dr.Sort.data{}, {==}, up, s, x, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, Dr.Sort.data{}, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.row{Con{+a, +as}}, +so, +up}:
      Re.row.ok(a, as, s, x, env, r, n, h, i, v, hi, En.ent.clean(Dr.Ent{None{}, Dr.Node.row{Con{a, as}}, so, up}, x, i, env, r, v, he), En.ent.known(Dr.Ent{None{}, Dr.Node.row{Con{a, as}}, so, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.row{Nil{}}, _, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.fun{+d, +c, +vs}, +so, +up}:
      Ho.fun.build(~limits, so, up, cx, d, c, vs, s, x, env, r, n, h, i, v, hi, En.ent.known(Dr.Ent{None{}, Dr.Node.fun{d, c, vs}, so, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.exp{+c, +vs}, +so, +up}:
      Ho.exp.build(~limits, so, up, cx, c, vs, s, x, env, r, n, h, i, v, hi, En.ent.known(Dr.Ent{None{}, Dr.Node.exp{c, vs}, so, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.pap{+k, +d, +p}, +so, +up}:
      Ho.pap.ok(~limits, cx, k, x, f(k), d, p, so, up, s, env, r, n, h, i, v, hi, q, he, En.ent.known(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, v, he))
    case Dr.Ent{None{}, Dr.Node.any{}, _, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.norm{_}, _, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.view{_, _}, _, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.two{_, _, _}, _, _}:
      Unit{}
    case Dr.Ent{None{}, Dr.Node.open{_}, _, _}:
      Unit{}

# The law
# -------

def build.name(~limits: Cfg.Limits, +cx: Dr.Ctx, +s: Dr.St, +x: R.Cx, f: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, k: R.Named(r, i)) -> R.Act.is(Dr.St.build(~limits, Dr.Tab.at(Dr.St.tab(s), i), cx, s, i), x, env):
  match k:
    case (+v, hi0):
      +hi = {hi0 : R.Is(D.Rho.at(r, i), v)}
      build.ent(~limits, Dr.Tab.at(Dr.St.tab(s), i), cx, s, x, f, env, r, n, h, i, v, hi, {==}, T.tab.at(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), i, v, hi))

# the first task of a state is a name that stands for a value
def task.named(-u: Dr.Run, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -i: Nat, -tk: List<&2, Nat>, -sh: Bool, -no: Bool, -sl: Bool, -pl: Bool, -go: Bool, -ev: Maybe<&2, List<&2, Dr.Sym>>, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat,
  h: R.StOk(Dr.St{u, fs, t, Dr.Mode{Con{i, tk}, sh, no, sl, pl, go, ev}}, x, env, r, n)) -> R.Named(r, i):
  match h:
    case (_, (_, (_, (_, ((k, _), _))))):
      k

def build.mode(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, hc: R.Ctx.fits(~limits, cx, R.Cx.env(x)), +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, o: Dr.Mode, +i: Nat, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St.task(Dr.St{u, fs, t, o}, i), x, env, r, n)) ->
  R.Act.is(Dr.St.build(~limits, Dr.Tab.at(t, i), cx, Dr.St.task(Dr.St{u, fs, t, o}, i), i), x, env):
  match hc:
    case (_, f):
      match o:
        case Dr.Mode{+tk, +sh, +no, +sl, +pl, +go, +ev}:
          build.name(~limits, cx, Dr.St{u, fs, t, Dr.Mode{Con{i, tk}, sh, no, sl, pl, go, ev}}, x, f, env, r, n, h, i, task.named(u, fs, t, i, tk, sh, no, sl, pl, go, ev, x, env, r, n, h))

def A.build.ok(limits, x, cx, hc, u, fs, t, o, i, env, r, n, h):
  build.mode(~limits, x, cx, hc, u, fs, t, o, i, env, r, n, h)
