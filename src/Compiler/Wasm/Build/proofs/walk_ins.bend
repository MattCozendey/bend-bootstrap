# Build: the code of a function names what its instructions name
# =============================================================
#
# A function that makes a cell keeps the register hp in a local (Em.Fun.body), so the words
# of its cells are written.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/proofs/locals.bend as Lc
import ../../Link/proofs/bodies.bend as Bo
import ../../Link/proofs/codes.bend as Cd
import ./walk_names.bend as N
import ./walk_put.bend as P
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../Build/proofs/fun_names.bend as Fun
import ../../../Native/proofs/same.bend as Sam
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/kit.bend as K1
import ../../Link/proofs/terms.bend as Te

# Cells
# -----

# the register hp is in a local when the code c makes a cell
def Ready(hp: Em.Hp, -c: Nt.Ins) -> Data:
  match hp:
    case Em.Hp.local{_, _}:
      Unit
    case Em.Hp.global{}:
      K1.No(Lc.Cells(c, False{}))

# how the two ways of a test, and the code after a cell or a call, are ready

def ready.if(hp: Em.Hp, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, r: Ready(hp, Nt.Ins.if{o, x, y, h, m})) -> K1.P2(Ready(hp, h), Ready(hp, m)):
  match hp:
    case Em.Hp.local{_, _}:
      (Unit{}, Unit{})
    case Em.Hp.global{}:
      By.bool(Lc.Cells(h, False{}), b => @e: K1.No(Lc.Cells(m, b)) -> K1.P2(K1.No(b), K1.No(Lc.Cells(m, False{}))), e => K1.ft(K1.P2(K1.No(True{}), K1.No(Lc.Cells(m, False{}))), (%Lc.cells.t(m) : {_ == False{} : Bool}; e)), e => ({==}, e))(r)

def ready.same(hp: Em.Hp, -c: Nt.Ins, -d: Nt.Ins, e: {Lc.Cells(c, False{}) == Lc.Cells(d, False{}) : Bool}, r: Ready(hp, c)) -> Ready(hp, d):
  match hp:
    case Em.Hp.local{_, _}:
      Unit{}
    case Em.Hp.global{}:
      %e : K1.No(_)
      r

def ready.whole(at: Em.At, -c: Nt.Ins, r: Ready(Em.At.hp(at), c)) -> Ready(Em.At.hp(Em.At.whole(at)), c):
  match at:
    case Em.At{_, Em.Hp.local{_, _}}:
      Unit{}
    case Em.At{_, Em.Hp.global{}}:
      r

def ready.cell(at: Em.At, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, -n: Nat, r: Ready(Em.At.hp(at), Nt.Ins.cell{t, es, c})) -> K1.P2(K1.Yes(P.Hp.is_local(Em.At.hp(at))), Ready(Em.At.hp(Em.At.past(at, n)), c)):
  match at:
    case Em.At{_, Em.Hp.local{_, _}}:
      ({==}, Unit{})
    case Em.At{_, Em.Hp.global{}}:
      K1.ft(K1.P2(K1.Yes(P.Hp.is_local(Em.Hp.global{})), Ready(Em.At.hp(Em.At.past(at, n)), c)), (%Lc.cells.t(c) : {_ == False{} : Bool}; r))

# where a jump goes to the start of its own function, that function has no name in the code
def Own(me: Em.Self, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match me:
    case Em.Self.none{}:
      False{}
    case Em.Self.loop{f, _, _}:
      Fun.Fn.is(f, s, k)

def own.in(me: Em.Self, +s: Nt.Side, +k: Fun.Name(), no: K1.No(Own(me, s, k))) -> K1.No(Own(Em.Self.in(me), s, k)):
  match me:
    case Em.Self.none{}:
      no
    case Em.Self.loop{+f, +n, +d}:
      By.bool(Nat.is_lt(d, 100n), b => K1.No(Own(Em.Self.if(b, f, n, 1n+d), s, k)), no, {==})

def news.has(es: List<&2, Nt.Exp>, +i: Nat, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Fun.Exps.has(es, s, k))) -> N.Has(Em.News.push(es, i, at, ps), s, k):
  match es:
    case Nil{}:
      K1.ff(N.Has(ps, s, k), g)
    case Con{+e, +rest}:
      +qs = Em.News.push(rest, 1n+i, at, ps)
      Boo.or.case(Fun.Exp.has(e, s, k), Fun.Exps.has(rest, s, k), N.Has(Em.New.push(Em.Loc.is(e, i), e, at, qs), s, k), g, +q => By.bool.of(Em.Loc.is(e, i), b2 => N.Has(Em.New.push(b2, e, at, qs), s, k), eb => K1.ff(N.Has(qs, s, k), (%Cd.loc.is(e, i, eb) : K1.Yes(Fun.Exp.has(_, s, k)); q : K1.Yes(Fun.Exp.has(Nt.Exp.loc{i}, s, k)))), eb => P.exp.has(e, at, qs, s, k, q)), +q => By.bool(Em.Loc.is(e, i), b => N.Has(Em.New.push(b, e, at, qs), s, k), news.has(rest, 1n+i, at, ps, s, k, q), P.exp.keep(e, at, qs, s, k, news.has(rest, 1n+i, at, ps, s, k, q))))

def puts.jump(+f: Nt.Fn, +es: List<&2, Nt.Exp>, +at: Em.At, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Bool.or(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k)))) -> N.Has(Em.Exp.puts(es, at, Con{Em.Instr.jump{f}, Nil{}}), s, k):
  Boo.or.case(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k), N.Has(Em.Exp.puts(es, at, Con{Em.Instr.jump{f}, Nil{}}), s, k), g, q => P.puts.keep(es, at, Con{Em.Instr.jump{f}, Nil{}}, s, k, Boo.or.l(Fun.Fn.is(f, s, k), False{}, q)), q => P.puts.has(es, at, Con{Em.Instr.jump{f}, Nil{}}, s, k, q))

def ins.has(c: Nt.Ins, +n: U32, +at: Em.At, +s: Nt.Side, +k: Fun.Name(), +r: Ready(Em.At.hp(at), c), +g: K1.Yes(Fun.Ins.has(c, s, k)), +me: Em.Self, +no: K1.No(Own(me, s, k))) -> N.Has(Em.Ins.code(c, n, at, me), s, k):
  match c:
    case Nt.Ins.let{+e, +c2}:
      +t1 = Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), at, me))
      Boo.or.case(Fun.Exp.has(e, s, k), Fun.Ins.has(c2, s, k), N.Has(Em.Ins.code(c, n, at, me), s, k), g, q => P.exp.has(e, at, t1, s, k, q), q => P.exp.keep(e, at, t1, s, k, ins.has(c2, U32.inc(n), at, s, k, ready.same(Em.At.hp(at), c, c2, {==}, r), q, me, no)))
    case Nt.Ins.if{+o, +x, +y, +h, +m}:
      +t3 = Em.Self.in(me)
      +t4 = Em.Ins.code(m, n, at, t3)
      +t2 = Em.Put.if(Em.Ins.code(h, n, at, t3), t4, Nil{})
      Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Ins.has(h, s, k), Fun.Ins.has(m, s, k)), N.Has(Em.Test.put(o, x, y, at, t2), s, k), g, q2 => P.exp.has(x, at, P.Test.after(o, y, at, t2), s, k, q2), q2 => P.test.keep(o, x, y, at, t2, s, k, Boo.or.map(Fun.Ins.has(h, s, k), Fun.Ins.has(m, s, k), N.Code.has(Em.Ins.code(h, n, at, t3), s, k), Bool.or(N.Code.has(t4, s, k), False{}), q2, z => ins.has(h, n, at, s, k, K1.p2.fst(Ready(Em.At.hp(at), h), Ready(Em.At.hp(at), m), ready.if(Em.At.hp(at), o, x, y, h, m, r)), z, t3, own.in(me, s, k, no)), z => Boo.or.l(N.Code.has(t4, s, k), False{}, ins.has(m, n, at, s, k, K1.p2.snd(Ready(Em.At.hp(at), h), Ready(Em.At.hp(at), m), ready.if(Em.At.hp(at), o, x, y, h, m, r)), z, t3, own.in(me, s, k, no))))))
    case Nt.Ins.cell{+t, +es, +c2}:
      +t6 = ready.cell(at, t, es, c2, List.length(&2, Nt.Exp, es), r)
      +t5 = Em.At.past(at, List.length(&2, Nt.Exp, es))
      +t7 = Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), t5, me))
      Boo.or.case(Fun.Exps.has(es, s, k), Fun.Ins.has(c2, s, k), N.Has(Em.Ins.code(c, n, at, me), s, k), g, q => P.cell.has(Em.At.hp(at), t, es, at, t7, s, k, K1.p2.fst(K1.Yes(P.Hp.is_local(Em.At.hp(at))), Ready(Em.At.hp(t5), c2), t6), q), q => P.cell.keep(Em.At.hp(at), t, es, at, t7, s, k, ins.has(c2, U32.inc(n), t5, s, k, K1.p2.snd(K1.Yes(P.Hp.is_local(Em.At.hp(at))), Ready(Em.At.hp(t5), c2), t6), q, me, no)))
    case Nt.Ins.call{+u, +es, +c2}:
      +t8 = Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), Em.At.whole(at), me))
      Boo.or.case(Fun.Exps.has(es, s, k), Fun.Ins.has(c2, s, k), N.Has(Em.Ins.code(c, n, at, me), s, k), g, q => P.call.has(u, es, at, t8, s, k, q), q => P.save.keep(Em.At.hp(at), Em.Exp.puts(es, at, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(Em.At.hp(at), t8)}), s, k, P.puts.keep(es, at, Con{Em.Instr.call{U32.from_nat(u)}, Em.Hp.load(Em.At.hp(at), t8)}, s, k, {\{Em.Hp.global: ins.has(c2, U32.inc(n), Em.At.whole(at), s, k, ready.whole(at, c2, ready.same(Em.At.hp(at), c, c2, {==}, r)), q, me, no); \{Em.Hp.local: _ => _ => ins.has(c2, U32.inc(n), Em.At.whole(at), s, k, ready.whole(at, c2, ready.same(Em.At.hp(at), c, c2, {==}, r)), q, me, no); \{}}} : @hp2: Em.Hp -> N.Has(Em.Hp.load(hp2, t8), s, k)}(Em.At.hp(at)))))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2}:
      +t11 = Em.Exp.put(a, at, Em.Hp.fill(Em.At.hp(at), Nil{}))
      +t10 = Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{}))
      +t9 = Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), Em.At.whole(at), me))
      P.test.keep(o, x, y, at, Em.Put.if(t11, t10, t9), s, k, Boo.or.r(N.Code.has(t11, s, k), Bool.or(N.Code.has(t10, s, k), N.Code.has(t9, s, k)), Boo.or.map(Fun.Exps.has(es, s, k), Fun.Ins.has(c2, s, k), N.Code.has(t10, s, k), N.Code.has(t9, s, k), g, q => P.call.has(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{}), s, k, q), q => ins.has(c2, U32.inc(n), Em.At.whole(at), s, k, ready.whole(at, c2, ready.same(Em.At.hp(at), c, c2, {==}, r)), q, me, no))))
    case Nt.Ins.jump{+f, +es}:
      P.save.keep(Em.At.hp(at), Em.Jump.put(me, f, es, at), s, k, {\{Em.Self.none: no2 => puts.jump(f, es, at, s, k, g); \{Em.Self.loop: +f2 => +n2 => +d => no2 => By.bool.of(Em.Self.is(f2, n2, f, List.length(&2, Nt.Exp, es)), b => N.Has(Em.Jump.if(b, f, es, d, at), s, k), +e2 => (+ps = Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}); -t12 = N.Has(Em.News.push(es, 0n, at, ps), s, k); Boo.or.case(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k), t12, g, q3 => K1.ft(t12, (%q3 : {_ == False{} : Bool}; (%Sam.fn.eq(f2, f, K1.and.r(Nat.is_eq(n2, List.length(&2, Nt.Exp, es)), Nt.Fn.is_eq(f2, f), e2)) : K1.No(Fun.Fn.is(_, s, k)); no2))), q3 => news.has(es, 0n, at, ps, s, k, q3))), e2 => puts.jump(f, es, at, s, k, g)); \{}}} : @me2: Em.Self -> @+no2: K1.No(Own(me2, s, k)) -> N.Has(Em.Jump.put(me2, f, es, at), s, k)}(me, no))
    case Nt.Ins.goto{+e, +es}:
      P.save.keep(Em.At.hp(at), Em.Exp.puts(es, at, Em.Exp.put(e, at, Te.wrap.goto(es))), s, k, P.puts.has(es, at, Em.Exp.put(e, at, Te.wrap.goto(es)), s, k, g))
    case Nt.Ins.store{+a, +i, +e, +c2}:
      K1.ff(N.Has(Em.Ins.code(Nt.Ins.store{a, i, e, c2}, n, at, me), s, k), g)
    case Nt.Ins.set{+i, +e, +c2}:
      K1.ff(N.Has(Em.Ins.code(Nt.Ins.set{i, e, c2}, n, at, me), s, k), g)
    case Nt.Ins.put{_, _, _, _}:
      K1.ff(N.Has(Em.Ins.code(c, n, at, me), s, k), g)
    case Nt.Ins.grow{_, _}:
      K1.ff(N.Has(Em.Ins.code(c, n, at, me), s, k), g)
    case Nt.Ins.flat_get{_, _}:
      K1.ff(N.Has(Em.Ins.code(c, n, at, me), s, k), g)
    case Nt.Ins.flat_set{_, _, _}:
      K1.ff(N.Has(Em.Ins.code(c, n, at, me), s, k), g)
    case Nt.Ins.flat_grow{_, _}:
      K1.ff(N.Has(Em.Ins.code(c, n, at, me), s, k), g)
    case Nt.Ins.ret{_}:
      K1.ff(N.Has(Em.Ins.code(c, n, at, me), s, k), g)
    case Nt.Ins.trap{}:
      K1.ff(N.Has(Em.Ins.code(c, n, at, me), s, k), g)

def Body.xs(b: Em.Body) -> N.Is():
  match b:
    case Em.Body{_, _, xs}:
      xs

def inner.has(r: Em.Seen, +n: U32, +c: Nt.Ins, +me: Em.Self, +s: Nt.Side, +k: Fun.Name(), e: {Lc.Seen.cells(r) == Lc.Cells(c, False{}) : Bool}, +no: K1.No(Own(me, s, k)), g: K1.Yes(Fun.Ins.has(c, s, k))) -> N.Has(Bo.Inner(r, n, c, me), s, k):
  match r:
    case Em.Seen{+m, False{}}:
      ins.has(c, n, Em.At{m, Em.Hp.global{}}, s, k, Equal.sym(Bool, False{}, Lc.Cells(c, False{}), e), g, me, no)
    case Em.Seen{+m, True{}}:
      ins.has(c, n, Em.At{m, Em.Hp.local{U32.inc(m), 0}}, s, k, Unit{}, g, me, no)

# FACT: the code of a function names what the function names, but for the function itself
def fun.has(f: Nt.Fun, +s: Nt.Side, +k: Fun.Name(), no: K1.No(Fun.Fun.is(f, s, k)), +g: K1.Yes(Fun.Fun.has(f, s, k))) -> N.Has(Body.xs(Em.Fun.put(f)), s, k):
  match f:
    case Nt.Fun{+f0, +n, +c}:
      +t1 = Lc.seen.cells(c, U32.from_nat(n), Em.Seen{0, False{}})
      +r = Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}})
      %Equal.sym(Em.Body, Em.Fun.put(f), Bo.Shape(Bo.IsLoop(f0, n, c), r, f0, n, U32.from_nat(n), c), Bo.shape(f0, n, c)) : N.Has(Body.xs(_), s, k)
      By.bool(Bo.IsLoop(f0, n, c), b => N.Has(Bo.Wrap(b, Bo.Inner(r, U32.from_nat(n), c, Bo.Me(b, f0, n))), s, k), Boo.or.l(N.Code.has(Bo.Inner(r, U32.from_nat(n), c, Em.Self.loop{f0, n, 0n}), s, k), False{}, inner.has(r, U32.from_nat(n), c, Em.Self.loop{f0, n, 0n}, s, k, t1, no, g)), inner.has(r, U32.from_nat(n), c, Em.Self.none{}, s, k, t1, {==}, g))
