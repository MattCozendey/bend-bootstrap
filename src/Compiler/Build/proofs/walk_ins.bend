# Build: the code of a function names what its instructions name
# =============================================================
#
# A function that makes a cell keeps the register hp in a local (Em.Fun.body), so the words
# of its cells are written.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/proofs/locals.bend as Lc
import ./kit.bend as K
import ./walk_homes.bend as H
import ./walk_names.bend as N
import ./walk_put.bend as P

# Cells
# -----

def cells.true(c: Nt.Ins) -> {Lc.Cells(c, True{}) == True{} : Bool}:
  match c:
    case Nt.Ins.let{_, +c2}:
      cells.true(c2)
    case Nt.Ins.if{_, _, _, +h, +m}:
      %Equal.sym(Bool, Lc.Cells(h, True{}), True{}, cells.true(h)) : {Lc.Cells(m, _) == True{} : Bool}
      cells.true(m)
    case Nt.Ins.cell{_, _, +c2}:
      cells.true(c2)
    case Nt.Ins.call{_, _, +c2}:
      cells.true(c2)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}:
      cells.true(c2)
    case Nt.Ins.store{_, _, _, +c2}:
      cells.true(c2)
    case Nt.Ins.set{_, _, +c2}:
      cells.true(c2)
    case Nt.Ins.put{_, _, _, +c2}:
      cells.true(c2)
    case Nt.Ins.grow{_, +c2}:
      cells.true(c2)
    case Nt.Ins.flat_get{_, +c2}:
      cells.true(c2)
    case Nt.Ins.flat_set{_, _, +c2}:
      cells.true(c2)
    case Nt.Ins.flat_grow{_, +c2}:
      cells.true(c2)
    case Nt.Ins.jump{_, _}:
      {==}
    case Nt.Ins.goto{_, _}:
      {==}
    case Nt.Ins.ret{_}:
      {==}
    case Nt.Ins.trap{}:
      {==}

def cells.no(b: Bool, +c: Nt.Ins, e: {Lc.Cells(c, b) == False{} : Bool}) -> K.P2({b == False{} : Bool}, {Lc.Cells(c, False{}) == False{} : Bool}):
  match b:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {Lc.Cells(c, False{}) == False{} : Bool}), Equal.trans(Bool, True{}, Lc.Cells(c, True{}), False{}, Equal.sym(Bool, Lc.Cells(c, True{}), True{}, cells.true(c)), e))
    case False{}:
      ({==}, e)

# the register hp is in a local when the code c makes a cell
def Ready(hp: Em.Hp, -c: Nt.Ins) -> Data:
  match hp:
    case Em.Hp.local{_, _}:
      Unit
    case Em.Hp.global{}:
      {Lc.Cells(c, False{}) == False{} : Bool}

# how the two ways of a test, and the code after a cell or a call, are ready

def ready.if(hp: Em.Hp, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, r: Ready(hp, Nt.Ins.if{o, x, y, h, m})) -> K.P2(Ready(hp, h), Ready(hp, m)):
  match hp:
    case Em.Hp.local{_, _}:
      (Unit{}, Unit{})
    case Em.Hp.global{}:
      cells.no(Lc.Cells(h, False{}), m, r)

def ready.same(hp: Em.Hp, -c: Nt.Ins, -d: Nt.Ins, e: {Lc.Cells(c, False{}) == Lc.Cells(d, False{}) : Bool}, r: Ready(hp, c)) -> Ready(hp, d):
  match hp:
    case Em.Hp.local{_, _}:
      Unit{}
    case Em.Hp.global{}:
      %e : {_ == False{} : Bool}
      r

def ready.whole(at: Em.At, -c: Nt.Ins, r: Ready(Em.At.hp(at), c)) -> Ready(Em.At.hp(Em.At.whole(at)), c):
  match at:
    case Em.At{_, Em.Hp.local{_, _}}:
      Unit{}
    case Em.At{_, Em.Hp.global{}}:
      r

def ready.cell(at: Em.At, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, -n: Nat, r: Ready(Em.At.hp(at), Nt.Ins.cell{t, es, c})) -> K.P2(H.True(P.Hp.is_local(Em.At.hp(at))), Ready(Em.At.hp(Em.At.past(at, n)), c)):
  match at:
    case Em.At{_, Em.Hp.local{_, _}}:
      ({==}, Unit{})
    case Em.At{+u, Em.Hp.global{}}:
      K.ft(K.P2(H.True(P.Hp.is_local(Em.Hp.global{})), Ready(Em.At.hp(Em.At.past(Em.At{u, Em.Hp.global{}}, n)), c)), Equal.trans(Bool, True{}, Lc.Cells(c, True{}), False{}, Equal.sym(Bool, Lc.Cells(c, True{}), True{}, cells.true(c)), r))

# Codes
# -----

# the two ways a and b of a test
def if.has(+a: N.Is(), +b: N.Is(), +h: Nt.Ins, +m: Nt.Ins, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +s: Nt.Side, +k: N.Name(), g: H.True(Bool.or(N.Exp.has(x, s, k), Bool.or(N.Ins.has(h, s, k), N.Ins.has(m, s, k)))), r1: Ready(Em.At.hp(at), h), r2: Ready(Em.At.hp(at), m), f1: @+r: Ready(Em.At.hp(at), h) -> @q: H.True(N.Ins.has(h, s, k)) -> N.Has(a, s, k), f2: @+r: Ready(Em.At.hp(at), m) -> @q: H.True(N.Ins.has(m, s, k)) -> N.Has(b, s, k)) -> N.Has(Em.Test.put(o, x, y, at, Em.Put.if(a, b, Nil{})), s, k):
  N.or.case(N.Exp.has(x, s, k), Bool.or(N.Ins.has(h, s, k), N.Ins.has(m, s, k)), N.Has(Em.Test.put(o, x, y, at, Em.Put.if(a, b, Nil{})), s, k), g, q => P.test.has(o, x, y, at, Em.Put.if(a, b, Nil{}), s, k, q),
    q => P.test.keep(o, x, y, at, Em.Put.if(a, b, Nil{}), s, k, N.or.map(N.Ins.has(h, s, k), N.Ins.has(m, s, k), N.Code.has(a, s, k), Bool.or(N.Code.has(b, s, k), False{}), q, z => f1(r1, z), z => H.or.l(N.Code.has(b, s, k), False{}, f2(r2, z)))))

def ins.has(c: Nt.Ins, +n: U32, +at: Em.At, +s: Nt.Side, +k: N.Name(), +r: Ready(Em.At.hp(at), c), g: H.True(N.Ins.has(c, s, k))) -> N.Has(Em.Ins.put(c, n, at), s, k):
  match c:
    case Nt.Ins.let{+e, +c2}:
      N.or.case(N.Exp.has(e, s, k), N.Ins.has(c2, s, k), N.Has(Em.Ins.put(Nt.Ins.let{e, c2}, n, at), s, k), g, q => P.exp.has(e, at, Em.Put.set(n, Em.Ins.put(c2, U32.inc(n), at)), s, k, q), q => P.exp.keep(e, at, Em.Put.set(n, Em.Ins.put(c2, U32.inc(n), at)), s, k, ins.has(c2, U32.inc(n), at, s, k, ready.same(Em.At.hp(at), Nt.Ins.let{e, c2}, c2, {==}, r), q)))
    case Nt.Ins.if{+o, +x, +y, +h, +m}:
      if.has(Em.Ins.put(h, n, at), Em.Ins.put(m, n, at), h, m, o, x, y, at, s, k, g, K.p2.fst(Ready(Em.At.hp(at), h), Ready(Em.At.hp(at), m), ready.if(Em.At.hp(at), o, x, y, h, m, r)), K.p2.snd(Ready(Em.At.hp(at), h), Ready(Em.At.hp(at), m), ready.if(Em.At.hp(at), o, x, y, h, m, r)), +i => q => ins.has(h, n, at, s, k, i, q), +i => q => ins.has(m, n, at, s, k, i, q))
    case Nt.Ins.cell{+t, +es, +c2}:
      N.or.case(N.Exps.has(es, s, k), N.Ins.has(c2, s, k), N.Has(Em.Ins.put(Nt.Ins.cell{t, es, c2}, n, at), s, k), g, q => P.cell.has(Em.At.hp(at), t, es, at, Em.Put.set(n, Em.Ins.put(c2, U32.inc(n), Em.At.past(at, List.length(&2, Nt.Exp, es)))), s, k, K.p2.fst(H.True(P.Hp.is_local(Em.At.hp(at))), Ready(Em.At.hp(Em.At.past(at, List.length(&2, Nt.Exp, es))), c2), ready.cell(at, t, es, c2, List.length(&2, Nt.Exp, es), r)), q), q => P.cell.keep(Em.At.hp(at), t, es, at, Em.Put.set(n, Em.Ins.put(c2, U32.inc(n), Em.At.past(at, List.length(&2, Nt.Exp, es)))), s, k, ins.has(c2, U32.inc(n), Em.At.past(at, List.length(&2, Nt.Exp, es)), s, k, K.p2.snd(H.True(P.Hp.is_local(Em.At.hp(at))), Ready(Em.At.hp(Em.At.past(at, List.length(&2, Nt.Exp, es))), c2), ready.cell(at, t, es, c2, List.length(&2, Nt.Exp, es), r)), q)))
    case Nt.Ins.call{+u, +es, +c2}:
      N.or.case(N.Exps.has(es, s, k), N.Ins.has(c2, s, k), N.Has(Em.Ins.put(Nt.Ins.call{u, es, c2}, n, at), s, k), g, q => P.call.has(u, es, at, Em.Put.set(n, Em.Ins.put(c2, U32.inc(n), Em.At.whole(at))), s, k, q), q => P.call.keep(u, es, at, Em.Put.set(n, Em.Ins.put(c2, U32.inc(n), Em.At.whole(at))), s, k, ins.has(c2, U32.inc(n), Em.At.whole(at), s, k, ready.whole(at, c2, ready.same(Em.At.hp(at), Nt.Ins.call{u, es, c2}, c2, {==}, r)), q)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2}:
      P.test.keep(o, x, y, at, Em.Put.if(Em.Exp.put(a, at, Em.Hp.fill(Em.At.hp(at), Nil{})), Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{})), Em.Put.set(n, Em.Ins.put(c2, U32.inc(n), Em.At.whole(at)))), s, k, H.or.r(N.Code.has(Em.Exp.put(a, at, Em.Hp.fill(Em.At.hp(at), Nil{})), s, k), Bool.or(N.Code.has(Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{})), s, k), N.Code.has(Em.Put.set(n, Em.Ins.put(c2, U32.inc(n), Em.At.whole(at))), s, k)), N.or.map(N.Exps.has(es, s, k), N.Ins.has(c2, s, k), N.Code.has(Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{})), s, k), N.Code.has(Em.Put.set(n, Em.Ins.put(c2, U32.inc(n), Em.At.whole(at))), s, k), g, q => P.call.has(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{}), s, k, q), q => ins.has(c2, U32.inc(n), Em.At.whole(at), s, k, ready.whole(at, c2, ready.same(Em.At.hp(at), Nt.Ins.fix{o, x, y, a, u, es, c2}, c2, {==}, r)), q))))
    case Nt.Ins.jump{+f, +es}:
      +k0 = U32.from_nat(List.length(&2, Nt.Exp, es))
      P.save.keep(Em.At.hp(at), Em.Exp.puts(es, at, Con{Em.Instr.jump{f, k0}, Nil{}}), s, k, N.or.case(N.Fn.is(f, s, k), N.Exps.has(es, s, k), N.Has(Em.Exp.puts(es, at, Con{Em.Instr.jump{f, k0}, Nil{}}), s, k), g, q => P.puts.keep(es, at, Con{Em.Instr.jump{f, k0}, Nil{}}, s, k, H.or.l(N.Fn.is(f, s, k), False{}, q)), q => P.puts.has(es, at, Con{Em.Instr.jump{f, k0}, Nil{}}, s, k, q)))
    case Nt.Ins.goto{+e, +es}:
      P.save.keep(Em.At.hp(at), Em.Exp.puts(es, at, Em.Exp.put(e, at, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), s, k, P.puts.has(es, at, Em.Exp.put(e, at, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), s, k, g))
    case Nt.Ins.store{+a, +i, +e, +c2}:
      K.ff(N.Has(Em.Ins.put(Nt.Ins.store{a, i, e, c2}, n, at), s, k), g)
    case Nt.Ins.set{+i, +e, +c2}:
      K.ff(N.Has(Em.Ins.put(Nt.Ins.set{i, e, c2}, n, at), s, k), g)
    case Nt.Ins.put{+a, +x, +e, +c2}:
      K.ff(N.Has(Em.Ins.put(Nt.Ins.put{a, x, e, c2}, n, at), s, k), g)
    case Nt.Ins.grow{+e, +c2}:
      K.ff(N.Has(Em.Ins.put(Nt.Ins.grow{e, c2}, n, at), s, k), g)
    case Nt.Ins.flat_get{+e, +c2}:
      K.ff(N.Has(Em.Ins.put(Nt.Ins.flat_get{e, c2}, n, at), s, k), g)
    case Nt.Ins.flat_set{+a, +e, +c2}:
      K.ff(N.Has(Em.Ins.put(Nt.Ins.flat_set{a, e, c2}, n, at), s, k), g)
    case Nt.Ins.flat_grow{+e, +c2}:
      K.ff(N.Has(Em.Ins.put(Nt.Ins.flat_grow{e, c2}, n, at), s, k), g)
    case Nt.Ins.ret{+e}:
      K.ff(N.Has(Em.Ins.put(Nt.Ins.ret{e}, n, at), s, k), g)
    case Nt.Ins.trap{}:
      K.ff(N.Has(Em.Ins.put(Nt.Ins.trap{}, n, at), s, k), g)

def Body.xs(b: Em.Body) -> N.Is():
  match b:
    case Em.Body{_, _, xs}:
      xs

def body.has(r: Em.Seen, +t: U32, +n: U32, +c: Nt.Ins, +s: Nt.Side, +k: N.Name(), e: {Lc.Seen.cells(r) == Lc.Cells(c, False{}) : Bool}, g: H.True(N.Ins.has(c, s, k))) -> N.Has(Body.xs(Em.Fun.body(r, t, n, c)), s, k):
  match r:
    case Em.Seen{+m, False{}}:
      ins.has(c, n, Em.At{m, Em.Hp.global{}}, s, k, Equal.sym(Bool, False{}, Lc.Cells(c, False{}), e), g)
    case Em.Seen{+m, True{}}:
      ins.has(c, n, Em.At{m, Em.Hp.local{U32.inc(m), 0}}, s, k, Unit{}, g)

# FACT: the code of a function names what the function names
def fun.has(f: Nt.Fun, +s: Nt.Side, +k: N.Name(), g: H.True(N.Fun.has(f, s, k))) -> N.Has(Body.xs(Em.Fun.put(f)), s, k):
  match f:
    case Nt.Fun{_, +n, +c}:
      body.has(Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}}), Em.Type.words(n), U32.from_nat(n), c, s, k, Lc.seen.cells(c, U32.from_nat(n), Em.Seen{0, False{}}), g)
