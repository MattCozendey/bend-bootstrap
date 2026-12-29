# Build: the code of a function names what its instructions name
# =============================================================
#
# A function that makes a cell keeps the register hp in a local (Em.Fun.body), so the words
# of its cells are written.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Link/proofs/locals.bend as Lc
import ../../Link/proofs/bodies.bend as Bo
import ../../Link/proofs/codes.bend as Cd
import ../../../../Compiler/Build/proofs/kit.bend as K
import ./walk_names.bend as N
import ./walk_put.bend as P
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../../../Compiler/Native/proofs/same.bend as Sam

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

def ready.cell(at: Em.At, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, -n: Nat, r: Ready(Em.At.hp(at), Nt.Ins.cell{t, es, c})) -> K.P2(Boo.True(P.Hp.is_local(Em.At.hp(at))), Ready(Em.At.hp(Em.At.past(at, n)), c)):
  match at:
    case Em.At{_, Em.Hp.local{_, _}}:
      ({==}, Unit{})
    case Em.At{+u, Em.Hp.global{}}:
      K.ft(K.P2(Boo.True(P.Hp.is_local(Em.Hp.global{})), Ready(Em.At.hp(Em.At.past(Em.At{u, Em.Hp.global{}}, n)), c)), Equal.trans(Bool, True{}, Lc.Cells(c, True{}), False{}, Equal.sym(Bool, Lc.Cells(c, True{}), True{}, cells.true(c)), r))

# Codes
# -----

# the two ways a and b of a test
def if.has(+a: N.Is(), +b: N.Is(), +h: Nt.Ins, +m: Nt.Ins, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Bool.or(Fun.Exp.has(x, s, k), Bool.or(Fun.Ins.has(h, s, k), Fun.Ins.has(m, s, k)))), r1: Ready(Em.At.hp(at), h), r2: Ready(Em.At.hp(at), m), f1: @+r: Ready(Em.At.hp(at), h) -> @q: Boo.True(Fun.Ins.has(h, s, k)) -> N.Has(a, s, k), f2: @+r: Ready(Em.At.hp(at), m) -> @q: Boo.True(Fun.Ins.has(m, s, k)) -> N.Has(b, s, k)) -> N.Has(Em.Test.put(o, x, y, at, Em.Put.if(a, b, Nil{})), s, k):
  Boo.or.case(Fun.Exp.has(x, s, k), Bool.or(Fun.Ins.has(h, s, k), Fun.Ins.has(m, s, k)), N.Has(Em.Test.put(o, x, y, at, Em.Put.if(a, b, Nil{})), s, k), g, q => P.test.has(o, x, y, at, Em.Put.if(a, b, Nil{}), s, k, q),
    q => P.test.keep(o, x, y, at, Em.Put.if(a, b, Nil{}), s, k, Boo.or.map(Fun.Ins.has(h, s, k), Fun.Ins.has(m, s, k), N.Code.has(a, s, k), Bool.or(N.Code.has(b, s, k), False{}), q, z => f1(r1, z), z => Boo.or.l(N.Code.has(b, s, k), False{}, f2(r2, z)))))

# where a jump goes to the start of its own function, that function has no name in the code
def Own(me: Em.Self, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match me:
    case Em.Self.none{}:
      False{}
    case Em.Self.loop{f, _, _}:
      Fun.Fn.is(f, s, k)

def own.if(b: Bool, +f: Nt.Fn, +n: Nat, +d: Nat, +s: Nt.Side, +k: Fun.Name(), no: {Fun.Fn.is(f, s, k) == False{} : Bool}) -> {Own(Em.Self.if(b, f, n, d), s, k) == False{} : Bool}:
  match b:
    case True{}:
      no
    case False{}:
      {==}

def own.in(me: Em.Self, +s: Nt.Side, +k: Fun.Name(), no: {Own(me, s, k) == False{} : Bool}) -> {Own(Em.Self.in(me), s, k) == False{} : Bool}:
  match me:
    case Em.Self.none{}:
      no
    case Em.Self.loop{+f, +n, +d}:
      own.if(Nat.is_lt(d, 100n), f, n, 1n+d, s, k, no)

def new.keep(b: Bool, +e: Nt.Exp, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), h: N.Has(ps, s, k)) -> N.Has(Em.New.push(b, e, at, ps), s, k):
  match b:
    case True{}:
      h
    case False{}:
      P.exp.keep(e, at, ps, s, k, h)

def new.has(b: Bool, +e: Nt.Exp, +i: Nat, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), eb: {Em.Loc.is(e, i) == b : Bool}, g: Boo.True(Fun.Exp.has(e, s, k))) -> N.Has(Em.New.push(b, e, at, ps), s, k):
  match b:
    case True{}:
      K.ff(N.Has(ps, s, k), (%Cd.loc.is(e, i, eb) : Boo.True(Fun.Exp.has(_, s, k)); g : Boo.True(Fun.Exp.has(Nt.Exp.loc{i}, s, k))))
    case False{}:
      P.exp.has(e, at, ps, s, k, g)

def news.has(es: List<&2, Nt.Exp>, +i: Nat, +at: Em.At, +ps: N.Is(), +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exps.has(es, s, k))) -> N.Has(Em.News.push(es, i, at, ps), s, k):
  match es:
    case Nil{}:
      K.ff(N.Has(ps, s, k), g)
    case Con{+e, +rest}:
      +qs = Em.News.push(rest, 1n+i, at, ps)
      Boo.or.case(Fun.Exp.has(e, s, k), Fun.Exps.has(rest, s, k), N.Has(Em.New.push(Em.Loc.is(e, i), e, at, qs), s, k), g, q => new.has(Em.Loc.is(e, i), e, i, at, qs, s, k, {==}, q), q => new.keep(Em.Loc.is(e, i), e, at, qs, s, k, news.has(rest, 1n+i, at, ps, s, k, q)))

def puts.jump(+f: Nt.Fn, +es: List<&2, Nt.Exp>, +at: Em.At, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Bool.or(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k)))) -> N.Has(Em.Exp.puts(es, at, Con{Em.Instr.jump{f}, Nil{}}), s, k):
  Boo.or.case(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k), N.Has(Em.Exp.puts(es, at, Con{Em.Instr.jump{f}, Nil{}}), s, k), g, q => P.puts.keep(es, at, Con{Em.Instr.jump{f}, Nil{}}, s, k, Boo.or.l(Fun.Fn.is(f, s, k), False{}, q)), q => P.puts.has(es, at, Con{Em.Instr.jump{f}, Nil{}}, s, k, q))

def jump.if(b: Bool, +f2: Nt.Fn, +n: Nat, +d: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +at: Em.At, +s: Nt.Side, +k: Fun.Name(), +no: {Fun.Fn.is(f2, s, k) == False{} : Bool}, +e: {Em.Self.is(f2, n, f, List.length(&2, Nt.Exp, es)) == b : Bool}, g: Boo.True(Bool.or(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k)))) -> N.Has(Em.Jump.if(b, f, es, d, at), s, k):
  match b:
    case True{}:
      +ps = Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})
      Boo.or.case(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k), N.Has(Em.News.push(es, 0n, at, ps), s, k), g,
        q => K.ft(N.Has(Em.News.push(es, 0n, at, ps), s, k), Equal.trans(Bool, True{}, Fun.Fn.is(f, s, k), False{}, Equal.sym(Bool, Fun.Fn.is(f, s, k), True{}, q), (%Sam.fn.eq(f2, f, K.and.r(Nat.is_eq(n, List.length(&2, Nt.Exp, es)), Nt.Fn.is_eq(f2, f), e)) : {Fun.Fn.is(_, s, k) == False{} : Bool}; no))),
        q => news.has(es, 0n, at, ps, s, k, q))
    case False{}:
      puts.jump(f, es, at, s, k, g)

def jump.has(me: Em.Self, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +at: Em.At, +s: Nt.Side, +k: Fun.Name(), +no: {Own(me, s, k) == False{} : Bool}, g: Boo.True(Bool.or(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k)))) -> N.Has(Em.Jump.put(me, f, es, at), s, k):
  match me:
    case Em.Self.none{}:
      puts.jump(f, es, at, s, k, g)
    case Em.Self.loop{+f2, +n, +d}:
      jump.if(Em.Self.is(f2, n, f, List.length(&2, Nt.Exp, es)), f2, n, d, f, es, at, s, k, no, {==}, g)

def ins.has(c: Nt.Ins, +n: U32, +at: Em.At, +s: Nt.Side, +k: Fun.Name(), +r: Ready(Em.At.hp(at), c), g: Boo.True(Fun.Ins.has(c, s, k)), +me: Em.Self, +no: {Own(me, s, k) == False{} : Bool}) -> N.Has(Em.Ins.code(c, n, at, me), s, k):
  match c:
    case Nt.Ins.let{+e, +c2}:
      Boo.or.case(Fun.Exp.has(e, s, k), Fun.Ins.has(c2, s, k), N.Has(Em.Ins.code(Nt.Ins.let{e, c2}, n, at, me), s, k), g, q => P.exp.has(e, at, Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), at, me)), s, k, q), q => P.exp.keep(e, at, Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), at, me)), s, k, ins.has(c2, U32.inc(n), at, s, k, ready.same(Em.At.hp(at), Nt.Ins.let{e, c2}, c2, {==}, r), q, me, no)))
    case Nt.Ins.if{+o, +x, +y, +h, +m}:
      if.has(Em.Ins.code(h, n, at, Em.Self.in(me)), Em.Ins.code(m, n, at, Em.Self.in(me)), h, m, o, x, y, at, s, k, g, K.p2.fst(Ready(Em.At.hp(at), h), Ready(Em.At.hp(at), m), ready.if(Em.At.hp(at), o, x, y, h, m, r)), K.p2.snd(Ready(Em.At.hp(at), h), Ready(Em.At.hp(at), m), ready.if(Em.At.hp(at), o, x, y, h, m, r)), +i => q => ins.has(h, n, at, s, k, i, q, Em.Self.in(me), own.in(me, s, k, no)), +i => q => ins.has(m, n, at, s, k, i, q, Em.Self.in(me), own.in(me, s, k, no)))
    case Nt.Ins.cell{+t, +es, +c2}:
      Boo.or.case(Fun.Exps.has(es, s, k), Fun.Ins.has(c2, s, k), N.Has(Em.Ins.code(Nt.Ins.cell{t, es, c2}, n, at, me), s, k), g, q => P.cell.has(Em.At.hp(at), t, es, at, Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), Em.At.past(at, List.length(&2, Nt.Exp, es)), me)), s, k, K.p2.fst(Boo.True(P.Hp.is_local(Em.At.hp(at))), Ready(Em.At.hp(Em.At.past(at, List.length(&2, Nt.Exp, es))), c2), ready.cell(at, t, es, c2, List.length(&2, Nt.Exp, es), r)), q), q => P.cell.keep(Em.At.hp(at), t, es, at, Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), Em.At.past(at, List.length(&2, Nt.Exp, es)), me)), s, k, ins.has(c2, U32.inc(n), Em.At.past(at, List.length(&2, Nt.Exp, es)), s, k, K.p2.snd(Boo.True(P.Hp.is_local(Em.At.hp(at))), Ready(Em.At.hp(Em.At.past(at, List.length(&2, Nt.Exp, es))), c2), ready.cell(at, t, es, c2, List.length(&2, Nt.Exp, es), r)), q, me, no)))
    case Nt.Ins.call{+u, +es, +c2}:
      Boo.or.case(Fun.Exps.has(es, s, k), Fun.Ins.has(c2, s, k), N.Has(Em.Ins.code(Nt.Ins.call{u, es, c2}, n, at, me), s, k), g, q => P.call.has(u, es, at, Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), Em.At.whole(at), me)), s, k, q), q => P.call.keep(u, es, at, Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), Em.At.whole(at), me)), s, k, ins.has(c2, U32.inc(n), Em.At.whole(at), s, k, ready.whole(at, c2, ready.same(Em.At.hp(at), Nt.Ins.call{u, es, c2}, c2, {==}, r)), q, me, no)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2}:
      P.test.keep(o, x, y, at, Em.Put.if(Em.Exp.put(a, at, Em.Hp.fill(Em.At.hp(at), Nil{})), Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{})), Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), Em.At.whole(at), me))), s, k, Boo.or.r(N.Code.has(Em.Exp.put(a, at, Em.Hp.fill(Em.At.hp(at), Nil{})), s, k), Bool.or(N.Code.has(Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{})), s, k), N.Code.has(Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), Em.At.whole(at), me)), s, k)), Boo.or.map(Fun.Exps.has(es, s, k), Fun.Ins.has(c2, s, k), N.Code.has(Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{})), s, k), N.Code.has(Em.Put.set(n, Em.Ins.code(c2, U32.inc(n), Em.At.whole(at), me)), s, k), g, q => P.call.has(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{}), s, k, q), q => ins.has(c2, U32.inc(n), Em.At.whole(at), s, k, ready.whole(at, c2, ready.same(Em.At.hp(at), Nt.Ins.fix{o, x, y, a, u, es, c2}, c2, {==}, r)), q, me, no))))
    case Nt.Ins.jump{+f, +es}:
      P.save.keep(Em.At.hp(at), Em.Jump.put(me, f, es, at), s, k, jump.has(me, f, es, at, s, k, no, g))
    case Nt.Ins.goto{+e, +es}:
      P.save.keep(Em.At.hp(at), Em.Exp.puts(es, at, Em.Exp.put(e, at, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))), s, k, P.puts.has(es, at, Em.Exp.put(e, at, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}})), s, k, g))
    case Nt.Ins.store{+a, +i, +e, +c2}:
      K.ff(N.Has(Em.Ins.code(Nt.Ins.store{a, i, e, c2}, n, at, me), s, k), g)
    case Nt.Ins.set{+i, +e, +c2}:
      K.ff(N.Has(Em.Ins.code(Nt.Ins.set{i, e, c2}, n, at, me), s, k), g)
    case Nt.Ins.put{+a, +x, +e, +c2}:
      K.ff(N.Has(Em.Ins.code(Nt.Ins.put{a, x, e, c2}, n, at, me), s, k), g)
    case Nt.Ins.grow{+e, +c2}:
      K.ff(N.Has(Em.Ins.code(Nt.Ins.grow{e, c2}, n, at, me), s, k), g)
    case Nt.Ins.flat_get{+e, +c2}:
      K.ff(N.Has(Em.Ins.code(Nt.Ins.flat_get{e, c2}, n, at, me), s, k), g)
    case Nt.Ins.flat_set{+a, +e, +c2}:
      K.ff(N.Has(Em.Ins.code(Nt.Ins.flat_set{a, e, c2}, n, at, me), s, k), g)
    case Nt.Ins.flat_grow{+e, +c2}:
      K.ff(N.Has(Em.Ins.code(Nt.Ins.flat_grow{e, c2}, n, at, me), s, k), g)
    case Nt.Ins.ret{+e}:
      K.ff(N.Has(Em.Ins.code(Nt.Ins.ret{e}, n, at, me), s, k), g)
    case Nt.Ins.trap{}:
      K.ff(N.Has(Em.Ins.code(Nt.Ins.trap{}, n, at, me), s, k), g)

def Body.xs(b: Em.Body) -> N.Is():
  match b:
    case Em.Body{_, _, xs}:
      xs

def inner.has(r: Em.Seen, +n: U32, +c: Nt.Ins, +me: Em.Self, +s: Nt.Side, +k: Fun.Name(), e: {Lc.Seen.cells(r) == Lc.Cells(c, False{}) : Bool}, +no: {Own(me, s, k) == False{} : Bool}, g: Boo.True(Fun.Ins.has(c, s, k))) -> N.Has(Bo.Inner(r, n, c, me), s, k):
  match r:
    case Em.Seen{+m, False{}}:
      ins.has(c, n, Em.At{m, Em.Hp.global{}}, s, k, Equal.sym(Bool, False{}, Lc.Cells(c, False{}), e), g, me, no)
    case Em.Seen{+m, True{}}:
      ins.has(c, n, Em.At{m, Em.Hp.local{U32.inc(m), 0}}, s, k, Unit{}, g, me, no)

def wrap.has(b: Bool, +r: Em.Seen, +f: Nt.Fn, +w: Nat, +n: U32, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), e: {Lc.Seen.cells(r) == Lc.Cells(c, False{}) : Bool}, +no: {Fun.Fn.is(f, s, k) == False{} : Bool}, g: Boo.True(Fun.Ins.has(c, s, k))) -> N.Has(Bo.Wrap(b, Bo.Inner(r, n, c, Bo.Me(b, f, w))), s, k):
  match b:
    case True{}:
      Boo.or.l(N.Code.has(Bo.Inner(r, n, c, Em.Self.loop{f, w, 0n}), s, k), False{}, inner.has(r, n, c, Em.Self.loop{f, w, 0n}, s, k, e, no, g))
    case False{}:
      inner.has(r, n, c, Em.Self.none{}, s, k, e, {==}, g)

# FACT: the code of a function names what the function names, but for the function itself
def fun.has(f: Nt.Fun, +s: Nt.Side, +k: Fun.Name(), no: {Fun.Fun.is(f, s, k) == False{} : Bool}, g: Boo.True(Fun.Fun.has(f, s, k))) -> N.Has(Body.xs(Em.Fun.put(f)), s, k):
  match f:
    case Nt.Fun{+f0, +n, +c}:
      +r = Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}})
      %Equal.sym(Em.Body, Em.Fun.put(Nt.Fun{f0, n, c}), Bo.Shape(Bo.IsLoop(f0, n, c), r, f0, n, U32.from_nat(n), c), Bo.shape(f0, n, c)) : N.Has(Body.xs(_), s, k)
      wrap.has(Bo.IsLoop(f0, n, c), r, f0, n, U32.from_nat(n), c, s, k, Lc.seen.cells(c, U32.from_nat(n), Em.Seen{0, False{}}), no, g)
