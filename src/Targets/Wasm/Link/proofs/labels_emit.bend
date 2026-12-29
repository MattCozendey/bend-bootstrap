# Link: a code names the labels of its expressions
# ================================================
#
# When the program uses each label that the code of an expression names (Us.Knows), it uses
# those of the expression (La.Labs), and those of the code that comes after it (exp).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ./nums.bend as Nu
import ./table.bend as Tb
import ./uses.bend as Us
import ./labs.bend as La

def Is() -> Data:
  List<&2, Em.Instr>

# One thing after another
# -----------------------

def join.of(-A: Data, -C: Data, -D: Data, a: A, s: K.P2(C, D)) -> K.P2(K.P2(A, C), D):
  (c, d) = s
  ((a, c), d)

# A and what comes after it, from which one gets C and D
def join(-A: Data, -B: Data, -C: Data, -D: Data, r: K.P2(A, B), f: B -> K.P2(C, D)) -> K.P2(K.P2(A, C), D):
  (a, b) = r
  join.of(A, C, D, a, f(b))

def then(-A: Data, -B: Data, -D: Data, r: K.P2(A, B), f: B -> D) -> K.P2(A, D):
  (a, b) = r
  (a, f(b))

# Constants
# ---------

def ref(f: Nt.Fn, -hi: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Ref.put(hi, f, ps), n)) -> Us.Knows(ps, n):
  match f:
    case Nt.Fn.def{_, _, _}:
      h
    case Nt.Fn.rt{_}:
      h

def ptr(t: Nt.Cell, -d: Bool, u: Bool, -a: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Ptr.put(t, d, u, a, ps), n)) -> K.P2(La.Cell.labs(n, t), Us.Knows(ps, n)):
  match t u:
    case Nt.Cell.ctor{_, _} False{}:
      h
    case Nt.Cell.ctor{_, _} True{}:
      h
    case Nt.Cell.pair{_} False{}:
      (Unit{}, h)
    case Nt.Cell.pair{_} True{}:
      (Unit{}, h)
    case Nt.Cell.con{} False{}:
      (Unit{}, h)
    case Nt.Cell.con{} True{}:
      (Unit{}, h)
    case Nt.Cell.fun{} False{}:
      (Unit{}, h)
    case Nt.Cell.fun{} True{}:
      (Unit{}, h)
    case Nt.Cell.exp{} False{}:
      (Unit{}, h)
    case Nt.Cell.exp{} True{}:
      (Unit{}, h)
    case Nt.Cell.frame{} False{}:
      (Unit{}, h)
    case Nt.Cell.frame{} True{}:
      (Unit{}, h)

def word(w: Nt.Wd, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Wd.put(w, ps), n)) -> K.P2(La.Wd.labs(n, w), Us.Knows(ps, n)):
  match w:
    case Nt.Wd.ptr{t, +d, +a, +uw810}:
      ptr(t, d, uw810, Em.Eight(a), ps, n, h)
    case Nt.Wd.ctor{_}:
      h
    case Nt.Wd.odd{_}:
      h
    case Nt.Wd.lab{_}:
      h
    case Nt.Wd.rfl{}:
      (Unit{}, h)
    case Nt.Wd.opq{}:
      (Unit{}, h)
    case Nt.Wd.nil{}:
      (Unit{}, h)
    case Nt.Wd.nat{_}:
      (Unit{}, h)
    case Nt.Wd.word{_, _}:
      (Unit{}, h)
    case Nt.Wd.u32{_}:
      (Unit{}, h)
    case Nt.Wd.fun{+f}:
      (Unit{}, ref(f, Em.Hi(Em.Kind.fun(), 0), ps, n, h))
    case Nt.Wd.exp{+f}:
      (Unit{}, ref(f, Em.Hi(Em.Kind.exp(), 0), ps, n, h))
    case Nt.Wd.none{}:
      (Unit{}, h)
    case Nt.Wd.hdr{+c, +f}:
      (Unit{}, ref(f, Em.Hi(Em.Kind.hdr(c), 0), ps, n, h))
    case Nt.Wd.fwd{_}:
      (Unit{}, h)
    case Nt.Wd.adr{_}:
      (Unit{}, h)
    case Nt.Wd.num{_}:
      (Unit{}, h)
    case Nt.Wd.slot{_, _}:
      (Unit{}, h)
    case Nt.Wd.raw{_}:
      (Unit{}, h)
    case Nt.Wd.flat{_, _}:
      (Unit{}, h)
    case Nt.Wd.arr{_, _, _, False{}}:
      (Unit{}, h)
    case Nt.Wd.arr{_, _, _, True{}}:
      (Unit{}, h)

# Fields
# ------

def field(s: Nt.Special, i: Nat, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Field.put(s, i, t, ps), n)) -> K.P2(Us.Knows(Em.Field.put(s, i, 0, Nil{}), n), Us.Knows(ps, n)):
  match s i:
    case Nt.Special.none{} _:
      (Unit{}, h)
    case Nt.Special.zero{} _:
      (a, b) = h
      (c, d) = b
      ((a, (c, Unit{})), d)
    case Nt.Special.succ{} _:
      (a, b) = h
      (c, d) = b
      ((a, (c, Unit{})), d)
    case Nt.Special.wnil{} _:
      (a, b) = h
      (c, d) = b
      ((a, (c, Unit{})), d)
    case Nt.Special.wcon{} 0n:
      (a, b) = h
      (c, d) = b
      ((a, (c, Unit{})), d)
    case Nt.Special.wcon{} 1n+_:
      (a, b) = h
      (c, d) = b
      ((a, (c, Unit{})), d)
    case Nt.Special.u32{} _:
      (a, b) = h
      (c, d) = b
      ((a, (c, Unit{})), d)

# Tests
# -----
#
# tail: the program uses the labels of the code after a test. swap: with another code after
# it, and with another local for the word, a test names the same labels.

def few.tail(b: Bool, -c: Nat, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.count.if(b, c, ps), n)) -> Us.Knows(ps, n):
  match b:
    case True{}:
      h
    case False{}:
      h

def few.swap(b: Bool, -c: Nat, -qs: Is(), -n: Nu.Nums, g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.count.if(b, c, qs), n):
  match b:
    case True{}:
      g
    case False{}:
      g

def count.tail(c: Nat, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.count(c, ps), n)) -> Us.Knows(ps, n):
  match c:
    case 0n:
      h
    case 1n++p:
      few.tail(Nat.is_lt(p, 15n), 1n+p, ps, n, h)

def count.swap(c: Nat, -qs: Is(), -n: Nu.Nums, g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.count(c, qs), n):
  match c:
    case 0n:
      g
    case 1n++p:
      few.swap(Nat.is_lt(p, 15n), 1n+p, qs, n, g)

def ctor.tail(s: Nt.Special, -k: Tb.Key(), -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.ctor(s, k, t, ps), n)) -> Us.Knows(ps, n):
  match s:
    case Nt.Special.zero{}:
      (_, r) = h
      r
    case Nt.Special.succ{}:
      (_, r) = h
      r
    case Nt.Special.wnil{}:
      (_, r) = h
      r
    case Nt.Special.wcon{}:
      (_, r) = h
      r
    case Nt.Special.u32{}:
      (_, r) = h
      r
    case Nt.Special.none{}:
      (_, r) = h
      r

def ctor.swap(s: Nt.Special, -k: Tb.Key(), -t: U32, -u: U32, -ps: Is(), -qs: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.ctor(s, k, t, ps), n), g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.ctor(s, k, u, qs), n):
  match s:
    case Nt.Special.zero{}:
      (a, _) = h
      (a, g)
    case Nt.Special.succ{}:
      (a, _) = h
      (a, g)
    case Nt.Special.wnil{}:
      (a, _) = h
      (a, g)
    case Nt.Special.wcon{}:
      (a, _) = h
      (a, g)
    case Nt.Special.u32{}:
      (a, _) = h
      (a, g)
    case Nt.Special.none{}:
      (a, _) = h
      (a, g)

def cell.if.tail(b: Bool, -c: Nat, -k: Tb.Key(), -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.cell.if(b, c, k, ps), n)) -> Us.Knows(ps, n):
  match b:
    case True{}:
      (_, r) = h
      r
    case False{}:
      h

def cell.if.swap(b: Bool, -c: Nat, -k: Tb.Key(), -ps: Is(), -qs: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.cell.if(b, c, k, ps), n), g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.cell.if(b, c, k, qs), n):
  match b:
    case True{}:
      (a, _) = h
      (a, g)
    case False{}:
      g

def cell.tail(c: Nat, -k: Tb.Key(), -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.cell(c, k, ps), n)) -> Us.Knows(ps, n):
  match c:
    case 0n:
      (_, r) = h
      r
    case 1n++p:
      cell.if.tail(Nat.is_lt(p, 15n), 1n+p, k, ps, n, h)

def cell.swap(c: Nat, -k: Tb.Key(), -ps: Is(), -qs: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.cell(c, k, ps), n), g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.cell(c, k, qs), n):
  match c:
    case 0n:
      (a, _) = h
      (a, g)
    case 1n++p:
      cell.if.swap(Nat.is_lt(p, 15n), 1n+p, k, ps, qs, n, h, g)

def fields.if(same: Bool, +c: Nat, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.fields.if(same, c, t, ps), n)) -> K.P2(Us.Knows(Em.Is.fields.if(same, c, 0, Nil{}), n), Us.Knows(ps, n)):
  match same:
    case True{}:
      (count.swap(c, Em.Put.either(Nil{}), n, Unit{}), count.tail(c, Em.Put.either(ps), n, h))
    case False{}:
      (count.swap(c, Em.Put.both(Nil{}), n, Unit{}), count.tail(c, Em.Put.both(ps), n, h))

def fields(s: Nt.Special, +c: Nat, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.fields(s, c, t, ps), n)) -> K.P2(Us.Knows(Em.Is.fields(s, c, 0, Nil{}), n), Us.Knows(ps, n)):
  match s:
    case Nt.Special.none{}:
      (count.swap(c, Nil{}, n, Unit{}), count.tail(c, ps, n, h))
    case Nt.Special.zero{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), c), c, t, ps, n, h)
    case Nt.Special.succ{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), c), c, t, ps, n, h)
    case Nt.Special.wnil{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), c), c, t, ps, n, h)
    case Nt.Special.wcon{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), c), c, t, ps, n, h)
    case Nt.Special.u32{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), c), c, t, ps, n, h)

# the code after the first question of Is.exact
def Exact.more(+c: Nat, +k: Tb.Key(), +t: U32, ps: Is()) -> Is():
  Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(c, k, Em.Put.either(Em.Put.both(ps))))))

def exact.if(same: Bool, +s: Nt.Special, +k: Tb.Key(), +c: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +h: Us.Knows(Em.Is.exact.if(same, s, k, c, t, ps), n)) -> K.P2(Us.Knows(Em.Is.exact.if(same, s, k, c, 0, Nil{}), n), Us.Knows(ps, n)):
  match same:
    case True{}:
      +r = {ctor.tail(s, k, t, Exact.more(c, k, t, ps), n, h) : Us.Knows(Em.Is.cell(c, k, Em.Put.either(Em.Put.both(ps))), n)}
      (ctor.swap(s, k, t, 0, Exact.more(c, k, t, ps), Exact.more(c, k, 0, Nil{}), n, h, cell.swap(c, k, Em.Put.either(Em.Put.both(ps)), Em.Put.either(Em.Put.both(Nil{})), n, r, Unit{})), cell.tail(c, k, Em.Put.either(Em.Put.both(ps)), n, r))
    case False{}:
      (cell.swap(c, k, ps, Nil{}, n, h, Unit{}), cell.tail(c, k, ps, n, h))

def exact(s: Nt.Special, +k: Tb.Key(), +c: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +h: Us.Knows(Em.Is.exact(s, k, c, t, ps), n)) -> K.P2(Us.Knows(Em.Is.exact(s, k, c, 0, Nil{}), n), Us.Knows(ps, n)):
  match s:
    case Nt.Special.none{}:
      (cell.swap(c, k, ps, Nil{}, n, h, Unit{}), cell.tail(c, k, ps, n, h))
    case Nt.Special.zero{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), c), Nt.Special.zero{}, k, c, t, ps, n, h)
    case Nt.Special.succ{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), c), Nt.Special.succ{}, k, c, t, ps, n, h)
    case Nt.Special.wnil{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), c), Nt.Special.wnil{}, k, c, t, ps, n, h)
    case Nt.Special.wcon{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), c), Nt.Special.wcon{}, k, c, t, ps, n, h)
    case Nt.Special.u32{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), c), Nt.Special.u32{}, k, c, t, ps, n, h)

def test.mid(o: Nt.Test, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Test.mid(o, t, ps), n)) -> K.P2(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), Us.Knows(ps, n)):
  match o:
    case Nt.Test.bits{}:
      (a, b) = h
      (c, d) = b
      ((a, (c, Unit{})), d)
    case Nt.Test.rel{_}:
      (Unit{}, h)
    case Nt.Test.num{_}:
      (Unit{}, h)
    case Nt.Test.eq{}:
      (Unit{}, h)
    case Nt.Test.lt{}:
      (Unit{}, h)
    case Nt.Test.is_ctor{}:
      (Unit{}, h)
    case Nt.Test.ctor{_}:
      (Unit{}, h)
    case Nt.Test.count{_, _}:
      (Unit{}, h)
    case Nt.Test.exact{_, _}:
      (Unit{}, h)
    case Nt.Test.is_pair{}:
      (Unit{}, h)
    case Nt.Test.pair{_}:
      (Unit{}, h)
    case Nt.Test.live{}:
      (Unit{}, h)
    case Nt.Test.fun{}:
      (Unit{}, h)
    case Nt.Test.exp{}:
      (Unit{}, h)
    case Nt.Test.is_lab{}:
      (Unit{}, h)
    case Nt.Test.lab{_}:
      (Unit{}, h)
    case Nt.Test.same{}:
      (Unit{}, h)
    case Nt.Test.rfl{}:
      (Unit{}, h)
    case Nt.Test.nil{}:
      (Unit{}, h)
    case Nt.Test.con{}:
      (Unit{}, h)
    case Nt.Test.none{}:
      (Unit{}, h)
    case Nt.Test.small{}:
      (Unit{}, h)
    case Nt.Test.ptr{}:
      (Unit{}, h)
    case Nt.Test.data{}:
      (Unit{}, h)
    case Nt.Test.fwd{}:
      (Unit{}, h)
    case Nt.Test.arr{}:
      (Unit{}, h)
    case Nt.Test.unique{}:
      (Unit{}, h)

def test.fin(o: Nt.Test, +t: U32, +ps: Is(), +n: Nu.Nums, +h: Us.Knows(Em.Test.fin(o, t, ps), n)) -> K.P2(Us.Knows(Em.Test.fin(o, 0, Nil{}), n), Us.Knows(ps, n)):
  match o:
    case Nt.Test.rel{Nt.Rel.eq{}}:
      (Unit{}, h)
    case Nt.Test.rel{Nt.Rel.lt{}}:
      (Unit{}, h)
    case Nt.Test.rel{Nt.Rel.bit{}}:
      (Unit{}, h)
    case Nt.Test.num{_}:
      (Unit{}, h)
    case Nt.Test.eq{}:
      (Unit{}, h)
    case Nt.Test.lt{}:
      (Unit{}, h)
    case Nt.Test.is_ctor{}:
      (Unit{}, h)
    case Nt.Test.ctor{+k}:
      (ctor.swap(Nt.Special.of(k), k, t, 0, ps, Nil{}, n, h, Unit{}), ctor.tail(Nt.Special.of(k), k, t, ps, n, h))
    case Nt.Test.count{+k, +c}:
      fields(Nt.Special.of(k), c, t, ps, n, h)
    case Nt.Test.exact{+k, +c}:
      exact(Nt.Special.of(k), k, c, t, ps, n, h)
    case Nt.Test.is_pair{}:
      (Unit{}, h)
    case Nt.Test.pair{_}:
      (Unit{}, h)
    case Nt.Test.live{}:
      (Unit{}, h)
    case Nt.Test.fun{}:
      (Unit{}, h)
    case Nt.Test.exp{}:
      (Unit{}, h)
    case Nt.Test.is_lab{}:
      (Unit{}, h)
    case Nt.Test.lab{_}:
      (a, b) = h
      ((a, Unit{}), b)
    case Nt.Test.same{}:
      (Unit{}, h)
    case Nt.Test.rfl{}:
      (Unit{}, h)
    case Nt.Test.nil{}:
      (Unit{}, h)
    case Nt.Test.con{}:
      (Unit{}, h)
    case Nt.Test.none{}:
      (Unit{}, h)
    case Nt.Test.small{}:
      (Unit{}, h)
    case Nt.Test.bits{}:
      (Unit{}, h)
    case Nt.Test.ptr{}:
      (Unit{}, h)
    case Nt.Test.data{}:
      (Unit{}, h)
    case Nt.Test.fwd{}:
      (Unit{}, h)
    case Nt.Test.arr{}:
      (Unit{}, h)
    case Nt.Test.unique{}:
      (Unit{}, h)

# Operations
# ----------

def prim.mid(p: Nt.Prim, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Prim.mid(p, ps), n)) -> K.P2(Us.Knows(Em.Prim.mid(p, Nil{}), n), Us.Knows(ps, n)):
  match p:
    case Nt.Prim.nat_add{}:
      (Unit{}, h)
    case Nt.Prim.nat_sub{}:
      (Unit{}, h)
    case Nt.Prim.nat_mul{}:
      (Unit{}, h)
    case Nt.Prim.nat_div{}:
      (Unit{}, h)
    case Nt.Prim.nat_mod{}:
      (Unit{}, h)
    case Nt.Prim.u32_div{}:
      (Unit{}, h)
    case Nt.Prim.u32_mod{}:
      (Unit{}, h)
    case Nt.Prim.nat_double{}:
      (Unit{}, h)
    case Nt.Prim.nat_pred{}:
      (Unit{}, h)
    case Nt.Prim.u32_add{}:
      (Unit{}, h)
    case Nt.Prim.u32_sub{}:
      (Unit{}, h)
    case Nt.Prim.u32_mul{}:
      (Unit{}, h)
    case Nt.Prim.u32_and{}:
      (Unit{}, h)
    case Nt.Prim.u32_or{}:
      (Unit{}, h)
    case Nt.Prim.u32_xor{}:
      (Unit{}, h)
    case Nt.Prim.u32_not{}:
      (Unit{}, h)
    case Nt.Prim.u32_inc{}:
      (Unit{}, h)
    case Nt.Prim.u32_shl{}:
      (Unit{}, h)
    case Nt.Prim.u32_shr{}:
      (Unit{}, h)
    case Nt.Prim.u32_shln{}:
      (Unit{}, h)
    case Nt.Prim.u32_shrn{}:
      (Unit{}, h)
    case Nt.Prim.u32_to_nat{}:
      (Unit{}, h)
    case Nt.Prim.u32_count{Nt.Count.ones{}}:
      (Unit{}, h)
    case Nt.Prim.u32_count{Nt.Count.zeros{}}:
      (Unit{}, h)
    case Nt.Prim.u32_count{Nt.Count.log{}}:
      (Unit{}, h)
    case Nt.Prim.u32_from_nat{}:
      (Unit{}, h)
    case Nt.Prim.u32_fit{_}:
      (Unit{}, h)
    case Nt.Prim.word_u32{_}:
      (Unit{}, h)
    case Nt.Prim.word_nat{_}:
      (Unit{}, h)
    case Nt.Prim.f32{_}:
      (Unit{}, h)
    case Nt.Prim.u32_word{}:
      (Unit{}, h)
    case Nt.Prim.word_tail{_}:
      (Unit{}, h)

def op.mid(o: Nt.Op, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Op.mid(o, ps), n)) -> K.P2(Us.Knows(Em.Op.mid(o, Nil{}), n), Us.Knows(ps, n)):
  match o:
    case Nt.Op.prim{p}:
      prim.mid(p, ps, n, h)
    case Nt.Op.q1{}:
      (Unit{}, h)
    case Nt.Op.succ{}:
      (Unit{}, h)
    case Nt.Op.cons{}:
      (a, b) = h
      ((a, Unit{}), b)
    case Nt.Op.snoc{}:
      (a, b) = h
      ((a, Unit{}), b)
    case Nt.Op.to_u32{}:
      (Unit{}, h)
    case Nt.Op.label{}:
      (Unit{}, h)
    case Nt.Op.build{}:
      (Unit{}, h)
    case Nt.Op.odd{}:
      (Unit{}, h)
    case Nt.Op.data{}:
      (Unit{}, h)
    case Nt.Op.move{}:
      (Unit{}, h)
    case Nt.Op.adr{}:
      (Unit{}, h)
    case Nt.Op.fwd{}:
      (Unit{}, h)
    case Nt.Op.u32_of_num{}:
      (Unit{}, h)
    case Nt.Op.size{}:
      (Unit{}, h)
    case Nt.Op.plus{}:
      (Unit{}, h)
    case Nt.Op.minus{}:
      (Unit{}, h)
    case Nt.Op.at{}:
      (Unit{}, h)
    case Nt.Op.span{}:
      (Unit{}, h)
    case Nt.Op.add{}:
      (Unit{}, h)
    case Nt.Op.sub{}:
      (Unit{}, h)
    case Nt.Op.half{}:
      (Unit{}, h)
    case Nt.Op.words{}:
      (Unit{}, h)
    case Nt.Op.slot{}:
      (Unit{}, h)
    case Nt.Op.mul{}:
      (Unit{}, h)
    case Nt.Op.num{}:
      (Unit{}, h)
    case Nt.Op.arr{}:
      (Unit{}, h)
    case Nt.Op.share{}:
      (Unit{}, h)
    case Nt.Op.keep{}:
      (Unit{}, h)
    case Nt.Op.own{}:
      (Unit{}, h)
    case Nt.Op.fresh{}:
      (Unit{}, h)
    case Nt.Op.count{}:
      (Unit{}, h)
    case Nt.Op.from{}:
      (Unit{}, h)
    case Nt.Op.right{}:
      (Unit{}, h)
    case Nt.Op.left{}:
      (Unit{}, h)

def prim.fin(p: Nt.Prim, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Prim.fin(p, t, ps), n)) -> Us.Knows(ps, n):
  match p:
    case Nt.Prim.nat_add{}:
      h
    case Nt.Prim.nat_sub{}:
      h
    case Nt.Prim.nat_mul{}:
      h
    case Nt.Prim.nat_div{}:
      h
    case Nt.Prim.nat_mod{}:
      h
    case Nt.Prim.u32_div{}:
      h
    case Nt.Prim.u32_mod{}:
      h
    case Nt.Prim.nat_double{}:
      h
    case Nt.Prim.nat_pred{}:
      h
    case Nt.Prim.u32_add{}:
      h
    case Nt.Prim.u32_sub{}:
      h
    case Nt.Prim.u32_mul{}:
      h
    case Nt.Prim.u32_and{}:
      h
    case Nt.Prim.u32_or{}:
      h
    case Nt.Prim.u32_xor{}:
      h
    case Nt.Prim.u32_not{}:
      h
    case Nt.Prim.u32_inc{}:
      h
    case Nt.Prim.u32_shl{}:
      h
    case Nt.Prim.u32_shr{}:
      h
    case Nt.Prim.u32_shln{}:
      h
    case Nt.Prim.u32_shrn{}:
      h
    case Nt.Prim.u32_to_nat{}:
      h
    case Nt.Prim.u32_count{Nt.Count.ones{}}:
      h
    case Nt.Prim.u32_count{Nt.Count.zeros{}}:
      h
    case Nt.Prim.u32_count{Nt.Count.log{}}:
      h
    case Nt.Prim.u32_from_nat{}:
      h
    case Nt.Prim.u32_fit{_}:
      h
    case Nt.Prim.word_u32{_}:
      h
    case Nt.Prim.word_nat{_}:
      h
    case Nt.Prim.f32{_}:
      h
    case Nt.Prim.u32_word{}:
      h
    case Nt.Prim.word_tail{_}:
      h

def op.fin(o: Nt.Op, -t: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Op.fin(o, t, ps), n)) -> Us.Knows(ps, n):
  match o:
    case Nt.Op.prim{p}:
      prim.fin(p, t, ps, n, h)
    case Nt.Op.q1{}:
      h
    case Nt.Op.succ{}:
      h
    case Nt.Op.cons{}:
      h
    case Nt.Op.snoc{}:
      h
    case Nt.Op.to_u32{}:
      h
    case Nt.Op.label{}:
      h
    case Nt.Op.build{}:
      h
    case Nt.Op.odd{}:
      h
    case Nt.Op.data{}:
      h
    case Nt.Op.move{}:
      h
    case Nt.Op.adr{}:
      h
    case Nt.Op.fwd{}:
      h
    case Nt.Op.u32_of_num{}:
      h
    case Nt.Op.size{}:
      h
    case Nt.Op.plus{}:
      h
    case Nt.Op.minus{}:
      h
    case Nt.Op.at{}:
      h
    case Nt.Op.span{}:
      h
    case Nt.Op.add{}:
      h
    case Nt.Op.sub{}:
      h
    case Nt.Op.half{}:
      h
    case Nt.Op.words{}:
      h
    case Nt.Op.slot{}:
      h
    case Nt.Op.mul{}:
      h
    case Nt.Op.num{}:
      h
    case Nt.Op.arr{}:
      h
    case Nt.Op.share{}:
      h
    case Nt.Op.keep{}:
      h
    case Nt.Op.own{}:
      h
    case Nt.Op.fresh{}:
      h
    case Nt.Op.count{}:
      h
    case Nt.Op.from{}:
      h
    case Nt.Op.right{}:
      h
    case Nt.Op.left{}:
      h

def shift.by(b: Bool, -o: Em.Opcode, -c: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Shift.by(b, o, c, ps), n)) -> Us.Knows(ps, n):
  match b:
    case True{}:
      h
    case False{}:
      h

# Registers
# ---------

def more(b: Bool, -c: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Put.more.if(b, c, ps), n)) -> Us.Knows(ps, n):
  match b:
    case True{}:
      h
    case False{}:
      h

def hp.get(hp: Em.Hp, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Hp.get(hp, ps), n)) -> Us.Knows(ps, n):
  match hp:
    case Em.Hp.global{}:
      h
    case Em.Hp.local{_, +c}:
      more(U32.is_zero(c), c, ps, n, h)

def reg(i: Nat, +hp: Em.Hp, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Reg.put(i, hp, ps), n)) -> Us.Knows(ps, n):
  match i:
    case 0n:
      hp.get(hp, ps, n, h)
    case 1n+_:
      h

# Expressions
# -----------

# what the walk over an expression gives
def Has(+e: Nt.Exp, -ps: Is(), +n: Nu.Nums) -> Data:
  K.P2(La.Labs(e, n), Us.Knows(ps, n))

# the second word of a test or an operation, if it has one
def second(two: Bool, -y: Is() -> Is(), -qs: Is(), -G: Data, -n: Nu.Nums, h: Us.Knows(Em.Second.put(two, y, qs), n), iy: Us.Knows(y(qs), n) -> K.P2(G, Us.Knows(qs, n))) -> K.P2(La.Opt(two, G), Us.Knows(qs, n)):
  match two:
    case True{}:
      iy(h)
    case False{}:
      (Unit{}, h)

# the code of an operation after that of its first word
def After(+o: Nt.Op, y: Nt.Exp, +at: Em.At, ps: Is()) -> Is():
  Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)))

# the labels of an operation, but for those of its first word
def Rest(+o: Nt.Op, y: Nt.Exp, +n: Nu.Nums) -> Data:
  K.P2(Us.Knows(Em.Op.mid(o, Nil{}), n), La.Opt(Em.Op.is_two(o), La.Labs(y, n)))

def after(+o: Nt.Op, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(After(o, y, at, ps), n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) -> K.P2(Rest(o, y, n), Us.Knows(ps, n)):
  +qs = Em.Op.fin(o, Em.At.tmp(at), ps)
  +zs = Em.Second.put(Em.Op.is_two(o), rs => Em.Exp.put(y, at, rs), qs)
  join(Us.Knows(Em.Op.mid(o, Nil{}), n), Us.Knows(zs, n), La.Opt(Em.Op.is_two(o), La.Labs(y, n)), Us.Knows(ps, n), op.mid(o, zs, n, h), a =>
    then(La.Opt(Em.Op.is_two(o), La.Labs(y, n)), Us.Knows(qs, n), Us.Knows(ps, n), second(Em.Op.is_two(o), rs => Em.Exp.put(y, at, rs), qs, La.Labs(y, n), n, a, b => iy(qs, b)), c => op.fin(o, Em.At.tmp(at), ps, n, c)))

def plain(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, r: Has(x, After(o, y, at, ps), n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) -> Has(Nt.Exp.op{o, x, y}, ps, n):
  join(La.Labs(x, n), Us.Knows(After(o, y, at, ps), n), Rest(o, y, n), Us.Knows(ps, n), r, a => after(o, y, at, ps, n, a, iy))

# qs: a shorter code after that of the first word, which names no label
def short(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, -ps: Is(), +n: Nu.Nums, -qs: Is(), r: Has(x, qs, n), g: Rest(o, y, n), f: Us.Knows(qs, n) -> Us.Knows(ps, n)) -> Has(Nt.Exp.op{o, x, y}, ps, n):
  (lx, a) = r
  ((lx, g), f(a))

# Exp.put has a shorter code for some operations of a constant
def op(o: Nt.Op, y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps), n), ix: @+qs: Is() -> Us.Knows(Em.Exp.put(x, at, qs), n) -> Has(x, qs, n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) ->
  Has(Nt.Exp.op{o, x, y}, ps, n):
  match o y:
    case Nt.Op.prim{Nt.Prim.nat_add{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.nat_add{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.nat_add{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.nat_sub{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.nat_sub{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.nat_mul{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.nat_mul{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.nat_div{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.nat_div{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.nat_div{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.nat_mod{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.nat_mod{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.nat_mod{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_div{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_div{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_div{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_mod{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_mod{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_mod{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.nat_double{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.nat_double{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.nat_double{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.nat_pred{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.nat_pred{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_add{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_add{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_add{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_sub{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_sub{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_sub{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_mul{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_mul{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_mul{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_and{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_and{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_and{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_or{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_or{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_or{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_xor{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_xor{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_xor{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_not{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_not{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_not{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_inc{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_inc{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_inc{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shl{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_shl{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shl{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shr{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_shr{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shr{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.nat{+j}}:
      short(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nat{j}}, ps, n, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), ix(Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps), h), (Unit{}, Unit{}), a => shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps, n, a))
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.loc{+i2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.loc{i2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.loc{i2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.reg{+i2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.reg{i2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.reg{i2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.load{+e2, +i2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.load{e2, i2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.load{e2, i2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.field{+k2, +e2, +i2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.field{k2, e2, i2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.field{k2, e2, i2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.byte{+e2, +x2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.byte{e2, x2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.byte{e2, x2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.op{+o2, +x2, +y2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.op{o2, x2, y2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.op{o2, x2, y2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw811}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw811}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw811}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.rfl{}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.opq{}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.nil{}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.none{}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.num{+n2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.nat{+j}}:
      short(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nat{j}}, ps, n, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), ix(Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps), h), (Unit{}, Unit{}), a => shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps, n, a))
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.loc{+i2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.loc{i2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.loc{i2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.reg{+i2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.reg{i2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.reg{i2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.load{+e2, +i2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.load{e2, i2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.load{e2, i2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.field{+k2, +e2, +i2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.field{k2, e2, i2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.field{k2, e2, i2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.byte{+e2, +x2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.byte{e2, x2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.byte{e2, x2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.op{+o2, +x2, +y2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.op{o2, x2, y2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.op{o2, x2, y2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw812}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw812}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw812}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.rfl{}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.opq{}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.nil{}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.none{}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.num{+n2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.num{n2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_to_nat{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_count{+c0}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_count{c0}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_count{c0}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_from_nat{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_fit{+q8}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_fit{q8}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.word_u32{+q8}} +y0:
      plain(Nt.Op.prim{Nt.Prim.word_u32{q8}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.word_u32{q8}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.word_nat{+pn}} +y0:
      plain(Nt.Op.prim{Nt.Prim.word_nat{pn}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.word_nat{pn}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_word{}} +y0:
      plain(Nt.Op.prim{Nt.Prim.u32_word{}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_word{}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.word_tail{+pn}} +y0:
      plain(Nt.Op.prim{Nt.Prim.word_tail{pn}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.word_tail{pn}}, y0, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.f32{+pn}} +y0:
      plain(Nt.Op.prim{Nt.Prim.f32{pn}}, x, y0, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.f32{pn}}, y0, at, ps), h), iy)
    case Nt.Op.q1{} +y0:
      plain(Nt.Op.q1{}, x, y0, at, ps, n, ix(After(Nt.Op.q1{}, y0, at, ps), h), iy)
    case Nt.Op.succ{} +y0:
      plain(Nt.Op.succ{}, x, y0, at, ps, n, ix(After(Nt.Op.succ{}, y0, at, ps), h), iy)
    case Nt.Op.cons{} +y0:
      plain(Nt.Op.cons{}, x, y0, at, ps, n, ix(After(Nt.Op.cons{}, y0, at, ps), h), iy)
    case Nt.Op.snoc{} +y0:
      plain(Nt.Op.snoc{}, x, y0, at, ps, n, ix(After(Nt.Op.snoc{}, y0, at, ps), h), iy)
    case Nt.Op.to_u32{} +y0:
      plain(Nt.Op.to_u32{}, x, y0, at, ps, n, ix(After(Nt.Op.to_u32{}, y0, at, ps), h), iy)
    case Nt.Op.label{} +y0:
      plain(Nt.Op.label{}, x, y0, at, ps, n, ix(After(Nt.Op.label{}, y0, at, ps), h), iy)
    case Nt.Op.build{} +y0:
      plain(Nt.Op.build{}, x, y0, at, ps, n, ix(After(Nt.Op.build{}, y0, at, ps), h), iy)
    case Nt.Op.odd{} +y0:
      plain(Nt.Op.odd{}, x, y0, at, ps, n, ix(After(Nt.Op.odd{}, y0, at, ps), h), iy)
    case Nt.Op.data{} +y0:
      plain(Nt.Op.data{}, x, y0, at, ps, n, ix(After(Nt.Op.data{}, y0, at, ps), h), iy)
    case Nt.Op.move{} +y0:
      plain(Nt.Op.move{}, x, y0, at, ps, n, ix(After(Nt.Op.move{}, y0, at, ps), h), iy)
    case Nt.Op.adr{} +y0:
      plain(Nt.Op.adr{}, x, y0, at, ps, n, ix(After(Nt.Op.adr{}, y0, at, ps), h), iy)
    case Nt.Op.fwd{} +y0:
      plain(Nt.Op.fwd{}, x, y0, at, ps, n, ix(After(Nt.Op.fwd{}, y0, at, ps), h), iy)
    case Nt.Op.u32_of_num{} +y0:
      plain(Nt.Op.u32_of_num{}, x, y0, at, ps, n, ix(After(Nt.Op.u32_of_num{}, y0, at, ps), h), iy)
    case Nt.Op.size{} +y0:
      plain(Nt.Op.size{}, x, y0, at, ps, n, ix(After(Nt.Op.size{}, y0, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.num{+j}}:
      short(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.num{j}}, ps, n, Em.Eight.put(j, Em.Put.add(ps)), ix(Em.Eight.put(j, Em.Put.add(ps)), h), (Unit{}, Unit{}), a => a)
    case Nt.Op.plus{} Nt.Exp.loc{+i2}:
      plain(Nt.Op.plus{}, x, Nt.Exp.loc{i2}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.loc{i2}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.reg{+i2}:
      plain(Nt.Op.plus{}, x, Nt.Exp.reg{i2}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.reg{i2}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.load{+e2, +i2}:
      plain(Nt.Op.plus{}, x, Nt.Exp.load{e2, i2}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.load{e2, i2}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.field{+k2, +e2, +i2}:
      plain(Nt.Op.plus{}, x, Nt.Exp.field{k2, e2, i2}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.field{k2, e2, i2}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.byte{+e2, +x2}:
      plain(Nt.Op.plus{}, x, Nt.Exp.byte{e2, x2}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.byte{e2, x2}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.op{+o2, +x2, +y2}:
      plain(Nt.Op.plus{}, x, Nt.Exp.op{o2, x2, y2}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.op{o2, x2, y2}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      plain(Nt.Op.plus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw813}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw813}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw813}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.rfl{}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.opq{}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.nil{}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.nat{+n2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.none{}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.num{+j}}:
      short(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.num{j}}, ps, n, Em.Eight.put(j, Em.Put.sub(ps)), ix(Em.Eight.put(j, Em.Put.sub(ps)), h), (Unit{}, Unit{}), a => a)
    case Nt.Op.minus{} Nt.Exp.loc{+i2}:
      plain(Nt.Op.minus{}, x, Nt.Exp.loc{i2}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.loc{i2}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.reg{+i2}:
      plain(Nt.Op.minus{}, x, Nt.Exp.reg{i2}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.reg{i2}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.load{+e2, +i2}:
      plain(Nt.Op.minus{}, x, Nt.Exp.load{e2, i2}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.load{e2, i2}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.field{+k2, +e2, +i2}:
      plain(Nt.Op.minus{}, x, Nt.Exp.field{k2, e2, i2}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.field{k2, e2, i2}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.byte{+e2, +x2}:
      plain(Nt.Op.minus{}, x, Nt.Exp.byte{e2, x2}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.byte{e2, x2}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.op{+o2, +x2, +y2}:
      plain(Nt.Op.minus{}, x, Nt.Exp.op{o2, x2, y2}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.op{o2, x2, y2}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.if{+o2, +x2, +y2, +a2, +b2}:
      plain(Nt.Op.minus{}, x, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.if{o2, x2, y2, a2, b2}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.ptr{+t2, +d2, +a2, +uw814}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw814}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ptr{t2, d2, a2, uw814}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.ctor{+k2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.ctor{k2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.odd{+k2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.odd{k2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.lab{+k2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.lab{k2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.rfl{}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.rfl{}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.opq{}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.opq{}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.nil{}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nil{}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.nat{+n2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.nat{n2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.word{+n2, +w2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.word{n2, w2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.u32{+w2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.u32{w2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.fun{+f2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fun{f2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.exp{+f2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.exp{f2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.none{}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.none{}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.none{}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.hdr{+n2, +f2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.hdr{n2, f2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.fwd{+a2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.fwd{a2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.adr{+a2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.adr{a2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.slot{+a2, +n2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.slot{a2, n2}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.raw{+bs2}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.raw{bs2}}, at, ps), h), iy)
    case Nt.Op.at{} +y0:
      plain(Nt.Op.at{}, x, y0, at, ps, n, ix(After(Nt.Op.at{}, y0, at, ps), h), iy)
    case Nt.Op.span{} +y0:
      plain(Nt.Op.span{}, x, y0, at, ps, n, ix(After(Nt.Op.span{}, y0, at, ps), h), iy)
    case Nt.Op.add{} +y0:
      plain(Nt.Op.add{}, x, y0, at, ps, n, ix(After(Nt.Op.add{}, y0, at, ps), h), iy)
    case Nt.Op.sub{} +y0:
      plain(Nt.Op.sub{}, x, y0, at, ps, n, ix(After(Nt.Op.sub{}, y0, at, ps), h), iy)
    case Nt.Op.half{} +y0:
      plain(Nt.Op.half{}, x, y0, at, ps, n, ix(After(Nt.Op.half{}, y0, at, ps), h), iy)
    case Nt.Op.words{} +y0:
      plain(Nt.Op.words{}, x, y0, at, ps, n, ix(After(Nt.Op.words{}, y0, at, ps), h), iy)
    case Nt.Op.slot{} +y0:
      plain(Nt.Op.slot{}, x, y0, at, ps, n, ix(After(Nt.Op.slot{}, y0, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.flat{+ws, +pg}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.flat{+ws, +pg}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.flat{+ws, +pg}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.flat{+ws, +pg}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.flat{ws, pg}}, at, ps), h), iy)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw815}}:
      plain(Nt.Op.minus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw815}}, at, ps, n, ix(After(Nt.Op.minus{}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw815}}, at, ps), h), iy)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw816}}:
      plain(Nt.Op.plus{}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw816}}, at, ps, n, ix(After(Nt.Op.plus{}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw816}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw817}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw817}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw817}}, at, ps), h), iy)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.arr{+ax, +sx, +kx, +uw818}}:
      plain(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw818}}, at, ps, n, ix(After(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Exp.imm{Nt.Wd.arr{ax, sx, kx, uw818}}, at, ps), h), iy)
    case Nt.Op.mul{} +y0:
      plain(Nt.Op.mul{}, x, y0, at, ps, n, ix(After(Nt.Op.mul{}, y0, at, ps), h), iy)
    case Nt.Op.num{} +y0:
      plain(Nt.Op.num{}, x, y0, at, ps, n, ix(After(Nt.Op.num{}, y0, at, ps), h), iy)
    case Nt.Op.arr{} +y0:
      plain(Nt.Op.arr{}, x, y0, at, ps, n, ix(After(Nt.Op.arr{}, y0, at, ps), h), iy)
    case Nt.Op.share{} +y0:
      plain(Nt.Op.share{}, x, y0, at, ps, n, ix(After(Nt.Op.share{}, y0, at, ps), h), iy)
    case Nt.Op.keep{} +y0:
      plain(Nt.Op.keep{}, x, y0, at, ps, n, ix(After(Nt.Op.keep{}, y0, at, ps), h), iy)
    case Nt.Op.own{} +y0:
      plain(Nt.Op.own{}, x, y0, at, ps, n, ix(After(Nt.Op.own{}, y0, at, ps), h), iy)
    case Nt.Op.fresh{} +y0:
      plain(Nt.Op.fresh{}, x, y0, at, ps, n, ix(After(Nt.Op.fresh{}, y0, at, ps), h), iy)
    case Nt.Op.count{} +y0:
      plain(Nt.Op.count{}, x, y0, at, ps, n, ix(After(Nt.Op.count{}, y0, at, ps), h), iy)
    case Nt.Op.from{} +y0:
      plain(Nt.Op.from{}, x, y0, at, ps, n, ix(After(Nt.Op.from{}, y0, at, ps), h), iy)
    case Nt.Op.right{} +y0:
      plain(Nt.Op.right{}, x, y0, at, ps, n, ix(After(Nt.Op.right{}, y0, at, ps), h), iy)
    case Nt.Op.left{} +y0:
      plain(Nt.Op.left{}, x, y0, at, ps, n, ix(After(Nt.Op.left{}, y0, at, ps), h), iy)

# the labels of a test
def Asks(+o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +n: Nu.Nums) -> Data:
  K.P2(La.Labs(x, n), K.P2(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), K.P2(La.Opt(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n))))

# the code of a test after that of its first word
def Test.after(+o: Nt.Test, y: Nt.Exp, +at: Em.At, ps: Is()) -> Is():
  Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)))

def test.last(+o: Nt.Test, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)), n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) ->
  K.P2(K.P2(La.Opt(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n)), Us.Knows(ps, n)):
  +qs = Em.Test.fin(o, Em.At.tmp(at), ps)
  join(La.Opt(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(qs, n), Us.Knows(Em.Test.fin(o, 0, Nil{}), n), Us.Knows(ps, n), second(Em.Test.is_two(o), rs => Em.Exp.put(y, at, rs), qs, La.Labs(y, n), n, h, c => iy(qs, c)), d => test.fin(o, Em.At.tmp(at), ps, n, d))

def asks(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, r: Has(x, Test.after(o, y, at, ps), n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) -> K.P2(Asks(o, x, y, n), Us.Knows(ps, n)):
  +zs = Em.Second.put(Em.Test.is_two(o), rs => Em.Exp.put(y, at, rs), Em.Test.fin(o, Em.At.tmp(at), ps))
  join(La.Labs(x, n), Us.Knows(Test.after(o, y, at, ps), n), K.P2(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), K.P2(La.Opt(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n))), Us.Knows(ps, n), r, a =>
    join(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), Us.Knows(zs, n), K.P2(La.Opt(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n)), Us.Knows(ps, n), test.mid(o, Em.At.tmp(at), zs, n, a), b => test.last(o, y, at, ps, n, b, iy)))

def branches(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, r: K.P2(Asks(o, x, y, n), Us.Knows(Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps), n)),
  ia: Us.Knows(Em.Exp.put(a, at, Nil{}), n) -> Has(a, Nil{}, n), ib: Us.Knows(Em.Exp.put(b, at, Nil{}), n) -> Has(b, Nil{}, n)) -> Has(Nt.Exp.if{o, x, y, a, b}, ps, n):
  (t, k) = r
  (lx, t1) = t
  (m, t2) = t1
  (two, f) = t2
  (ka, k1) = k
  (kb, kp) = k1
  ((lx, (m, (two, (f, (K.p2.fst(La.Labs(a, n), Unit, ia(ka)), K.p2.fst(La.Labs(b, n), Unit, ib(kb))))))), kp)

# FACT: the program uses the labels of an expression, and of the code after it
def exp(e: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, h: Us.Knows(Em.Exp.put(e, at, ps), n)) -> Has(e, ps, n):
  match e:
    case Nt.Exp.loc{_}:
      (Unit{}, h)
    case Nt.Exp.imm{w}:
      word(w, ps, n, h)
    case Nt.Exp.reg{i}:
      (Unit{}, reg(i, Em.At.hp(at), ps, n, h))
    case Nt.Exp.load{+x, +i}:
      exp(x, at, Em.Put.load(i, ps), n, h)
    case Nt.Exp.field{+k, +x, +i}:
      +s = Nt.Special.of(k)
      +qs = Em.Field.put(s, i, Em.At.tmp(at), ps)
      join(La.Labs(x, n), Us.Knows(qs, n), Us.Knows(Em.Field.put(s, i, 0, Nil{}), n), Us.Knows(ps, n), exp(x, at, qs, n, h), a => field(s, i, Em.At.tmp(at), ps, n, a))
    case Nt.Exp.byte{+x, +y}:
      +qs = Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))}))
      join(La.Labs(x, n), Us.Knows(Em.Exp.put(y, at, qs), n), La.Labs(y, n), Us.Knows(ps, n), exp(x, at, Em.Exp.put(y, at, qs), n, h), a => exp(y, at, qs, n, a))
    case Nt.Exp.op{+o, +x, +y}:
      op(o, y, x, at, ps, n, h, qs => a => exp(x, at, qs, n, a), qs => a => exp(y, at, qs, n, a))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +qs = Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)
      branches(o, x, y, a, b, at, ps, n, asks(o, x, y, at, qs, n, exp(x, at, Test.after(o, y, at, qs), n, h), rs => c => exp(y, at, rs, n, c)), c => exp(a, at, Nil{}, n, c), c => exp(b, at, Nil{}, n, c))
