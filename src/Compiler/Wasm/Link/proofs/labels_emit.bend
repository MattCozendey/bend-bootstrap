# Link: a code names the labels of its expressions
# ================================================
#
# When the program uses each label that the code of an expression names (Us.Knows), it uses
# those of the expression (La.Labs), and those of the code that comes after it (exp).

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ./nums.bend as Nu
import ./table.bend as Tb
import ./uses.bend as Us
import ./labs.bend as La
import ../../../../Shared/proofs/split.bend as By
import ./near.bend as Ne
import ../../../../Shared/proofs/lin.bend as L
import ../../Flat/proofs/terms.bend as Te
import ./terms.bend as Te2

def Is() -> Data:
  List<&2, Em.Instr>

# A and what comes after it, from which one gets C and D
def join(-A: Data, -B: Data, -C: Data, -D: Data, r: K.P2(A, B), f: B -> K.P2(C, D)) -> K.P2(K.P2(A, C), D):
  (a, b) = r
  {\{Tuple: c => d => ((a, c), d); \{}} : @s2: K.P2(C, D) -> K.P2(K.P2(A, C), D)}(f(b))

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

def count.tail(c: Nat, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.count(c, ps), n)) -> Us.Knows(ps, n):
  match c:
    case 0n:
      h
    case 1n++p:
      By.bool(Nat.is_lt(p, 15n), b => @h2: Us.Knows(Em.Is.count.if(b, 1n+p, ps), n) -> Us.Knows(ps, n), h2 => h2, h2 => h2)(h)

def count.swap(c: Nat, -qs: Is(), -n: Nu.Nums, +g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.count(c, qs), n):
  match c:
    case 0n:
      g
    case 1n++p:
      By.bool(Nat.is_lt(p, 15n), b => Us.Knows(Em.Is.count.if(b, 1n+p, qs), n), g, g)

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

def cell.tail(c: Nat, -k: Tb.Key(), -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.cell(c, k, ps), n)) -> Us.Knows(ps, n):
  match c:
    case 0n:
      (_, r) = h
      r
    case 1n++p:
      {\{True: \{Tuple: _ => r2 => r2; \{}}; \{False: h2 => h2; \{}}} : @b2: Bool -> @h2: Us.Knows(Em.Is.cell.if(b2, 1n+p, k, ps), n) -> Us.Knows(ps, n)}(Nat.is_lt(p, 15n), h)

def cell.swap(c: Nat, -k: Tb.Key(), -ps: Is(), -qs: Is(), -n: Nu.Nums, h: Us.Knows(Em.Is.cell(c, k, ps), n), g: Us.Knows(qs, n)) -> Us.Knows(Em.Is.cell(c, k, qs), n):
  match c:
    case 0n:
      (a, _) = h
      (a, g)
    case 1n++p:
      {\{True: \{Tuple: a2 => _ => (a2, g); \{}}; \{False: h2 => g; \{}}} : @b2: Bool -> @h2: Us.Knows(Em.Is.cell.if(b2, 1n+p, k, ps), n) -> Us.Knows(Em.Is.cell.if(b2, 1n+p, k, qs), n)}(Nat.is_lt(p, 15n), h)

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
      fields.if(Te2.is_eq.of2(s, c), c, t, ps, n, h)
    case Nt.Special.succ{}:
      fields.if(Te2.is_eq.of2(s, c), c, t, ps, n, h)
    case Nt.Special.wnil{}:
      fields.if(Te2.is_eq.of2(s, c), c, t, ps, n, h)
    case Nt.Special.wcon{}:
      fields.if(Te2.is_eq.of2(s, c), c, t, ps, n, h)
    case Nt.Special.u32{}:
      fields.if(Te2.is_eq.of2(s, c), c, t, ps, n, h)

# the code after the first question of Is.exact
def Exact.more(+c: Nat, +k: Tb.Key(), +t: U32, ps: Is()) -> Is():
  Te.get.packed(t, c, k, ps)

def exact.if(same: Bool, +s: Nt.Special, +k: Tb.Key(), +c: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +h: Us.Knows(Em.Is.exact.if(same, s, k, c, t, ps), n)) -> K.P2(Us.Knows(Em.Is.exact.if(same, s, k, c, 0, Nil{}), n), Us.Knows(ps, n)):
  match same:
    case True{}:
      -t1 = Em.Put.either(Em.Put.both(ps))
      +r = {ctor.tail(s, k, t, Exact.more(c, k, t, ps), n, h) : Us.Knows(Em.Is.cell(c, k, t1), n)}
      (ctor.swap(s, k, t, 0, Exact.more(c, k, t, ps), Exact.more(c, k, 0, Nil{}), n, h, cell.swap(c, k, t1, Em.Put.either(Em.Put.both(Nil{})), n, r, Unit{})), cell.tail(c, k, t1, n, r))
    case False{}:
      (cell.swap(c, k, ps, Nil{}, n, h, Unit{}), cell.tail(c, k, ps, n, h))

def exact(s: Nt.Special, +k: Tb.Key(), +c: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +h: Us.Knows(Em.Is.exact(s, k, c, t, ps), n)) -> K.P2(Us.Knows(Em.Is.exact(s, k, c, 0, Nil{}), n), Us.Knows(ps, n)):
  match s:
    case Nt.Special.none{}:
      (cell.swap(c, k, ps, Nil{}, n, h, Unit{}), cell.tail(c, k, ps, n, h))
    case Nt.Special.zero{}:
      exact.if(Te2.is_eq.of2(s, c), s, k, c, t, ps, n, h)
    case Nt.Special.succ{}:
      exact.if(Te2.is_eq.of2(s, c), s, k, c, t, ps, n, h)
    case Nt.Special.wnil{}:
      exact.if(Te2.is_eq.of2(s, c), s, k, c, t, ps, n, h)
    case Nt.Special.wcon{}:
      exact.if(Te2.is_eq.of2(s, c), s, k, c, t, ps, n, h)
    case Nt.Special.u32{}:
      exact.if(Te2.is_eq.of2(s, c), s, k, c, t, ps, n, h)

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

def shift.by(b: Bool, -o: Em.Opcode, -c: U32, -ps: Is(), -n: Nu.Nums, h: Us.Knows(Em.Shift.by(b, o, c, ps), n)) -> Us.Knows(ps, n):
  match b:
    case True{}:
      h
    case False{}:
      h

# Expressions
# -----------

# what the walk over an expression gives
def Has(+e: Nt.Exp, -ps: Is(), +n: Nu.Nums) -> Data:
  K.P2(La.Labs(e, n), Us.Knows(ps, n))

# the second word of a test or an operation, if it has one
def second(two: Bool, -y: Is() -> Is(), -qs: Is(), -G: Data, -n: Nu.Nums, h: Us.Knows(Em.Second.put(two, y, qs), n), iy: Us.Knows(y(qs), n) -> K.P2(G, Us.Knows(qs, n))) -> K.P2(L.When(two, G), Us.Knows(qs, n)):
  match two:
    case True{}:
      iy(h)
    case False{}:
      (Unit{}, h)

# the code of an operation after that of its first word
# the labels of an operation, but for those of its first word
def Rest(+o: Nt.Op, y: Nt.Exp, +n: Nu.Nums) -> Data:
  K.P2(Us.Knows(Em.Op.mid(o, Nil{}), n), L.When(Nt.Op.is_two(o), La.Labs(y, n)))

# Exp.put has a shorter code for some operations of a constant
# the short code names no label
def near(+n0: Ne.Near, +x: Nt.Exp, +ps: Is(), +n: Nu.Nums, r: Has(x, Ne.Near.code(n0, ps), n)) -> Has(Nt.Exp.op{Ne.Near.op(n0), x, Nt.Exp.imm{Ne.Near.wd(n0)}}, ps, n):
  (lx, a) = r
  ((lx, {\{Ne.Near.plus: _ => (Unit{}, Unit{}); \{Ne.Near.minus: _ => (Unit{}, Unit{}); \{Ne.Near.shln: _ => (Unit{}, Unit{}); \{Ne.Near.shrn: _ => (Unit{}, Unit{}); \{}}}}} : @m: Ne.Near -> Rest(Ne.Near.op(m), Nt.Exp.imm{Ne.Near.wd(m)}, n)}(n0)),
    {\{Ne.Near.plus: _ => h => h; \{Ne.Near.minus: _ => h => h; \{Ne.Near.shln: +j => h => shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps, n, h); \{Ne.Near.shrn: +j => h => shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps, n, h); \{}}}}} : @m: Ne.Near -> @h: Us.Knows(Ne.Near.code(m, ps), n) -> Us.Knows(ps, n)}(n0, a))

# the labels of a test
def Asks(+o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +n: Nu.Nums) -> Data:
  K.P2(La.Labs(x, n), K.P2(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), K.P2(L.When(Em.Test.is_two(o), La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n))))

# the code of a test after that of its first word
def Test.after(+o: Nt.Test, y: Nt.Exp, +at: Em.At, ps: Is()) -> Is():
  Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Test.fin(o, Em.At.tmp(at), ps)))

def asks(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, r: Has(x, Test.after(o, y, at, ps), n), iy: @+qs: Is() -> Us.Knows(Em.Exp.put(y, at, qs), n) -> Has(y, qs, n)) -> K.P2(Asks(o, x, y, n), Us.Knows(ps, n)):
  +t2 = Em.Test.is_two(o)
  -t1 = K.P2(L.When(t2, La.Labs(y, n)), Us.Knows(Em.Test.fin(o, 0, Nil{}), n))
  +zs = Em.Second.put(t2, rs => Em.Exp.put(y, at, rs), Em.Test.fin(o, Em.At.tmp(at), ps))
  join(La.Labs(x, n), Us.Knows(Test.after(o, y, at, ps), n), K.P2(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), t1), Us.Knows(ps, n), r, a =>
    join(Us.Knows(Em.Test.mid(o, 0, Nil{}), n), Us.Knows(zs, n), t1, Us.Knows(ps, n), {\{Nt.Test.bits: \{Tuple: a2 => \{Tuple: c => d => ((a2, (c, Unit{})), d); \{}}; \{}}; \{Nt.Test.rel: _ => h2 => (Unit{}, h2); \{Nt.Test.num: _ => h2 => (Unit{}, h2); \{Nt.Test.eq: h2 => (Unit{}, h2); \{Nt.Test.lt: h2 => (Unit{}, h2); \{Nt.Test.is_ctor: h2 => (Unit{}, h2); \{Nt.Test.ctor: _ => h2 => (Unit{}, h2); \{Nt.Test.count: _ => _ => h2 => (Unit{}, h2); \{Nt.Test.exact: _ => _ => h2 => (Unit{}, h2); \{Nt.Test.is_pair: h2 => (Unit{}, h2); \{Nt.Test.pair: _ => h2 => (Unit{}, h2); \{Nt.Test.live: h2 => (Unit{}, h2); \{Nt.Test.fun: h2 => (Unit{}, h2); \{Nt.Test.exp: h2 => (Unit{}, h2); \{Nt.Test.is_lab: h2 => (Unit{}, h2); \{Nt.Test.lab: _ => h2 => (Unit{}, h2); \{Nt.Test.same: h2 => (Unit{}, h2); \{Nt.Test.rfl: h2 => (Unit{}, h2); \{Nt.Test.nil: h2 => (Unit{}, h2); \{Nt.Test.con: h2 => (Unit{}, h2); \{Nt.Test.none: h2 => (Unit{}, h2); \{Nt.Test.small: h2 => (Unit{}, h2); \{Nt.Test.ptr: h2 => (Unit{}, h2); \{Nt.Test.data: h2 => (Unit{}, h2); \{Nt.Test.fwd: h2 => (Unit{}, h2); \{Nt.Test.arr: h2 => (Unit{}, h2); \{Nt.Test.unique: h2 => (Unit{}, h2); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @o2: Nt.Test -> @h2: Us.Knows(Em.Test.mid(o2, Em.At.tmp(at), zs), n) -> K.P2(Us.Knows(Em.Test.mid(o2, 0, Nil{}), n), Us.Knows(zs, n))}(o, a), b => (+qs2 = Em.Test.fin(o, Em.At.tmp(at), ps); join(L.When(t2, La.Labs(y, n)), Us.Knows(qs2, n), Us.Knows(Em.Test.fin(o, 0, Nil{}), n), Us.Knows(ps, n), second(t2, rs2 => Em.Exp.put(y, at, rs2), qs2, La.Labs(y, n), n, b, c2 => iy(qs2, c2)), d2 => test.fin(o, Em.At.tmp(at), ps, n, d2)))))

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
      (Unit{}, By.nat(i, i2 => @h2: Us.Knows(Em.Reg.put(i2, Em.At.hp(at), ps), n) -> Us.Knows(ps, n), h2 => {\{Em.Hp.global: h3 => h3; \{Em.Hp.local: _ => +c2 => h3 => By.bool(U32.is_zero(c2), b2 => @h22: Us.Knows(Em.Put.more.if(b2, c2, ps), n) -> Us.Knows(ps, n), h22 => h22, h22 => h22)(h3); \{}}} : @hp2: Em.Hp -> @h3: Us.Knows(Em.Hp.get(hp2, ps), n) -> Us.Knows(ps, n)}(Em.At.hp(at), h2), _ => h2 => h2)(h))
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
      Ne.ops(o2 => y2 => c => (Us.Knows(c, n) -> (@+qs3: Is() -> Us.Knows(Em.Exp.put(x, at, qs3), n) -> Has(x, qs3, n)) -> (@+qs3: Is() -> Us.Knows(Em.Exp.put(y2, at, qs3), n) -> Has(y2, qs3, n)) -> Has(Nt.Exp.op{o2, x, y2}, ps, n)), o, y, x, at, ps, +n2 => h2 => jx => _ => near(n2, x, ps, n, jx(Ne.Near.code(n2, ps), h2)), +o2 => +y2 => h2 => jx => jy => (+t1 = Nt.Op.is_two(o2); join(La.Labs(x, n), Us.Knows(Ne.After(o2, y2, at, ps), n), Rest(o2, y2, n), Us.Knows(ps, n), jx(Ne.After(o2, y2, at, ps), h2), a3 => (+qs2 = Em.Op.fin(o2, Em.At.tmp(at), ps); +zs = Em.Second.put(t1, rs => Em.Exp.put(y2, at, rs), qs2); join(Us.Knows(Em.Op.mid(o2, Nil{}), n), Us.Knows(zs, n), L.When(t1, La.Labs(y2, n)), Us.Knows(ps, n), op.mid(o2, zs, n, a3), a2 => then(L.When(t1, La.Labs(y2, n)), Us.Knows(qs2, n), Us.Knows(ps, n), second(t1, rs => Em.Exp.put(y2, at, rs), qs2, La.Labs(y2, n), n, a2, b => jy(qs2, b)), c => {\{Nt.Op.prim: p => h22 => prim.fin(p, Em.At.tmp(at), ps, n, h22); \{Nt.Op.q1: h22 => h22; \{Nt.Op.succ: h22 => h22; \{Nt.Op.cons: h22 => h22; \{Nt.Op.snoc: h22 => h22; \{Nt.Op.to_u32: h22 => h22; \{Nt.Op.label: h22 => h22; \{Nt.Op.build: h22 => h22; \{Nt.Op.odd: h22 => h22; \{Nt.Op.data: h22 => h22; \{Nt.Op.move: h22 => h22; \{Nt.Op.adr: h22 => h22; \{Nt.Op.fwd: h22 => h22; \{Nt.Op.u32_of_num: h22 => h22; \{Nt.Op.size: h22 => h22; \{Nt.Op.plus: h22 => h22; \{Nt.Op.minus: h22 => h22; \{Nt.Op.at: h22 => h22; \{Nt.Op.span: h22 => h22; \{Nt.Op.add: h22 => h22; \{Nt.Op.sub: h22 => h22; \{Nt.Op.half: h22 => h22; \{Nt.Op.words: h22 => h22; \{Nt.Op.slot: h22 => h22; \{Nt.Op.mul: h22 => h22; \{Nt.Op.num: h22 => h22; \{Nt.Op.arr: h22 => h22; \{Nt.Op.share: h22 => h22; \{Nt.Op.keep: h22 => h22; \{Nt.Op.own: h22 => h22; \{Nt.Op.fresh: h22 => h22; \{Nt.Op.count: h22 => h22; \{Nt.Op.from: h22 => h22; \{Nt.Op.right: h22 => h22; \{Nt.Op.left: h22 => h22; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @o22: Nt.Op -> @h22: Us.Knows(Em.Op.fin(o22, Em.At.tmp(at), ps), n) -> Us.Knows(ps, n)}(o2, c)))))))(h, qs => a => exp(x, at, qs, n, a), qs => a => exp(y, at, qs, n, a))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +qs = Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)
      branches(o, x, y, a, b, at, ps, n, asks(o, x, y, at, qs, n, exp(x, at, Test.after(o, y, at, qs), n, h), rs => c => exp(y, at, rs, n, c)), c => exp(a, at, Nil{}, n, c), c => exp(b, at, Nil{}, n, c))
