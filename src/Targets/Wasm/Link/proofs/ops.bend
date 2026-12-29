# Link: the codes of operations and expressions fit
# =================================================
#
# The code of an expression pushes its word (put). It is valid when the expression is
# (Nt.Exp.is_valid).

import Base
import ../../../../Shared/f32.bend as F32
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ./adds.bend as Ad
import ./words.bend as Wo
import ./tests.bend as Te

def Is() -> Data:
  Ad.Is()

def Vs() -> Data:
  Ad.Vs()

# Operations
# ----------

# the width of what Prim.mid leaves
def Prim.wide(p: Nt.Prim) -> Bool:
  match p:
    case Nt.Prim.u32_add{}:
      False{}
    case Nt.Prim.u32_sub{}:
      False{}
    case Nt.Prim.u32_mul{}:
      False{}
    case _:
      True{}

def prim.mid(p: Nt.Prim, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Prim.mid(p, ps), ps, Con{True{}, us}, Con{Prim.wide(p), us}, c):
  match p:
    case Nt.Prim.nat_add{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.nat_sub{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.nat_mul{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.nat_div{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.nat_mod{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_div{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_mod{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.nat_double{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.nat_pred{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_add{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_sub{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_mul{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_and{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_or{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_xor{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_not{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_inc{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_shl{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_shr{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_shln{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_shrn{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_to_nat{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_count{Nt.Count.ones{}}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_count{Nt.Count.zeros{}}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_count{Nt.Count.log{}}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_from_nat{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_fit{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.word_u32{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.word_nat{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_word{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.f32{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.word_tail{_}:
      ({==}, ({==}, ({==}, (0n, {==}))))

# d kinds less, for d <= 34
def Down.plus(n: Nat) -> Bool:
  Bool.not(H.sign(Em.Hi(U32.add(2, U32.from_nat(n)), 0)))

def Tail.plus(n: Nat) -> Bool:
  Bool.not(H.sign(Em.Hi(Em.Kind.word(n), Em.Flag.data())))

def down(+d: U32, -ps: Is(), -us: Vs(), -c: Ad.Cx, h: Wo.Plus(Em.Hi(d, 0))) -> Ad.Adds(Em.Kind.down(d, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  ({==}, ({==}, (Ad.and(Bool.not(H.sign(Em.Hi(d, 0))), Ad.Fits(ps, c), Ad.Fits(ps, c), h, {==}), (0n, {==}))))

def tail(+n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx, h: {Nat.is_le(n, 32n) == True{} : Bool}) -> Ad.Adds(Em.Put.low(Em.Put.shr(1, Em.I64(Em.Hi(Em.Kind.word(n), Em.Flag.data()), 0, Em.Put.or(ps)))), ps, Con{True{}, us}, Con{True{}, us}, c):
  ({==}, ({==}, (Ad.and(Tail.plus(n), Ad.Fits(ps, c), Ad.Fits(ps, c), Wo.each(~Tail.plus, 32n, n, {==}, h), {==}), (0n, {==}))))

def One.plus(n: Nat) -> Bool:
  Bool.not(H.sign(Em.Hi(U32.add(1, U32.from_nat(n)), 0)))

def fit(+n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx, h: {Nat.is_le(n, 32n) == True{} : Bool}) -> Ad.Adds(Em.I64(0, Em.Kind.mask(n), Em.Put.and(Em.I64(Em.Hi(Em.Kind.word(n), Em.Flag.data()), 0, Em.Put.or(ps)))), ps, Con{True{}, us}, Con{True{}, us}, c):
  ({==}, ({==}, (Ad.and(Tail.plus(n), Ad.Fits(ps, c), Ad.Fits(ps, c), Wo.each(~Tail.plus, 32n, n, {==}, h), {==}), (0n, {==}))))

# p: its number of bits is no more than 32
def Prim.is_valid(p: Nt.Prim) -> Bool:
  match p:
    case Nt.Prim.u32_fit{n}:
      Nat.is_le(n, 32n)
    case Nt.Prim.word_u32{n}:
      Nat.is_le(n, 32n)
    case Nt.Prim.word_nat{n}:
      Nat.is_le(n, 32n)
    case Nt.Prim.word_tail{n}:
      Nat.is_le(n, 32n)
    case _:
      True{}

def prim.fin(p: Nt.Prim, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Te.Ok(t, c), v: {Prim.is_valid(p) == True{} : Bool}) -> Ad.Adds(Em.Prim.fin(p, t, ps), ps, Te.Two(Nt.Prim.is_two(p), Prim.wide(p), us), Con{True{}, us}, c):
  match p:
    case Nt.Prim.nat_add{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.nat_sub{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.nat_mul{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.nat_div{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.nat_mod{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.u32_div{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.u32_mod{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.nat_double{}:
      ({==}, (Te.t4(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.nat_pred{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_add{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_sub{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_mul{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_and{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_or{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_xor{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_not{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_inc{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_shl{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_shr{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_shln{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.u32_shrn{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.u32_to_nat{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_count{Nt.Count.ones{}}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_count{Nt.Count.zeros{}}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_count{Nt.Count.log{}}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_from_nat{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.u32_fit{+n}:
      fit(n, ps, us, c, v)
    case Nt.Prim.word_u32{+n}:
      down(U32.add(1, U32.from_nat(n)), ps, us, c, Wo.each(~One.plus, 32n, n, {==}, v))
    case Nt.Prim.word_nat{+n}:
      down(U32.add(2, U32.from_nat(n)), ps, us, c, Wo.each(~Down.plus, 32n, n, {==}, v))
    case Nt.Prim.u32_word{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Prim.f32{F32.Flo.add{}}:
      ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.f32{F32.Flo.sub{}}:
      ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.f32{F32.Flo.mul{}}:
      ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.f32{F32.Flo.div{}}:
      ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.f32{F32.Flo.sqrt{}}:
      ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.f32{F32.Flo.floor{}}:
      ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.f32{F32.Flo.ceil{}}:
      ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.f32{F32.Flo.trunc{}}:
      ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.f32{F32.Flo.convert{}}:
      ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Prim.word_tail{+n}:
      tail(n, ps, us, c, v)

def Op.wide(o: Nt.Op) -> Bool:
  match o:
    case Nt.Op.prim{p}:
      Prim.wide(p)
    case _:
      True{}

def op.mid(o: Nt.Op, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Op.mid(o, ps), ps, Con{True{}, us}, Con{Op.wide(o), us}, c):
  match o:
    case Nt.Op.q1{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.succ{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.cons{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.snoc{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.to_u32{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.label{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.build{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.odd{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.data{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.prim{+p}:
      prim.mid(p, ps, us, c)
    case Nt.Op.move{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.adr{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.fwd{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.u32_of_num{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.size{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.plus{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.minus{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.at{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.span{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.add{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.sub{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.half{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.words{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.slot{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.mul{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.num{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.arr{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.share{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.keep{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.own{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.fresh{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.count{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.from{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.right{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.left{}:
      ({==}, ({==}, ({==}, (0n, {==}))))

def prim.valid(p: Nt.Prim, h: {Nt.Op.is_valid(Nt.Op.prim{p}) == True{} : Bool}) -> {Prim.is_valid(p) == True{} : Bool}:
  match p:
    case Nt.Prim.nat_add{}:
      {==}
    case Nt.Prim.nat_sub{}:
      {==}
    case Nt.Prim.nat_mul{}:
      {==}
    case Nt.Prim.nat_div{}:
      {==}
    case Nt.Prim.nat_mod{}:
      {==}
    case Nt.Prim.u32_div{}:
      {==}
    case Nt.Prim.u32_mod{}:
      {==}
    case Nt.Prim.nat_double{}:
      {==}
    case Nt.Prim.nat_pred{}:
      {==}
    case Nt.Prim.u32_add{}:
      {==}
    case Nt.Prim.u32_sub{}:
      {==}
    case Nt.Prim.u32_mul{}:
      {==}
    case Nt.Prim.u32_and{}:
      {==}
    case Nt.Prim.u32_or{}:
      {==}
    case Nt.Prim.u32_xor{}:
      {==}
    case Nt.Prim.u32_not{}:
      {==}
    case Nt.Prim.u32_inc{}:
      {==}
    case Nt.Prim.u32_shl{}:
      {==}
    case Nt.Prim.u32_shr{}:
      {==}
    case Nt.Prim.u32_shln{}:
      {==}
    case Nt.Prim.u32_shrn{}:
      {==}
    case Nt.Prim.u32_to_nat{}:
      {==}
    case Nt.Prim.u32_count{Nt.Count.ones{}}:
      {==}
    case Nt.Prim.u32_count{Nt.Count.zeros{}}:
      {==}
    case Nt.Prim.u32_count{Nt.Count.log{}}:
      {==}
    case Nt.Prim.u32_from_nat{}:
      {==}
    case Nt.Prim.u32_fit{_}:
      h
    case Nt.Prim.word_u32{_}:
      h
    case Nt.Prim.word_nat{_}:
      h
    case Nt.Prim.u32_word{}:
      {==}
    case Nt.Prim.f32{_}:
      {==}
    case Nt.Prim.word_tail{_}:
      h

def op.fin(o: Nt.Op, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Te.Ok(t, c), v: {Nt.Op.is_valid(o) == True{} : Bool}) -> Ad.Adds(Em.Op.fin(o, t, ps), ps, Te.Two(Em.Op.is_two(o), Op.wide(o), us), Con{True{}, us}, c):
  match o:
    case Nt.Op.q1{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.succ{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.cons{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Op.snoc{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Op.to_u32{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.label{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.build{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Op.odd{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.data{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.prim{+p}:
      prim.fin(p, ps, us, t, c, h, prim.valid(p, v))
    case Nt.Op.move{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.adr{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.fwd{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.u32_of_num{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.size{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Op.plus{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.minus{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.at{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.span{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.add{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.sub{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.half{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.words{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.slot{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.mul{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.num{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.arr{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.share{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.keep{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.own{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.fresh{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Op.count{}:
      ({==}, (Te.t3(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Op.from{}:
      ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Op.right{}:
      ({==}, (Te.t4(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Op.left{}:
      ({==}, (Te.t4(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))

def Shift.small(n: Nat) -> Bool:
  U32.is_lt(U32.from_nat(n), 64)

def shift.small(+n: Nat, h: {Nat.is_lt(n, 32n) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(n), 64) == True{} : Bool}:
  Wo.each(~Shift.small, 31n, n, {==}, K.lt.le(n, 32n, h))

# a shift by a constant
def by.shl.if(ok: Bool, +n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx, e: {Nat.is_lt(n, 32n) == ok : Bool}) -> Ad.Adds(Em.Shift.by(ok, Em.Opcode.shl32{}, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  match ok:
    case True{}:
      ({==}, ({==}, (Ad.and(U32.is_lt(U32.from_nat(n), 64), Ad.Fits(ps, c), Ad.Fits(ps, c), shift.small(n, e), {==}), (0n, {==}))))
    case False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))

def by.shl(+n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Shift.by(Nat.is_lt(n, 32n), Em.Opcode.shl32{}, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  by.shl.if(Nat.is_lt(n, 32n), n, ps, us, c, {==})

# a shift by a constant
def by.shr.if(ok: Bool, +n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx, e: {Nat.is_lt(n, 32n) == ok : Bool}) -> Ad.Adds(Em.Shift.by(ok, Em.Opcode.shr32{}, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  match ok:
    case True{}:
      ({==}, ({==}, (Ad.and(U32.is_lt(U32.from_nat(n), 64), Ad.Fits(ps, c), Ad.Fits(ps, c), shift.small(n, e), {==}), (0n, {==}))))
    case False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))

def by.shr(+n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Shift.by(Nat.is_lt(n, 32n), Em.Opcode.shr32{}, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  by.shr.if(Nat.is_lt(n, 32n), n, ps, us, c, {==})

