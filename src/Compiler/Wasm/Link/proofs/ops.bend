# Link: the codes of operations and expressions fit
# =================================================
#
# The code of an expression pushes its word (put). It is valid when the expression is
# (Nt.Exp.is_valid).

import Base
import ../../../../Shared/f32.bend as F32
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ./adds.bend as Ad
import ./words.bend as Wo
import ./tests.bend as Te
import ../../../../Shared/proofs/split.bend as By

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

def One.plus(n: Nat) -> Bool:
  Bool.not(H.sign(Em.Hi(U32.add(1, U32.from_nat(n)), 0)))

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

def op.fin(o: Nt.Op, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Te.Ok(t, c), v: {Nt.Op.is_valid(o) == True{} : Bool}) -> Ad.Adds(Em.Op.fin(o, t, ps), ps, Te.Two(Nt.Op.is_two(o), Op.wide(o), us), Con{True{}, us}, c):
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
      {\{Nt.Prim.nat_add: v2 => ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{Nt.Prim.nat_sub: v2 => ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{Nt.Prim.nat_mul: v2 => ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{Nt.Prim.nat_div: v2 => ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{Nt.Prim.nat_mod: v2 => ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{Nt.Prim.u32_div: v2 => ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{Nt.Prim.u32_mod: v2 => ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{Nt.Prim.nat_double: v2 => ({==}, (Te.t4(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{Nt.Prim.nat_pred: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_add: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_sub: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_mul: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_and: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_or: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_xor: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_not: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_inc: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_shl: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_shr: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_shln: v2 => ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{Nt.Prim.u32_shrn: v2 => ({==}, (Te.t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{Nt.Prim.u32_to_nat: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_count: \{Nt.Count.ones: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Count.zeros: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Count.log: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{}}}}; \{Nt.Prim.u32_from_nat: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.u32_fit: +n => v2 => ({==}, ({==}, (Ad.and(Tail.plus(n), Ad.Fits(ps, c), Ad.Fits(ps, c), Wo.each(~Tail.plus, 32n, n, {==}, v2), {==}), (0n, {==})))); \{Nt.Prim.word_u32: +n => v2 => down(U32.add(1, U32.from_nat(n)), ps, us, c, Wo.each(~One.plus, 32n, n, {==}, v2)); \{Nt.Prim.word_nat: +n => v2 => down(U32.add(2, U32.from_nat(n)), ps, us, c, Wo.each(~Down.plus, 32n, n, {==}, v2)); \{Nt.Prim.u32_word: v2 => ({==}, ({==}, ({==}, (0n, {==})))); \{Nt.Prim.f32: \{F32.Flo.add: v2 => ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{F32.Flo.sub: v2 => ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{F32.Flo.mul: v2 => ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{F32.Flo.div: v2 => ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{F32.Flo.sqrt: v2 => ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{F32.Flo.floor: v2 => ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{F32.Flo.ceil: v2 => ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{F32.Flo.trunc: v2 => ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{F32.Flo.convert: v2 => ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==})))); \{}}}}}}}}}}; \{Nt.Prim.word_tail: +n => v2 => ({==}, ({==}, (Ad.and(Tail.plus(n), Ad.Fits(ps, c), Ad.Fits(ps, c), Wo.each(~Tail.plus, 32n, n, {==}, v2), {==}), (0n, {==})))); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @p2: Nt.Prim -> @v2: {Prim.is_valid(p2) == True{} : Bool} -> Ad.Adds(Em.Prim.fin(p2, t, ps), ps, Te.Two(Nt.Prim.is_two(p2), Prim.wide(p2), us), Con{True{}, us}, c)}(p, {\{Nt.Prim.nat_add: h2 => {==}; \{Nt.Prim.nat_sub: h2 => {==}; \{Nt.Prim.nat_mul: h2 => {==}; \{Nt.Prim.nat_div: h2 => {==}; \{Nt.Prim.nat_mod: h2 => {==}; \{Nt.Prim.u32_div: h2 => {==}; \{Nt.Prim.u32_mod: h2 => {==}; \{Nt.Prim.nat_double: h2 => {==}; \{Nt.Prim.nat_pred: h2 => {==}; \{Nt.Prim.u32_add: h2 => {==}; \{Nt.Prim.u32_sub: h2 => {==}; \{Nt.Prim.u32_mul: h2 => {==}; \{Nt.Prim.u32_and: h2 => {==}; \{Nt.Prim.u32_or: h2 => {==}; \{Nt.Prim.u32_xor: h2 => {==}; \{Nt.Prim.u32_not: h2 => {==}; \{Nt.Prim.u32_inc: h2 => {==}; \{Nt.Prim.u32_shl: h2 => {==}; \{Nt.Prim.u32_shr: h2 => {==}; \{Nt.Prim.u32_shln: h2 => {==}; \{Nt.Prim.u32_shrn: h2 => {==}; \{Nt.Prim.u32_to_nat: h2 => {==}; \{Nt.Prim.u32_count: \{Nt.Count.ones: h2 => {==}; \{Nt.Count.zeros: h2 => {==}; \{Nt.Count.log: h2 => {==}; \{}}}}; \{Nt.Prim.u32_from_nat: h2 => {==}; \{Nt.Prim.u32_fit: _ => h2 => h2; \{Nt.Prim.word_u32: _ => h2 => h2; \{Nt.Prim.word_nat: _ => h2 => h2; \{Nt.Prim.u32_word: h2 => {==}; \{Nt.Prim.f32: _ => h2 => {==}; \{Nt.Prim.word_tail: _ => h2 => h2; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @p3: Nt.Prim -> @h2: {Nt.Op.is_valid(Nt.Op.prim{p3}) == True{} : Bool} -> {Prim.is_valid(p3) == True{} : Bool}}(p, v))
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

def by.shl(+n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Shift.by(Nat.is_lt(n, 32n), Em.Opcode.shl32{}, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  By.bool.of(Nat.is_lt(n, 32n), ok => Ad.Adds(Em.Shift.by(ok, Em.Opcode.shl32{}, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c), e => ({==}, ({==}, (Ad.and(U32.is_lt(U32.from_nat(n), 64), Ad.Fits(ps, c), Ad.Fits(ps, c), shift.small(n, e), {==}), (0n, {==})))), e => ({==}, ({==}, ({==}, (0n, {==})))))

def by.shr(+n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Shift.by(Nat.is_lt(n, 32n), Em.Opcode.shr32{}, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  By.bool.of(Nat.is_lt(n, 32n), ok => Ad.Adds(Em.Shift.by(ok, Em.Opcode.shr32{}, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c), e => ({==}, ({==}, (Ad.and(U32.is_lt(U32.from_nat(n), 64), Ad.Fits(ps, c), Ad.Fits(ps, c), shift.small(n, e), {==}), (0n, {==})))), e => ({==}, ({==}, ({==}, (0n, {==})))))

