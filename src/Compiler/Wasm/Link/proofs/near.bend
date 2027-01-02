# Link: an operation of an expression with a constant
# =================================================
#
# With a constant as its second word, four operations have a shorter code (Em.Exp.put).
# ops: what holds for each of these four, and for the long code of every operation, holds
# for the code of an operation.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ./place.bend as Pc
import ../../Build/proofs/terms.bend as Te

type Near is Data:
  Near.plus{j: Nat}
  Near.minus{j: Nat}
  Near.shln{j: Nat}
  Near.shrn{j: Nat}

def Near.op(n: Near) -> Nt.Op:
  match n:
    case Near.plus{_}:
      Nt.Op.plus{}
    case Near.minus{_}:
      Nt.Op.minus{}
    case Near.shln{_}:
      Te.prim.u32_shln()
    case Near.shrn{_}:
      Te.prim.u32_shrn()

# the constant
def Near.wd(n: Near) -> Nt.Wd:
  match n:
    case Near.plus{j}:
      Nt.Wd.num{j}
    case Near.minus{j}:
      Nt.Wd.num{j}
    case Near.shln{j}:
      Nt.Wd.nat{j}
    case Near.shrn{j}:
      Nt.Wd.nat{j}

# the short code, after that of the first word
def Near.code(n: Near, ps: Pc.Is()) -> Pc.Is():
  match n:
    case Near.plus{j}:
      Em.Eight.put(j, Em.Put.add(ps))
    case Near.minus{j}:
      Em.Eight.put(j, Em.Put.sub(ps))
    case Near.shln{+j}:
      Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps)
    case Near.shrn{+j}:
      Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps)

# the long code, after that of the first word
def After(+o: Nt.Op, y: Nt.Exp, +at: Em.At, ps: Pc.Is()) -> Pc.Is():
  Em.Op.mid(o, Em.Second.put(Nt.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)))

def ops(-G: Nt.Op -> Nt.Exp -> Pc.Is() -> Type, o: Nt.Op, y: Nt.Exp, -x: Nt.Exp, -at: Em.At, -ps: Pc.Is(),
  short: @n: Near -> G(Near.op(n), Nt.Exp.imm{Near.wd(n)}, Em.Exp.put(x, at, Near.code(n, ps))),
  long: @o2: Nt.Op -> @y2: Nt.Exp -> G(o2, y2, Em.Exp.put(x, at, After(o2, y2, at, ps)))) -> G(o, y, Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps)):
  match o y:
    case Nt.Op.prim{Nt.Prim.nat_add{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.nat_sub{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.nat_mul{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.nat_div{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.nat_mod{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_div{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_mod{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.nat_double{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.nat_pred{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_add{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_sub{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_mul{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_and{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_or{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_xor{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_not{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_inc{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_shl{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_shr{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.nat{j}}:
      short(Near.shln{j})
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.loc{_}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.reg{_}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.load{_, _}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.field{_, _, _}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.byte{_, _}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.op{_, _, _}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.if{_, _, _, _, _}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.ctor{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.odd{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.lab{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.rfl{}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.opq{}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.nil{}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.word{_, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.u32{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.fun{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.exp{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.none{}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.fwd{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.adr{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.num{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.raw{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.nat{j}}:
      short(Near.shrn{j})
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.loc{_}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.reg{_}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.load{_, _}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.field{_, _, _}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.byte{_, _}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.op{_, _, _}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.if{_, _, _, _, _}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.ctor{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.odd{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.lab{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.rfl{}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.opq{}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.nil{}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.word{_, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.u32{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.fun{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.exp{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.none{}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.fwd{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.adr{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.num{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.raw{_}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_to_nat{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_count{_}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_from_nat{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_fit{_}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.word_u32{_}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.word_nat{_}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.u32_word{}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.word_tail{_}} y0:
      long(o, y0)
    case Nt.Op.prim{Nt.Prim.f32{_}} y0:
      long(o, y0)
    case Nt.Op.q1{} y0:
      long(o, y0)
    case Nt.Op.succ{} y0:
      long(o, y0)
    case Nt.Op.cons{} y0:
      long(o, y0)
    case Nt.Op.snoc{} y0:
      long(o, y0)
    case Nt.Op.to_u32{} y0:
      long(o, y0)
    case Nt.Op.label{} y0:
      long(o, y0)
    case Nt.Op.build{} y0:
      long(o, y0)
    case Nt.Op.odd{} y0:
      long(o, y0)
    case Nt.Op.data{} y0:
      long(o, y0)
    case Nt.Op.move{} y0:
      long(o, y0)
    case Nt.Op.adr{} y0:
      long(o, y0)
    case Nt.Op.fwd{} y0:
      long(o, y0)
    case Nt.Op.u32_of_num{} y0:
      long(o, y0)
    case Nt.Op.size{} y0:
      long(o, y0)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.num{j}}:
      short(Near.plus{j})
    case Nt.Op.plus{} Nt.Exp.loc{_}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.reg{_}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.load{_, _}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.field{_, _, _}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.byte{_, _}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.op{_, _, _}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.if{_, _, _, _, _}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.ctor{_}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.odd{_}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.lab{_}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.rfl{}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.opq{}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.nil{}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.nat{_}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.word{_, _}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.u32{_}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.fun{_}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.exp{_}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.none{}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.fwd{_}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.adr{_}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.raw{_}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.num{j}}:
      short(Near.minus{j})
    case Nt.Op.minus{} Nt.Exp.loc{_}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.reg{_}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.load{_, _}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.field{_, _, _}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.byte{_, _}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.op{_, _, _}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.if{_, _, _, _, _}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.ctor{_}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.odd{_}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.lab{_}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.rfl{}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.opq{}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.nil{}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.nat{_}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.word{_, _}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.u32{_}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.fun{_}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.exp{_}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.none{}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.fwd{_}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.adr{_}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.raw{_}}:
      long(o, y)
    case Nt.Op.at{} y0:
      long(o, y0)
    case Nt.Op.span{} y0:
      long(o, y0)
    case Nt.Op.add{} y0:
      long(o, y0)
    case Nt.Op.sub{} y0:
      long(o, y0)
    case Nt.Op.half{} y0:
      long(o, y0)
    case Nt.Op.words{} y0:
      long(o, y0)
    case Nt.Op.slot{} y0:
      long(o, y0)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      long(o, y)
    case Nt.Op.minus{} Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      long(o, y)
    case Nt.Op.plus{} Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shrn{}} Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      long(o, y)
    case Nt.Op.prim{Nt.Prim.u32_shln{}} Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      long(o, y)
    case Nt.Op.mul{} y0:
      long(o, y0)
    case Nt.Op.num{} y0:
      long(o, y0)
    case Nt.Op.arr{} y0:
      long(o, y0)
    case Nt.Op.share{} y0:
      long(o, y0)
    case Nt.Op.keep{} y0:
      long(o, y0)
    case Nt.Op.own{} y0:
      long(o, y0)
    case Nt.Op.fresh{} y0:
      long(o, y0)
    case Nt.Op.count{} y0:
      long(o, y0)
    case Nt.Op.from{} y0:
      long(o, y0)
    case Nt.Op.right{} y0:
      long(o, y0)
    case Nt.Op.left{} y0:
      long(o, y0)
