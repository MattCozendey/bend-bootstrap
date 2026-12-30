# Link: the five shapes of Exp.put on an operation
# ================================================
#
# Shared view of Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps): four constant-folded
# shortcuts (u32_shln/u32_shrn by nat, plus/minus by num) and the plain form.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em

def Is() -> Data:
  List<&2, Em.Instr>

def After(+o: Nt.Op, y: Nt.Exp, +at: Em.At, ps: Is()) -> Is():
  Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps)))

type Put<-o: Nt.Op, -x: Nt.Exp, -y: Nt.Exp, -at: Em.At, -ps: Is()> is Type:
  Put.shln{+j: Nat, eo: {o == Nt.Op.prim{Nt.Prim.u32_shln{}} : Nt.Op}, ey: {y == Nt.Exp.imm{Nt.Wd.nat{j}} : Nt.Exp}, ep: {Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps) == Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shl32{}, U32.from_nat(j), ps)) : Is()}}
  Put.shrn{+j: Nat, eo: {o == Nt.Op.prim{Nt.Prim.u32_shrn{}} : Nt.Op}, ey: {y == Nt.Exp.imm{Nt.Wd.nat{j}} : Nt.Exp}, ep: {Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps) == Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(j, 32n), Em.Opcode.shr32{}, U32.from_nat(j), ps)) : Is()}}
  Put.plus{+j: Nat, eo: {o == Nt.Op.plus{} : Nt.Op}, ey: {y == Nt.Exp.imm{Nt.Wd.num{j}} : Nt.Exp}, ep: {Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps) == Em.Exp.put(x, at, Em.Eight.put(j, Em.Put.add(ps))) : Is()}}
  Put.minus{+j: Nat, eo: {o == Nt.Op.minus{} : Nt.Op}, ey: {y == Nt.Exp.imm{Nt.Wd.num{j}} : Nt.Exp}, ep: {Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps) == Em.Exp.put(x, at, Em.Eight.put(j, Em.Put.sub(ps))) : Is()}}
  Put.plain{ep: {Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps) == Em.Exp.put(x, at, After(o, y, at, ps)) : Is()}}

def wd.shln(w: Nt.Wd, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{w}, at, ps>:
  match w:
    case Nt.Wd.nat{+j}: Put.shln{j, {==}, {==}, {==}}
    case Nt.Wd.ptr{_, _, _, _}: Put.plain{{==}}
    case Nt.Wd.ctor{_}: Put.plain{{==}}
    case Nt.Wd.odd{_}: Put.plain{{==}}
    case Nt.Wd.lab{_}: Put.plain{{==}}
    case Nt.Wd.rfl{}: Put.plain{{==}}
    case Nt.Wd.opq{}: Put.plain{{==}}
    case Nt.Wd.nil{}: Put.plain{{==}}
    case Nt.Wd.word{_, _}: Put.plain{{==}}
    case Nt.Wd.u32{_}: Put.plain{{==}}
    case Nt.Wd.fun{_}: Put.plain{{==}}
    case Nt.Wd.exp{_}: Put.plain{{==}}
    case Nt.Wd.none{}: Put.plain{{==}}
    case Nt.Wd.hdr{_, _}: Put.plain{{==}}
    case Nt.Wd.fwd{_}: Put.plain{{==}}
    case Nt.Wd.adr{_}: Put.plain{{==}}
    case Nt.Wd.num{_}: Put.plain{{==}}
    case Nt.Wd.slot{_, _}: Put.plain{{==}}
    case Nt.Wd.raw{_}: Put.plain{{==}}
    case Nt.Wd.arr{_, _, _, _}: Put.plain{{==}}
    case Nt.Wd.flat{_, _}: Put.plain{{==}}

def exp.shln(y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.prim{Nt.Prim.u32_shln{}}, x, y, at, ps>:
  match y:
    case Nt.Exp.imm{w}: wd.shln(w, x, at, ps)
    case Nt.Exp.loc{_}: Put.plain{{==}}
    case Nt.Exp.reg{_}: Put.plain{{==}}
    case Nt.Exp.load{_, _}: Put.plain{{==}}
    case Nt.Exp.field{_, _, _}: Put.plain{{==}}
    case Nt.Exp.byte{_, _}: Put.plain{{==}}
    case Nt.Exp.op{_, _, _}: Put.plain{{==}}
    case Nt.Exp.if{_, _, _, _, _}: Put.plain{{==}}

def wd.shrn(w: Nt.Wd, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{w}, at, ps>:
  match w:
    case Nt.Wd.nat{+j}: Put.shrn{j, {==}, {==}, {==}}
    case Nt.Wd.ptr{_, _, _, _}: Put.plain{{==}}
    case Nt.Wd.ctor{_}: Put.plain{{==}}
    case Nt.Wd.odd{_}: Put.plain{{==}}
    case Nt.Wd.lab{_}: Put.plain{{==}}
    case Nt.Wd.rfl{}: Put.plain{{==}}
    case Nt.Wd.opq{}: Put.plain{{==}}
    case Nt.Wd.nil{}: Put.plain{{==}}
    case Nt.Wd.word{_, _}: Put.plain{{==}}
    case Nt.Wd.u32{_}: Put.plain{{==}}
    case Nt.Wd.fun{_}: Put.plain{{==}}
    case Nt.Wd.exp{_}: Put.plain{{==}}
    case Nt.Wd.none{}: Put.plain{{==}}
    case Nt.Wd.hdr{_, _}: Put.plain{{==}}
    case Nt.Wd.fwd{_}: Put.plain{{==}}
    case Nt.Wd.adr{_}: Put.plain{{==}}
    case Nt.Wd.num{_}: Put.plain{{==}}
    case Nt.Wd.slot{_, _}: Put.plain{{==}}
    case Nt.Wd.raw{_}: Put.plain{{==}}
    case Nt.Wd.arr{_, _, _, _}: Put.plain{{==}}
    case Nt.Wd.flat{_, _}: Put.plain{{==}}

def exp.shrn(y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, y, at, ps>:
  match y:
    case Nt.Exp.imm{w}: wd.shrn(w, x, at, ps)
    case Nt.Exp.loc{_}: Put.plain{{==}}
    case Nt.Exp.reg{_}: Put.plain{{==}}
    case Nt.Exp.load{_, _}: Put.plain{{==}}
    case Nt.Exp.field{_, _, _}: Put.plain{{==}}
    case Nt.Exp.byte{_, _}: Put.plain{{==}}
    case Nt.Exp.op{_, _, _}: Put.plain{{==}}
    case Nt.Exp.if{_, _, _, _, _}: Put.plain{{==}}

def wd.plus(w: Nt.Wd, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.plus{}, x, Nt.Exp.imm{w}, at, ps>:
  match w:
    case Nt.Wd.num{+j}: Put.plus{j, {==}, {==}, {==}}
    case Nt.Wd.ptr{_, _, _, _}: Put.plain{{==}}
    case Nt.Wd.ctor{_}: Put.plain{{==}}
    case Nt.Wd.odd{_}: Put.plain{{==}}
    case Nt.Wd.lab{_}: Put.plain{{==}}
    case Nt.Wd.rfl{}: Put.plain{{==}}
    case Nt.Wd.opq{}: Put.plain{{==}}
    case Nt.Wd.nil{}: Put.plain{{==}}
    case Nt.Wd.nat{_}: Put.plain{{==}}
    case Nt.Wd.word{_, _}: Put.plain{{==}}
    case Nt.Wd.u32{_}: Put.plain{{==}}
    case Nt.Wd.fun{_}: Put.plain{{==}}
    case Nt.Wd.exp{_}: Put.plain{{==}}
    case Nt.Wd.none{}: Put.plain{{==}}
    case Nt.Wd.hdr{_, _}: Put.plain{{==}}
    case Nt.Wd.fwd{_}: Put.plain{{==}}
    case Nt.Wd.adr{_}: Put.plain{{==}}
    case Nt.Wd.slot{_, _}: Put.plain{{==}}
    case Nt.Wd.raw{_}: Put.plain{{==}}
    case Nt.Wd.arr{_, _, _, _}: Put.plain{{==}}
    case Nt.Wd.flat{_, _}: Put.plain{{==}}

def exp.plus(y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.plus{}, x, y, at, ps>:
  match y:
    case Nt.Exp.imm{w}: wd.plus(w, x, at, ps)
    case Nt.Exp.loc{_}: Put.plain{{==}}
    case Nt.Exp.reg{_}: Put.plain{{==}}
    case Nt.Exp.load{_, _}: Put.plain{{==}}
    case Nt.Exp.field{_, _, _}: Put.plain{{==}}
    case Nt.Exp.byte{_, _}: Put.plain{{==}}
    case Nt.Exp.op{_, _, _}: Put.plain{{==}}
    case Nt.Exp.if{_, _, _, _, _}: Put.plain{{==}}

def wd.minus(w: Nt.Wd, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.minus{}, x, Nt.Exp.imm{w}, at, ps>:
  match w:
    case Nt.Wd.num{+j}: Put.minus{j, {==}, {==}, {==}}
    case Nt.Wd.ptr{_, _, _, _}: Put.plain{{==}}
    case Nt.Wd.ctor{_}: Put.plain{{==}}
    case Nt.Wd.odd{_}: Put.plain{{==}}
    case Nt.Wd.lab{_}: Put.plain{{==}}
    case Nt.Wd.rfl{}: Put.plain{{==}}
    case Nt.Wd.opq{}: Put.plain{{==}}
    case Nt.Wd.nil{}: Put.plain{{==}}
    case Nt.Wd.nat{_}: Put.plain{{==}}
    case Nt.Wd.word{_, _}: Put.plain{{==}}
    case Nt.Wd.u32{_}: Put.plain{{==}}
    case Nt.Wd.fun{_}: Put.plain{{==}}
    case Nt.Wd.exp{_}: Put.plain{{==}}
    case Nt.Wd.none{}: Put.plain{{==}}
    case Nt.Wd.hdr{_, _}: Put.plain{{==}}
    case Nt.Wd.fwd{_}: Put.plain{{==}}
    case Nt.Wd.adr{_}: Put.plain{{==}}
    case Nt.Wd.slot{_, _}: Put.plain{{==}}
    case Nt.Wd.raw{_}: Put.plain{{==}}
    case Nt.Wd.arr{_, _, _, _}: Put.plain{{==}}
    case Nt.Wd.flat{_, _}: Put.plain{{==}}

def exp.minus(y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.minus{}, x, y, at, ps>:
  match y:
    case Nt.Exp.imm{w}: wd.minus(w, x, at, ps)
    case Nt.Exp.loc{_}: Put.plain{{==}}
    case Nt.Exp.reg{_}: Put.plain{{==}}
    case Nt.Exp.load{_, _}: Put.plain{{==}}
    case Nt.Exp.field{_, _, _}: Put.plain{{==}}
    case Nt.Exp.byte{_, _}: Put.plain{{==}}
    case Nt.Exp.op{_, _, _}: Put.plain{{==}}
    case Nt.Exp.if{_, _, _, _, _}: Put.plain{{==}}

def prim(p: Nt.Prim, +y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.prim{p}, x, y, at, ps>:
  match p:
    case Nt.Prim.u32_shln{}: exp.shln(y, x, at, ps)
    case Nt.Prim.u32_shrn{}: exp.shrn(y, x, at, ps)
    case Nt.Prim.nat_add{}: Put.plain{{==}}
    case Nt.Prim.nat_sub{}: Put.plain{{==}}
    case Nt.Prim.nat_mul{}: Put.plain{{==}}
    case Nt.Prim.nat_div{}: Put.plain{{==}}
    case Nt.Prim.nat_mod{}: Put.plain{{==}}
    case Nt.Prim.u32_div{}: Put.plain{{==}}
    case Nt.Prim.u32_mod{}: Put.plain{{==}}
    case Nt.Prim.nat_double{}: Put.plain{{==}}
    case Nt.Prim.nat_pred{}: Put.plain{{==}}
    case Nt.Prim.u32_add{}: Put.plain{{==}}
    case Nt.Prim.u32_sub{}: Put.plain{{==}}
    case Nt.Prim.u32_mul{}: Put.plain{{==}}
    case Nt.Prim.u32_and{}: Put.plain{{==}}
    case Nt.Prim.u32_or{}: Put.plain{{==}}
    case Nt.Prim.u32_xor{}: Put.plain{{==}}
    case Nt.Prim.u32_not{}: Put.plain{{==}}
    case Nt.Prim.u32_inc{}: Put.plain{{==}}
    case Nt.Prim.u32_shl{}: Put.plain{{==}}
    case Nt.Prim.u32_shr{}: Put.plain{{==}}
    case Nt.Prim.u32_to_nat{}: Put.plain{{==}}
    case Nt.Prim.u32_count{_}: Put.plain{{==}}
    case Nt.Prim.u32_from_nat{}: Put.plain{{==}}
    case Nt.Prim.u32_fit{_}: Put.plain{{==}}
    case Nt.Prim.word_u32{_}: Put.plain{{==}}
    case Nt.Prim.word_nat{_}: Put.plain{{==}}
    case Nt.Prim.u32_word{}: Put.plain{{==}}
    case Nt.Prim.word_tail{_}: Put.plain{{==}}
    case Nt.Prim.f32{_}: Put.plain{{==}}

def put(o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<o, x, y, at, ps>:
  match o:
    case Nt.Op.prim{p}: prim(p, y, x, at, ps)
    case Nt.Op.plus{}: exp.plus(y, x, at, ps)
    case Nt.Op.minus{}: exp.minus(y, x, at, ps)
    case Nt.Op.q1{}: Put.plain{{==}}
    case Nt.Op.succ{}: Put.plain{{==}}
    case Nt.Op.cons{}: Put.plain{{==}}
    case Nt.Op.snoc{}: Put.plain{{==}}
    case Nt.Op.to_u32{}: Put.plain{{==}}
    case Nt.Op.label{}: Put.plain{{==}}
    case Nt.Op.build{}: Put.plain{{==}}
    case Nt.Op.odd{}: Put.plain{{==}}
    case Nt.Op.data{}: Put.plain{{==}}
    case Nt.Op.move{}: Put.plain{{==}}
    case Nt.Op.adr{}: Put.plain{{==}}
    case Nt.Op.fwd{}: Put.plain{{==}}
    case Nt.Op.u32_of_num{}: Put.plain{{==}}
    case Nt.Op.size{}: Put.plain{{==}}
    case Nt.Op.at{}: Put.plain{{==}}
    case Nt.Op.span{}: Put.plain{{==}}
    case Nt.Op.add{}: Put.plain{{==}}
    case Nt.Op.sub{}: Put.plain{{==}}
    case Nt.Op.half{}: Put.plain{{==}}
    case Nt.Op.words{}: Put.plain{{==}}
    case Nt.Op.slot{}: Put.plain{{==}}
    case Nt.Op.mul{}: Put.plain{{==}}
    case Nt.Op.num{}: Put.plain{{==}}
    case Nt.Op.arr{}: Put.plain{{==}}
    case Nt.Op.share{}: Put.plain{{==}}
    case Nt.Op.keep{}: Put.plain{{==}}
    case Nt.Op.own{}: Put.plain{{==}}
    case Nt.Op.fresh{}: Put.plain{{==}}
    case Nt.Op.count{}: Put.plain{{==}}
    case Nt.Op.from{}: Put.plain{{==}}
    case Nt.Op.right{}: Put.plain{{==}}
    case Nt.Op.left{}: Put.plain{{==}}
