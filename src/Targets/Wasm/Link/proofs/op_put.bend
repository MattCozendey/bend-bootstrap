# Link: the five shapes of Exp.put on an operation
# ================================================
#
# Shared view of Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps): four constant-folded
# shortcuts (u32_shln/u32_shrn by nat, plus/minus by num) and the plain form.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/nums.bend as Nu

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

def exp.one(+o: Nt.Op, y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is(),
  e: {Nv.exp.sees(Is(), Nv.exp.mask_f(1n, Is(), y0 => Em.Exp.put(Nt.Exp.op{o, x, y0}, at, ps), y0 => Em.Exp.put(x, at, After(o, y0, at, ps)))) == Nv.exp.sees(Is(), Nv.exp.def_f(Is(), y0 => Em.Exp.put(x, at, After(o, y0, at, ps)))) : Nt.Exp -> Is() -> Type},
  hit: @+w: Nt.Wd -> Put<o, x, Nt.Exp.imm{w}, at, ps>) -> Put<o, x, y, at, ps>:
  Nv.exp.at.f(1n, Is(), y, y0 => Em.Exp.put(Nt.Exp.op{o, x, y0}, at, ps), y0 => Em.Exp.put(x, at, After(o, y0, at, ps)),
    y0 => r => {Em.Exp.put(Nt.Exp.op{o, x, y0}, at, ps) == r : Is()} -> Put<o, x, y0, at, ps>,
    +y0 => ep => Put.plain{ep}, e, +w => _ => hit(w))({==})

def wd.one(+idx: Nat, +o: Nt.Op, w: Nt.Wd, +x: Nt.Exp, +at: Em.At, +ps: Is(),
  e: {Nv.wd.sees(Is(), Nv.wd.mask_f(idx, Is(), w0 => Em.Exp.put(Nt.Exp.op{o, x, Nt.Exp.imm{w0}}, at, ps), w0 => Em.Exp.put(x, at, After(o, Nt.Exp.imm{w0}, at, ps)))) == Nv.wd.sees(Is(), Nv.wd.def_f(Is(), w0 => Em.Exp.put(x, at, After(o, Nt.Exp.imm{w0}, at, ps)))) : Nt.Wd -> Is() -> Type},
  hit: Nv.Wd.HitF(idx, Is(), w0 => Em.Exp.put(Nt.Exp.op{o, x, Nt.Exp.imm{w0}}, at, ps), w0 => r => {Em.Exp.put(Nt.Exp.op{o, x, Nt.Exp.imm{w0}}, at, ps) == r : Is()} -> Put<o, x, Nt.Exp.imm{w0}, at, ps>)) -> Put<o, x, Nt.Exp.imm{w}, at, ps>:
  Nv.wd.at.f(idx, Is(), w, w0 => Em.Exp.put(Nt.Exp.op{o, x, Nt.Exp.imm{w0}}, at, ps), w0 => Em.Exp.put(x, at, After(o, Nt.Exp.imm{w0}, at, ps)),
    w0 => r => {Em.Exp.put(Nt.Exp.op{o, x, Nt.Exp.imm{w0}}, at, ps) == r : Is()} -> Put<o, x, Nt.Exp.imm{w0}, at, ps>,
    +w0 => ep => Put.plain{ep}, e, hit)({==})

def exp.shln(y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.prim{Nt.Prim.u32_shln{}}, x, y, at, ps>:
  exp.one(Nt.Op.prim{Nt.Prim.u32_shln{}}, y, x, at, ps, {==}, +w => wd.one(7n, Nt.Op.prim{Nt.Prim.u32_shln{}}, w, x, at, ps, {==}, +j => _ => Put.shln{j, {==}, {==}, {==}}))

def exp.shrn(y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, y, at, ps>:
  exp.one(Nt.Op.prim{Nt.Prim.u32_shrn{}}, y, x, at, ps, {==}, +w => wd.one(7n, Nt.Op.prim{Nt.Prim.u32_shrn{}}, w, x, at, ps, {==}, +j => _ => Put.shrn{j, {==}, {==}, {==}}))

def exp.plus(y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.plus{}, x, y, at, ps>:
  exp.one(Nt.Op.plus{}, y, x, at, ps, {==}, +w => wd.one(Nu.n16(), Nt.Op.plus{}, w, x, at, ps, {==}, +j => _ => Put.plus{j, {==}, {==}, {==}}))

def exp.minus(y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.minus{}, x, y, at, ps>:
  exp.one(Nt.Op.minus{}, y, x, at, ps, {==}, +w => wd.one(Nu.n16(), Nt.Op.minus{}, w, x, at, ps, {==}, +j => _ => Put.minus{j, {==}, {==}, {==}}))

type PrimK is Data:
  PrimK.shln{}
  PrimK.shrn{}
  PrimK.plain{}

def Prim.k(p: Nt.Prim) -> PrimK:
  match p:
    case Nt.Prim.u32_shln{}: PrimK.shln{}
    case Nt.Prim.u32_shrn{}: PrimK.shrn{}
    case _: PrimK.plain{}

def PrimK.eq(a: PrimK, b: PrimK) -> Bool:
  match a b:
    case PrimK.shln{} PrimK.shln{}: True{}
    case PrimK.shrn{} PrimK.shrn{}: True{}
    case PrimK.plain{} PrimK.plain{}: True{}
    case _ _: False{}

def Prim.d(k: PrimK, +p: Nt.Prim, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is()) -> Is():
  match k:
    case PrimK.shln{}: Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, y}, at, ps)
    case PrimK.shrn{}: Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, y}, at, ps)
    case PrimK.plain{}: Em.Exp.put(x, at, After(Nt.Op.prim{p}, y, at, ps))

def prim.by(k: PrimK, +p: Nt.Prim, +y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is(), ek: {Prim.k(p) == k : PrimK}, ep: {Em.Exp.put(Nt.Exp.op{Nt.Op.prim{p}, x, y}, at, ps) == Prim.d(k, p, x, y, at, ps) : Is()}) -> Put<Nt.Op.prim{p}, x, y, at, ps>:
  match k:
    case PrimK.shln{}:
      Nv.prim.at(Nu.n19(), p, q => PrimK.eq(PrimK.shln{}, Prim.k(q)), q => Put<Nt.Op.prim{q}, x, y, at, ps>, Equal.cong(PrimK, Bool, k0 => PrimK.eq(PrimK.shln{}, k0), Prim.k(p), PrimK.shln{}, ek), {==}, _ => exp.shln(y, x, at, ps))
    case PrimK.shrn{}:
      Nv.prim.at(Nu.n20(), p, q => PrimK.eq(PrimK.shrn{}, Prim.k(q)), q => Put<Nt.Op.prim{q}, x, y, at, ps>, Equal.cong(PrimK, Bool, k0 => PrimK.eq(PrimK.shrn{}, k0), Prim.k(p), PrimK.shrn{}, ek), {==}, _ => exp.shrn(y, x, at, ps))
    case PrimK.plain{}:
      Put.plain{ep}

def prim(p: Nt.Prim, +y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<Nt.Op.prim{p}, x, y, at, ps>:
  Nv.prim.at.f(Nu.n99(), Is(), p, q => Em.Exp.put(Nt.Exp.op{Nt.Op.prim{q}, x, y}, at, ps), q => Prim.d(Prim.k(q), q, x, y, at, ps),
    q => r => {Em.Exp.put(Nt.Exp.op{Nt.Op.prim{q}, x, y}, at, ps) == r : Is()} -> Put<Nt.Op.prim{q}, x, y, at, ps>,
    +q => ep => prim.by(Prim.k(q), q, y, x, at, ps, {==}, ep), {==}, Unit{})({==})

type OpK is Data:
  OpK.prim{}
  OpK.plus{}
  OpK.minus{}
  OpK.plain{}

def Op.k(o: Nt.Op) -> OpK:
  match o:
    case Nt.Op.prim{_}: OpK.prim{}
    case Nt.Op.plus{}: OpK.plus{}
    case Nt.Op.minus{}: OpK.minus{}
    case _: OpK.plain{}

def OpK.eq(a: OpK, b: OpK) -> Bool:
  match a b:
    case OpK.prim{} OpK.prim{}: True{}
    case OpK.plus{} OpK.plus{}: True{}
    case OpK.minus{} OpK.minus{}: True{}
    case OpK.plain{} OpK.plain{}: True{}
    case _ _: False{}

def Op.d(k: OpK, +o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is()) -> Is():
  match k:
    case OpK.prim{}: Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps)
    case OpK.plus{}: Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, y}, at, ps)
    case OpK.minus{}: Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, y}, at, ps)
    case OpK.plain{}: Em.Exp.put(x, at, After(o, y, at, ps))

def put.by(k: OpK, +o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is(), ek: {Op.k(o) == k : OpK}, ep: {Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps) == Op.d(k, o, x, y, at, ps) : Is()}) -> Put<o, x, y, at, ps>:
  match k:
    case OpK.prim{}:
      Nv.op.at(9n, o, o0 => OpK.eq(OpK.prim{}, Op.k(o0)), o0 => Put<o0, x, y, at, ps>, Equal.cong(OpK, Bool, k0 => OpK.eq(OpK.prim{}, k0), Op.k(o), OpK.prim{}, ek), {==}, +p => _ => prim(p, y, x, at, ps))
    case OpK.plus{}:
      Nv.op.at(14n, o, o0 => OpK.eq(OpK.plus{}, Op.k(o0)), o0 => Put<o0, x, y, at, ps>, Equal.cong(OpK, Bool, k0 => OpK.eq(OpK.plus{}, k0), Op.k(o), OpK.plus{}, ek), {==}, _ => exp.plus(y, x, at, ps))
    case OpK.minus{}:
      Nv.op.at(15n, o, o0 => OpK.eq(OpK.minus{}, Op.k(o0)), o0 => Put<o0, x, y, at, ps>, Equal.cong(OpK, Bool, k0 => OpK.eq(OpK.minus{}, k0), Op.k(o), OpK.minus{}, ek), {==}, _ => exp.minus(y, x, at, ps))
    case OpK.plain{}:
      Put.plain{ep}

def put(o: Nt.Op, +y: Nt.Exp, +x: Nt.Exp, +at: Em.At, +ps: Is()) -> Put<o, x, y, at, ps>:
  Nv.op.at.f(Nu.n99(), Is(), o, o0 => Em.Exp.put(Nt.Exp.op{o0, x, y}, at, ps), o0 => Op.d(Op.k(o0), o0, x, y, at, ps),
    o0 => r => {Em.Exp.put(Nt.Exp.op{o0, x, y}, at, ps) == r : Is()} -> Put<o0, x, y, at, ps>,
    +o0 => ep => put.by(Op.k(o0), o0, y, x, at, ps, {==}, ep), {==}, Unit{})({==})
