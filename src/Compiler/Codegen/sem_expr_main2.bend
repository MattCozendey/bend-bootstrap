# compiler: leaf cases of sx.main (copies for sem_expr_main.bend's Section 8)

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/am/impl.bend as AP
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX

def sx2.op.make(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  o: SX.sx.Op(x, meta, extra, m0, ctx)) -> SE.MakeSS(extra):
  (_, o1) = o
  (_, o2) = o1
  (m, _) = o2
  m

def sx2.op.ctx(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  o: SX.sx.Op(x, meta, extra, m0, ctx)) -> SS.CtxOk(x, meta, extra, m0, ctx):
  (_, o1) = o
  (_, o2) = o1
  (_, c) = o2
  c

# =============================================================================
# args_nil
# =============================================================================

def sx2.args_nil.q(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +nr: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hpe: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Nil{}, False{}, loop_in,
       st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Nil{}, bd, st):
  +ar = Cg.Cg.ctx.arity(ctx)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hz = SE.se.u32_to_nat_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)),
    SX.sx.ep.st0(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +RR = SX.sx.Roots(st, os, p_args, rs_caller)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hmem = SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hb : {Nat.is_eq(0n, 0n) && SS.CgH(x, meta, nregs, st, L, RR, sp, fs, []) &&
      SS.FrameBelow(st, st, nr, SS.Scratch(ar)) && SS.MemOk(x, st, st, L, bd) == True{} : Bool} =
    K.bool.and_i(Nat.is_eq(0n, 0n) && SS.CgH(x, meta, nregs, st, L, RR, sp, fs, []) && SS.FrameBelow(st, st, nr, SS.Scratch(ar)),
      SS.MemOk(x, st, st, L, bd),
      K.bool.and_i(Nat.is_eq(0n, 0n) && SS.CgH(x, meta, nregs, st, L, RR, sp, fs, []), SS.FrameBelow(st, st, nr, SS.Scratch(ar)),
        K.bool.and_i(Nat.is_eq(0n, 0n), SS.CgH(x, meta, nregs, st, L, RR, sp, fs, []), {==}, hcgh),
        SE.se.frame_below.refl(st, nr, SS.Scratch(ar))),
      hmem)
  +hfa : {SS.SameFixed(st, st) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) == True{} : Bool} =
    K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)),
      SE.se.same_fixed.refl(st), SE.se.op.img_agree_refl(x, Lg.St.cells(st)))
  of : SX.sx.ArgsPost.of(U32.to_nat(Lg.St.reg(st, Cg.Cg.r.st(ar))), x, meta, nregs, SE.se.ctx.self_k(ctx), ar, nr, Nil{},
      False{}, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Nil{}, bd, st) =
    %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st, Cg.Cg.r.st(ar))), 0n, hz) :
      SX.sx.ArgsPost.of(_, x, meta, nregs, SE.se.ctx.self_k(ctx), ar, nr, Nil{},
        False{}, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Nil{}, bd, st)
    (L, (Nil{}, (hb, Unit{})))
  (hfa, of)

def sx2.case.args_nil(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat
) -> SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Nil{}, Some{Cg.Cg.ArgsOut{Mc.M.nop(), Nil{}, nr, nr, 0, False{}, False{}}}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb =>
    SE.se.exec.nop(x, bd, R.Funcs(extra), st,
      st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Nil{}, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Nil{}, bd, st2),
      sx2.args_nil.q(x, meta, extra, nregs, m0, ctx, nr, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
        SX.sx.pa.pre(x, meta, nregs, m0, ctx, nr, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Nil{}, hpre)))

# =============================================================================
# lab
# =============================================================================

def sx2.lab.s(+ctx: Cg.Cg.Ctx, +lk: List<&2, Word(8n)>, +dst: Nat) -> Cr.Cir.Stmt:
  Bool.pick(Cr.Cir.Stmt, U32.is_le(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk), 16),
    Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)))),
    Mc.M.make(dst, Mc.M.c(525), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)), Mc.M.c(0)))

def sx2.lab.nt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +lk: List<&2, Word(8n)>, +dst: Nat
) -> SX.sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Lab{lk}, dst,
       sx2.lab.s(ctx, lk, dst), Cg.Cg.nat_max(nr, 1n+dst), False{}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => op =>
    +mr = Cg.Cg.nat_max(nr, 1n+dst)
    +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Lab{lk}, hpre)
    +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
    SE.se.op.lab(x, meta, extra, nregs, ctx, nr, dst, lk, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
      hep,
      SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Lab{lk}, hpre),
      SX.sx.pe.names(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Lab{lk}, hpre),
      SE.se.op.ctx_ok_frame(x, meta, extra, m0, Lg.St.cells(st), ctx,
        SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
        SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
        sx2.op.ctx(x, meta, extra, m0, ctx, op)),
      tb,
      SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))

def sx2.case.lab(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +lk: List<&2, Word(8n)>, +dst: Nat, kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Lab{lk}, dst,
       Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
         Cg.Cg.Out{Bool.pick(Cr.Cir.Stmt, U32.is_le(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk), 16),
           Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)))),
           Mc.M.make(dst, Mc.M.c(525), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)), Mc.M.c(0))),
           Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})):
  SX.sx.leaf(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Lab{lk}, dst,
    sx2.lab.s(ctx, lk, dst), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{},
    kit, sx2.lab.nt(x, meta, extra, nregs, m0, ctx, env, owned, nr, lk, dst))

# =============================================================================
# rfl
# =============================================================================

def sx2.rfl.s(+dst: Nat) -> Cr.Cir.Stmt:
  Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0))

def sx2.rfl.nt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat
) -> SX.sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Rfl{}, dst,
       sx2.rfl.s(dst), Cg.Cg.nat_max(nr, 1n+dst), False{}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => op =>
    +mr = Cg.Cg.nat_max(nr, 1n+dst)
    +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Rfl{}, hpre)
    +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
    SE.se.op.rfl(x, meta, extra, nregs, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
      hep,
      SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Rfl{}, hpre),
      tb,
      SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
      sx2.op.make(x, meta, extra, m0, ctx, op), SX.sx.bd_room(x, 1n, st, L, bd))

def sx2.case.rfl(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +dst: Nat, kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Rfl{}, dst,
       Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
         Cg.Cg.Out{Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0)),
           Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})):
  SX.sx.leaf(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Rfl{}, dst,
    sx2.rfl.s(dst), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{},
    kit, sx2.rfl.nt(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst))
