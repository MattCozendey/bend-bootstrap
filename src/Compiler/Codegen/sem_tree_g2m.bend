# compiler: Cg.tree case tree{Mat} at the top of a node (helper file of agent treeG2)
# ==================================================================================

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
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as Prf
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_tree_g5s.bend as SG
import ./sem_tree_main.bend as STM
import ./sem_tree_g2.bend as G2
import ./sem_tree_g3m.bend as G3M
import ./sem_tree_g3n.bend as G3N
import ./sem_tree_g3p.bend as TG3P
import ../Machine/routines/unpack.bend as UP
import ./sem_expr_ops3.bend as O3
import ./sem_prims.bend as SP
import ../Machine/heap/view.bend as HpV
import ../Cir/simulation_numbers.bend as Z

# =============================================================================
# 1. Bail
# =============================================================================

def tg2m.bail(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +t: Bk.Term,
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, Cg.Cg.bail(ctx, owned), nr, False{}, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +e1 => +e2 => +e3 => +hp => +hhd => hw => hrt => htb => hfr => her =>
    STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, nr, next_p, owned, loop_in, False{}, st, L, es, ss, os, p_args,
      rs_caller, sp, fs, bd, t, e3, hp, her, kb)

# =============================================================================
# 1b. Facts from a node's Pre, and the unit label
# =============================================================================

def tg2m.pre_cgh(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool}:
  +hsx = K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))), STM.stm.NamesOk(Hp.Cx.ks(x), t), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), t), SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), t) && (SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)), STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp))))))
  +hex = K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(mr, nregs), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) && SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st), SX.sx.pre.unf(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)))))))
  SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hex)

def tg2m.pre_vm(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}) ->
  {SX.sx.VmF(x, meta, st) == True{} : Bool}:
  +P1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +P2 = STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss)
  +P3 = Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx))
  +P4 = (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))
  +P5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
  +P6 = SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)
  +P7 = STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
  +hsx = K.bool.and_l(P1, P2, K.bool.and_l(P1 && P2, P3, K.bool.and_l(P1 && P2 && P3, P4,
    K.bool.and_l(P1 && P2 && P3 && P4, P5, K.bool.and_l(P1 && P2 && P3 && P4 && P5, P6,
      K.bool.and_l(P1 && P2 && P3 && P4 && P5 && P6, P7, hp))))))
  SX.sx.pp.vm(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)

def tg2m.ep_po(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  ep: STM.STM.EP<x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs>) ->
  {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool}:
  match ep:
    case STM.STM.EP{_, _, _, _, _, +hpo, _, _, _}:
      hpo

def tg2m.pre_po(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}) ->
  {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool}:
  +hsx = K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))), STM.stm.NamesOk(Hp.Cx.ks(x), t), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), t), SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), t) && (SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)), STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp))))))
  +hex = K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(mr, nregs), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) && SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st), SX.sx.pre.unf(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)))))))
  tg2m.ep_po(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs,
    STM.stm.ep(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hex))

def tg2m.pre_names(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}) ->
  {STM.stm.NamesOk(Hp.Cx.ks(x), t) == True{} : Bool}:
  K.bool.and_r(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))), STM.stm.NamesOk(Hp.Cx.ks(x), t), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), t), SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), t) && (SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)), STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp)))

def tg2m.pre_scs(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}) ->
  {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) == True{} : Bool}:
  K.bool.and_r(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))), STM.stm.NamesOk(Hp.Cx.ks(x), t), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), t), SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), t) && (SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)), STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp))))))

# the unit label cell of the image
def tg2m.unit_fixed(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +G: Nat,
  +h: {SS.ImgOK.fixed(G, x, meta, m) == True{} : Bool}) ->
  {SS.ImgOK.lab(G, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) == True{} : Bool}:
  +a = SS.ImgOK.lab(G, x, meta, m, Mc.N.unit(), Pg.Program.name.unit())
  K.bool.case(a, {a == True{} : Bool},
    +ht => ht,
    +hf => K.bool.ff({a == True{} : Bool},
      (%hf : {_ && SS.ImgOK.lab(G, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(G, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(G, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(G, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(G, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(G, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(G, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(G, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(G, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(G, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) && SS.ImgOK.at(G, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])) && SS.ImgOK.at(G, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])) && SS.ImgOK.at(G, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}) == True{} : Bool}; h)))

# the name of the label number 0 is unit
def tg2m.unit_name(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State,
  +hfix: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) ->
  {Hp.V.name(Hp.Cx.ks(x), Mc.N.unit()) == Some{Pg.Program.name.unit()} : Maybe<&2, List<&2, Word(8n)>>}:
  +m = Lg.St.cells(st)
  +ks = Hp.Cx.ks(x)
  +id = Mc.N.unit()
  +k = Pg.Program.name.unit()
  +c = Mc.I.lab(id)
  +nim = U32.to_nat(Hp.Cx.im(x))
  +hfx = O3.ops3.imgok_fixed(x, meta, m, O3.ops3.fix_imgok(x, meta, nregs, st, hfix))
  +hlab = tg2m.unit_fixed(x, meta, m, nim, hfx)
  +hfd = SE.se.u32_eq_ok(Hp.Fd(2n, m, c), id,
    K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, c), id), SS.ImgOK.at(nim, x, meta, m, c, Bk.Term.Lab{k}), hlab))
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, c), id), SS.ImgOK.at(nim, x, meta, m, c, Bk.Term.Lab{k}), hlab)
  +hs12 = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(nim, x, meta, m, c, 0n), Bk.Term.Lab{k}),
    Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat)
  +hvis = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(nim, x, meta, m, c, 0n), Bk.Term.Lab{k}), hs12)
  +eim = O3.ops3.v_is_some(SS.V.tm(nim, x, meta, m, c, 0n), Bk.Term.Lab{k}, hvis)
  +et = O3.ops3.tag13(x, meta, m, c, k, nim, eim)
  +h307n = Z.le.of(307, Hp.Cx.im(x), O3.ops3.imgok_307(x, meta, m, O3.ops3.fix_imgok(x, meta, nregs, st, hfix)))
  +him = O3.ops3.fuel13(nim, N.le_trans(1n, 307n, nim, N.toLe(1n, 307n, {==}), h307n), x, meta, m, c, et)
  +e1 = Equal.trans(Maybe<&2, Bk.Term>, SS.V.tm(1n, x, meta, m, c, 0n), SS.V.tm(nim, x, meta, m, c, 0n), Some{Bk.Term.Lab{k}},
    Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(nim, x, meta, m, c, 0n), SS.V.tm(1n, x, meta, m, c, 0n), him), eim)
  +eb = O3.ops3.keep_build(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
    e => None{}, e => None{}, tg => d1 => d2 => kk => None{}), x, meta, m, c, 0n, Bk.Term.Lab{k}, e1)
  +eb13 : {Hp.V.lab(Hp.V.name(ks, Hp.Fd(2n, m, c))) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>} =
    (%et : {Hp.V.build(U32.to_nat(_), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg => d1 => d2 => kk => None{}) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}; eb)
  +enm = O3.ops3.lab_inv(Hp.V.name(ks, Hp.Fd(2n, m, c)), k, eb13)
  (%hfd : {Hp.V.name(ks, _) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}; enm)

def tg2m.is_some_n(m: Maybe<&2, List<&2, Word(8n)>>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def tg2m.unsome_or(m: Maybe<&2, List<&2, Word(8n)>>, +d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match m:
    case Some{v}:
      v
    case None{}:
      d

# the id of a name at index 0
def tg2m.id0(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>,
  +h: {Hp.V.name(ks, Mc.N.unit()) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Mc.N.unit() == Mc.Img.id(ks, k, 0) : U32}:
  match ks:
    case Nil{}:
      K.bool.ff({Mc.N.unit() == Mc.Img.id(Nil{}, k, 0) : U32},
        Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, z => tg2m.is_some_n(z), None{}, Some{k}, h))
    case Con{+k0, +r}:
      +e0 = Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, z => tg2m.unsome_or(z, k0), Some{k0}, Some{k}, h)
      (%e0 : {Mc.N.unit() == Mc.Img.id(Con{k0, r}, _, 0) : U32};
        (%Equal.sym(Bool, Sd.Name.is_eq(k0, k0), True{}, SE.se.name_eq_refl(k0)) :
          {Mc.N.unit() == Mc.Img.ref.if(_, 0, u => Mc.Img.id(r, k0, U32.inc(0))) : U32}; {==}))

# the Mat key test against the unit label
def tg2m.unit_iff(+x: Hp.Cx, +ids: Mc.Img.Trie, +mk: List<&2, Word(8n)>,
  +hk: {SE.LabOk(Hp.Cx.ks(x), mk) == True{} : Bool},
  +hids: {ids == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie},
  +hn: {Hp.V.name(Hp.Cx.ks(x), Mc.N.unit()) == Some{Pg.Program.name.unit()} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {U32.is_eq(Mc.Img.trie.find(ids, mk), Mc.N.unit()) == Sd.Name.is_eq(Pg.Program.name.unit(), mk) : Bool}:
  Equal.trans(Bool, U32.is_eq(Mc.Img.trie.find(ids, mk), Mc.N.unit()), Sd.Name.is_eq(mk, Pg.Program.name.unit()), Sd.Name.is_eq(Pg.Program.name.unit(), mk),
    G2.tg2.name_eq_iff(Hp.Cx.ks(x), Mc.Img.trie.find(ids, mk), Mc.N.unit(), mk, Pg.Program.name.unit(),
      G2.tg2.lab_name(x, ids, mk, hk, hids), G2.tg2.lab_id(x, ids, mk, hk, hids),
      hn, tg2m.id0(Hp.Cx.ks(x), Pg.Program.name.unit(), hn)),
    G3N.tg3n.name_sym(mk, Pg.Program.name.unit()))

# the same, from a Mat node's Pre
def tg2m.unit_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool},
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == Sd.Name.is_eq(Pg.Program.name.unit(), mk) : Bool}:
  +hh = tg2m.pre_cgh(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp)
  +hnm = tg2m.pre_names(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp)
  +hk = K.bool.and_l(SE.LabOk(Hp.Cx.ks(x), mk), STM.stm.NamesOk(Hp.Cx.ks(x), h),
    K.bool.and_l(SE.LabOk(Hp.Cx.ks(x), mk) && STM.stm.NamesOk(Hp.Cx.ks(x), h), STM.stm.NamesOk(Hp.Cx.ks(x), m), hnm))
  +hfix = SE.se.mk.room(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hh)
  tg2m.unit_iff(x, Cg.Cg.ctx.ids(ctx), mk, hk, G2.tg2.hids(x, meta, extra, ctx, sbody, fx, st, nregs, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hh,
    tg2m.pre_vm(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp), kb),
    tg2m.unit_name(x, meta, nregs, st, hfix))

def tg2m.uh_c(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == True{} : Bool},
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +ss1: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss1) == rest : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  +heq : {Sd.Name.is_eq(Pg.Program.name.unit(), mk) == True{} : Bool} =
    Equal.trans(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), mk), U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()), True{},
      Equal.sym(Bool, U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()), Sd.Name.is_eq(Pg.Program.name.unit(), mk), tg2m.unit_eq(x, meta, extra, nregs, ctx, sbody, fx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, os, p_args, rs_caller, sp, fs, bd, mk, h, m, hp, kb)), hb)
  +hp2 = G2.tg2.pre7(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Mat{mk, h, m}), SG.tg5.Sg(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, st, SX.sx.Roots(st, os, p_args, rs_caller)),
      STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss1), (SS.LiveVarsOk(es, h, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss1)) || SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), STM.stm.NamesOk(Hp.Cx.ks(x), h), SG.tg5.Sg(h, List.length(&2, STM.STM.Sc, ss1), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(ss1, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp,
      G2.tg2.imp_and_r(STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss1)),
      G2.tg2.lvx_h(SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n), SS.LiveVarsOk(es, h, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}), STM.stm.ScVals(Hp.Cx.ds(x), ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), G2.tg2.lvo_h(es, mk, h, m, 0n)),
      G2.tg2.imp_and3_2(SE.LabOk(Hp.Cx.ks(x), mk), STM.stm.NamesOk(Hp.Cx.ks(x), h), STM.stm.NamesOk(Hp.Cx.ks(x), m)),
      G2.tg2.imp_sgx_h(SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Sg1(h, List.length(&2, STM.STM.Sc, ss1), SS.ArgsDrop(next_p, p_args)), SG.tg5.Sg1(m, 1n+List.length(&2, STM.STM.Sc, ss1), SS.ArgsDrop(next_p, p_args)), Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)),
      G2.tg2.imp_and_r(STM.stm.ScRt1(Cg.Cg.Scrut.unit{}, st, SX.sx.Roots(st, os, p_args, rs_caller)), STM.stm.ScRt(ss1, st, SX.sx.Roots(st, os, p_args, rs_caller))))
  +hal2 = G2.tg2.al_h(El.Quan.live(q), STM.stm.AllLive(ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), hhd)
  hw2 : STM.stm.W2(Hp.Cx.ds(x), h, es, ss1, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    G2.tg2.w2_fx(x, meta, extra, ctx, sbody, fx, p_args, tg2m.pre_po(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp),
      El.Quan.live(q), STM.stm.AllLive(ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)) && SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)),
      El.Eval.walk.pick(Sd.Name.is_eq(Pg.Program.name.unit(), mk), El.Eval.walk(h, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))), El.Eval.walk(m, SS.EnvItems.terms(es), Con{El.Arg{q, Bk.Term.Lab{Pg.Program.name.unit()}}, List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))})), El.Eval.walk(h, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))), El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), Bk.Term.App{q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{Pg.Program.name.unit()}}), El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), El.Term.subst(h, SS.EnvItems.terms(es), 0n)),
      Equal.cong(Bool, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk.pick(z, El.Eval.walk(h, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))), El.Eval.walk(m, SS.EnvItems.terms(es), Con{El.Arg{q, Bk.Term.Lab{Pg.Program.name.unit()}}, List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))})), Sd.Name.is_eq(Pg.Program.name.unit(), mk), True{}, heq),
      G2.tg2.imp_and_l(SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1))), hhd,
      SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n) && (STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}) && STM.stm.ScVals(Hp.Cx.ds(x), ss1)), SS.LiveVarsOk(es, h, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss1), G2.tg2.lvw_h(SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n), SS.LiveVarsOk(es, h, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}), STM.stm.ScVals(Hp.Cx.ds(x), ss1), G2.tg2.lvo_h(es, mk, h, m, 0n)),
      +e => G2.tg2.step_spine(Hp.Cx.ds(x), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), Bk.Term.App{q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{Pg.Program.name.unit()}}, El.Term.subst(h, SS.EnvItems.terms(es), 0n), G2.tg2.st_mat_h(Hp.Cx.ds(x), q, mk, Pg.Program.name.unit(), El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), e, heq)),
      +e => f => G2.tg2.stuck_fwd(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{Pg.Program.name.unit()}, mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), {==}, G2.tg2.st_mat_dead(Hp.Cx.ds(x), q, mk, Pg.Program.name.unit(), El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), e), f), hw)
  hh(st, L, es, ss1, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hp2, hal2, hw2, hrt, htb, hfr, G2.tg2.eroom_h(L, mk, h, m, bd, her))

def tg2m.um_c(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == False{} : Bool},
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, m, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +ss1: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}) == Con{Cg.Cg.Scrut.unit{}, rest} : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  +heq : {Sd.Name.is_eq(Pg.Program.name.unit(), mk) == False{} : Bool} =
    Equal.trans(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), mk), U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()), False{},
      Equal.sym(Bool, U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()), Sd.Name.is_eq(Pg.Program.name.unit(), mk), tg2m.unit_eq(x, meta, extra, nregs, ctx, sbody, fx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, os, p_args, rs_caller, sp, fs, bd, mk, h, m, hp, kb)), hb)
  +hp2 = G2.tg2.pre7(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Mat{mk, h, m}), SG.tg5.Sg(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, st, SX.sx.Roots(st, os, p_args, rs_caller)),
      STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}), (SS.LiveVarsOk(es, m, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) || SG.tg5.Ef(m, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})), STM.stm.NamesOk(Hp.Cx.ks(x), m), SG.tg5.Sg(m, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp,
      G2.tg2.imp_or_self(STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})),
      G2.tg2.lvx_m(SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n), SS.LiveVarsOk(es, m, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}), STM.stm.ScVals(Hp.Cx.ds(x), ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), G2.tg2.lvo_m(es, mk, h, m, 0n)),
      G2.tg2.imp_and3_3(SE.LabOk(Hp.Cx.ks(x), mk), STM.stm.NamesOk(Hp.Cx.ks(x), h), STM.stm.NamesOk(Hp.Cx.ks(x), m)),
      G2.tg2.imp_sgx_m(SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Sg1(h, List.length(&2, STM.STM.Sc, ss1), SS.ArgsDrop(next_p, p_args)), SG.tg5.Sg1(m, 1n+List.length(&2, STM.STM.Sc, ss1), SS.ArgsDrop(next_p, p_args)), Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)),
      G2.tg2.imp_or_self(STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, st, SX.sx.Roots(st, os, p_args, rs_caller))))
  +hal2 = G2.tg2.al_m(El.Quan.live(q), STM.stm.AllLive(ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), hhd)
  hw2 : STM.stm.W2(Hp.Cx.ds(x), m, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    G2.tg2.w2_fx(x, meta, extra, ctx, sbody, fx, p_args, tg2m.pre_po(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp),
      El.Quan.live(q), STM.stm.AllLive(ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)) && SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)),
      El.Eval.walk.pick(Sd.Name.is_eq(Pg.Program.name.unit(), mk), El.Eval.walk(h, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))), El.Eval.walk(m, SS.EnvItems.terms(es), Con{El.Arg{q, Bk.Term.Lab{Pg.Program.name.unit()}}, List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))})), El.Eval.walk(m, SS.EnvItems.terms(es), Con{El.Arg{q, Bk.Term.Lab{Pg.Program.name.unit()}}, List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))}), El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), Bk.Term.App{q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{Pg.Program.name.unit()}}), El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), Bk.Term.App{q, El.Term.subst(m, SS.EnvItems.terms(es), 0n), Bk.Term.Lab{Pg.Program.name.unit()}}),
      Equal.cong(Bool, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk.pick(z, El.Eval.walk(h, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))), El.Eval.walk(m, SS.EnvItems.terms(es), Con{El.Arg{q, Bk.Term.Lab{Pg.Program.name.unit()}}, List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))})), Sd.Name.is_eq(Pg.Program.name.unit(), mk), False{}, heq),
      G2.tg2.imp_and_r(SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1))), hhd,
      SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n) && (STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}) && STM.stm.ScVals(Hp.Cx.ds(x), ss1)), SS.LiveVarsOk(es, m, 0n) && (STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}) && STM.stm.ScVals(Hp.Cx.ds(x), ss1)), G2.tg2.lvw_m(SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n), SS.LiveVarsOk(es, m, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}), STM.stm.ScVals(Hp.Cx.ds(x), ss1), G2.tg2.lvo_m(es, mk, h, m, 0n)),
      +e => G2.tg2.step_spine(Hp.Cx.ds(x), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), Bk.Term.App{q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{Pg.Program.name.unit()}}, Bk.Term.App{q, El.Term.subst(m, SS.EnvItems.terms(es), 0n), Bk.Term.Lab{Pg.Program.name.unit()}}, G2.tg2.st_mat_m(Hp.Cx.ds(x), q, mk, Pg.Program.name.unit(), El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), e, heq)),
      +e => f => G2.tg2.stuck_fwd(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{Pg.Program.name.unit()}, mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), {==}, G2.tg2.st_mat_dead(Hp.Cx.ds(x), q, mk, Pg.Program.name.unit(), El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), e), f), hw)
  hh(st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hp2, hal2, hw2, hrt, htb, hfr, G2.tg2.eroom_m(L, mk, h, m, bd, her))

def tg2m.hd_unit(l: List<&2, Cg.Cg.Scrut>) -> Bool:
  match l:
    case Con{Cg.Cg.Scrut.unit{}, _}:
      True{}
    case _:
      False{}

def tg2m.tl(l: List<&2, Cg.Cg.Scrut>) -> List<&2, Cg.Cg.Scrut>:
  match l:
    case Con{_, r}:
      r
    case Nil{}:
      Nil{}

def tg2m.uh_w(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == True{} : Bool},
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss) == Con{Cg.Cg.Scrut.unit{}, rest} : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, ss), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, ss)) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match ss:
    case Nil{}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Nil{}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.cell{+a}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.cell{a}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{+a, +b}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.nat_rem{a, b}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, +q, +v}, +ss1}:
      +hscs = tg2m.pre_scs(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, v}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp)
      +hv = K.bool.and_l(C.Term.is_eq(v, Bk.Term.Lab{Pg.Program.name.unit()}), El.Quan.live(q), K.bool.and_l(STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Cg.Cg.Scrut.unit{}, q, v), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss1), hscs))
      +ev = C.term.is_eq_ok(v, Bk.Term.Lab{Pg.Program.name.unit()}, hv)
      +hp2 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool} =
        (%ev : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, _}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool}; hp)
      +hhd2 : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) == True{} : Bool} = (%ev : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, _}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, _}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, _}, ss1})) == True{} : Bool}; hhd)
      hw2 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) = (%ev : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, _}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
      tg2m.uh_c(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, s, mr, ul, hb, hh, st, L, es, q, ss1, os, p_args, rs_caller, sp, fs, bd, loop_in,
        e1, Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => tg2m.tl(z), Con{Cg.Cg.Scrut.unit{}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2), e3, hp2, hhd2, hw2, hrt, htb, hfr, her, kb)
    case Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{+a}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.con_tail{a}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{+a, +b}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.con_pair{a, b}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{+a, +b}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.word_tail{a, b}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.word_val{+a, +b}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.word_val{a, b}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))

def tg2m.um_w(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == False{} : Bool},
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, m, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss) == Con{Cg.Cg.Scrut.unit{}, rest} : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, ss), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, ss)) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match ss:
    case Nil{}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Nil{}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.cell{+a}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.cell{a}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{+a, +b}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.nat_rem{a, b}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, +q, +v}, +ss1}:
      +hscs = tg2m.pre_scs(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, v}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp)
      +hv = K.bool.and_l(C.Term.is_eq(v, Bk.Term.Lab{Pg.Program.name.unit()}), El.Quan.live(q), K.bool.and_l(STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Cg.Cg.Scrut.unit{}, q, v), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss1), hscs))
      +ev = C.term.is_eq_ok(v, Bk.Term.Lab{Pg.Program.name.unit()}, hv)
      +hp2 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool} =
        (%ev : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, _}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool}; hp)
      +hhd2 : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1})) == True{} : Bool} = (%ev : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, _}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, _}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, _}, ss1})) == True{} : Bool}; hhd)
      hw2 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, Bk.Term.Lab{Pg.Program.name.unit()}}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) = (%ev : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q, _}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
      tg2m.um_c(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, s, mr, ul, hb, hh, st, L, es, q, ss1, os, p_args, rs_caller, sp, fs, bd, loop_in,
        e1, e2, e3, hp2, hhd2, hw2, hrt, htb, hfr, her, kb)
    case Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{+a}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.con_tail{a}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{+a, +b}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.con_pair{a, b}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{+a, +b}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.word_tail{a, b}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))
    case Con{STM.STM.Sc{Cg.Cg.Scrut.word_val{+a, +b}, _, _}, +ss1}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg2m.hd_unit(z), Con{Cg.Cg.Scrut.word_val{a, b}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.unit{}, rest}, e2))

def tg2m.cc_h(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +r: Nat, +j: List<&2, Word(8n)>,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, sh, mrh, ulh, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +ss1: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss1) == rest : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd),
  +heq: {Sd.Name.is_eq(j, mk) == True{} : Bool},
  +hv0: {U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)) == True{} : Bool},
  +he: {Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), st) == Some{Bool.to_u32(U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)))} : Maybe<&2, U32>}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  +hp0 = G2.tg2.sw_pre(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(Cg.Cg.nat_max(mrh, mrm), nregs), Nat.is_le(mrh, nregs), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Mat{mk, h, m}), SG.tg5.Sg(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp, G2.tg2.imp_max_l(mrh, mrm, nregs))
  +hp2 = G2.tg2.pre7(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mrh, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Mat{mk, h, m}), SG.tg5.Sg(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, st, SX.sx.Roots(st, os, p_args, rs_caller)),
      STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss1), (SS.LiveVarsOk(es, h, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss1)) || SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), STM.stm.NamesOk(Hp.Cx.ks(x), h), SG.tg5.Sg(h, List.length(&2, STM.STM.Sc, ss1), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(ss1, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp0,
      G2.tg2.imp_and_r(STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss1)),
      G2.tg2.lvx_h(SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n), SS.LiveVarsOk(es, h, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}), STM.stm.ScVals(Hp.Cx.ds(x), ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), G2.tg2.lvo_h(es, mk, h, m, 0n)),
      G2.tg2.imp_and3_2(SE.LabOk(Hp.Cx.ks(x), mk), STM.stm.NamesOk(Hp.Cx.ks(x), h), STM.stm.NamesOk(Hp.Cx.ks(x), m)),
      G2.tg2.imp_sgx_h(SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Sg1(h, List.length(&2, STM.STM.Sc, ss1), SS.ArgsDrop(next_p, p_args)), SG.tg5.Sg1(m, 1n+List.length(&2, STM.STM.Sc, ss1), SS.ArgsDrop(next_p, p_args)), Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)),
      G2.tg2.imp_and_r(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, st, SX.sx.Roots(st, os, p_args, rs_caller)), STM.stm.ScRt(ss1, st, SX.sx.Roots(st, os, p_args, rs_caller))))
  +hal2 = G2.tg2.al_h(El.Quan.live(q), STM.stm.AllLive(ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), hhd)
  hw2 : STM.stm.W2(Hp.Cx.ds(x), h, es, ss1, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    G2.tg2.w2_fx(x, meta, extra, ctx, sbody, fx, p_args, tg2m.pre_po(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp),
      El.Quan.live(q), STM.stm.AllLive(ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)) && SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)),
      El.Eval.walk.pick(Sd.Name.is_eq(j, mk), El.Eval.walk(h, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))), El.Eval.walk(m, SS.EnvItems.terms(es), Con{El.Arg{q, Bk.Term.Lab{j}}, List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))})), El.Eval.walk(h, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))), El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), Bk.Term.App{q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}}), El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), El.Term.subst(h, SS.EnvItems.terms(es), 0n)),
      Equal.cong(Bool, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk.pick(z, El.Eval.walk(h, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))), El.Eval.walk(m, SS.EnvItems.terms(es), Con{El.Arg{q, Bk.Term.Lab{j}}, List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))})), Sd.Name.is_eq(j, mk), True{}, heq),
      G2.tg2.imp_and_l(SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1))), hhd,
      SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n) && (STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}) && STM.stm.ScVals(Hp.Cx.ds(x), ss1)), SS.LiveVarsOk(es, h, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss1), G2.tg2.lvw_h(SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n), SS.LiveVarsOk(es, h, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}), STM.stm.ScVals(Hp.Cx.ds(x), ss1), G2.tg2.lvo_h(es, mk, h, m, 0n)),
      +e => G2.tg2.step_spine(Hp.Cx.ds(x), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), Bk.Term.App{q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}}, El.Term.subst(h, SS.EnvItems.terms(es), 0n), G2.tg2.st_mat_h(Hp.Cx.ds(x), q, mk, j, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), e, heq)),
      +e => f => G2.tg2.stuck_fwd(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}, mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), {==}, G2.tg2.st_mat_dead(Hp.Cx.ds(x), q, mk, j, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), e), f), hw)
  ex = hh(st, L, es, ss1, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hp2, hal2, hw2, hrt, htb, hfr, G2.tg2.eroom_h(L, mk, h, m, bd, her))
  ex2 = ST.st.exec.wk(x, bd, R.Funcs(extra), sh, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
    st2 => qq => G2.tg2.post_ul(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh, ulh || ulm, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2, G2.tg2.imp_or_l(ulh, ulm), qq),
    ex)
  ST.st.exec.if(x, bd, R.Funcs(extra), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), sh, sm, st, Bool.to_u32(U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), he,
    (%Equal.sym(Bool, U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)), True{}, hv0) :
      SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), sm, sh), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)); ex2))

def tg2m.cc_m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +r: Nat, +j: List<&2, Word(8n)>,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hm: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, m, sm, mrm, ulm, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +ss1: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}) == Con{Cg.Cg.Scrut.cell{r}, rest} : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd),
  +heq: {Sd.Name.is_eq(j, mk) == False{} : Bool},
  +hv0: {U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)) == False{} : Bool},
  +he: {Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), st) == Some{Bool.to_u32(U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)))} : Maybe<&2, U32>}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  +hp0 = G2.tg2.sw_pre(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(Cg.Cg.nat_max(mrh, mrm), nregs), Nat.is_le(mrm, nregs), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Mat{mk, h, m}), SG.tg5.Sg(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp, G2.tg2.imp_max_r(mrh, mrm, nregs))
  +hp2 = G2.tg2.pre7(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mrm, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Mat{mk, h, m}), SG.tg5.Sg(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, st, SX.sx.Roots(st, os, p_args, rs_caller)),
      STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), (SS.LiveVarsOk(es, m, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) || SG.tg5.Ef(m, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})), STM.stm.NamesOk(Hp.Cx.ks(x), m), SG.tg5.Sg(m, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp0,
      G2.tg2.imp_or_self(STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})),
      G2.tg2.lvx_m(SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n), SS.LiveVarsOk(es, m, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}), STM.stm.ScVals(Hp.Cx.ds(x), ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), G2.tg2.lvo_m(es, mk, h, m, 0n)),
      G2.tg2.imp_and3_3(SE.LabOk(Hp.Cx.ks(x), mk), STM.stm.NamesOk(Hp.Cx.ks(x), h), STM.stm.NamesOk(Hp.Cx.ks(x), m)),
      G2.tg2.imp_sgx_m(SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Sg1(h, List.length(&2, STM.STM.Sc, ss1), SS.ArgsDrop(next_p, p_args)), SG.tg5.Sg1(m, 1n+List.length(&2, STM.STM.Sc, ss1), SS.ArgsDrop(next_p, p_args)), Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)),
      G2.tg2.imp_or_self(STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, st, SX.sx.Roots(st, os, p_args, rs_caller))))
  +hal2 = G2.tg2.al_m(El.Quan.live(q), STM.stm.AllLive(ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), hhd)
  hw2 : STM.stm.W2(Hp.Cx.ds(x), m, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    G2.tg2.w2_fx(x, meta, extra, ctx, sbody, fx, p_args, tg2m.pre_po(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp),
      El.Quan.live(q), STM.stm.AllLive(ss1), SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)) && SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1)),
      El.Eval.walk.pick(Sd.Name.is_eq(j, mk), El.Eval.walk(h, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))), El.Eval.walk(m, SS.EnvItems.terms(es), Con{El.Arg{q, Bk.Term.Lab{j}}, List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))})), El.Eval.walk(m, SS.EnvItems.terms(es), Con{El.Arg{q, Bk.Term.Lab{j}}, List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))}), El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), Bk.Term.App{q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}}), El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), Bk.Term.App{q, El.Term.subst(m, SS.EnvItems.terms(es), 0n), Bk.Term.Lab{j}}),
      Equal.cong(Bool, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk.pick(z, El.Eval.walk(h, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))), El.Eval.walk(m, SS.EnvItems.terms(es), Con{El.Arg{q, Bk.Term.Lab{j}}, List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args))})), Sd.Name.is_eq(j, mk), False{}, heq),
      G2.tg2.imp_and_r(SG.tg5.Ef(h, List.length(&2, STM.STM.Sc, ss1)), SG.tg5.Ef(m, 1n+List.length(&2, STM.STM.Sc, ss1))), hhd,
      SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n) && (STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}) && STM.stm.ScVals(Hp.Cx.ds(x), ss1)), SS.LiveVarsOk(es, m, 0n) && (STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}) && STM.stm.ScVals(Hp.Cx.ds(x), ss1)), G2.tg2.lvw_m(SS.LiveVarsOk(es, Bk.Term.Mat{mk, h, m}, 0n), SS.LiveVarsOk(es, m, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}), STM.stm.ScVals(Hp.Cx.ds(x), ss1), G2.tg2.lvo_m(es, mk, h, m, 0n)),
      +e => G2.tg2.step_spine(Hp.Cx.ds(x), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), Bk.Term.App{q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}}, Bk.Term.App{q, El.Term.subst(m, SS.EnvItems.terms(es), 0n), Bk.Term.Lab{j}}, G2.tg2.st_mat_m(Hp.Cx.ds(x), q, mk, j, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), e, heq)),
      +e => f => G2.tg2.stuck_fwd(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), List.append(&2, El.Arg, STM.stm.args(ss1), SS.ArgsDrop(next_p, p_args)), q, Bk.Term.Mat{mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}, mk, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), {==}, G2.tg2.st_mat_dead(Hp.Cx.ds(x), q, mk, j, El.Term.subst(h, SS.EnvItems.terms(es), 0n), El.Term.subst(m, SS.EnvItems.terms(es), 0n), e), f), hw)
  ex = hm(st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hp2, hal2, hw2, hrt, htb, hfr, G2.tg2.eroom_m(L, mk, h, m, bd, her))
  ex2 = ST.st.exec.wk(x, bd, R.Funcs(extra), sm, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
    st2 => qq => G2.tg2.post_ul(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulm, ulh || ulm, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2, G2.tg2.imp_or_r(ulh, ulm), qq),
    ex)
  ST.st.exec.if(x, bd, R.Funcs(extra), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), sh, sm, st, Bool.to_u32(U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), he,
    (%Equal.sym(Bool, U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)), False{}, hv0) :
      SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), sm, sh), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)); ex2))

def tg2m.cb(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +r: Nat, +j: List<&2, Word(8n)>,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, sh, mrh, ulh, False{}), hm: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, m, sm, mrm, ulm, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +ss1: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}) == Con{Cg.Cg.Scrut.cell{r}, rest} : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd),
  b: Bool,
  +heq: {Sd.Name.is_eq(j, mk) == b : Bool},
  +hv0: {U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)) == b : Bool},
  +he: {Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), st) == Some{Bool.to_u32(U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)))} : Maybe<&2, U32>}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match b:
    case True{}:
      tg2m.cc_h(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, r, j, sh, mrh, ulh, sm, mrm, ulm, hh, st, L, es, q, ss1, os, p_args, rs_caller, sp, fs, bd, loop_in, e1,
        Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => tg2m.tl(z), Con{Cg.Cg.Scrut.cell{r}, STM.stm.scs(ss1)}, Con{Cg.Cg.Scrut.cell{r}, rest}, e2),
        e3, hp, hhd, hw, hrt, htb, hfr, her, heq, hv0, he)
    case False{}:
      tg2m.cc_m(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, r, j, sh, mrh, ulh, sm, mrm, ulm, hm, st, L, es, q, ss1, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hp, hhd, hw, hrt, htb, hfr, her, heq, hv0, he)

# =============================================================================
# 2. Unit scrutinee
# =============================================================================

def tg2m.unit_h(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == True{} : Bool},
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, s, mr, ul, False{}),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, s, mr, ul, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +e1 => +e2 => +e3 => +hp => +hhd => hw => hrt => htb => hfr => her =>
    tg2m.uh_w(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, s, mr, ul, hb, hh, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in,
      e1, e2, e3, hp, hhd, hw, hrt, htb, hfr, her, kb)

def tg2m.unit_m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == False{} : Bool},
  hm: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, m, s, mr, ul, False{}),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, s, mr, ul, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +e1 => +e2 => +e3 => +hp => +hhd => hw => hrt => htb => hfr => her =>
    tg2m.um_w(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, s, mr, ul, hb, hm, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in,
      e1, e2, e3, hp, hhd, hw, hrt, htb, hfr, her, kb)

def tg2m.unit_hm(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, mh: Maybe<&2, Cg.Cg.Out>,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == True{} : Bool},
  hh: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, False{}, mh),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, False{}, mh):
  match mh:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tg2m.unit_h(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, s, mr, ul, hb, hh, kb)

def tg2m.unit_mm(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, mm: Maybe<&2, Cg.Cg.Out>,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == False{} : Bool},
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, m, False{}, mm),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, False{}, mm):
  match mm:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tg2m.unit_m(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, s, mr, ul, hb, hm, kb)

def tg2m.unit_b(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, b: Bool,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == b : Bool},
  mh: Maybe<&2, Cg.Cg.Out>, mm: Maybe<&2, Cg.Cg.Out>,
  hh: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, False{}, mh),
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, m, False{}, mm),
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, False{}, Cg.Cg.tbr.bool(b, _ => mh, _ => mm)):
  match b:
    case True{}:
      tg2m.unit_hm(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, mh, hb, hh, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case False{}:
      tg2m.unit_mm(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, mm, hb, hm, STM.stm.kl.kit(x, meta, extra, ctx, kb))

# =============================================================================
# 3. Cell scrutinee
# =============================================================================

def tg2m.cell_s(+ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +mid: U32, +sh: Cr.Cir.Stmt, +sm: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.lab())),
    Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(mid)), sh, sm),
    Cg.Cg.bail(ctx, owned))

def tg2m.cf(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +r: Nat, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, sh, mrh, ulh, False{}), hm: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, m, sm, mrm, ulm, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +v: Bk.Term, +ss1: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +escr: {STM.stm.scs(ss1) == rest : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1})) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}>,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> SS.Exec(x, bd, R.Funcs(extra), tg2m.cell_s(ctx, owned, r, Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{pp, +hss, _, _, _, _, _}:
      match pp:
        case STM.STM.PP{ep, _, _, _, _, _, +hvm}:
          match ep:
            case STM.STM.EP{+g1, +g2, _, _, _, _, _, _, +g9}:
              +ar = Cg.Cg.ctx.arity(ctx)
              +funcs = R.Funcs(extra)
              +rs0 : List<&2, Hp.Rt> =
                List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
              +c = Lg.St.reg(st, r)
              +cells = Lg.St.cells(st)
              +sok = STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q, v)
              +hsc = K.bool.and_l(sok, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss1), hss)
              +a1 = SS.EnvRegValid(ar, nr, r)
              +a2 = Hp.V.in(x, st, L, c)
              +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
              +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), cells, c), x, st, L)
              +s3 = K.bool.and_l(a1 && a2 && a3, a4, hsc)
              +s2 = K.bool.and_l(a1 && a2, a3, s3)
              +hheld = K.bool.and_r(a1 && a2, a3, s3)
              +hin = K.bool.and_r(a1, a2, s2)
              +herv = K.bool.and_l(a1, a2, s2)
              +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, g9)
              +hrlt = SE.se.env_reg_lt(ar, nr, r, herv, g1)
              +hlt : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool} =
                SE.se.nat_lt_via(r, nr, Lg.St.nregs(st), hrlt, SE.se.nat_le_trans(nr, nregs, Lg.St.nregs(st), g2, hn))
              +hreg = ST.st.reg_some(st, r, hlt)
              +hic = TG3P.tg3p.in_is_cell(x, meta, nregs, st, L, rs0, sp, fs, c, g9, hin)
              +mp = SX.sx.vm.mp(x, meta, st, hvm)
              +f0 = Hp.Fd(0n, cells, c)
              +gr = Mc.M.g(r)
              +ef0 = UP.up.eval_field(True{}, 0n, gr, st, c, hreg, hic)
              +ea = UP.up.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, gr), Mc.M.c(63), st, f0, 63, ef0, {==})
              +va = Cr.Cir.op.eval(Cr.Cir.Op.and{}, f0, 63)
              +hev = UP.up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.and(Mc.M.f(0n, gr), Mc.M.c(63)), Mc.M.c(Mc.T.lab()), st,
                va, Mc.T.lab(), ea, {==})
              Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
              +bst : Cr.Cir.Stmt = Cg.Cg.bail(ctx, owned)
              +kst : Cr.Cir.Stmt = Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk))), sh, sm)
              ST.st.pair_elim(STM.STM.Kit<x, meta, extra, ctx>, STM.STM.Kit<x, meta, extra, ctx>,
                SS.Exec(x, bd, R.Funcs(extra), tg2m.cell_s(ctx, owned, r, Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
                STM.stm.kl.two(x, meta, extra, ctx, kb), k1 => k2 =>
                hb : SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd) -> SS.Exec(x, bd, funcs, bst, st, Q) = hx =>
                  STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, owned, loop_in, ulh || ulm, st, L, es,
                    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, e3, hp, hx, k1)
                hlab : SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd) -> {U32.is_eq(va, Mc.T.lab()) == True{} : Bool} -> SS.Exec(x, bd, funcs, kst, st, Q) =
                  hy => +e_l =>
                    +etl : {Hp.Tg(cells, c) == 13 : U32} = UP.up.u32_eq_ok(Hp.Tg(cells, c), Mc.T.lab(), e_l)
                    G3M.tg3m.lab_kid(x, meta, st, c, v, mp, hheld, etl, SS.Exec(x, bd, funcs, kst, st, Q),
                      +j => +ej => +hn2 => +hid =>
                        +hp2 : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool} = (%ej : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, _}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool}; hp)
                        +hhd2 : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1})) == True{} : Bool} = (%ej : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, _}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, _}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, _}, ss1})) == True{} : Bool}; hhd)
                        hw2 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) = (%ej : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, _}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
                        +ev2 = UP.up.eval_field(True{}, 2n, gr, st, c, hreg, hic)
                        +hev2 = UP.up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, gr), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)), st, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), ev2, {==})
                        +hnm = tg2m.pre_names(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, Bk.Term.Lab{j}}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp2)
                        +hk = K.bool.and_l(SE.LabOk(Hp.Cx.ks(x), mk), STM.stm.NamesOk(Hp.Cx.ks(x), h),
                          K.bool.and_l(SE.LabOk(Hp.Cx.ks(x), mk) && STM.stm.NamesOk(Hp.Cx.ks(x), h), STM.stm.NamesOk(Hp.Cx.ks(x), m), hnm))
                        +ids = Cg.Cg.ctx.ids(ctx)
                        +hids = G2.tg2.hids(x, meta, extra, ctx, sbody, fx, st, nregs, L, rs0, sp, fs, g9, hvm, k2)
                        +heqv = G2.tg2.name_eq_iff(Hp.Cx.ks(x), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), j, mk, hn2, hid,
                          G2.tg2.lab_name(x, ids, mk, hk, hids), G2.tg2.lab_id(x, ids, mk, hk, hids))
                        tg2m.cb(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, r, j, sh, mrh, ulh, sm, mrm, ulm, hh, hm,
                          st, L, es, q, ss1, os, p_args, rs_caller, sp, fs, bd, loop_in, e1,
                          Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.cell{r}, z}, STM.stm.scs(ss1), rest, escr),
                          e3, hp2, hhd2, hw2, hrt, htb, hfr, hy, U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)),
                          Equal.sym(Bool, U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)), Sd.Name.is_eq(j, mk), heqv), {==}, hev2))
                TG3P.tg3p.er_dup(L, Bk.Term.Mat{mk, h, m}, bd, her, SS.Exec(x, bd, funcs, Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.lab())), kst, bst), st, Q),
                  herA => herB => SE.se.exec.if(x, bd, funcs, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.lab())), kst, bst, st,
                    Bool.to_u32(U32.is_eq(va, Mc.T.lab())), Q, hev,
                    G3M.tg3m.sel1(U32.is_eq(va, Mc.T.lab()), z => SS.Exec(x, bd, funcs, z, st, Q), bst, kst, hlab(herA), hb(herB)))))


def tg2m.cw(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +r: Nat, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, sh, mrh, ulh, False{}), hm: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, m, sm, mrm, ulm, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, ss), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, ss)) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), hfr: SS.FRoom(x, rs_caller, fs, bd), her: SS.ERoom(L, Bk.Term.Mat{mk, h, m}, bd),
  shp: TG3P.tg3p.Sh(ss, Cg.Cg.Scrut.cell{r}, rest),
  kb: STM.stm.KL(x, meta, extra, ctx)) -> SS.Exec(x, bd, R.Funcs(extra), tg2m.cell_s(ctx, owned, r, Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q, r1) = shp
  (+v, r2) = r1
  (+ss1, r3) = r2
  (+ess, +escr) = r3
  +hp1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool} = (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}) == True{} : Bool}; hp)
  +hhd1 : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1}), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1})) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1})) == True{} : Bool} = (%ess : {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Mat{mk, h, m}, _), STM.stm.HeadOk(Bk.Term.Mat{mk, h, m}, _)) || SG.tg5.Ef(Bk.Term.Mat{mk, h, m}, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) = (%ess : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{mk, h, m}, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg2m.cf(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, r, mk, h, m, sh, mrh, ulh, sm, mrm, ulm, hh, hm, st, L, es, q, v, ss1, os, p_args, rs_caller, sp, fs, bd, loop_in,
    e1, escr, e3, hp1, hhd1, hw1, hrt, htb, hfr, her,
    STM.stm.np(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q, v}, ss1}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{mk, h, m}, hp1), kb)

def tg2m.cell_sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +r: Nat, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, sh, mrh, ulh, False{}),
  hm: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, m, sm, mrm, ulm, False{}),
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, tg2m.cell_s(ctx, owned, r, Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), sh, sm),
    Cg.Cg.nat_max(mrh, mrm), ulh || ulm, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +e1 => +e2 => +e3 => +hp => +hhd => hw => hrt => htb => hfr => her =>
    tg2m.cw(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, r, mk, h, m, sh, mrh, ulh, sm, mrm, ulm, hh, hm, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in,
      e1, e3, hp, hhd, hw, hrt, htb, hfr, her, TG3P.tg3p.sh(ss, Cg.Cg.Scrut.cell{r}, rest, e2), kb)

def tg2m.cell(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +r: Nat, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  mh: Maybe<&2, Cg.Cg.Out>, mm: Maybe<&2, Cg.Cg.Out>,
  hh: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, False{}, mh),
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, m, False{}, mm),
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, False{},
    Cg.Cg.bind_out(mh, oh => Cg.Cg.bind_out(mm, om => Cg.Cg.out.mat_cell(ctx, owned, r, Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), oh, om)))):
  match mh mm:
    case Some{Cg.Cg.Out{+sh, +mrh, _, _, _, +ulh, _}} Some{Cg.Cg.Out{+sm, +mrm, _, _, _, +ulm, _}}:
      tg2m.cell_sok(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, r, mk, h, m, sh, mrh, ulh, sm, mrm, ulm, hh, hm, kb)
    case None{} _:
      Unit{}
    case Some{Cg.Cg.Out{_, _, _, _, _, _, _}} None{}:
      Unit{}

# =============================================================================
# 4. The case
# =============================================================================

def tg2m.sc(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}})):
  match scruts:
    case Nil{}:
      Unit{}
    case Con{Cg.Cg.Scrut.unit{}, +rest}:
      tg2m.unit_b(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()), {==},
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h})), Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m})), G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h}), G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih2, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m}), kb)
    case Con{Cg.Cg.Scrut.cell{+r}, +rest}:
      tg2m.cell(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, r, mk, h, m, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h})), Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m})), G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h}), G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih2, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m}), kb)
    case Con{Cg.Cg.Scrut.nat_rem{+a, +b}, +rest}:
      tg2m.bail(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{a, b}, rest}, owned, next_p, nr, fx, Bk.Term.Mat{mk, h, m}, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Con{Cg.Cg.Scrut.con_tail{+a}, +rest}:
      tg2m.bail(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_tail{a}, rest}, owned, next_p, nr, fx, Bk.Term.Mat{mk, h, m}, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Con{Cg.Cg.Scrut.con_pair{+a, +b}, +rest}:
      tg2m.bail(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_pair{a, b}, rest}, owned, next_p, nr, fx, Bk.Term.Mat{mk, h, m}, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Con{Cg.Cg.Scrut.word_tail{+a, +b}, +rest}:
      tg2m.bail(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_tail{a, b}, rest}, owned, next_p, nr, fx, Bk.Term.Mat{mk, h, m}, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Con{Cg.Cg.Scrut.word_val{+a, +b}, +rest}:
      tg2m.bail(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_val{a, b}, rest}, owned, next_p, nr, fx, Bk.Term.Mat{mk, h, m}, STM.stm.kl.kit(x, meta, extra, ctx, kb))

def tg2.case.mat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +mk: List<&2, Word(8n)>,
  +h: Bk.Term,
  +m: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}})):
  tg2m.sc(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, mk, h, m, ih, ih2, kb)
