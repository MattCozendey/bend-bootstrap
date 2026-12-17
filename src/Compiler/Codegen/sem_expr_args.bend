# compiler: the live-argument cases of Cg.expr (ETask.args)
# ========================================================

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
import ./sem_vm.bend as VM
import ./sem_expr_mr.bend as MR
import ./sem_expr_main.bend as SX
import ./sem_mem_room.bend as MM
import ./sem_post_mono.bend as PM
import ./sem_expr_room.bend as XR
import ./sem_expr_ops3.bend as OPS3
import ./sem_expr_ops2.bend as OPS2
import ./sem_img_root.bend as SIR
import ./sem_unit_root.bend as UR
import ./sem_expr_main3.bend as S3

# =============================================================================
# A live argument's quantity: the Arg-list predicates on Con{Arg{q, t}, rest}
# =============================================================================

def sxa.q.tb(q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +t: Bk.Term,
  +rest: List<&2, Cg.Cg.Arg>, +bd: SS.Bound, tb: SX.sx.ArgsTB(ds, ets, Con{Cg.Cg.Arg{q, t}, rest}, bd)) ->
  SS.TermBound(ds, El.Term.subst(t, ets, 0n), bd) & SX.sx.ArgsTB(ds, ets, rest, bd):
  match q:
    case Bk.Quan.Q0{}:
      MR.sxm.ff(SS.TermBound(ds, El.Term.subst(t, ets, 0n), bd) & SX.sx.ArgsTB(ds, ets, rest, bd), hq)
    case Bk.Quan.Q1{}:
      tb
    case Bk.Quan.Q2{}:
      tb

def sxa.q.lv(q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +es: List<&2, SS.EnvItem>, +t: Bk.Term,
  +rest: List<&2, Cg.Cg.Arg>,
  +h: {SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{q, t}, rest}) == True{} : Bool}) ->
  {SS.LiveVarsOk(es, t, 0n) && SE.ArgsLiveVarsOk(es, rest) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      MR.sxm.ff({SS.LiveVarsOk(es, t, 0n) && SE.ArgsLiveVarsOk(es, rest) == True{} : Bool}, hq)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def sxa.q.steps(q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +t: Bk.Term,
  +rest: List<&2, Cg.Cg.Arg>, +v: Bk.Term, +vargs: List<&2, El.Arg>, +bd: SS.Bound,
  +hC: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  s0: SS.Steps0B(ds, El.Term.subst(t, ets, 0n), v, bd),
  hs: SS.ArgsSteps(ds, ets, rest, vargs, bd)) ->
  SS.ArgsSteps(ds, ets, Con{Cg.Cg.Arg{q, t}, rest}, Con{El.Arg{q, v}, vargs}, bd):
  match q:
    case Bk.Quan.Q0{}:
      MR.sxm.ff(SS.ArgsSteps(ds, ets, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, rest}, Con{El.Arg{Bk.Quan.Q0{}, v}, vargs}, bd), hq)
    case Bk.Quan.Q1{}:
      (hC, (s0, hs))
    case Bk.Quan.Q2{}:
      (hC, (s0, hs))

def sxa.q.stuck(q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +t: Bk.Term,
  +rest: List<&2, Cg.Cg.Arg>, +bd: SS.Bound,
  h: Or(SS.Eval.stuck(ds, El.Term.subst(t, ets, 0n)),
    &v:Bk.Term -> {El.Eval.vals(ds, v, False{}) == True{} : Bool} &
      SS.Steps0B(ds, El.Term.subst(t, ets, 0n), v, bd) & SX.sx.ArgsStuck(ds, ets, rest, bd))) ->
  SX.sx.ArgsStuck(ds, ets, Con{Cg.Cg.Arg{q, t}, rest}, bd):
  match q:
    case Bk.Quan.Q0{}:
      MR.sxm.ff(SX.sx.ArgsStuck(ds, ets, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, rest}, bd), hq)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

# =============================================================================
# The rest's precondition (nr held, 1+nr next)
# =============================================================================

def sxa.room.b(+os: List<&2, SS.OwnItem>, +ar: Nat, +rs_caller: List<&2, Hp.Rt>, +nregs: Nat, +nr: Nat, +va: Bk.Term,
  +h: {SX.sx.Room(os, ar, rs_caller, nregs, nr) == True{} : Bool}
) -> {SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, ar, rs_caller, nregs, 1n+nr) == True{} : Bool}:
  h

def sxa.owned.b(+ar: Nat, +nr: Nat, +os: List<&2, SS.OwnItem>, +va: Bk.Term,
  +h: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hf: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool}
) -> {SS.OwnedOk(ar, 1n+nr, Con{SS.OwnItem{nr, va}, os}) == True{} : Bool}:
  +hnd = K.bool.and_l(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), h)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), h)
  +hno = S3.sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, nr, hin, SE.se.nat_le_refl(nr))
  K.bool.and_i(Bool.not(K.Has(SS.OwnItems.regs(os), nr)) && SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(Con{nr, SS.OwnItems.regs(os)}, Cg.Cg.r.first(ar), 1n+nr),
    K.bool.and_i(Bool.not(K.Has(SS.OwnItems.regs(os), nr)), SS.RegsNodup(SS.OwnItems.regs(os)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), hno), hnd),
    K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_lt(nr, 1n+nr), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), 1n+nr),
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_lt(nr, 1n+nr), hf, S3.sx3.lt_s(nr)),
      SE.se.regs_in_range_weaken(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, 1n+nr, S3.sx3.le_s(nr), hin)))

def sxa.preR(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +stA: Cr.Cir.State, +LA: List<&2, U32>, +va: Bk.Term, +mrb: Nat, +rest: List<&2, Cg.Cg.Arg>,
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hag0: {I.ImgOK.agree(x, m0, Lg.St.cells(st)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hroom: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hnb: {SE.ArgsNamesOk(Hp.Cx.ks(x), rest) == True{} : Bool},
  +hlb: {SE.ArgsLiveVarsOk(es, rest) == True{} : Bool},
  +hn2: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  +hfaA: {SS.SameFixed(st, stA) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)) == True{} : Bool},
  +hbA: {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && SS.MemOk(x, st, stA, LA, bd) == True{} : Bool},
  hroot: SE.se.EnvRooted(es, stA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta)
) -> {SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), rest) && SE.ArgsLiveVarsOk(es, rest) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpar = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hplen = S3.sx3.plen(Hp.Cx.ds(x), ar, SE.se.ctx.qmask(ctx), p_args, hpar)
  +hcghA = K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)))
  +hfrA = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)))
  +hmemA = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)
  +hagA = K.bool.and_r(SS.SameFixed(st, stA), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)), hfaA)
  +hf2 = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, 1n+nr, hfirst, S3.sx3.le_s(nr))
  +hf1 = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, 1n+nr, hfirst, S3.sx3.le_s(nr))
  +F1 = S3.sx3.fr.weak1(st, stA, nr, Con{nr, SS.Scratch(ar)}, hfrA)
  +hnonr = S3.sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, nr, hin, SE.se.nat_le_refl(nr))
  +EA = S3.sx3.fr.roots(ar, nr, nr, st, stA, os, p_args, rs_caller, F1, hfirst, hfirst, hos, hnonr, hplen)
  +R1 = SE.se.frame_below.reg(st, stA, 1n+nr, Con{nr, SS.Scratch(ar)}, ar, hfrA, S3.sx3.lt_first(ar, 1n+nr, hf2),
    S3.sx3.has_low(ar, nr, ar, S3.sx3.lt_first(ar, nr, hfirst), S3.sx3.lt4(ar)))
  +R2 = SE.se.frame_below.reg(st, stA, 1n+nr, Con{nr, SS.Scratch(ar)}, 3n+ar, hfrA, S3.sx3.lt_first3(ar, 1n+nr, hf2),
    S3.sx3.has_low(ar, nr, 3n+ar, S3.sx3.lt_first3(ar, nr, hfirst), S3.sx3.lt_s(3n+ar)))
  +h3 : {U32.is_zero(Lg.St.reg(stA, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(stA, ar), Lg.St.reg(st, ar), R1) : {U32.is_zero(_) == True{} : Bool};
    SX.sx.ep.st0(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +h4 : {SS.LoopOk(loop_in, Lg.St.reg(stA, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(stA, 3n+ar), Lg.St.reg(st, 3n+ar), R2) : {SS.LoopOk(loop_in, _, p_args) == True{} : Bool};
    SX.sx.ep.loop(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +h9 : {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(stA, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), EA) :
      {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, _}, sp, fs, []) == True{} : Bool};
    hcghA
  +hep2 = S3.sx3.ep.mk(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs,
    hf2, hn2, h3, h4, SX.sx.ep.lref(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hpar,
    sxa.owned.b(ar, nr, os, va, hos, hfirst),
    S3.sx3.law.efr(x, meta, nregs, ar, nr, 1n+nr, Con{nr, SS.Scratch(ar)}, st, stA, L, LA, es,
      Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs,
      S3.sx3.le_s(nr), henv, F1, hagA, hcghA,
      S3.sx3.env_disj(es, x, meta, ar, nr, st, L, nr, SE.se.nat_le_refl(nr), hfirst, henv),
      hroot),
    h9)
  +hpre = K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) && SS.MemOk(x, stA, stA, LA, bd), SX.sx.VmF(x, meta, stA), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), SS.MemOk(x, stA, stA, LA, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(stA)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs), Nat.is_le(mrb, nregs), hep2, hmrb), SE.se.op.img_agree_trans(x, m0, Lg.St.cells(st), Lg.St.cells(stA), hag0, hagA)), h307), sxa.room.b(os, ar, rs_caller, nregs, nr, va, hroom)), SE.se.mem_ok_self(x, st, stA, LA, bd, hmemA)), SX.sx.vm.frame(x, meta, st, stA, hfaA, hvm))
  K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), rest), SE.ArgsLiveVarsOk(es, rest), K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd), SE.ArgsNamesOk(Hp.Cx.ks(x), rest), hpre, hnb), hlb)

def sxa.vpre(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mrv: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +v: Bk.Term,
  +hpe: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hnm: {SE.ExprNamesOk(Hp.Cx.ks(x), v) == True{} : Bool},
  +hlv: {SS.LiveVarsOk(es, v, 0n) == True{} : Bool},
  +hmrv: {Nat.is_le(mrv, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool}
) -> {SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), v) && SS.LiveVarsOk(es, v, 0n) == True{} : Bool}:
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho)
  +he0 = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hroom : {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) == True{} : Bool} =
    SE.se.nat_le_succ_r(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, nr), SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))
  +hPre = K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) && SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), SS.MemOk(x, st, st, L, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(st)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(mrv, nregs), SX.sx.ep.up(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep, h1n), hmrv), SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), hroom), SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))
  +hDF = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr) && Bool.not(K.Has(SS.OwnItems.regs(os), nr)), Bool.not(K.Has(SS.EnvItems.regs(es), nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr), Bool.not(K.Has(SS.OwnItems.regs(os), nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 1n+nr), har, SX.sx.nat.lt_succ(nr)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), SX.sx.has.out(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, hin))), K.bool.not_f(K.Has(SS.EnvItems.regs(es), nr), SX.sx.env.nh(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, he0, har)))
  K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), v), SS.LiveVarsOk(es, v, 0n), K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), v), K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os), hPre, hDF), hnm), hlv)

# =============================================================================
# Frames and posts
# =============================================================================

def sxa.fb(+st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +nr: Nat, +ar: Nat,
  +h01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +h12: {SS.FrameBelow(st1, st2, 1n+nr, SS.Scratch(ar)) == True{} : Bool}) ->
  {SS.FrameBelow(st, st2, nr, SS.Scratch(ar)) == True{} : Bool}:
  SE.se.op.frame_below_trans(st, st1, st2, nr, 1n+nr, Con{nr, SS.Scratch(ar)}, SS.Scratch(ar), SS.Scratch(ar),
    SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)),
    K.bool.and_i(SE.se.subset_below(Con{nr, SS.Scratch(ar)}, nr, SS.Scratch(ar)), SE.se.subset_below(SS.Scratch(ar), nr, SS.Scratch(ar)),
      S3.sx3.sub.hi(nr, SS.Scratch(ar), nr, SS.Scratch(ar), SX.sx.nat.ge_refl(nr), SX.sx.sb.refl(SS.Scratch(ar), nr)),
      SX.sx.sb.refl(SS.Scratch(ar), nr)),
    h01, h12)

# a failure of the first argument (it ran under BdShrink(bd, k)) is a failure of the arguments
def sxa.fl.of(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>,
  +rs2: List<&2, Nat>, +bd: SS.Bound, +k: Nat, +st1: Cr.Cir.State,
  +hne: {Nat.is_eq(code_n, 0n) == False{} : Bool},
  h: SS.NonTailPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.subst(t, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, k), st1)
) -> SX.sx.ArgsPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st1):
  match code_n:
    case 0n:
      MR.sxm.ff(SX.sx.ArgsPost.of(0n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st1),
        Equal.sym(Bool, Nat.is_eq(0n, 0n), False{}, hne))
    case 1n+c1:
      match c1:
        case 0n:
          h
        case 1n+c2:
          match c2:
            case 0n:
              (+L2, hb) = h
              (L2, PM.pm.last(True{} && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []),
                x, st, st1, L2, bd, k, hb))
            case 1n+c3:
              match c3:
                case 0n:
                  (+L2, h1) = h
                  (hb, stk) = h1
                  (L2, (PM.pm.last(True{} && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []),
                      x, st, st1, L2, bd, k, hb),
                    sxa.q.stuck(q, hq, Hp.Cx.ds(x), SS.EnvItems.terms(es), t, rest, bd, Inl{stk})))
                case 1n+c4:
                  match c4:
                    case 0n:
                      (+L2, hb) = h
                      (L2, PM.pm.last(True{} && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
                        x, st, st1, L2, bd, k, hb))
                    case 1n+c5:
                      h

def sxa.fl(cf1: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>,
  +rs2: List<&2, Nat>, +cf2: Bool, +bd: SS.Bound) ->
  Bool.pick(Type, cf1,
    @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, El.Term.subst(t, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))), st1) ->
    SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st1), Unit):
  match cf1:
    case False{}:
      Unit{}
    case True{}:
      +st1 => hfa => +hne => h =>
        (hfa, sxa.fl.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, ctx, nr, loop_in, st, os, p_args, rs_caller, sp, fs,
          es, q, hq, t, rest, rs2, bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), st1, hne, h))

# the rest's post, after the first argument's, is the arguments' post
def sxa.of(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +v1: Bk.Term,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>,
  +rs2: List<&2, Nat>, +cf1: Bool, +cf2: Bool, +bd: SS.Bound,
  +hfirst: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +F1: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +EA: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hC1: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hk1: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  s0: SS.Steps0B(Hp.Cx.ds(x), El.Term.subst(t, SS.EnvItems.terms(es), 0n), v1, bd),
  h: SX.sx.ArgsPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, rs2, cf2, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), rest, bd, st2)
) -> SX.sx.ArgsPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st2):
  match code_n:
    case 0n:
      (+L2, h1) = h
      (+vargs, h2) = h1
      (hb2r, h3) = h2
      (hs2, hk2r) = h3
      +XS = SS.ArgsRts(st2, rs2, vargs)
      +R1 = SX.sx.Roots(st1, os, p_args, rs_caller)
      +a1 : Hp.Rt = Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}
      +a2 : Hp.Rt = Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}
      +BA = Nat.is_eq(List.length(&2, Nat, rs2), List.length(&2, El.Arg, vargs))
      +BC = SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, XS, Con{a1, R1}), sp, fs, [])
      +BF = SS.FrameBelow(st1, st2, 1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)))
      +BM = SS.MemOk(x, st1, st2, L2, bd)
      +hb2 : {BA && BC && BF && BM == True{} : Bool} = hb2r
      +hk2 : {SS.Kept(st1, st2, Con{a1, R1}) == True{} : Bool} = hk2r
      +hACF = K.bool.and_l(BA && BC && BF, BM, hb2)
      +hM = K.bool.and_r(BA && BC && BF, BM, hb2)
      +hAC = K.bool.and_l(BA && BC, BF, hACF)
      +hF = K.bool.and_r(BA && BC, BF, hACF)
      +hA = K.bool.and_l(BA, BC, hAC)
      +hC = K.bool.and_r(BA, BC, hAC)
      +E1 = SE.se.frame_below.reg(st1, st2, 1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, hF, S3.sx3.lt_s(nr),
        SE.se.has_scratch_false(Cg.Cg.ctx.arity(ctx), nr, K.bool.or_r(Nat.is_lt(nr, Cg.Cg.ctx.arity(ctx)), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), hfirst)))
      +EQA = Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, XS, Con{a1, z}), R1, SX.sx.Roots(st, os, p_args, rs_caller), EA)
      +EQB = Equal.cong(U32, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, XS, Con{Hp.Rt{z, 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}), Lg.St.reg(st1, nr), Lg.St.reg(st2, nr),
        Equal.sym(U32, Lg.St.reg(st2, nr), Lg.St.reg(st1, nr), E1))
      +EQT = Equal.trans(List<&2, Hp.Rt>, List.append(&2, Hp.Rt, XS, Con{a1, R1}), List.append(&2, Hp.Rt, XS, Con{a1, SX.sx.Roots(st, os, p_args, rs_caller)}),
        List.append(&2, Hp.Rt, XS, Con{a2, SX.sx.Roots(st, os, p_args, rs_caller)}), EQA, EQB)
      +hC3 = SE.se.cgh.roots_eq(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, XS, Con{a1, R1}), List.append(&2, Hp.Rt, XS, Con{a2, SX.sx.Roots(st, os, p_args, rs_caller)}), sp, fs, hC, EQT)
      +hC4 = SE.se.cgh_pull_mid(x, meta, nregs, st2, L2, XS, Nil{}, a2, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, [], hC3)
      +hFB = sxa.fb(st, st1, st2, nr, Cg.Cg.ctx.arity(ctx), F1, hF)
      +hMT = SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, hM)
      +BA2 = Nat.is_eq(List.length(&2, Nat, Con{nr, rs2}), List.length(&2, El.Arg, Con{El.Arg{q, v1}, vargs}))
      +BC2 = SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st2, Con{nr, rs2}, Con{El.Arg{q, v1}, vargs}), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, [])
      +BF2 = SS.FrameBelow(st, st2, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)))
      +BM2 = SS.MemOk(x, st, st2, L2, bd)
      +hkt : {SS.Kept(st1, st2, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} =
        %EA : {SS.Kept(st1, st2, _) == True{} : Bool};
        SE.se.kept.tail(st1, st2, a1, R1, hk2)
      (L2, (Con{El.Arg{q, v1}, vargs},
        (K.bool.and_i(BA2 && BC2 && BF2, BM2, K.bool.and_i(BA2 && BC2, BF2, K.bool.and_i(BA2, BC2, hA, hC4), hFB), hMT),
         (sxa.q.steps(q, hq, Hp.Cx.ds(x), SS.EnvItems.terms(es), t, rest, v1, vargs, bd, hC1, s0, hs2),
          SE.se.kept.trans(x, meta, nregs, st, st1, st2, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hh0, hk1, hkt)))))
    case 1n+c1:
      match c1:
        case 0n:
          h
        case 1n+c2:
          match c2:
            case 0n:
              (+L2, hb) = h
              (L2, SX.sx.c5(cf2, loop_in, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))),
                SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []),
                SS.MemOk(x, st1, st2, L2, bd), cf1 || cf2,
                SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []),
                SS.MemOk(x, st, st2, L2, bd), hb,
                +ha => K.bool.or_r(cf1, cf2, ha), +hd => hd, +he => SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, he)))
            case 1n+c3:
              match c3:
                case 0n:
                  (+L2, h1) = h
                  (hb, stk) = h1
                  (L2, (SX.sx.c4(cf2, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []),
                      SS.MemOk(x, st1, st2, L2, bd), cf1 || cf2, SS.MemOk(x, st, st2, L2, bd), hb,
                      +ha => K.bool.or_r(cf1, cf2, ha), +hd => SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, hd)),
                    sxa.q.stuck(q, hq, Hp.Cx.ds(x), SS.EnvItems.terms(es), t, rest, bd, Inr{(v1, (hC1, (s0, stk)))})))
                case 1n+c4:
                  match c4:
                    case 0n:
                      (+L2, hb) = h
                      +hPR = SX.sx.prts.eq(st, st1, Cg.Cg.ctx.arity(ctx), nr, p_args, F1, hpl, hfirst)
                      (L2, SX.sx.c5(cf2, Bool.not(loop_in), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))),
                        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []),
                        SS.MemOk(x, st1, st2, L2, bd), cf1 || cf2,
                        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
                        SS.MemOk(x, st, st2, L2, bd), hb,
                        +ha => K.bool.or_r(cf1, cf2, ha),
                        +hd => SE.se.cgh.roots_eq(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller),
                          List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, hd,
                          Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, z, rs_caller), SS.ParamRts(st1, p_args), SS.ParamRts(st, p_args), hPR)),
                        +he => SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, he)))
                    case 1n+c5:
                      h

def sxa.conv(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +v1: Bk.Term,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +es: List<&2, SS.EnvItem>, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>,
  +rs2: List<&2, Nat>, +cf1: Bool, +cf2: Bool, +bd: SS.Bound,
  +hfirst: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +F1: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +EA: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hC1: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hk1: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  s0: SS.Steps0B(Hp.Cx.ds(x), El.Term.subst(t, SS.EnvItems.terms(es), 0n), v1, bd),
  pp: SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, rs2, cf2, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), rest, bd, st2)
) -> SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st2):
  (hfa12r, of2) = pp
  +hfa12 : {SS.SameFixed(st1, st2) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool} = hfa12r
  (K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
     SE.se.same_fixed.trans(st, st1, st2,
       K.bool.and_l(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01),
       K.bool.and_l(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa12)),
     SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
       K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01),
       K.bool.and_r(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa12))),
   sxa.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, ctx, nr, loop_in, st, st1, st2, L, L1, v1, os, p_args, rs_caller, sp, fs,
     es, q, hq, t, rest, rs2, cf1, cf2, bd, hfirst, F1, hD, EA, hpl, hC1, hk1, hh0, s0, of2))

# =============================================================================
# After the first argument: the rest
# =============================================================================

def sxa.k1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +mr1: Nat, +cf1: Bool, +s2: Cr.Cir.Stmt, +rs2: List<&2, Nat>, +nr2: Nat, +mr2: Nat, +dp2: U32, +cf2: Bool, +hnt2: Bool,
  ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, Cg.Cg.ArgsOut{s2, rs2, nr2, mr2, dp2, cf2, hnt2}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool, +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>}, +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), Con{Cg.Cg.Arg{q, t}, rest}) && SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{q, t}, rest}) == True{} : Bool},
  +hm1: {Nat.is_le(1n+nr, mr1) == True{} : Bool},
  tbr: SX.sx.ArgsTB(Hp.Cx.ds(x), SS.EnvItems.terms(es), rest, bd),
  +st1: Cr.Cir.State, +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +L1: List<&2, U32>, +v1: Bk.Term,
  +hb: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hk1: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  s0: SS.Steps0B(Hp.Cx.ds(x), El.Term.subst(t, SS.EnvItems.terms(es), 0n), v1, bd),
  herR: SS.ERoom(L1, SX.sx.args.tm(rest), bd),
  hrB2: SE.se.EnvRooted(es, st1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta) & SE.se.EnvRooted(es, st1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st2)):
  (hrP, hrI) = hrB2
  +hP = SX.sx.pa.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{q, t}, rest}, hpre)
  +hN = SX.sx.pa.names(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{q, t}, rest}, hpre)
  +hLV = sxa.q.lv(q, hq, es, t, rest, SX.sx.pa.lvo(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{q, t}, rest}, hpre))
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hmx = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hmr1 = MR.sxm.le_trans(mr1, Cg.Cg.nat_max(mr1, mr2), nregs, MR.sxm.max_l(mr1, mr1, mr2, MR.sxm.le_refl(mr1)), hmx)
  +hmr2 = MR.sxm.le_trans(mr2, Cg.Cg.nat_max(mr1, mr2), nregs, MR.sxm.max_r(mr2, mr1, mr2, MR.sxm.le_refl(mr2)), hmx)
  +h1n = MR.sxm.le_trans(1n+nr, mr1, nregs, hm1, hmr1)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), hos)
  +hpar = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hplen = S3.sx3.plen(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args, hpar)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpar)
  +CG1 = SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, [])
  +FR1 = SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))})
  +VV = El.Eval.vals(Hp.Cx.ds(x), v1, False{})
  +MM1 = SS.MemOk(x, st, st1, L1, bd)
  +hCFV = K.bool.and_l(CG1 && FR1 && VV, MM1, hb)
  +hD = K.bool.and_r(CG1 && FR1 && VV, MM1, hb)
  +hC1 = K.bool.and_r(CG1 && FR1, VV, hCFV)
  +hFR1 = K.bool.and_r(CG1, FR1, K.bool.and_l(CG1 && FR1, VV, hCFV))
  +F1 = S3.sx3.fr.weak1(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, hFR1)
  +hnonr = S3.sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nr, hin, SE.se.nat_le_refl(nr))
  +EA = S3.sx3.fr.roots(Cg.Cg.ctx.arity(ctx), nr, nr, st, st1, os, p_args, rs_caller, F1, hfirst, hfirst, hos, hnonr, hplen)
  +hpreR = sxa.preR(x, meta, extra, nregs, m0, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, st1, L1, v1, mr2, rest,
    hep, SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP),
    SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP),
    SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP),
    K.bool.and_r(SE.ExprNamesOk(Hp.Cx.ks(x), t), SE.ArgsNamesOk(Hp.Cx.ks(x), rest), hN),
    K.bool.and_r(SS.LiveVarsOk(es, t, 0n), SE.ArgsLiveVarsOk(es, rest), hLV),
    h1n, hmr2, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP), hfa01, hb, hrP)
  +ho2 : {SS.OwnItems.regs(Con{SS.OwnItem{nr, v1}, os}) == Con{nr, owned} : List<&2, Nat>} =
    %ho : {Con{nr, SS.OwnItems.regs(os)} == Con{nr, _} : List<&2, Nat>};
    {==}
  +hh0 = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  SE.se.exec.wk(x, bd, R.Funcs(extra), s2, st1,
    st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, rs2, cf2, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), rest, bd, st2),
    st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st2),
    +st2 => pp => sxa.conv(x, meta, nregs, ctx, nr, loop_in, st, st1, st2, L, L1, v1, os, p_args, rs_caller, sp, fs, es, q, hq, t, rest, rs2, cf1, cf2, bd,
      hfirst, F1, hD, EA, hpl, hC1, hk1, hh0, hfa01, s0, pp),
    ih2(st1, L1, es, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, bd, loop_in, he, ho2, hpreR, tbr, herR,
      (%Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(st1, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), EA) : SE.se.EnvRooted(es, st1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, _}, x, meta); hrI)))

def sxa.k0(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +mr1: Nat, +cf1: Bool, +s2: Cr.Cir.Stmt, +rs2: List<&2, Nat>, +nr2: Nat, +mr2: Nat, +dp2: U32, +cf2: Bool, +hnt2: Bool,
  ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, Cg.Cg.ArgsOut{s2, rs2, nr2, mr2, dp2, cf2, hnt2}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool, +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>}, +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), Con{Cg.Cg.Arg{q, t}, rest}) && SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{q, t}, rest}) == True{} : Bool},
  +hm1: {Nat.is_le(1n+nr, mr1) == True{} : Bool},
  tbr: SX.sx.ArgsTB(Hp.Cx.ds(x), SS.EnvItems.terms(es), rest, bd),
  her2: SS.ERoom(L, Bk.Term.Tup{Bk.Quan.Q1{}, t, SX.sx.args.tm(rest)}, bd),
  hrB: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  +st1: Cr.Cir.State, +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  of0: SS.NonTailPost.of(0n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, cf1, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.subst(t, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))), st1)
) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st2)):
  (+L1, p1) = of0
  (+v1, p2) = p1
  (hbSr, p3) = p2
  (hsS, hk1r) = p3
  +hk1 : {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} = hk1r
  +CG1 = SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, [])
  +FR1 = SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))})
  +VV = El.Eval.vals(Hp.Cx.ds(x), v1, False{})
  +MS = SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))))
  +hbS : {CG1 && FR1 && VV && MS == True{} : Bool} = hbSr
  +hmS = K.bool.and_r(CG1 && FR1 && VV, MS, hbS)
  +hCFV = K.bool.and_l(CG1 && FR1 && VV, MS, hbS)
  +hD = MM.mr.mem.wk(x, st, st1, L1, bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), hmS)
  +hb = K.bool.and_i(CG1 && FR1 && VV, SS.MemOk(x, st, st1, L1, bd), hCFV, hD)
  +hFR1 = K.bool.and_r(CG1, FR1, K.bool.and_l(CG1 && FR1, VV, hCFV))
  +hCG1 = K.bool.and_l(CG1, FR1, K.bool.and_l(CG1 && FR1, VV, hCFV))
  +LUU : U32 = Mc.I.lab(Mc.N.unit())
  +LTU : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
  +hU = K.bool.and_r(Hp.V.img(x, Lg.St.cells(st1), LUU), SS.V.held.at(x, meta, st1, LUU, 0n, LTU),
    K.bool.and_l(Hp.V.img(x, Lg.St.cells(st1), LUU) && SS.V.held.at(x, meta, st1, LUU, 0n, LTU),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), LUU), x, st1, L1),
      UR.ur.unit(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, hCG1)))
  +hP = SX.sx.pa.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{q, t}, rest}, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hvm = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  sxa.k1(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, hq, t, rest, mr1, cf1, s2, rs2, nr2, mr2, dp2, cf2, hnt2, ih2, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, hm1, tbr, st1, hfa01, L1, v1, hb, hk1,
    MM.mr.s0.wk(Hp.Cx.ds(x), El.Term.subst(t, SS.EnvItems.terms(es), 0n), v1, bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), hsS),
    PM.pm.eroom.wk(L1, SX.sx.args.tm(rest), bd, 0n, PM.pm.eroom.next(x, st, st1, L, L1, Bk.Term.Tup{Bk.Quan.Q1{}, t, SX.sx.args.tm(rest)}, SX.sx.args.tm(rest), bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), 0n, her2,
      XR.xr.q.mono(Pg.Term.size(SX.sx.args.tm(rest)), Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, t, SX.sx.args.tm(rest)}),
        N.le_succ(Pg.Term.size(SX.sx.args.tm(rest)), Nat.add(Pg.Term.size(t), Pg.Term.size(SX.sx.args.tm(rest))), N.le_add_l(Pg.Term.size(t), Pg.Term.size(SX.sx.args.tm(rest))))),
      hmS, N.le_refl(Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))))),
    SX.sx.er.dup(es, st1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta,
      SE.se.env_rooted.cons(es, st1, Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller), x, meta,
        SE.se.env_rooted.kept(es, x, meta, nregs, st, st1, L, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs,
          SX.sx.vm.mp(x, meta, st, hvm), SX.sx.vm.rm(x, meta, st1, SX.sx.vm.frame(x, meta, st, st1, hfa01, hvm)),
          SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
          S3.sx3.fr.weak1(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, hFR1),
          S3.sx3.env_disj(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, nr, SE.se.nat_le_refl(nr), hfirst, henv),
          S3.sx3.env_lt(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, hfirst, henv), hk1, hU, hrB))))

# =============================================================================
# The first argument, then the rest
# =============================================================================

def sxa.go2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +s1: Cr.Cir.Stmt, +mr1: Nat, +dp1: U32, +cf1: Bool, +ue1: Bool, +ul1: Bool, +hnt1: Bool, +s2: Cr.Cir.Stmt, +rs2: List<&2, Nat>, +nr2: Nat, +mr2: Nat, +dp2: U32, +cf2: Bool, +hnt2: Bool,
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, t, nr, Cg.Cg.Out{s1, mr1, dp1, cf1, ue1, ul1, hnt1}), ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, Cg.Cg.ArgsOut{s2, rs2, nr2, mr2, dp2, cf2, hnt2}),
  +hm1: {Nat.is_le(1n+nr, mr1) == True{} : Bool},
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool, +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>}, +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), Con{Cg.Cg.Arg{q, t}, rest}) && SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{q, t}, rest}) == True{} : Bool},
  tbt: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(t, SS.EnvItems.terms(es), 0n), bd), tbr: SX.sx.ArgsTB(Hp.Cx.ds(x), SS.EnvItems.terms(es), rest, bd),
  herTa: SS.ERoom(L, t, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))))), herTb: SS.ERoom(L, t, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))))), her2: SS.ERoom(L, Bk.Term.Tup{Bk.Quan.Q1{}, t, SX.sx.args.tm(rest)}, bd),
  hrA: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta), hrB: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf1, Cg.Cg.ctx.arity(ctx), s1, s2), st, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st2)):
  +hP = SX.sx.pa.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{q, t}, rest}, hpre)
  +hN = SX.sx.pa.names(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{q, t}, rest}, hpre)
  +hLV = sxa.q.lv(q, hq, es, t, rest, SX.sx.pa.lvo(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{q, t}, rest}, hpre))
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hmx = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hmr1 = MR.sxm.le_trans(mr1, Cg.Cg.nat_max(mr1, mr2), nregs, MR.sxm.max_l(mr1, mr1, mr2, MR.sxm.le_refl(mr1)), hmx)
  +h1n = MR.sxm.le_trans(1n+nr, mr1, nregs, hm1, hmr1)
  +harn = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +hvp = sxa.vpre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), mr1, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, t, hP,
    K.bool.and_l(SE.ExprNamesOk(Hp.Cx.ks(x), t), SE.ArgsNamesOk(Hp.Cx.ks(x), rest), hN),
    K.bool.and_l(SS.LiveVarsOk(es, t, 0n), SE.ArgsLiveVarsOk(es, rest), hLV), hmr1, h1n)
  +hvpS = SX.sx.pre4.shrink(x, meta, nregs, m0, ctx, 1n+nr, mr1, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), t,
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), t), SS.LiveVarsOk(es, t, 0n), hvp, herTa)
  XR.xr.seq.gs(cf1, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.subst(t, SS.EnvItems.terms(es), 0n), bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), s1, s2,
    st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st2), harn,
    ih1(st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))), loop_in, he, ho, hvpS, MM.mr.tb.shrink(Hp.Cx.ds(x), El.Term.subst(t, SS.EnvItems.terms(es), 0n), bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), tbt), herTb, hrA),
    +st1 => hfa01 => of0 => sxa.k0(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, hq, t, rest, mr1, cf1, s2, rs2, nr2, mr2, dp2, cf2, hnt2, ih2, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, hm1, tbr, her2, hrB, st1, hfa01, of0),
    sxa.fl(cf1, x, meta, nregs, ctx, nr, loop_in, st, os, p_args, rs_caller, sp, fs, es, q, hq, t, rest, rs2, cf2, bd))

def sxa.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +s1: Cr.Cir.Stmt, +mr1: Nat, +dp1: U32, +cf1: Bool, +ue1: Bool, +ul1: Bool, +hnt1: Bool, +s2: Cr.Cir.Stmt, +rs2: List<&2, Nat>, +nr2: Nat, +mr2: Nat, +dp2: U32, +cf2: Bool, +hnt2: Bool,
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, t, nr, Cg.Cg.Out{s1, mr1, dp1, cf1, ue1, ul1, hnt1}), ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, Cg.Cg.ArgsOut{s2, rs2, nr2, mr2, dp2, cf2, hnt2}),
  +hm1: {Nat.is_le(1n+nr, mr1) == True{} : Bool},
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool, +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>}, +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mr1, mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), Con{Cg.Cg.Arg{q, t}, rest}) && SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{q, t}, rest}) == True{} : Bool},
  tbp: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(t, SS.EnvItems.terms(es), 0n), bd) & SX.sx.ArgsTB(Hp.Cx.ds(x), SS.EnvItems.terms(es), rest, bd),
  her1: SS.ERoom(L, Bk.Term.Tup{Bk.Quan.Q1{}, t, SX.sx.args.tm(rest)}, bd), her2: SS.ERoom(L, Bk.Term.Tup{Bk.Quan.Q1{}, t, SX.sx.args.tm(rest)}, bd),
  hr2: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) & SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf1, Cg.Cg.ctx.arity(ctx), s1, s2), st, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st2)):
  (tbt, tbr) = tbp
  (hrA, hrB) = hr2
  XR.xr.eroom.dup(L, t, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))),
    PM.pm.eroom.child(L, Bk.Term.Tup{Bk.Quan.Q1{}, t, SX.sx.args.tm(rest)}, t, bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), her1, XR.xr.sz.two(0n, Pg.Term.size(t), Pg.Term.size(SX.sx.args.tm(rest)), N.le_zero(4n))),
    SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf1, Cg.Cg.ctx.arity(ctx), s1, s2), st, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st2)),
    a => b => sxa.go2(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, hq, t, rest, s1, mr1, dp1, cf1, ue1, ul1, hnt1, s2, rs2, nr2, mr2, dp2, cf2, hnt2, ih1, ih2, hm1, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre,
      tbt, tbr, a, b, her2, hrA, hrB))

def sxa.core(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +s1: Cr.Cir.Stmt, +mr1: Nat, +dp1: U32, +cf1: Bool, +ue1: Bool, +ul1: Bool, +hnt1: Bool, +s2: Cr.Cir.Stmt, +rs2: List<&2, Nat>, +nr2: Nat, +mr2: Nat, +dp2: U32, +cf2: Bool, +hnt2: Bool,
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, t, nr, Cg.Cg.Out{s1, mr1, dp1, cf1, ue1, ul1, hnt1}), ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, Cg.Cg.ArgsOut{s2, rs2, nr2, mr2, dp2, cf2, hnt2}),
  +hm1: {Nat.is_le(1n+nr, mr1) == True{} : Bool}
) -> SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{q, t}, rest},
       Cg.Cg.ArgsOut{Cg.Cg.seq_if(cf1, Cg.Cg.ctx.arity(ctx), s1, s2), Con{nr, rs2}, nr2, Cg.Cg.nat_max(mr1, mr2), U32.max(dp1, dp2), cf1 || cf2, hnt1 || hnt2}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => hroot =>
    XR.xr.eroom.dup(L, Bk.Term.Tup{Bk.Quan.Q1{}, t, SX.sx.args.tm(rest)}, bd, her, SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf1, Cg.Cg.ctx.arity(ctx), s1, s2), st, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{q, t}, rest}, bd, st2)),
      her1 => her2 => sxa.go(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, hq, t, rest, s1, mr1, dp1, cf1, ue1, ul1, hnt1, s2, rs2, nr2, mr2, dp2, cf2, hnt2, ih1, ih2, hm1, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre,
        sxa.q.tb(q, hq, Hp.Cx.ds(x), SS.EnvItems.terms(es), t, rest, bd, tb), her1, her2, SX.sx.er.dup(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta, hroot)))

# =============================================================================
# The Maybe layers of Cg.expr's ETask.args case for a live argument
# =============================================================================

def sxa.l3(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +s1: Cr.Cir.Stmt, +mr1: Nat, +dp1: U32, +cf1: Bool, +ue1: Bool, +ul1: Bool, +hnt1: Bool, ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, t, nr, Cg.Cg.Out{s1, mr1, dp1, cf1, ue1, ul1, hnt1}),
  +hm1: {Nat.is_le(1n+nr, mr1) == True{} : Bool},
  ao: Cg.Cg.ArgsOut, h2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, ao)
) -> SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{q, t}, rest},
       Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, Cg.Cg.Out{s1, mr1, dp1, cf1, ue1, ul1, hnt1}, Some{ao})):
  match ao h2:
    case Cg.Cg.ArgsOut{+s2, +rs2, +nr2, +mr2, +dp2, +cf2, +hnt2} h2:
      sxa.core(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, hq, t, rest, s1, mr1, dp1, cf1, ue1, ul1, hnt1, s2, rs2, nr2, mr2, dp2, cf2, hnt2, ih1, h2, hm1)

def sxa.l2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +s1: Cr.Cir.Stmt, +mr1: Nat, +dp1: U32, +cf1: Bool, +ue1: Bool, +ul1: Bool, +hnt1: Bool, ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, t, nr, Cg.Cg.Out{s1, mr1, dp1, cf1, ue1, ul1, hnt1}),
  +hm1: {Nat.is_le(1n+nr, mr1) == True{} : Bool},
  m2: Maybe<&2, Cg.Cg.ArgsOut>, h2: SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, m2)
) -> SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{q, t}, rest},
       Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, Cg.Cg.Out{s1, mr1, dp1, cf1, ue1, ul1, hnt1}, m2)):
  match m2 h2:
    case None{} _:
      Unit{}
    case Some{ao} h2:
      sxa.l3(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, hq, t, rest, s1, mr1, dp1, cf1, ue1, ul1, hnt1, ih1, hm1, ao, h2)

def sxa.l1b(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>,
  o1: Cg.Cg.Out, h1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, t, nr, o1),
  hm1: MR.sxm.MrE(1n+nr, Some{o1}),
  m2: Maybe<&2, Cg.Cg.ArgsOut>, h2: SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, m2)
) -> SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{q, t}, rest}, Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, o1, m2)):
  match o1 h1 hm1:
    case Cg.Cg.Out{+s1, +mr1, +dp1, +cf1, +ue1, +ul1, +hnt1} h1 hm1:
      sxa.l2(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, hq, t, rest, s1, mr1, dp1, cf1, ue1, ul1, hnt1, h1, hm1, m2, h2)

def sxa.l1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>,
  m1: Maybe<&2, Cg.Cg.Out>, h1: SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, t, nr, m1),
  hm1: MR.sxm.MrE(1n+nr, m1),
  m2: Maybe<&2, Cg.Cg.ArgsOut>, h2: SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, m2)
) -> SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{q, t}, rest},
       Cg.Cg.ebr.args_one(m1, o1 => Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, o1, m2))):
  match m1 h1 hm1:
    case None{} _ _:
      Unit{}
    case Some{o1} h1 hm1:
      sxa.l1b(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, hq, t, rest, o1, h1, hm1, m2, h2)

# the case args_live of Cg.expr (as SX.sx.case.args_live states it)
def sxa.case.args_live(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool},
  +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{q, t}, rest},
       Cg.Cg.ebr.args_one(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})),
         o1 => Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, o1,
           Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))))):
  sxa.l1(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, hq, t, rest,
    Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})),
    rec1(env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr}),
    MR.sxm.main(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr}),
    Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
    rec2(env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))

def sxa.vpre0(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mrv: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +v: Bk.Term,
  +hpe: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hnm: {SE.ExprNamesOk(Hp.Cx.ks(x), v) == True{} : Bool},
  +hmrv: {Nat.is_le(mrv, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool}
) -> {SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) == True{} : Bool}:
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho)
  +he0 = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hroom : {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) == True{} : Bool} =
    SE.se.nat_le_succ_r(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, nr), SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))
  +hPre = K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) && SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), SS.MemOk(x, st, st, L, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(st)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(mrv, nregs), SX.sx.ep.up(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep, h1n), hmrv), SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), hroom), SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))
  +hDF = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr) && Bool.not(K.Has(SS.OwnItems.regs(os), nr)), Bool.not(K.Has(SS.EnvItems.regs(es), nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr), Bool.not(K.Has(SS.OwnItems.regs(os), nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 1n+nr), har, SX.sx.nat.lt_succ(nr)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), SX.sx.has.out(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, hin))), K.bool.not_f(K.Has(SS.EnvItems.regs(es), nr), SX.sx.env.nh(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, he0, har)))
  K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os), hPre, hDF)

def sxa.preR0(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +stA: Cr.Cir.State, +LA: List<&2, U32>, +va: Bk.Term, +mrb: Nat, +rest: List<&2, Cg.Cg.Arg>,
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hag0: {I.ImgOK.agree(x, m0, Lg.St.cells(st)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hroom: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hnb: {SE.ArgsNamesOk(Hp.Cx.ks(x), rest) == True{} : Bool},
  +hlb: {SE.ArgsLiveVarsOk(es, rest) == True{} : Bool},
  +hn2: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  +hfaA: {SS.SameFixed(st, stA) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)) == True{} : Bool},
  +hbA: {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && True{} && SS.MemOk(x, st, stA, LA, bd) == True{} : Bool},
  hroot: SE.se.EnvRooted(es, stA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta)
) -> {SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), rest) && SE.ArgsLiveVarsOk(es, rest) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpar = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hplen = S3.sx3.plen(Hp.Cx.ds(x), ar, SE.se.ctx.qmask(ctx), p_args, hpar)
  +hcghA = K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), True{}, K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && True{}, SS.MemOk(x, st, stA, LA, bd), hbA)))
  +hfrA = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), True{}, K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && True{}, SS.MemOk(x, st, stA, LA, bd), hbA)))
  +hmemA = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && True{}, SS.MemOk(x, st, stA, LA, bd), hbA)
  +hagA = K.bool.and_r(SS.SameFixed(st, stA), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)), hfaA)
  +hf2 = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, 1n+nr, hfirst, S3.sx3.le_s(nr))
  +hf1 = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, 1n+nr, hfirst, S3.sx3.le_s(nr))
  +F1 = S3.sx3.fr.weak1(st, stA, nr, Con{nr, SS.Scratch(ar)}, hfrA)
  +hnonr = S3.sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, nr, hin, SE.se.nat_le_refl(nr))
  +EA = S3.sx3.fr.roots(ar, nr, nr, st, stA, os, p_args, rs_caller, F1, hfirst, hfirst, hos, hnonr, hplen)
  +R1 = SE.se.frame_below.reg(st, stA, 1n+nr, Con{nr, SS.Scratch(ar)}, ar, hfrA, S3.sx3.lt_first(ar, 1n+nr, hf2),
    S3.sx3.has_low(ar, nr, ar, S3.sx3.lt_first(ar, nr, hfirst), S3.sx3.lt4(ar)))
  +R2 = SE.se.frame_below.reg(st, stA, 1n+nr, Con{nr, SS.Scratch(ar)}, 3n+ar, hfrA, S3.sx3.lt_first3(ar, 1n+nr, hf2),
    S3.sx3.has_low(ar, nr, 3n+ar, S3.sx3.lt_first3(ar, nr, hfirst), S3.sx3.lt_s(3n+ar)))
  +h3 : {U32.is_zero(Lg.St.reg(stA, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(stA, ar), Lg.St.reg(st, ar), R1) : {U32.is_zero(_) == True{} : Bool};
    SX.sx.ep.st0(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +h4 : {SS.LoopOk(loop_in, Lg.St.reg(stA, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(stA, 3n+ar), Lg.St.reg(st, 3n+ar), R2) : {SS.LoopOk(loop_in, _, p_args) == True{} : Bool};
    SX.sx.ep.loop(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +h9 : {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(stA, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), EA) :
      {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, _}, sp, fs, []) == True{} : Bool};
    hcghA
  +hep2 = S3.sx3.ep.mk(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs,
    hf2, hn2, h3, h4, SX.sx.ep.lref(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hpar,
    sxa.owned.b(ar, nr, os, va, hos, hfirst),
    S3.sx3.law.efr(x, meta, nregs, ar, nr, 1n+nr, Con{nr, SS.Scratch(ar)}, st, stA, L, LA, es,
      Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs,
      S3.sx3.le_s(nr), henv, F1, hagA, hcghA,
      S3.sx3.env_disj(es, x, meta, ar, nr, st, L, nr, SE.se.nat_le_refl(nr), hfirst, henv),
      hroot),
    h9)
  +hpre = K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) && SS.MemOk(x, stA, stA, LA, bd), SX.sx.VmF(x, meta, stA), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), SS.MemOk(x, stA, stA, LA, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(stA)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs), Nat.is_le(mrb, nregs), hep2, hmrb), SE.se.op.img_agree_trans(x, m0, Lg.St.cells(st), Lg.St.cells(stA), hag0, hagA)), h307), sxa.room.b(os, ar, rs_caller, nregs, nr, va, hroom)), SE.se.mem_ok_self(x, st, stA, LA, bd, hmemA)), SX.sx.vm.frame(x, meta, st, stA, hfaA, hvm))
  K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), rest), SE.ArgsLiveVarsOk(es, rest), K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd), SE.ArgsNamesOk(Hp.Cx.ks(x), rest), hpre, hnb), hlb)

# the rest's post, after the first argument's, is the arguments' post
def sxa.of0(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +v1: Bk.Term,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +es: List<&2, SS.EnvItem>, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>,
  +rs2: List<&2, Nat>, +cf1: Bool, +cf2: Bool, +bd: SS.Bound,
  +hfirst: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +F1: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +EA: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hQ: {C.Term.is_eq(v1, El.Term.subst(t, SS.EnvItems.terms(es), 0n)) == True{} : Bool},
  +hk1: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  h: SX.sx.ArgsPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, rs2, cf2, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), rest, bd, st2)
) -> SX.sx.ArgsPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, rest}, bd, st2):
  match code_n:
    case 0n:
      (+L2, h1) = h
      (+vargs, h2) = h1
      (hb2r, h3) = h2
      (hs2, hk2r) = h3
      +XS = SS.ArgsRts(st2, rs2, vargs)
      +R1 = SX.sx.Roots(st1, os, p_args, rs_caller)
      +a1 : Hp.Rt = Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}
      +a2 : Hp.Rt = Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}
      +BA = Nat.is_eq(List.length(&2, Nat, rs2), List.length(&2, El.Arg, vargs))
      +BC = SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, XS, Con{a1, R1}), sp, fs, [])
      +BF = SS.FrameBelow(st1, st2, 1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)))
      +BM = SS.MemOk(x, st1, st2, L2, bd)
      +hb2 : {BA && BC && BF && BM == True{} : Bool} = hb2r
      +hk2 : {SS.Kept(st1, st2, Con{a1, R1}) == True{} : Bool} = hk2r
      +hACF = K.bool.and_l(BA && BC && BF, BM, hb2)
      +hM = K.bool.and_r(BA && BC && BF, BM, hb2)
      +hAC = K.bool.and_l(BA && BC, BF, hACF)
      +hF = K.bool.and_r(BA && BC, BF, hACF)
      +hA = K.bool.and_l(BA, BC, hAC)
      +hC = K.bool.and_r(BA, BC, hAC)
      +E1 = SE.se.frame_below.reg(st1, st2, 1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, hF, S3.sx3.lt_s(nr),
        SE.se.has_scratch_false(Cg.Cg.ctx.arity(ctx), nr, K.bool.or_r(Nat.is_lt(nr, Cg.Cg.ctx.arity(ctx)), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), hfirst)))
      +EQA = Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, XS, Con{a1, z}), R1, SX.sx.Roots(st, os, p_args, rs_caller), EA)
      +EQB = Equal.cong(U32, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, XS, Con{Hp.Rt{z, 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}), Lg.St.reg(st1, nr), Lg.St.reg(st2, nr),
        Equal.sym(U32, Lg.St.reg(st2, nr), Lg.St.reg(st1, nr), E1))
      +EQT = Equal.trans(List<&2, Hp.Rt>, List.append(&2, Hp.Rt, XS, Con{a1, R1}), List.append(&2, Hp.Rt, XS, Con{a1, SX.sx.Roots(st, os, p_args, rs_caller)}),
        List.append(&2, Hp.Rt, XS, Con{a2, SX.sx.Roots(st, os, p_args, rs_caller)}), EQA, EQB)
      +hC3 = SE.se.cgh.roots_eq(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, XS, Con{a1, R1}), List.append(&2, Hp.Rt, XS, Con{a2, SX.sx.Roots(st, os, p_args, rs_caller)}), sp, fs, hC, EQT)
      +hC4 = SE.se.cgh_pull_mid(x, meta, nregs, st2, L2, XS, Nil{}, a2, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, [], hC3)
      +hFB = sxa.fb(st, st1, st2, nr, Cg.Cg.ctx.arity(ctx), F1, hF)
      +hMT = SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, hM)
      +BA2 = Nat.is_eq(List.length(&2, Nat, Con{nr, rs2}), List.length(&2, El.Arg, Con{El.Arg{Bk.Quan.Q0{}, v1}, vargs}))
      +BC2 = SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st2, Con{nr, rs2}, Con{El.Arg{Bk.Quan.Q0{}, v1}, vargs}), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, [])
      +BF2 = SS.FrameBelow(st, st2, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)))
      +BM2 = SS.MemOk(x, st, st2, L2, bd)
      +hkt : {SS.Kept(st1, st2, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} =
        %EA : {SS.Kept(st1, st2, _) == True{} : Bool};
        SE.se.kept.tail(st1, st2, a1, R1, hk2)
      (L2, (Con{El.Arg{Bk.Quan.Q0{}, v1}, vargs},
        (K.bool.and_i(BA2 && BC2 && BF2, BM2, K.bool.and_i(BA2 && BC2, BF2, K.bool.and_i(BA2, BC2, hA, hC4), hFB), hMT),
         ((hQ, hs2),
          SE.se.kept.trans(x, meta, nregs, st, st1, st2, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hh0, hk1, hkt)))))
    case 1n+c1:
      match c1:
        case 0n:
          h
        case 1n+c2:
          match c2:
            case 0n:
              (+L2, hb) = h
              (L2, SX.sx.c5(cf2, loop_in, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))),
                SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []),
                SS.MemOk(x, st1, st2, L2, bd), cf1 || cf2,
                SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []),
                SS.MemOk(x, st, st2, L2, bd), hb,
                +ha => K.bool.or_r(cf1, cf2, ha), +hd => hd, +he => SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, he)))
            case 1n+c3:
              match c3:
                case 0n:
                  (+L2, h1) = h
                  (hb, stk) = h1
                  (L2, (SX.sx.c4(cf2, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []),
                      SS.MemOk(x, st1, st2, L2, bd), cf1 || cf2, SS.MemOk(x, st, st2, L2, bd), hb,
                      +ha => K.bool.or_r(cf1, cf2, ha), +hd => SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, hd)),
                    stk))
                case 1n+c4:
                  match c4:
                    case 0n:
                      (+L2, hb) = h
                      +hPR = SX.sx.prts.eq(st, st1, Cg.Cg.ctx.arity(ctx), nr, p_args, F1, hpl, hfirst)
                      (L2, SX.sx.c5(cf2, Bool.not(loop_in), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))),
                        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []),
                        SS.MemOk(x, st1, st2, L2, bd), cf1 || cf2,
                        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
                        SS.MemOk(x, st, st2, L2, bd), hb,
                        +ha => K.bool.or_r(cf1, cf2, ha),
                        +hd => SE.se.cgh.roots_eq(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller),
                          List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, hd,
                          Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, z, rs_caller), SS.ParamRts(st1, p_args), SS.ParamRts(st, p_args), hPR)),
                        +he => SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, he)))
                    case 1n+c5:
                      h

def sxa.conv0(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +v1: Bk.Term,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +es: List<&2, SS.EnvItem>, +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>,
  +rs2: List<&2, Nat>, +cf1: Bool, +cf2: Bool, +bd: SS.Bound,
  +hfirst: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +F1: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +EA: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hQ: {C.Term.is_eq(v1, El.Term.subst(t, SS.EnvItems.terms(es), 0n)) == True{} : Bool},
  +hk1: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  pp: SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, rs2, cf2, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), rest, bd, st2)
) -> SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, cf1 || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, rest}, bd, st2):
  (hfa12r, of2) = pp
  +hfa12 : {SS.SameFixed(st1, st2) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool} = hfa12r
  (K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
     SE.se.same_fixed.trans(st, st1, st2,
       K.bool.and_l(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01),
       K.bool.and_l(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa12)),
     SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
       K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01),
       K.bool.and_r(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa12))),
   sxa.of0(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, ctx, nr, loop_in, st, st1, st2, L, L1, v1, os, p_args, rs_caller, sp, fs,
     es, t, rest, rs2, cf1, cf2, bd, hfirst, F1, hD, EA, hpl, hQ, hk1, hh0, of2))


# =============================================================================
# A Q0 argument: Cg.expr.q0_arg copies an env register (Var only)
# =============================================================================

# the facts of a looked-up variable, live or not (None: nothing)
def sxa.LookQ(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  m: Maybe<&2, Nat>, +t: Bk.Term) -> Type:
  match m:
    case None{}:
      Unit
    case Some{+r}:
      {SS.EnvRegValid(k, nr, r) &&
        (SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L)) == True{} : Bool}

def sxa.q0.hit(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +r: Nat, +live: Bool, +t: Bk.Term, +rest: List<&2, SS.EnvItem>,
  +he: {SS.EnvOk(x, meta, k, nr, st, L, Con{SS.EnvItem{r, live, t}, rest}) == True{} : Bool}
) -> sxa.LookQ(x, meta, k, nr, st, L, Some{r}, t):
  +c = Lg.St.reg(st, r)
  +BA = SS.EnvRegValid(k, nr, r)
  +BB = Hp.V.in(x, st, L, c)
  +BC = SS.V.held.at(x, meta, st, c, 0n, t)
  +BD = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
  +BE = Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +BF = SS.EnvOk(x, meta, k, nr, st, L, rest)
  +h5 = K.bool.and_l(BA && BB && BC && BD && BE, BF, he)
  +h4 = K.bool.and_l(BA && BB && BC && BD, BE, h5)
  +h3 = K.bool.and_l(BA && BB && BC, BD, h4)
  +h2 = K.bool.and_l(BA && BB, BC, h3)
  K.bool.and_i(BA, BC && BB && BD, K.bool.and_l(BA, BB, h2),
    K.bool.and_i(BC && BB, BD, K.bool.and_i(BC, BB, K.bool.and_r(BA && BB, BC, h3), K.bool.and_r(BA, BB, h2)),
      K.bool.and_r(BA && BB && BC, BD, h4)))

def sxa.q0.look(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  es: List<&2, SS.EnvItem>, i: Nat,
  +he: {SS.EnvOk(x, meta, k, nr, st, L, es) == True{} : Bool}
) -> sxa.LookQ(x, meta, k, nr, st, L, Cg.Cg.env.get(SS.EnvItems.regs(es), i), El.Env.sub(SS.EnvItems.terms(es), i)):
  match es i:
    case Nil{} _:
      Unit{}
    case Con{SS.EnvItem{+r, +live, +t}, +rest} 0n:
      sxa.q0.hit(x, meta, k, nr, st, L, r, live, t, rest, he)
    case Con{SS.EnvItem{+r, +live, +t}, +rest} 1n++j:
      +c = Lg.St.reg(st, r)
      sxa.q0.look(x, meta, k, nr, st, L, rest, j,
        K.bool.and_r(SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) && SS.V.held.at(x, meta, st, c, 0n, t) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) &&
          (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
          SS.EnvOk(x, meta, k, nr, st, L, rest), he))

# after the copy: the rest of the arguments
def sxa.q0.k1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +i: Nat, +rest: List<&2, Cg.Cg.Arg>, +s2: Cr.Cir.Stmt, +rs2: List<&2, Nat>, +nr2: Nat, +mr2: Nat, +dp2: U32, +cf2: Bool, +hnt2: Bool, ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, Cg.Cg.ArgsOut{s2, rs2, nr2, mr2, dp2, cf2, hnt2}), +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool, +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>}, +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}) && SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}) == True{} : Bool},
  tbr: SX.sx.ArgsTB(Hp.Cx.ds(x), SS.EnvItems.terms(es), rest, bd),
  +st1: Cr.Cir.State, +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +L1: List<&2, U32>,
  +hb: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && True{} && SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hk1: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  herR: SS.ERoom(L1, SX.sx.args.tm(rest), bd),
  hrB2: SE.se.EnvRooted(es, st1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta) & SE.se.EnvRooted(es, st1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, False{} || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, bd, st2)):
  (hrP, hrI) = hrB2
  +hP = SX.sx.pa.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, hpre)
  +hN = SX.sx.pa.names(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, hpre)
  +hLV = SX.sx.pa.lvo(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hmx = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hmr1 = MR.sxm.le_trans(Cg.Cg.nat_max(1n+nr, 1n+nr), Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), nregs, MR.sxm.max_l(Cg.Cg.nat_max(1n+nr, 1n+nr), Cg.Cg.nat_max(1n+nr, 1n+nr), mr2, MR.sxm.le_refl(Cg.Cg.nat_max(1n+nr, 1n+nr))), hmx)
  +hmr2 = MR.sxm.le_trans(mr2, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), nregs, MR.sxm.max_r(mr2, Cg.Cg.nat_max(1n+nr, 1n+nr), mr2, MR.sxm.le_refl(mr2)), hmx)
  +h1n = MR.sxm.le_trans(1n+nr, Cg.Cg.nat_max(1n+nr, 1n+nr), nregs, MR.sxm.max_l(1n+nr, 1n+nr, 1n+nr, MR.sxm.le_refl(1n+nr)), hmr1)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), hos)
  +hpar = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hplen = S3.sx3.plen(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args, hpar)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpar)
  +CG1 = SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, [])
  +FR1 = SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))})
  +MM1 = SS.MemOk(x, st, st1, L1, bd)
  +hCFV = K.bool.and_l(CG1 && FR1 && True{}, MM1, hb)
  +hD = K.bool.and_r(CG1 && FR1 && True{}, MM1, hb)
  +hFR1 = K.bool.and_r(CG1, FR1, K.bool.and_l(CG1 && FR1, True{}, hCFV))
  +F1 = S3.sx3.fr.weak1(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, hFR1)
  +hnonr = S3.sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nr, hin, SE.se.nat_le_refl(nr))
  +EA = S3.sx3.fr.roots(Cg.Cg.ctx.arity(ctx), nr, nr, st, st1, os, p_args, rs_caller, F1, hfirst, hfirst, hos, hnonr, hplen)
  +hpreR = sxa.preR0(x, meta, extra, nregs, m0, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, st1, L1, El.Env.sub(SS.EnvItems.terms(es), i), mr2, rest,
    hep, SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP),
    SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP),
    SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP),
    K.bool.and_r(SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Var{i}), SE.ArgsNamesOk(Hp.Cx.ks(x), rest), hN),
    hLV,
    h1n, hmr2, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP), hfa01, hb, hrP)
  +ho2 : {SS.OwnItems.regs(Con{SS.OwnItem{nr, El.Env.sub(SS.EnvItems.terms(es), i)}, os}) == Con{nr, owned} : List<&2, Nat>} =
    %ho : {Con{nr, SS.OwnItems.regs(os)} == Con{nr, _} : List<&2, Nat>};
    {==}
  +hh0 = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hQ : {C.Term.is_eq(El.Env.sub(SS.EnvItems.terms(es), i), El.Term.subst(Bk.Term.Var{i}, SS.EnvItems.terms(es), 0n)) == True{} : Bool} = C.term.is_eq_refl(El.Env.sub(SS.EnvItems.terms(es), i))
  SE.se.exec.wk(x, bd, R.Funcs(extra), s2, st1,
    st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, rs2, cf2, loop_in, st1, Con{SS.OwnItem{nr, El.Env.sub(SS.EnvItems.terms(es), i)}, os}, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), rest, bd, st2),
    st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, False{} || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, bd, st2),
    +st2 => pp => sxa.conv0(x, meta, nregs, ctx, nr, loop_in, st, st1, st2, L, L1, El.Env.sub(SS.EnvItems.terms(es), i), os, p_args, rs_caller, sp, fs, es, Bk.Term.Var{i}, rest, rs2, False{}, cf2, bd,
      hfirst, F1, hD, EA, hpl, hQ, hk1, hh0, hfa01, pp),
    ih2(st1, L1, es, Con{SS.OwnItem{nr, El.Env.sub(SS.EnvItems.terms(es), i)}, os}, p_args, rs_caller, sp, fs, bd, loop_in, he, ho2, hpreR, tbr, herR,
      (%Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(st1, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), EA) : SE.se.EnvRooted(es, st1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, _}, x, meta); hrI)))

def sxa.q0.k0(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +i: Nat, +rest: List<&2, Cg.Cg.Arg>, +s2: Cr.Cir.Stmt, +rs2: List<&2, Nat>, +nr2: Nat, +mr2: Nat, +dp2: U32, +cf2: Bool, +hnt2: Bool, ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, Cg.Cg.ArgsOut{s2, rs2, nr2, mr2, dp2, cf2, hnt2}), +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool, +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>}, +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}) && SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}) == True{} : Bool},
  tbr: SX.sx.ArgsTB(Hp.Cx.ds(x), SS.EnvItems.terms(es), rest, bd),
  her2: SS.ERoom(L, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{i}, SX.sx.args.tm(rest)}, bd),
  hrB: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  +st1: Cr.Cir.State,
  post: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} & (&L2:List<&2, U32> -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))))) && SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool})
) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, False{} || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, bd, st2)):
  (hfa01r, p1) = post
  (+L1, hb1r) = p1
  +hfa01 : {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} = hfa01r
  +Z1 = U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))))
  +CG1 = SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, [])
  +FR1 = SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))})
  +MS = SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))))
  +KP = SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller))
  +hb1 : {Z1 && CG1 && FR1 && MS && KP == True{} : Bool} = hb1r
  +hk1 = K.bool.and_r(Z1 && CG1 && FR1 && MS, KP, hb1)
  +h4 = K.bool.and_l(Z1 && CG1 && FR1 && MS, KP, hb1)
  +hmS = K.bool.and_r(Z1 && CG1 && FR1, MS, h4)
  +h3 = K.bool.and_l(Z1 && CG1 && FR1, MS, h4)
  +hFR1 = K.bool.and_r(Z1 && CG1, FR1, h3)
  +hCG1 = K.bool.and_r(Z1, CG1, K.bool.and_l(Z1 && CG1, FR1, h3))
  +hD = MM.mr.mem.wk(x, st, st1, L1, bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), hmS)
  +hb = K.bool.and_i(CG1 && FR1 && True{}, SS.MemOk(x, st, st1, L1, bd),
    K.bool.and_i(CG1 && FR1, True{}, K.bool.and_i(CG1, FR1, hCG1, hFR1), {==}), hD)
  +LUU : U32 = Mc.I.lab(Mc.N.unit())
  +LTU : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
  +hU = K.bool.and_r(Hp.V.img(x, Lg.St.cells(st1), LUU), SS.V.held.at(x, meta, st1, LUU, 0n, LTU),
    K.bool.and_l(Hp.V.img(x, Lg.St.cells(st1), LUU) && SS.V.held.at(x, meta, st1, LUU, 0n, LTU),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), LUU), x, st1, L1),
      UR.ur.unit(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, hCG1)))
  +hP = SX.sx.pa.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hvm = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  sxa.q0.k1(x, meta, extra, nregs, m0, ctx, env, owned, nr, i, rest, s2, rs2, nr2, mr2, dp2, cf2, hnt2, ih2, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tbr, st1, hfa01, L1, hb, hk1,
    PM.pm.eroom.wk(L1, SX.sx.args.tm(rest), bd, 0n, PM.pm.eroom.next(x, st, st1, L, L1, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{i}, SX.sx.args.tm(rest)}, SX.sx.args.tm(rest), bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), 0n, her2,
      XR.xr.q.mono(Pg.Term.size(SX.sx.args.tm(rest)), Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{i}, SX.sx.args.tm(rest)}),
        N.le_succ(Pg.Term.size(SX.sx.args.tm(rest)), Nat.add(Pg.Term.size(Bk.Term.Var{i}), Pg.Term.size(SX.sx.args.tm(rest))), N.le_add_l(Pg.Term.size(Bk.Term.Var{i}), Pg.Term.size(SX.sx.args.tm(rest))))),
      hmS, N.le_refl(Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))))),
    SX.sx.er.dup(es, st1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta,
      SE.se.env_rooted.cons(es, st1, Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, SX.sx.Roots(st, os, p_args, rs_caller), x, meta,
        SE.se.env_rooted.kept(es, x, meta, nregs, st, st1, L, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs,
          SX.sx.vm.mp(x, meta, st, hvm), SX.sx.vm.rm(x, meta, st1, SX.sx.vm.frame(x, meta, st, st1, hfa01, hvm)),
          SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
          S3.sx3.fr.weak1(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, hFR1),
          S3.sx3.env_disj(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, nr, SE.se.nat_le_refl(nr), hfirst, henv),
          S3.sx3.env_lt(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, hfirst, henv), hk1, hU, hrB))))

# the copy under BdShrink(bd, rest's room), then the rest
def sxa.q0.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +i: Nat, +rest: List<&2, Cg.Cg.Arg>, +r: Nat, +hm: {Cg.Cg.env.get(env, i) == Some{r} : Maybe<&2, Nat>},
  op: SX.sx.Op(x, meta, extra, m0, ctx), +s2: Cr.Cir.Stmt, +rs2: List<&2, Nat>, +nr2: Nat, +mr2: Nat, +dp2: U32, +cf2: Bool, +hnt2: Bool, ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, Cg.Cg.ArgsOut{s2, rs2, nr2, mr2, dp2, cf2, hnt2}), +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool, +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>}, +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}) && SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}) == True{} : Bool},
  tb: SX.sx.ArgsTB(Hp.Cx.ds(x), SS.EnvItems.terms(es), rest, bd),
  her1: SS.ERoom(L, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{i}, SX.sx.args.tm(rest)}, bd), her2: SS.ERoom(L, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{i}, SX.sx.args.tm(rest)}, bd),
  hroot: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.do([Mc.M.set(nr, Mc.M.g(r)), Mc.M.inc(nr)]), s2}, st, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, False{} || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, bd, st2)):
  +hP = SX.sx.pa.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, hpre)
  +hN = SX.sx.pa.names(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, hpre)
  +hmx = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hmr1 = MR.sxm.le_trans(Cg.Cg.nat_max(1n+nr, 1n+nr), Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), nregs, MR.sxm.max_l(Cg.Cg.nat_max(1n+nr, 1n+nr), Cg.Cg.nat_max(1n+nr, 1n+nr), mr2, MR.sxm.le_refl(Cg.Cg.nat_max(1n+nr, 1n+nr))), hmx)
  +h1n = MR.sxm.le_trans(1n+nr, Cg.Cg.nat_max(1n+nr, 1n+nr), nregs, MR.sxm.max_l(1n+nr, 1n+nr, 1n+nr, MR.sxm.le_refl(1n+nr)), hmr1)
  +hvp = sxa.vpre0(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), Cg.Cg.nat_max(1n+nr, 1n+nr), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Var{i}, hP,
    K.bool.and_l(SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Var{i}), SE.ArgsNamesOk(Hp.Cx.ks(x), rest), hN), hmr1, h1n)
  +PR1 = SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, Cg.Cg.nat_max(1n+nr, 1n+nr), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +DF1 = SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os)
  +hPr1 = K.bool.and_l(PR1, DF1, hvp)
  +hDF = K.bool.and_r(PR1, DF1, hvp)
  +hPrS = SX.sx.pre.shrink(x, meta, nregs, m0, ctx, 1n+nr, Cg.Cg.nat_max(1n+nr, 1n+nr), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), Bk.Term.Var{i}, hPr1,
    PM.pm.eroom.child(L, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{i}, SX.sx.args.tm(rest)}, Bk.Term.Var{i}, bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), her1, XR.xr.sz.two(0n, Pg.Term.size(Bk.Term.Var{i}), Pg.Term.size(SX.sx.args.tm(rest)), N.le_zero(4n))))
  +hep1 = SX.sx.pp.ep(x, meta, nregs, m0, ctx, 1n+nr, Cg.Cg.nat_max(1n+nr, 1n+nr), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))), hPrS)
  +henv1 = SX.sx.ep.env(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep1)
  +hvm1 = SX.sx.pp.vm(x, meta, nregs, m0, ctx, 1n+nr, Cg.Cg.nat_max(1n+nr, 1n+nr), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))), hPrS)
  +hm2 : {Cg.Cg.env.get(SS.EnvItems.regs(es), i) == Some{r} : Maybe<&2, Nat>} =
    %Equal.sym(List<&2, Nat>, SS.EnvItems.regs(es), env, he) : {Cg.Cg.env.get(_, i) == Some{r} : Maybe<&2, Nat>};
    hm
  +ck = Lg.St.reg(st, r)
  +HV = SS.V.held.at(x, meta, st, ck, 0n, El.Env.sub(SS.EnvItems.terms(es), i)) && Hp.V.in(x, st, L, ck) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ck), x, st, L)
  +hf : {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), 1n+nr, r) && HV == True{} : Bool} =
    %hm2 : sxa.LookQ(x, meta, Cg.Cg.ctx.arity(ctx), 1n+nr, st, L, _, El.Env.sub(SS.EnvItems.terms(es), i));
    sxa.q0.look(x, meta, Cg.Cg.ctx.arity(ctx), 1n+nr, st, L, es, i, henv1)
  SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(nr, Mc.M.g(r)), Mc.M.inc(nr)]), s2, st, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, False{} || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, bd, st2),
    MM.mr.exec.shrink(x, bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))), R.Funcs(extra), Mc.M.do([Mc.M.set(nr, Mc.M.g(r)), Mc.M.inc(nr)]), st, st1 => {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} & (&L2:List<&2, U32> -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, El.Env.sub(SS.EnvItems.terms(es), i)}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest))))) && SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}),
      st1 => SS.Exec(x, bd, R.Funcs(extra), s2, st1, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, False{} || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, bd, st2)),
      +st1 => p => sxa.q0.k0(x, meta, extra, nregs, m0, ctx, env, owned, nr, i, rest, s2, rs2, nr2, mr2, dp2, cf2, hnt2, ih2, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her2, hroot, st1, p),
      SE.se.op.q0_var(x, meta, extra, nregs, ctx, 1n+nr, nr, r, El.Env.sub(SS.EnvItems.terms(es), i), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))),
        hep1, hDF, K.bool.and_l(SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), 1n+nr, r), HV, hf), K.bool.and_r(SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), 1n+nr, r), HV, hf),
        SX.sx.roots64(x, meta, nregs, m0, ctx, 1n+nr, Cg.Cg.nat_max(1n+nr, 1n+nr), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))), hPrS),
        SX.sx.op.inc(x, meta, extra, m0, ctx, op),
        SX.sx.pp.mem(x, meta, nregs, m0, ctx, 1n+nr, Cg.Cg.nat_max(1n+nr, 1n+nr), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(rest)))), hPrS),
        SX.sx.vm.mp(x, meta, st, hvm1), SX.sx.vm.rm(x, meta, st, hvm1), SX.sx.vm.ic(x, meta, st, hvm1))))

def sxa.q0.core(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +i: Nat, +rest: List<&2, Cg.Cg.Arg>, +r: Nat, +hm: {Cg.Cg.env.get(env, i) == Some{r} : Maybe<&2, Nat>},
  op: SX.sx.Op(x, meta, extra, m0, ctx), +s2: Cr.Cir.Stmt, +rs2: List<&2, Nat>, +nr2: Nat, +mr2: Nat, +dp2: U32, +cf2: Bool, +hnt2: Bool, ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, Cg.Cg.ArgsOut{s2, rs2, nr2, mr2, dp2, cf2, hnt2})
) -> SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest},
       Cg.Cg.ArgsOut{Cg.Cg.seq_if(False{}, Cg.Cg.ctx.arity(ctx), Mc.M.do([Mc.M.set(nr, Mc.M.g(r)), Mc.M.inc(nr)]), s2), Con{nr, rs2}, nr2, Cg.Cg.nat_max(Cg.Cg.nat_max(1n+nr, 1n+nr), mr2), U32.max(0, dp2), False{} || cf2, False{} || hnt2}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => hroot =>
    XR.xr.eroom.dup(L, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{i}, SX.sx.args.tm(rest)}, bd, her, SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.do([Mc.M.set(nr, Mc.M.g(r)), Mc.M.inc(nr)]), s2}, st, st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs2}, False{} || cf2, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest}, bd, st2)),
      her1 => her2 => sxa.q0.go(x, meta, extra, nregs, m0, ctx, env, owned, nr, i, rest, r, hm, op, s2, rs2, nr2, mr2, dp2, cf2, hnt2, ih2, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her1, her2, hroot))

def sxa.q0.m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +i: Nat, +rest: List<&2, Cg.Cg.Arg>, m: Maybe<&2, Nat>, +hm: {Cg.Cg.env.get(env, i) == m : Maybe<&2, Nat>},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx),
  m2: Maybe<&2, Cg.Cg.ArgsOut>, h2: SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, rest, m2)
) -> SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, Bk.Term.Var{i}}, rest},
       Cg.Cg.ebr.args_one(Cg.Cg.expr.var(m, False{}, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr), o1 => Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, o1, m2))):
  match m:
    case None{}:
      Unit{}
    case Some{+r}:
      match m2 h2:
        case None{} _:
          Unit{}
        case Some{ao} h2:
          match ao h2:
            case Cg.Cg.ArgsOut{+s2, +rs2, +nr2, +mr2, +dp2, +cf2, +hnt2} h2:
              sxa.q0.core(x, meta, extra, nregs, m0, ctx, env, owned, nr, i, rest, r, hm, SX.sx.kit.one(x, meta, extra, m0, ctx, kit(1n)), s2, rs2, nr2, mr2, dp2, cf2, hnt2, h2)

# the case args_q0 of Cg.expr (as SX.sx.case.args_q0 states it)
def sxa.case.args_q0(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, rest},
       Cg.Cg.ebr.args_one(Cg.Cg.expr.q0_arg(t, Cg.Cg.ctx.arity(ctx), env, owned, nr, 1n+nr),
         o1 => Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, o1,
           Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))))):
  match t:
    case Bk.Term.Var{+i}:
      sxa.q0.m(x, meta, extra, nregs, m0, ctx, env, owned, nr, i, rest, Cg.Cg.env.get(env, i), {==}, kit,
        Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
        rec2(env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))
    case Bk.Term.Ref{_}:
      Unit{}
    case Bk.Term.Ann{_, _}:
      Unit{}
    case Bk.Term.Let{_, _, _}:
      Unit{}
    case Bk.Term.Typ{_}:
      Unit{}
    case Bk.Term.Min{_, _}:
      Unit{}
    case Bk.Term.All{_, _, _}:
      Unit{}
    case Bk.Term.Lam{_, _}:
      Unit{}
    case Bk.Term.App{_, _, _}:
      Unit{}
    case Bk.Term.Sig{_, _, _}:
      Unit{}
    case Bk.Term.Tup{_, _, _}:
      Unit{}
    case Bk.Term.Prj{_}:
      Unit{}
    case Bk.Term.Enu{_}:
      Unit{}
    case Bk.Term.Lab{_}:
      Unit{}
    case Bk.Term.Mat{_, _, _}:
      Unit{}
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{_, _, _}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{_, _, _}:
      Unit{}
