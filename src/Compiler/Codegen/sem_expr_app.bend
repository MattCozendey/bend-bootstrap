# compiler: the App case of Cg.expr (sx.case.app), prefix sxp.
# =============================================================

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
import ./sem_expr_main2.bend as SX2
import ./sem_bapps.bend as BAPPS
import ./sem_expr_app_eval.bend as SXPE
import ../Machine/canon/impl.bend as CP
import ./sem_expr_app_prim.bend as SP
import ./sem_dtail.bend as DT
import ./sem_expr_app_gen.bend as SXPG

# split Cg.ebr.spine, keeping the spine's equation
def sxp.spine(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, tail: Bool, +e: Bk.Term, +dst: Nat, sp: Cg.Cg.Spine,
  +hsp: {Cg.Cg.spine(e) == sp : Cg.Cg.Spine},
  -on_ref: List<&2, Word(8n)> -> List<&2, Cg.Cg.Arg> -> Maybe<&2, Cg.Cg.Out>,
  -on_gen: Bk.Term -> List<&2, Cg.Cg.Arg> -> Maybe<&2, Cg.Cg.Out>,
  -R: Type, res: R,
  hr: @+hk:List<&2, Word(8n)> -> @+args:List<&2, Cg.Cg.Arg> -> {Cg.Cg.spine(e) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine} -> R ->
    SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, e, dst, on_ref(hk, args)),
  hg: @+head:Bk.Term -> @+args:List<&2, Cg.Cg.Arg> -> {Cg.Cg.spine(e) == Cg.Cg.Spine{head, args} : Cg.Cg.Spine} -> R ->
    SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, e, dst, on_gen(head, args))
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, e, dst, Cg.Cg.ebr.spine(sp, tail, on_ref, on_gen)):
  match tail sp:
    case _ Cg.Cg.Spine{Bk.Term.Ref{+hk}, +args}:
      hr(hk, args, hsp, res)
    case True{} Cg.Cg.Spine{Bk.Term.Var{+y0}, +args}:
      hg(Bk.Term.Var{y0}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Var{+y0}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Ann{+y0, +y1}, +args}:
      hg(Bk.Term.Ann{y0, y1}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Ann{+y0, +y1}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Let{+y0, +y1, +y2}, +args}:
      hg(Bk.Term.Let{y0, y1, y2}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Let{+y0, +y1, +y2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Typ{+y0}, +args}:
      hg(Bk.Term.Typ{y0}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Typ{+y0}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Min{+y0, +y1}, +args}:
      hg(Bk.Term.Min{y0, y1}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Min{+y0, +y1}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.All{+y0, +y1, +y2}, +args}:
      hg(Bk.Term.All{y0, y1, y2}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.All{+y0, +y1, +y2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Lam{+y0, +y1}, +args}:
      hg(Bk.Term.Lam{y0, y1}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Lam{+y0, +y1}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.App{+y0, +y1, +y2}, +args}:
      hg(Bk.Term.App{y0, y1, y2}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.App{+y0, +y1, +y2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Sig{+y0, +y1, +y2}, +args}:
      hg(Bk.Term.Sig{y0, y1, y2}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Sig{+y0, +y1, +y2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Tup{+y0, +y1, +y2}, +args}:
      hg(Bk.Term.Tup{y0, y1, y2}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Tup{+y0, +y1, +y2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Prj{+y0}, +args}:
      hg(Bk.Term.Prj{y0}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Prj{+y0}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Enu{+y0}, +args}:
      hg(Bk.Term.Enu{y0}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Enu{+y0}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Lab{+y0}, +args}:
      hg(Bk.Term.Lab{y0}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Lab{+y0}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Mat{+y0, +y1, +y2}, +args}:
      hg(Bk.Term.Mat{y0, y1, y2}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Mat{+y0, +y1, +y2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Efq{}, +args}:
      hg(Bk.Term.Efq{}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Efq{}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Eql{+y0, +y1, +y2}, +args}:
      hg(Bk.Term.Eql{y0, y1, y2}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Eql{+y0, +y1, +y2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Rfl{}, +args}:
      hg(Bk.Term.Rfl{}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Rfl{}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Rwt{+y0, +y1, +y2}, +args}:
      hg(Bk.Term.Rwt{y0, y1, y2}, args, hsp, res)
    case False{} Cg.Cg.Spine{Bk.Term.Rwt{+y0, +y1, +y2}, +args}:
      Unit{}


# =============================================================================
# Arguments, then a call statement (Cg.args_out.then): sx.ArgsPost composed
# =============================================================================

# with can_fail False, the arguments' post has code 0
def sxp.a.nf(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +bd: SS.Bound, +st2: Cr.Cir.State,
  h: SX.sx.ArgsPost.of(code_n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2)
) -> {code_n == 0n : Nat} & SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2):
  match code_n h:
    case 0n h0:
      ({==}, h0)
    case 1n he:
      Empty.absurd({code_n == 0n : Nat} & SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2), he)
    case 2n Tuple{+L1, hb}:
      K.bool.ff({code_n == 0n : Nat} & SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2),
        K.bool.and_l(False{}, loop_in,
          K.bool.and_l(False{} && loop_in, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
            K.bool.and_l(False{} && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
              SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
              K.bool.and_l(False{} && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
                SS.MemOk(x, st, st2, L1, bd), hb)))))
    case 3n h3:
      (+L1, p1) = h3
      (+hb, _) = p1
      K.bool.ff({code_n == 0n : Nat} & SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2),
        K.bool.and_l(False{}, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
          K.bool.and_l(False{} && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
            SS.CgH(x, meta, nregs, st2, L1, rs_caller, sp, fs, []),
            K.bool.and_l(False{} && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
              SS.CgH(x, meta, nregs, st2, L1, rs_caller, sp, fs, []), SS.MemOk(x, st, st2, L1, bd), hb))))
    case 4n Tuple{+L1, hb}:
      K.bool.ff({code_n == 0n : Nat} & SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2),
        K.bool.and_l(False{}, Bool.not(loop_in),
          K.bool.and_l(False{} && Bool.not(loop_in), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
            K.bool.and_l(False{} && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
              SS.CgH(x, meta, nregs, st2, L1, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
              K.bool.and_l(False{} && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                SS.CgH(x, meta, nregs, st2, L1, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
                SS.MemOk(x, st, st2, L1, bd), hb)))))
    case 5n+p he:
      Empty.absurd({code_n == 0n : Nat} & SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2), he)

# the arguments' post gives nregs <= nregs(st2)
def sxp.a.nregs(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +bd: SS.Bound, +st2: Cr.Cir.State,
  h: SX.sx.ArgsPost.of(code_n, x, meta, nregs, self_k, ar, nr, rs_out, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2)
) -> {Nat.is_le(nregs, Lg.St.nregs(st2)) == True{} : Bool} &
     SX.sx.ArgsPost.of(code_n, x, meta, nregs, self_k, ar, nr, rs_out, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2):
  match code_n h:
    case 0n h0:
      (+L2, p1) = h0
      (+vargs, p2) = p1
      (+hb, hst) = p2
      +LEN = Nat.is_eq(List.length(&2, Nat, rs_out), List.length(&2, El.Arg, vargs))
      +RTS : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.ArgsRts(st2, rs_out, vargs), SX.sx.Roots(st, os, p_args, rs_caller))
      +CGH = SS.CgH(x, meta, nregs, st2, L2, RTS, sp, fs, [])
      +FB = SS.FrameBelow(st, st2, nr, SS.Scratch(ar))
      +h1 = K.bool.and_l(LEN && CGH && FB, SS.MemOk(x, st, st2, L2, bd), hb)
      +h2 = K.bool.and_l(LEN && CGH, FB, h1)
      (SE.se.op.cgh_nregs(x, meta, nregs, st2, L2, RTS, sp, fs, K.bool.and_r(LEN, CGH, h2)),
       (L2, (vargs, (hb, hst))))
    case 1n he:
      Empty.absurd({Nat.is_le(nregs, Lg.St.nregs(st2)) == True{} : Bool} &
        SX.sx.ArgsPost.of(1n, x, meta, nregs, self_k, ar, nr, rs_out, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2), he)
    case 2n Tuple{+L2, hb_raw}:
      +RT : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}
      +A0 = can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar)))
      +hb : {A0 && SS.CgH(x, meta, nregs, st2, L2, RT, sp, fs, []) && SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} = hb_raw
      +h1 = K.bool.and_l(A0 && SS.CgH(x, meta, nregs, st2, L2, RT, sp, fs, []), SS.MemOk(x, st, st2, L2, bd), hb)
      (SE.se.op.cgh_nregs(x, meta, nregs, st2, L2, RT, sp, fs, K.bool.and_r(A0, SS.CgH(x, meta, nregs, st2, L2, RT, sp, fs, []), h1)),
       (L2, hb))
    case 3n h3:
      (+L2, p1) = h3
      (+hb, hstk) = p1
      +A0 = can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar)))
      +h1 = K.bool.and_l(A0 && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st, st2, L2, bd), hb)
      (SE.se.op.cgh_nregs(x, meta, nregs, st2, L2, rs_caller, sp, fs, K.bool.and_r(A0, SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), h1)),
       (L2, (hb, hstk)))
    case 4n Tuple{+L2, hb_raw}:
      +RT : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)
      +A0 = can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar)))
      +hb : {A0 && SS.CgH(x, meta, nregs, st2, L2, RT, sp, fs, []) && SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} = hb_raw
      +h1 = K.bool.and_l(A0 && SS.CgH(x, meta, nregs, st2, L2, RT, sp, fs, []), SS.MemOk(x, st, st2, L2, bd), hb)
      (SE.se.op.cgh_nregs(x, meta, nregs, st2, L2, RT, sp, fs, K.bool.and_r(A0, SS.CgH(x, meta, nregs, st2, L2, RT, sp, fs, []), h1)),
       (L2, hb))
    case 5n+p he:
      Empty.absurd({Nat.is_le(nregs, Lg.St.nregs(st2)) == True{} : Bool} &
        SX.sx.ArgsPost.of(5n+p, x, meta, nregs, self_k, ar, nr, rs_out, can_fail, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2), he)

# a failing arguments' post (code != 0) is a failing NonTailPost of the call (stuck lifts)
def sxp.a.fail(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +bd: SS.Bound, +k: Nat, +st2: Cr.Cir.State,
  +dst: Nat, +T: Bk.Term,
  +hne0: {Nat.is_eq(code_n, 0n) == False{} : Bool},
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, SS.BdShrink(bd, k)) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  h: SX.sx.ArgsPost.of(code_n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st2)
) -> SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  match code_n h:
    case 0n _:
      K.bool.tf(SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2), hne0)
    case 1n he:
      he
    case 2n Tuple{+L1, hb}:
      (L1, PM.pm.last(True{} && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
        x, st, st2, L1, bd, k, hb))
    case 3n h3:
      (+L1, p1) = h3
      (+hb, hs) = p1
      (L1, (PM.pm.last(True{} && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L1, rs_caller, sp, fs, []),
        x, st, st2, L1, bd, k, hb), lift(hs)))
    case 4n Tuple{+L1, hb}:
      (L1, PM.pm.last(True{} && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L1, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
        x, st, st2, L1, bd, k, hb))
    case 5n+p he:
      he

def sxp.seq.f2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +bd: SS.Bound, +k: Nat,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  pr: {U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == 0n : Nat} &
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2)
) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2):
  (+hc, hp) = pr
  +hz : {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st1, Cg.Cg.r.st(ar)), 0, SE.se.u32_to_nat_zero_eq(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hc)) :
      {U32.is_zero(_) == True{} : Bool};
    {==}
  k0(st1, hfa, hz, hp)

def sxp.seq.f(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +bd: SS.Bound, +k: Nat,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  q1: SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2)
) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2):
  (+hfa, hp) = q1
  sxp.seq.f2(x, meta, extra, nregs, self_k, ar, nr, rs_out, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, k, s2, Q2, st1, hfa,
    sxp.a.nf(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, loop_in,
      st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1, hp), k0)

def sxp.seq.pick(
  b: Bool, tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +rs_out: List<&2, Nat>, +dst: Nat, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +T: Bk.Term, +bd: SS.Bound, +k: Nat,
  +s2: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  hp: SX.sx.ArgsPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in,
    st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1),
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, SS.BdShrink(bd, k)) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1,
      st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
) -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == b : Bool} ->
     Bool.pick(Type, b, SS.Exec(x, bd, R.Funcs(extra), s2, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)),
       SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)):
  match b:
    case True{}:
      +hz => k0(st1, hfa, hz,
        (%SE.se.u32_to_nat_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hz) :
          SX.sx.ArgsPost.of(_, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1);
          hp))
    case False{}:
      +hnz =>
        +hne0 = SE.se.u32_to_nat_ne_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hnz)
        SX.sx.fail.post(tail, x, meta, nregs, self_k, ar, qm, nr, dst, nr, dst, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
          T, T, bd, st1, hfa, hne0, h => h,
          sxp.a.fail(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, loop_in,
            st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, k, st1, dst, T, hne0, lift, hp))


def sxp.seq.t2(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +rs_out: List<&2, Nat>, +dst: Nat, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +T: Bk.Term, +bd: SS.Bound, +k: Nat,
  +s2: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  pair: {Nat.is_le(nregs, Lg.St.nregs(st1)) == True{} : Bool} &
    SX.sx.ArgsPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1),
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, SS.BdShrink(bd, k)) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1,
      st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(ar)) == Some{v} : Maybe<&2, U32>} &
       Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), s2, st1,
         st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)),
         SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)):
  (+hn1, hp) = pair
  +hr_st : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(st1)) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(ar, Lg.St.nregs(st1), SE.se.nat_le_trans(1n+ar, nregs, Lg.St.nregs(st1),
      SE.se.nat_le_trans(1n+ar, Cg.Cg.r.first(ar), nregs, SE.se.nat_le_add_l(6n, 1n+ar), harn), hn1))
  (Lg.St.reg(st1, Cg.Cg.r.st(ar)),
    (Lg.reg.some(st1, Cg.Cg.r.st(ar), hr_st),
      sxp.seq.pick(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))), tail, x, meta, extra, nregs, self_k, ar, qm, nr, rs_out, dst, ul, loop_in,
        st, os, p_args, rs_caller, sp, fs, env_ts, args, T, bd, k, s2, st1, hfa, hp, lift, k0, {==})))

def sxp.seq.t(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +rs_out: List<&2, Nat>, +dst: Nat, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +T: Bk.Term, +bd: SS.Bound, +k: Nat,
  +s2: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  q1: SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1),
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, SS.BdShrink(bd, k)) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1,
      st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(ar)) == Some{v} : Maybe<&2, U32>} &
       Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), s2, st1,
         st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)),
         SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)):
  (+hfa, hp0) = q1
  sxp.seq.t2(tail, x, meta, extra, nregs, self_k, ar, qm, nr, rs_out, dst, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
    env_ts, args, T, bd, k, s2, st1, harn, hfa,
    sxp.a.nregs(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1, hp0), lift, k0)

# the arguments (statement sa, post sx.ArgsPost), then s2; the parent's post is an ExprPost with target T
def sxp.seq(
  cfa: Bool, +tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +rs_out: List<&2, Nat>, +dst: Nat, +cf: Bool, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +T: Bk.Term, +bd: SS.Bound, +k: Nat,
  +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt,
  +hcf: {Bool.not(cfa) || cf == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, SS.BdShrink(bd, k)) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  h1: SS.Exec(x, SS.BdShrink(bd, k), R.Funcs(extra), s1, st,
    st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1)),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1,
      st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, ar, s1, s2), st,
       st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  match cfa:
    case False{}:
      SE.se.exec.seq_if(False{}, x, bd, R.Funcs(extra), ar, s1, s2, st,
        st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1),
        st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
        MM.mr.exec.shrink(x, bd, k, R.Funcs(extra), s1, st, st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1), st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1), st1 => q => q, h1),
        +st1 => q1 => sxp.seq.f(x, meta, extra, nregs, self_k, ar, nr, rs_out, loop_in, st, os, p_args, rs_caller, sp, fs,
          env_ts, args, bd, k, s2, st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
          st1, q1, k0))
    case True{}:
      %Equal.sym(Bool, cf, True{}, hcf) :
        SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(True{}, ar, s1, s2), st,
          st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, _, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
      SE.se.exec.seq_if(True{}, x, bd, R.Funcs(extra), ar, s1, s2, st,
        st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1),
        st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
        MM.mr.exec.shrink(x, bd, k, R.Funcs(extra), s1, st, st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1), st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1), st1 => q => q, h1),
        +st1 => q1 => sxp.seq.t(tail, x, meta, extra, nregs, self_k, ar, qm, nr, rs_out, dst, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
          env_ts, args, T, bd, k, s2, st1, harn, q1, lift,
          (%hcf : @st1:Cr.Cir.State ->
            {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
            {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} ->
            SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1) ->
            SS.Exec(x, bd, R.Funcs(extra), s2, st1,
              st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, _, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2));
          k0)))

# =============================================================================
# The Ref head: small facts
# =============================================================================

# the arguments of a spine
def sxp.sp.as(sp: Cg.Cg.Spine) -> List<&2, Cg.Cg.Arg>:
  match sp:
    case Cg.Cg.Spine{_, as}:
      as

def sxp.hcf(cfa: Bool, +cfb: Bool) -> {Bool.not(cfa) || (cfa || cfb) == True{} : Bool}:
  match cfa:
    case False{}:
      {==}
    case True{}:
      {==}

def sxp.room.args(+L: List<&2, U32>, args: List<&2, Cg.Cg.Arg>, bd: SS.Bound,
  h: SS.ERoom(L, SX.sx.args.tm(args), bd)) -> SX.sx.args.room(L, args, bd):
  match args:
    case Nil{}:
      Unit{}
    case Con{Cg.Cg.Arg{_, +t}, +r}:
      h

# ERoom three times
def sxp.eroom.dup3(+L: List<&2, U32>, +e: Bk.Term, bd: SS.Bound, h: SS.ERoom(L, e, bd)) ->
  SS.ERoom(L, e, bd) & (SS.ERoom(L, e, bd) & SS.ERoom(L, e, bd)):
  match bd h:
    case SS.Bound.any{} _:
      (Unit{}, (Unit{}, Unit{}))
    case SS.Bound.fin{_, _, +cap} h0:
      +e0 : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(e))), cap) == True{} : Bool} = h0
      (e0, (e0, e0))

# =============================================================================
# Spines: sizes, names and live variables of the arguments
# =============================================================================

def sxp.sp.hd(sp: Cg.Cg.Spine) -> Bk.Term:
  match sp:
    case Cg.Cg.Spine{h, _}:
      h

def sxp.IsCon(l: List<&2, Cg.Cg.Arg>) -> Bool:
  match l:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def sxp.asz(l: List<&2, Cg.Cg.Arg>) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{Cg.Cg.Arg{_, t}, r}:
      1n+Nat.add(Pg.Term.size(t), sxp.asz(r))

def sxp.go.con(t: Bk.Term, +a: Cg.Cg.Arg, +acc: List<&2, Cg.Cg.Arg>) ->
  {sxp.IsCon(sxp.sp.as(Cg.Cg.spine.go(t, Con{a, acc}))) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      sxp.go.con(f, Cg.Cg.Arg{q, x}, Con{a, acc})
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def sxp.sz.go(t: Bk.Term, +acc: List<&2, Cg.Cg.Arg>) ->
  {Nat.add(Pg.Term.size(t), sxp.asz(acc)) ==
    Nat.add(Pg.Term.size(sxp.sp.hd(Cg.Cg.spine.go(t, acc))), sxp.asz(sxp.sp.as(Cg.Cg.spine.go(t, acc)))) : Nat}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      +sf = Pg.Term.size(f)
      +sx = Pg.Term.size(x)
      +A = sxp.asz(acc)
      +R = Nat.add(Pg.Term.size(sxp.sp.hd(Cg.Cg.spine.go(f, Con{Cg.Cg.Arg{q, x}, acc}))), sxp.asz(sxp.sp.as(Cg.Cg.spine.go(f, Con{Cg.Cg.Arg{q, x}, acc}))))
      Equal.trans(Nat, 1n+Nat.add(Nat.add(sf, sx), A), Nat.add(sf, 1n+Nat.add(sx, A)), R,
        Equal.trans(Nat, 1n+Nat.add(Nat.add(sf, sx), A), 1n+Nat.add(sf, Nat.add(sx, A)), Nat.add(sf, 1n+Nat.add(sx, A)),
          Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(sf, sx), A), Nat.add(sf, Nat.add(sx, A)), MM.mr.add_assoc(sf, sx, A)),
          Equal.sym(Nat, Nat.add(sf, 1n+Nat.add(sx, A)), 1n+Nat.add(sf, Nat.add(sx, A)), N.add_succ_r(sf, Nat.add(sx, A)))),
        sxp.sz.go(f, Con{Cg.Cg.Arg{q, x}, acc}))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def sxp.sz.tm1(r: List<&2, Cg.Cg.Arg>, +t: Bk.Term) ->
  {Pg.Term.size(SX.sx.args.tm1(r, t)) == Nat.add(Pg.Term.size(t), sxp.asz(r)) : Nat}:
  match r:
    case Nil{}:
      Equal.sym(Nat, Nat.add(Pg.Term.size(t), 0n), Pg.Term.size(t), N.add_zero(Pg.Term.size(t)))
    case Con{Cg.Cg.Arg{_, +t2}, +r2}:
      +st = Pg.Term.size(t)
      +S2 = Pg.Term.size(SX.sx.args.tm1(r2, t2))
      +A2 = Nat.add(Pg.Term.size(t2), sxp.asz(r2))
      Equal.trans(Nat, 1n+Nat.add(st, S2), 1n+Nat.add(st, A2), Nat.add(st, 1n+A2),
        Equal.cong(Nat, Nat, n => 1n+Nat.add(st, n), S2, A2, sxp.sz.tm1(r2, t2)),
        Equal.sym(Nat, Nat.add(st, 1n+A2), 1n+Nat.add(st, A2), N.add_succ_r(st, A2)))

def sxp.room.fin(args: List<&2, Cg.Cg.Arg>, +hc: {sxp.IsCon(args) == True{} : Bool}, +sE: Nat,
  +hE: {sE == 1n+sxp.asz(args) : Nat}) ->
  N.Le(Nat.add(8n, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(args)))), Nat.mul(4n, sE)):
  match args:
    case Nil{}:
      K.bool.ff(N.Le(Nat.add(8n, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(Nil{})))), Nat.mul(4n, sE)), hc)
    case Con{Cg.Cg.Arg{_, +t}, +r}:
      +S = Nat.add(Pg.Term.size(t), sxp.asz(r))
      +B = Nat.add(8n, Nat.mul(4n, S))
      +h1 = N.le_rw_r(B, B, Nat.mul(4n, 2n+S), Equal.sym(Nat, Nat.mul(4n, Nat.add(2n, S)), B, XR.xr.mul_add(4n, 2n, S)), N.le_refl(B))
      +h2 = N.le_rw_r(B, Nat.mul(4n, 2n+S), Nat.mul(4n, sE), Equal.cong(Nat, Nat, n => Nat.mul(4n, n), 2n+S, sE, Equal.sym(Nat, sE, 2n+S, hE)), h1)
      N.le_rw_l(B, Nat.add(8n, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm1(r, t)))), Nat.mul(4n, sE),
        Equal.cong(Nat, Nat, n => Nat.add(8n, Nat.mul(4n, n)), S, Pg.Term.size(SX.sx.args.tm1(r, t)), Equal.sym(Nat, Pg.Term.size(SX.sx.args.tm1(r, t)), S, sxp.sz.tm1(r, t))), h2)

def sxp.nm.go(+ks: List<&2, List<&2, Word(8n)>>, t: Bk.Term, +acc: List<&2, Cg.Cg.Arg>,
  +h1: {SE.ExprNamesOk(ks, t) == True{} : Bool}, +h2: {SE.ArgsNamesOk(ks, acc) == True{} : Bool}) ->
  {SE.ArgsNamesOk(ks, sxp.sp.as(Cg.Cg.spine.go(t, acc))) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      sxp.nm.go(ks, f, Con{Cg.Cg.Arg{q, x}, acc}, K.bool.and_l(SE.ExprNamesOk(ks, f), SE.ExprNamesOk(ks, x), h1),
        K.bool.and_i(SE.ExprNamesOk(ks, x), SE.ArgsNamesOk(ks, acc), K.bool.and_r(SE.ExprNamesOk(ks, f), SE.ExprNamesOk(ks, x), h1), h2))
    case Bk.Term.Var{_}:
      h2
    case Bk.Term.Ref{_}:
      h2
    case Bk.Term.Ann{_, _}:
      h2
    case Bk.Term.Let{_, _, _}:
      h2
    case Bk.Term.Typ{_}:
      h2
    case Bk.Term.Min{_, _}:
      h2
    case Bk.Term.All{_, _, _}:
      h2
    case Bk.Term.Lam{_, _}:
      h2
    case Bk.Term.Sig{_, _, _}:
      h2
    case Bk.Term.Tup{_, _, _}:
      h2
    case Bk.Term.Prj{_}:
      h2
    case Bk.Term.Enu{_}:
      h2
    case Bk.Term.Lab{_}:
      h2
    case Bk.Term.Mat{_, _, _}:
      h2
    case Bk.Term.Efq{}:
      h2
    case Bk.Term.Eql{_, _, _}:
      h2
    case Bk.Term.Rfl{}:
      h2
    case Bk.Term.Rwt{_, _, _}:
      h2

def sxp.lv.fq(q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat,
  +h: {Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d)) == True{} : Bool}) -> {Bool.not(Cg.Cg.free_in(f, d)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q1{}:
      K.bool.and_l(Bool.not(Cg.Cg.free_in(f, d)), Bool.not(Cg.Cg.free_in(x, d)), S3.sx3.not_or(Cg.Cg.free_in(f, d), Cg.Cg.free_in(x, d), h))
    case Bk.Quan.Q2{}:
      K.bool.and_l(Bool.not(Cg.Cg.free_in(f, d)), Bool.not(Cg.Cg.free_in(x, d)), S3.sx3.not_or(Cg.Cg.free_in(f, d), Cg.Cg.free_in(x, d), h))

def sxp.lv.xq(q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat, +hq: {El.Quan.live(q) == True{} : Bool},
  +h: {Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d)) == True{} : Bool}) -> {Bool.not(Cg.Cg.free_in(x, d)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({Bool.not(Cg.Cg.free_in(x, d)) == True{} : Bool}, hq)
    case Bk.Quan.Q1{}:
      K.bool.and_r(Bool.not(Cg.Cg.free_in(f, d)), Bool.not(Cg.Cg.free_in(x, d)), S3.sx3.not_or(Cg.Cg.free_in(f, d), Cg.Cg.free_in(x, d), h))
    case Bk.Quan.Q2{}:
      K.bool.and_r(Bool.not(Cg.Cg.free_in(f, d)), Bool.not(Cg.Cg.free_in(x, d)), S3.sx3.not_or(Cg.Cg.free_in(f, d), Cg.Cg.free_in(x, d), h))

def sxp.lv.fa(live: Bool, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat,
  +h: {live || Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d)) == True{} : Bool}) -> {live || Bool.not(Cg.Cg.free_in(f, d)) == True{} : Bool}:
  match live:
    case True{}:
      {==}
    case False{}:
      sxp.lv.fq(q, f, x, d, h)

def sxp.lv.xa(live: Bool, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat, +hq: {El.Quan.live(q) == True{} : Bool},
  +h: {live || Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d)) == True{} : Bool}) -> {live || Bool.not(Cg.Cg.free_in(x, d)) == True{} : Bool}:
  match live:
    case True{}:
      {==}
    case False{}:
      sxp.lv.xq(q, f, x, d, hq, h)

def sxp.lv.f(es: List<&2, SS.EnvItem>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat,
  +h: {SS.LiveVarsOk(es, Bk.Term.App{q, f, x}, d) == True{} : Bool}) -> {SS.LiveVarsOk(es, f, d) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, rest}:
      +A = live || Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d))
      K.bool.and_i(live || Bool.not(Cg.Cg.free_in(f, d)), SS.LiveVarsOk(rest, f, 1n+d),
        sxp.lv.fa(live, q, f, x, d, K.bool.and_l(A, SS.LiveVarsOk(rest, Bk.Term.App{q, f, x}, 1n+d), h)),
        sxp.lv.f(rest, q, f, x, 1n+d, K.bool.and_r(A, SS.LiveVarsOk(rest, Bk.Term.App{q, f, x}, 1n+d), h)))

def sxp.lv.x(es: List<&2, SS.EnvItem>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat, +hq: {El.Quan.live(q) == True{} : Bool},
  +h: {SS.LiveVarsOk(es, Bk.Term.App{q, f, x}, d) == True{} : Bool}) -> {SS.LiveVarsOk(es, x, d) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, rest}:
      +A = live || Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d))
      K.bool.and_i(live || Bool.not(Cg.Cg.free_in(x, d)), SS.LiveVarsOk(rest, x, 1n+d),
        sxp.lv.xa(live, q, f, x, d, hq, K.bool.and_l(A, SS.LiveVarsOk(rest, Bk.Term.App{q, f, x}, 1n+d), h)),
        sxp.lv.x(rest, q, f, x, 1n+d, hq, K.bool.and_r(A, SS.LiveVarsOk(rest, Bk.Term.App{q, f, x}, 1n+d), h)))

def sxp.lv.go(+es: List<&2, SS.EnvItem>, t: Bk.Term, +acc: List<&2, Cg.Cg.Arg>,
  +h1: {SS.LiveVarsOk(es, t, 0n) == True{} : Bool}, +h2: {SE.ArgsLiveVarsOk(es, acc) == True{} : Bool}) ->
  {SE.ArgsLiveVarsOk(es, sxp.sp.as(Cg.Cg.spine.go(t, acc))) == True{} : Bool}:
  match t:
    case Bk.Term.App{Bk.Quan.Q0{}, +f, +x}:
      sxp.lv.go(es, f, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, x}, acc}, sxp.lv.f(es, Bk.Quan.Q0{}, f, x, 0n, h1), h2)
    case Bk.Term.App{Bk.Quan.Q1{}, +f, +x}:
      sxp.lv.go(es, f, Con{Cg.Cg.Arg{Bk.Quan.Q1{}, x}, acc}, sxp.lv.f(es, Bk.Quan.Q1{}, f, x, 0n, h1),
        K.bool.and_i(SS.LiveVarsOk(es, x, 0n), SE.ArgsLiveVarsOk(es, acc), sxp.lv.x(es, Bk.Quan.Q1{}, f, x, 0n, {==}, h1), h2))
    case Bk.Term.App{Bk.Quan.Q2{}, +f, +x}:
      sxp.lv.go(es, f, Con{Cg.Cg.Arg{Bk.Quan.Q2{}, x}, acc}, sxp.lv.f(es, Bk.Quan.Q2{}, f, x, 0n, h1),
        K.bool.and_i(SS.LiveVarsOk(es, x, 0n), SE.ArgsLiveVarsOk(es, acc), sxp.lv.x(es, Bk.Quan.Q2{}, f, x, 0n, {==}, h1), h2))
    case Bk.Term.Var{_}:
      h2
    case Bk.Term.Ref{_}:
      h2
    case Bk.Term.Ann{_, _}:
      h2
    case Bk.Term.Let{_, _, _}:
      h2
    case Bk.Term.Typ{_}:
      h2
    case Bk.Term.Min{_, _}:
      h2
    case Bk.Term.All{_, _, _}:
      h2
    case Bk.Term.Lam{_, _}:
      h2
    case Bk.Term.Sig{_, _, _}:
      h2
    case Bk.Term.Tup{_, _, _}:
      h2
    case Bk.Term.Prj{_}:
      h2
    case Bk.Term.Enu{_}:
      h2
    case Bk.Term.Lab{_}:
      h2
    case Bk.Term.Mat{_, _, _}:
      h2
    case Bk.Term.Efq{}:
      h2
    case Bk.Term.Eql{_, _, _}:
      h2
    case Bk.Term.Rfl{}:
      h2
    case Bk.Term.Rwt{_, _, _}:
      h2

# sx.Pre with another mr below nregs
def sxp.pre.mr(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mr2: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +h2: {Nat.is_le(mr2, nregs) == True{} : Bool}
) -> {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr2, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}:
  +EP = SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs)
  +LE = Nat.is_le(mr2, nregs)
  +AG = I.ImgOK.agree(x, m0, Lg.St.cells(st))
  +IM = U32.is_le(307, Hp.Cx.im(x))
  +RM = SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr)
  +MO = SS.MemOk(x, st, st, L, bd)
  +VF = SX.sx.VmF(x, meta, st)
  SX.sx.pre.fold(x, meta, nregs, m0, ctx, nr, mr2, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, K.bool.and_i(EP && LE && AG && IM && RM && MO, VF,
    K.bool.and_i(EP && LE && AG && IM && RM, MO,
      K.bool.and_i(EP && LE && AG && IM, RM,
        K.bool.and_i(EP && LE && AG, IM,
          K.bool.and_i(EP && LE, AG,
            K.bool.and_i(EP, LE, SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h), h2),
            SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)),
          SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)),
        SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)),
      SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)),
    SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)))

# the names of a spine's arguments
def sxp.spine.names(+ks: List<&2, List<&2, Word(8n)>>, +e: Bk.Term,
  +h: {SE.ExprNamesOk(ks, e) == True{} : Bool}) -> {SE.ArgsNamesOk(ks, sxp.sp.as(Cg.Cg.spine(e))) == True{} : Bool}:
  sxp.nm.go(ks, e, Nil{}, h, {==})

# the live variables of a spine's arguments
def sxp.spine.lv(+es: List<&2, SS.EnvItem>, +e: Bk.Term,
  +h: {SS.LiveVarsOk(es, e, 0n) == True{} : Bool}) -> {SE.ArgsLiveVarsOk(es, sxp.sp.as(Cg.Cg.spine(e))) == True{} : Bool}:
  sxp.lv.go(es, e, Nil{}, h, {==})

# a Ref spine keeps two nodes (8 cells) beside its arguments' term
def sxp.spine.room(+aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine}) ->
  N.Le(Nat.add(8n, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(args)))), Nat.mul(4n, Pg.Term.size(Bk.Term.App{aq, af, ax}))):
  +E : Bk.Term = Bk.Term.App{aq, af, ax}
  +hg = sxp.sz.go(E, Nil{})
  +hE0 : {Nat.add(Pg.Term.size(E), 0n) == 1n+sxp.asz(args) : Nat} =
    %hsp : {Nat.add(Pg.Term.size(E), 0n) == Nat.add(Pg.Term.size(sxp.sp.hd(_)), sxp.asz(sxp.sp.as(_))) : Nat};
    hg
  +hE : {Pg.Term.size(E) == 1n+sxp.asz(args) : Nat} =
    Equal.trans(Nat, Pg.Term.size(E), Nat.add(Pg.Term.size(E), 0n), 1n+sxp.asz(args),
      Equal.sym(Nat, Nat.add(Pg.Term.size(E), 0n), Pg.Term.size(E), N.add_zero(Pg.Term.size(E))), hE0)
  +hc : {sxp.IsCon(args) == True{} : Bool} =
    %hsp : {sxp.IsCon(sxp.sp.as(_)) == True{} : Bool};
    sxp.go.con(af, Cg.Cg.Arg{aq, ax}, Nil{})
  sxp.room.fin(args, hc, Pg.Term.size(E), hE)

# the target of the App task is the spine of its arguments on the Ref
def sxp.tgt(+aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +ets: List<&2, Bk.Term>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine}) ->
  {El.Term.subst(Bk.Term.App{aq, af, ax}, ets, 0n) == El.Term.spine(SS.ArgsToEl(args, ets), Bk.Term.Ref{hk}) : Bk.Term}:
  Equal.trans(Bk.Term, El.Term.subst(Bk.Term.App{aq, af, ax}, ets, 0n),
    SE.se.spine_term(Cg.Cg.spine(Bk.Term.App{aq, af, ax}), ets),
    El.Term.spine(SS.ArgsToEl(args, ets), Bk.Term.Ref{hk}),
    SE.se.subst_spine_go(Bk.Term.App{aq, af, ax}, Nil{}, ets),
    Equal.cong(Cg.Cg.Spine, Bk.Term, s => SE.se.spine_term(s, ets), Cg.Cg.spine(Bk.Term.App{aq, af, ax}),
      Cg.Cg.Spine{Bk.Term.Ref{hk}, args}, hsp))

# =============================================================================
# The Ref head: what a call that Cg.expr.ref_call compiles knows of Eval
# =============================================================================

# the head of a compiled call is a value
def sxp.rc.val(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out,
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>}
) -> {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Ref{hk}, False{}) == True{} : Bool}:
  SXPE.sxpe.rc.val(x, meta, extra, m0, ctx, tail, owned, hk, args, rs, dst, nr2, o, op, hmo)

# no strict prefix of a compiled call steps
def sxp.rc.pfx(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out,
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  +vargs: List<&2, El.Arg>,
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool}
) -> {SE.PrefixNoStep(Hp.Cx.ds(x), vargs, Bk.Term.Ref{hk}) == True{} : Bool}:
  SXPE.sxpe.rc.pfx(x, meta, extra, m0, ctx, tail, owned, hk, args, rs, dst, nr2, o, op, hmo, vargs, hv)

# a stuck argument makes the call stuck
def sxp.rc.lift(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out,
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  +ets: List<&2, Bk.Term>, +bd: SS.Bound,
  hs: SX.sx.ArgsStuck(Hp.Cx.ds(x), ets, args, bd)
) -> SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, ets), Bk.Term.Ref{hk})):
  SXPE.sxpe.rc.lift(x, meta, extra, m0, ctx, tail, owned, hk, args, rs, dst, nr2, o, op, hmo, ets, bd, hs)

# the call's TermBound bounds each live argument
def sxp.rc.tb(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +dst: Nat, +nr2: Nat, +o: Cg.Cg.Out,
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{o} : Maybe<&2, Cg.Cg.Out>},
  +ets: List<&2, Bk.Term>, +bd: SS.Bound,
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, ets), Bk.Term.Ref{hk}), bd)
) -> SX.sx.ArgsTB(Hp.Cx.ds(x), ets, args, bd):
  SXPE.sxpe.rc.tb(x, meta, extra, m0, ctx, tail, owned, hk, args, rs, dst, nr2, o, op, hmo, ets, bd, tb)

# =============================================================================
# The Ref head: after the arguments, the call
# =============================================================================

# =============================================================================
# The Ref head: the arguments' values
# =============================================================================

# =============================================================================
# The arguments' registers: Cg.expr's ETask.args puts argument i in register nr+i
# =============================================================================

def sxp.AR(+nr: Nat, m: Maybe<&2, Cg.Cg.ArgsOut>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.ArgsOut{_, +rs, +nr2, +mr, _, _, _}}:
      {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mr) == True{} : Bool}

def sxp.rir.lo(rs: List<&2, Nat>, +lo1: Nat, +lo2: Nat, +hi: Nat,
  +hle: {Nat.is_le(lo1, lo2) == True{} : Bool},
  +hin: {SS.RegsInRange(rs, lo2, hi) == True{} : Bool}) -> {SS.RegsInRange(rs, lo1, hi) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(lo2, r) && Nat.is_lt(r, hi), SS.RegsInRange(rest, lo2, hi), hin)
      +h2 = K.bool.and_r(Nat.is_le(lo2, r) && Nat.is_lt(r, hi), SS.RegsInRange(rest, lo2, hi), hin)
      K.bool.and_i(Nat.is_le(lo1, r) && Nat.is_lt(r, hi), SS.RegsInRange(rest, lo1, hi),
        K.bool.and_i(Nat.is_le(lo1, r), Nat.is_lt(r, hi),
          SE.se.nat_le_trans(lo1, lo2, r, hle, K.bool.and_l(Nat.is_le(lo2, r), Nat.is_lt(r, hi), h1)),
          K.bool.and_r(Nat.is_le(lo2, r), Nat.is_lt(r, hi), h1)),
        sxp.rir.lo(rest, lo1, lo2, hi, hle, h2))

def sxp.ar.cons(+k: Nat, +nr: Nat, o1: Cg.Cg.Out, m2: Maybe<&2, Cg.Cg.ArgsOut>, h2: sxp.AR(1n+nr, m2)) ->
  sxp.AR(nr, Cg.Cg.args_out.cons(k, nr, o1, m2)):
  match o1 m2:
    case Cg.Cg.Out{_, +mr1, _, _, _, _, _} None{}:
      Unit{}
    case Cg.Cg.Out{_, +mr1, _, _, _, _, _} Some{Cg.Cg.ArgsOut{_, +rs, +nr2, +mr2, _, _, _}}:
      +hb : {SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mr2) == True{} : Bool} = h2
      +hra = K.bool.and_l(SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2), Nat.is_le(nr2, mr2), hb)
      +hm = K.bool.and_r(SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2), Nat.is_le(nr2, mr2), hb)
      +hr = K.bool.and_l(SS.RegsInRange(rs, 1n+nr, nr2), Nat.is_le(1n+nr, nr2), hra)
      +hs = K.bool.and_r(SS.RegsInRange(rs, 1n+nr, nr2), Nat.is_le(1n+nr, nr2), hra)
      +hle = SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr))
      K.bool.and_i(SS.RegsInRange(Con{nr, rs}, nr, nr2) && Nat.is_le(nr, nr2), Nat.is_le(nr2, Cg.Cg.nat_max(mr1, mr2)),
        K.bool.and_i(SS.RegsInRange(Con{nr, rs}, nr, nr2), Nat.is_le(nr, nr2),
          K.bool.and_i(Nat.is_le(nr, nr) && Nat.is_lt(nr, nr2), SS.RegsInRange(rs, nr, nr2),
            K.bool.and_i(Nat.is_le(nr, nr), Nat.is_lt(nr, nr2), SE.se.nat_le_refl(nr), SE.se.nat_lt_of_succ_le(nr, nr2, hs)),
            sxp.rir.lo(rs, nr, 1n+nr, nr2, hle, hr)),
          SE.se.nat_le_trans(nr, 1n+nr, nr2, hle, hs)),
        MR.sxm.max_r(nr2, mr1, mr2, hm))

def sxp.ar.one(mo: Maybe<&2, Cg.Cg.Out>, +k: Nat, +nr: Nat, m2: Maybe<&2, Cg.Cg.ArgsOut>, h2: sxp.AR(1n+nr, m2)) ->
  sxp.AR(nr, Cg.Cg.ebr.args_one(mo, o1 => Cg.Cg.args_out.cons(k, nr, o1, m2))):
  match mo:
    case None{}:
      Unit{}
    case Some{o}:
      sxp.ar.cons(k, nr, o, m2, h2)

def sxp.ar.go(f: Nat, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, args: List<&2, Cg.Cg.Arg>) ->
  sxp.AR(nr, Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args}))):
  match f args:
    case 0n _:
      Unit{}
    case 1n+(+g) Nil{}:
      K.bool.and_i(True{} && Nat.is_le(nr, nr), Nat.is_le(nr, nr),
        K.bool.and_i(True{}, Nat.is_le(nr, nr), {==}, SE.se.nat_le_refl(nr)), SE.se.nat_le_refl(nr))
    case 1n+(+g) Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +rest}:
      sxp.ar.one(Cg.Cg.expr.q0_arg(t, Cg.Cg.ctx.arity(ctx), env, owned, nr, 1n+nr), Cg.Cg.ctx.arity(ctx), nr,
        Cg.Cg.eres.args(Cg.Cg.expr(g, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
        sxp.ar.go(g, ctx, env, Con{nr, owned}, 1n+nr, rest))
    case 1n+(+g) Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +rest}:
      sxp.ar.one(Cg.Cg.eres.out(Cg.Cg.expr(g, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})), Cg.Cg.ctx.arity(ctx), nr,
        Cg.Cg.eres.args(Cg.Cg.expr(g, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
        sxp.ar.go(g, ctx, env, Con{nr, owned}, 1n+nr, rest))
    case 1n+(+g) Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +rest}:
      sxp.ar.one(Cg.Cg.eres.out(Cg.Cg.expr(g, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})), Cg.Cg.ctx.arity(ctx), nr,
        Cg.Cg.eres.args(Cg.Cg.expr(g, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
        sxp.ar.go(g, ctx, env, Con{nr, owned}, 1n+nr, rest))

def sxp.VS(+ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>, +bd: SS.Bound) -> Type:
  {SS.ValArgsOk(ds, args, vargs) == True{} : Bool} & SS.ArgsSteps(ds, ets, args, vargs, bd)

def sxp.asteps.q0(+ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +t: Bk.Term, +r1: List<&2, Cg.Cg.Arg>, +v: Bk.Term,
  +r2: List<&2, El.Arg>, +bd: SS.Bound,
  +he: {C.Term.is_eq(v, El.Term.subst(t, ets, 0n)) == True{} : Bool},
  p: sxp.VS(ds, ets, r1, r2, bd)) ->
  sxp.VS(ds, ets, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, r1}, Con{El.Arg{Bk.Quan.Q0{}, v}, r2}, bd):
  (+hv, hs) = p
  (hv, (he, hs))

def sxp.asteps.lvk(+q1: Bk.Quan, +q2: Bk.Quan, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +t: Bk.Term, +r1: List<&2, Cg.Cg.Arg>,
  +v: Bk.Term, +r2: List<&2, El.Arg>, +bd: SS.Bound,
  +hb: {C.Quan.is_eq(q1, q2) && El.Quan.live(q1) && El.Eval.vals(ds, v, False{}) == True{} : Bool},
  s0: SS.Steps0B(ds, El.Term.subst(t, ets, 0n), v, bd),
  p: sxp.VS(ds, ets, r1, r2, bd)) ->
  {C.Quan.is_eq(q1, q2) && (Bool.not(El.Quan.live(q1)) || El.Eval.vals(ds, v, False{})) && SS.ValArgsOk(ds, r1, r2) == True{} : Bool} &
  ({C.Quan.is_eq(q1, q2) && El.Quan.live(q1) && El.Eval.vals(ds, v, False{}) == True{} : Bool} &
    (SS.Steps0B(ds, El.Term.subst(t, ets, 0n), v, bd) & SS.ArgsSteps(ds, ets, r1, r2, bd))):
  (+hv, hs) = p
  +A = C.Quan.is_eq(q1, q2)
  +B = El.Quan.live(q1)
  +V = El.Eval.vals(ds, v, False{})
  +hA = K.bool.and_l(A, B, K.bool.and_l(A && B, V, hb))
  +hV = K.bool.and_r(A && B, V, hb)
  (K.bool.and_i(A && (Bool.not(B) || V), SS.ValArgsOk(ds, r1, r2),
     K.bool.and_i(A, Bool.not(B) || V, hA, K.bool.or_r(Bool.not(B), V, hV)), hv),
   (hb, (s0, hs)))

def sxp.asteps.val(+ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>, +bd: SS.Bound,
  h: SS.ArgsSteps(ds, ets, args, vargs, bd)) -> sxp.VS(ds, ets, args, vargs, bd):
  match args vargs:
    case Nil{} Nil{}:
      ({==}, h)
    case Nil{} Con{+a, +r}:
      Empty.absurd(sxp.VS(ds, ets, Nil{}, Con{a, r}, bd), h)
    case Con{+a, +r} Nil{}:
      SE.se.args_steps.cons_nil(a, r, ds, ets, bd, sxp.VS(ds, ets, Con{a, r}, Nil{}, bd), h)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q0{}, +v}, +r2}:
      (+he, hr) = h
      sxp.asteps.q0(ds, ets, t, r1, v, r2, bd, he, sxp.asteps.val(ds, ets, r1, r2, bd, hr))
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q1{}, +v}, +r2}:
      (+hb, p) = h
      (s0, hr) = p
      sxp.asteps.lvk(Bk.Quan.Q0{}, Bk.Quan.Q1{}, ds, ets, t, r1, v, r2, bd, hb, s0, sxp.asteps.val(ds, ets, r1, r2, bd, hr))
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q2{}, +v}, +r2}:
      (+hb, p) = h
      (s0, hr) = p
      sxp.asteps.lvk(Bk.Quan.Q0{}, Bk.Quan.Q2{}, ds, ets, t, r1, v, r2, bd, hb, s0, sxp.asteps.val(ds, ets, r1, r2, bd, hr))
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q0{}, +v}, +r2}:
      (+hb, p) = h
      (s0, hr) = p
      sxp.asteps.lvk(Bk.Quan.Q1{}, Bk.Quan.Q0{}, ds, ets, t, r1, v, r2, bd, hb, s0, sxp.asteps.val(ds, ets, r1, r2, bd, hr))
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q1{}, +v}, +r2}:
      (+hb, p) = h
      (s0, hr) = p
      sxp.asteps.lvk(Bk.Quan.Q1{}, Bk.Quan.Q1{}, ds, ets, t, r1, v, r2, bd, hb, s0, sxp.asteps.val(ds, ets, r1, r2, bd, hr))
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q2{}, +v}, +r2}:
      (+hb, p) = h
      (s0, hr) = p
      sxp.asteps.lvk(Bk.Quan.Q1{}, Bk.Quan.Q2{}, ds, ets, t, r1, v, r2, bd, hb, s0, sxp.asteps.val(ds, ets, r1, r2, bd, hr))
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q0{}, +v}, +r2}:
      (+hb, p) = h
      (s0, hr) = p
      sxp.asteps.lvk(Bk.Quan.Q2{}, Bk.Quan.Q0{}, ds, ets, t, r1, v, r2, bd, hb, s0, sxp.asteps.val(ds, ets, r1, r2, bd, hr))
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q1{}, +v}, +r2}:
      (+hb, p) = h
      (s0, hr) = p
      sxp.asteps.lvk(Bk.Quan.Q2{}, Bk.Quan.Q1{}, ds, ets, t, r1, v, r2, bd, hb, s0, sxp.asteps.val(ds, ets, r1, r2, bd, hr))
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +r1} Con{El.Arg{Bk.Quan.Q2{}, +v}, +r2}:
      (+hb, p) = h
      (s0, hr) = p
      sxp.asteps.lvk(Bk.Quan.Q2{}, Bk.Quan.Q2{}, ds, ets, t, r1, v, r2, bd, hb, s0, sxp.asteps.val(ds, ets, r1, r2, bd, hr))

# =============================================================================
# The Ref head: the call, after the arguments reached values
# =============================================================================

def sxp.isn(m: Maybe<&2, Cg.Cg.Out>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

def sxp.nsome(-G: Type, +o: Cg.Cg.Out, +e: {None{} == Some{o} : Maybe<&2, Cg.Cg.Out>}) -> G:
  K.bool.tf(G, Equal.cong(Maybe<&2, Cg.Cg.Out>, Bool, sxp.isn, None{}, Some{o}, e))

# --- sxp.amm: ValArgsOk and at most 4 arguments give ArgsMatchMask on Cg.args_qmask ---

# bit i, i+1, ... of qm are the liveness of args' quantities
def sxp.BitsAt(args: List<&2, Cg.Cg.Arg>, +qm: U32, +i: Nat) -> Type:
  match args:
    case Nil{}:
      Unit
    case Con{Cg.Cg.Arg{+q, _}, +rest}:
      {Hp.V.beq(El.Quan.live(q), U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)) == True{} : Bool} & sxp.BitsAt(rest, qm, 1n+i)

def sxp.qlive(q1: Bk.Quan, q2: Bk.Quan, +h: {C.Quan.is_eq(q1, q2) == True{} : Bool}) -> {El.Quan.live(q1) == El.Quan.live(q2) : Bool}:
  match q1 q2:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q0{}) == El.Quan.live(Bk.Quan.Q1{}) : Bool}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q0{}) == El.Quan.live(Bk.Quan.Q2{}) : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q1{}) == El.Quan.live(Bk.Quan.Q0{}) : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q1{}) == El.Quan.live(Bk.Quan.Q2{}) : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q2{}) == El.Quan.live(Bk.Quan.Q0{}) : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q2{}) == El.Quan.live(Bk.Quan.Q1{}) : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def sxp.bits1(b0: Bool) ->
  {Hp.V.beq(b0, U32.is_ne(U32.and(U32.shrn(U32.or(0, Bool.pick(U32, b0, U32.shln(1, 0n), 0)), 0n), 1), 0)) == True{} : Bool} & Unit:
  match b0:
    case True{}:
      ({==}, Unit{})
    case False{}:
      ({==}, Unit{})

def sxp.bits2(b0: Bool, b1: Bool) ->
  {Hp.V.beq(b0, U32.is_ne(U32.and(U32.shrn(U32.or(U32.or(0, Bool.pick(U32, b0, U32.shln(1, 0n), 0)), Bool.pick(U32, b1, U32.shln(1, 1n), 0)), 0n), 1), 0)) == True{} : Bool} & {Hp.V.beq(b1, U32.is_ne(U32.and(U32.shrn(U32.or(U32.or(0, Bool.pick(U32, b0, U32.shln(1, 0n), 0)), Bool.pick(U32, b1, U32.shln(1, 1n), 0)), 1n), 1), 0)) == True{} : Bool} & Unit:
  match b0 b1:
    case True{} True{}:
      (({==}, {==}, Unit{}))
    case True{} False{}:
      (({==}, {==}, Unit{}))
    case False{} True{}:
      (({==}, {==}, Unit{}))
    case False{} False{}:
      (({==}, {==}, Unit{}))

def sxp.bits3(b0: Bool, b1: Bool, b2: Bool) ->
  {Hp.V.beq(b0, U32.is_ne(U32.and(U32.shrn(U32.or(U32.or(U32.or(0, Bool.pick(U32, b0, U32.shln(1, 0n), 0)), Bool.pick(U32, b1, U32.shln(1, 1n), 0)), Bool.pick(U32, b2, U32.shln(1, 2n), 0)), 0n), 1), 0)) == True{} : Bool} & {Hp.V.beq(b1, U32.is_ne(U32.and(U32.shrn(U32.or(U32.or(U32.or(0, Bool.pick(U32, b0, U32.shln(1, 0n), 0)), Bool.pick(U32, b1, U32.shln(1, 1n), 0)), Bool.pick(U32, b2, U32.shln(1, 2n), 0)), 1n), 1), 0)) == True{} : Bool} & {Hp.V.beq(b2, U32.is_ne(U32.and(U32.shrn(U32.or(U32.or(U32.or(0, Bool.pick(U32, b0, U32.shln(1, 0n), 0)), Bool.pick(U32, b1, U32.shln(1, 1n), 0)), Bool.pick(U32, b2, U32.shln(1, 2n), 0)), 2n), 1), 0)) == True{} : Bool} & Unit:
  match b0 b1 b2:
    case True{} True{} True{}:
      ((({==}, {==}, {==}, Unit{})))
    case True{} True{} False{}:
      ((({==}, {==}, {==}, Unit{})))
    case True{} False{} True{}:
      ((({==}, {==}, {==}, Unit{})))
    case True{} False{} False{}:
      ((({==}, {==}, {==}, Unit{})))
    case False{} True{} True{}:
      ((({==}, {==}, {==}, Unit{})))
    case False{} True{} False{}:
      ((({==}, {==}, {==}, Unit{})))
    case False{} False{} True{}:
      ((({==}, {==}, {==}, Unit{})))
    case False{} False{} False{}:
      ((({==}, {==}, {==}, Unit{})))

def sxp.bits4(b0: Bool, b1: Bool, b2: Bool, b3: Bool) ->
  {Hp.V.beq(b0, U32.is_ne(U32.and(U32.shrn(U32.or(U32.or(U32.or(U32.or(0, Bool.pick(U32, b0, U32.shln(1, 0n), 0)), Bool.pick(U32, b1, U32.shln(1, 1n), 0)), Bool.pick(U32, b2, U32.shln(1, 2n), 0)), Bool.pick(U32, b3, U32.shln(1, 3n), 0)), 0n), 1), 0)) == True{} : Bool} & {Hp.V.beq(b1, U32.is_ne(U32.and(U32.shrn(U32.or(U32.or(U32.or(U32.or(0, Bool.pick(U32, b0, U32.shln(1, 0n), 0)), Bool.pick(U32, b1, U32.shln(1, 1n), 0)), Bool.pick(U32, b2, U32.shln(1, 2n), 0)), Bool.pick(U32, b3, U32.shln(1, 3n), 0)), 1n), 1), 0)) == True{} : Bool} & {Hp.V.beq(b2, U32.is_ne(U32.and(U32.shrn(U32.or(U32.or(U32.or(U32.or(0, Bool.pick(U32, b0, U32.shln(1, 0n), 0)), Bool.pick(U32, b1, U32.shln(1, 1n), 0)), Bool.pick(U32, b2, U32.shln(1, 2n), 0)), Bool.pick(U32, b3, U32.shln(1, 3n), 0)), 2n), 1), 0)) == True{} : Bool} & {Hp.V.beq(b3, U32.is_ne(U32.and(U32.shrn(U32.or(U32.or(U32.or(U32.or(0, Bool.pick(U32, b0, U32.shln(1, 0n), 0)), Bool.pick(U32, b1, U32.shln(1, 1n), 0)), Bool.pick(U32, b2, U32.shln(1, 2n), 0)), Bool.pick(U32, b3, U32.shln(1, 3n), 0)), 3n), 1), 0)) == True{} : Bool} & Unit:
  match b0 b1 b2 b3:
    case True{} True{} True{} True{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case True{} True{} True{} False{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case True{} True{} False{} True{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case True{} True{} False{} False{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case True{} False{} True{} True{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case True{} False{} True{} False{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case True{} False{} False{} True{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case True{} False{} False{} False{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case False{} True{} True{} True{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case False{} True{} True{} False{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case False{} True{} False{} True{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case False{} True{} False{} False{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case False{} False{} True{} True{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case False{} False{} True{} False{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case False{} False{} False{} True{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))
    case False{} False{} False{} False{}:
      (((({==}, {==}, {==}, {==}, Unit{}))))

def sxp.bits.of(args: List<&2, Cg.Cg.Arg>, +hlen: {Nat.is_le(List.length(&2, Cg.Cg.Arg, args), 4n) == True{} : Bool}) ->
  sxp.BitsAt(args, Cg.Cg.args_qmask(args, 0n, 0), 0n):
  match args:
    case Nil{}:
      Unit{}
    case Con{Cg.Cg.Arg{+q0, +t0}, +r0}:
      match r0:
        case Nil{}:
          sxp.bits1(El.Quan.live(q0))
        case Con{Cg.Cg.Arg{+q1, +t1}, +r1}:
          match r1:
            case Nil{}:
              sxp.bits2(El.Quan.live(q0), El.Quan.live(q1))
            case Con{Cg.Cg.Arg{+q2, +t2}, +r2}:
              match r2:
                case Nil{}:
                  sxp.bits3(El.Quan.live(q0), El.Quan.live(q1), El.Quan.live(q2))
                case Con{Cg.Cg.Arg{+q3, +t3}, +r3}:
                  match r3:
                    case Nil{}:
                      sxp.bits4(El.Quan.live(q0), El.Quan.live(q1), El.Quan.live(q2), El.Quan.live(q3))
                    case Con{+a4, +r4}:
                      K.bool.ff(sxp.BitsAt(Con{Cg.Cg.Arg{q0, t0}, Con{Cg.Cg.Arg{q1, t1}, Con{Cg.Cg.Arg{q2, t2}, Con{Cg.Cg.Arg{q3, t3}, Con{a4, r4}}}}},
                        Cg.Cg.args_qmask(Con{Cg.Cg.Arg{q0, t0}, Con{Cg.Cg.Arg{q1, t1}, Con{Cg.Cg.Arg{q2, t2}, Con{Cg.Cg.Arg{q3, t3}, Con{a4, r4}}}}}, 0n, 0), 0n), hlen)

def sxp.amm.go(+ds: List<&2, Bk.Def>, args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>, +i: Nat, +qm: U32,
  +h: {SS.ValArgsOk(ds, args, vargs) == True{} : Bool},
  hb: sxp.BitsAt(args, qm, i)) -> {SS.ArgsMatchMask(ds, vargs, qm, i) == True{} : Bool}:
  match args vargs:
    case Nil{} Nil{}:
      {==}
    case Con{Cg.Cg.Arg{+q1, +t1}, +r1} Con{El.Arg{+q2, +v}, +r2}:
      (+hb0, hbr) = hb
      +A = C.Quan.is_eq(q1, q2)
      +B = Bool.not(El.Quan.live(q1)) || El.Eval.vals(ds, v, False{})
      +BIT = U32.is_ne(U32.and(U32.shrn(qm, i), 1), 0)
      +hAB = K.bool.and_l(A && B, SS.ValArgsOk(ds, r1, r2), h)
      +hr = K.bool.and_r(A && B, SS.ValArgsOk(ds, r1, r2), h)
      +hA = K.bool.and_l(A, B, hAB)
      +hBv = K.bool.and_r(A, B, hAB)
      +el = sxp.qlive(q1, q2, hA)
      +p1 : {Hp.V.beq(El.Quan.live(q2), BIT) == True{} : Bool} =
        %el : {Hp.V.beq(_, BIT) == True{} : Bool}
        hb0
      +p2 : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool} =
        %el : {Bool.not(_) || El.Eval.vals(ds, v, False{}) == True{} : Bool}
        hBv
      K.bool.and_i(Hp.V.beq(El.Quan.live(q2), BIT) && (Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{})),
        SS.ArgsMatchMask(ds, r2, qm, 1n+i),
        K.bool.and_i(Hp.V.beq(El.Quan.live(q2), BIT), Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}), p1, p2),
        sxp.amm.go(ds, r1, r2, 1n+i, qm, hr, hbr))
    case Nil{} Con{El.Arg{+vq, +vv}, +vr}:
      K.bool.ff({SS.ArgsMatchMask(ds, Con{El.Arg{vq, vv}, vr}, qm, i) == True{} : Bool}, h)
    case Con{Cg.Cg.Arg{+q1, +t1}, +r1} Nil{}:
      K.bool.ff({SS.ArgsMatchMask(ds, Nil{}, qm, i) == True{} : Bool}, h)

# THEOREM: matched arguments of at most 4 carry Cg.args_qmask as their ArgsMatchMask
def sxp.amm(+ds: List<&2, Bk.Def>, +args: List<&2, Cg.Cg.Arg>, +vargs: List<&2, El.Arg>,
  +h: {SS.ValArgsOk(ds, args, vargs) == True{} : Bool},
  +hlen: {Nat.is_le(List.length(&2, Cg.Cg.Arg, args), 4n) == True{} : Bool}) ->
  {SS.ArgsMatchMask(ds, vargs, Cg.Cg.args_qmask(args, 0n, 0), 0n) == True{} : Bool}:
  sxp.amm.go(ds, args, vargs, 0n, Cg.Cg.args_qmask(args, 0n, 0), h, sxp.bits.of(args, hlen))

# --- br.fb: the tail fallback (one live argument, a const cat, a ref cell rat) ---

def sxp.unsome(+d: Cg.Cg.Out, m: Maybe<&2, Cg.Cg.Out>) -> Cg.Cg.Out:
  match m:
    case None{}:
      d
    case Some{+v}:
      v

def sxp.some_inj(+a: Cg.Cg.Out, +b: Cg.Cg.Out, +e: {Some{a} == Some{b} : Maybe<&2, Cg.Cg.Out>}) -> {a == b : Cg.Cg.Out}:
  Equal.cong(Maybe<&2, Cg.Cg.Out>, Cg.Cg.Out, m => sxp.unsome(a, m), Some{a}, Some{b}, e)

# registers in [lo, hi) miss any r < lo
def sxp.has_lt(rs: List<&2, Nat>, +lo: Nat, +hi: Nat, +r: Nat,
  +hin: {SS.RegsInRange(rs, lo, hi) == True{} : Bool},
  +hlt: {Nat.is_lt(r, lo) == True{} : Bool}) -> {K.Has(rs, r) == False{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x0, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(lo, x0) && Nat.is_lt(x0, hi), SS.RegsInRange(rest, lo, hi), hin)
      +h2 = K.bool.and_r(Nat.is_le(lo, x0) && Nat.is_lt(x0, hi), SS.RegsInRange(rest, lo, hi), hin)
      +hle = K.bool.and_l(Nat.is_le(lo, x0), Nat.is_lt(x0, hi), h1)
      +hrx = SE.se.nat_lt_via(r, lo, x0, hlt, hle)
      +hne : {Nat.is_eq(x0, r) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(x0, r), Nat.is_eq(r, x0), False{}, K.nat.is_eq_sym(x0, r), SE.se.nat_ne_of_lt(r, x0, hrx))
      K.bool.or_f(Nat.is_eq(x0, r), K.Has(rest, r), hne, sxp.has_lt(rest, lo, hi, r, h2, hlt))

# ValArgsOk pairs the lists one to one
def sxp.vlen(+ds: List<&2, Bk.Def>, args: List<&2, Cg.Cg.Arg>, vargs: List<&2, El.Arg>,
  +h: {SS.ValArgsOk(ds, args, vargs) == True{} : Bool}) ->
  {List.length(&2, Cg.Cg.Arg, args) == List.length(&2, El.Arg, vargs) : Nat}:
  match args vargs:
    case Nil{} Nil{}:
      {==}
    case Con{Cg.Cg.Arg{+q1, +t1}, +r1} Con{El.Arg{+q2, +v}, +r2}:
      +hr = K.bool.and_r(C.Quan.is_eq(q1, q2) && (Bool.not(El.Quan.live(q1)) || El.Eval.vals(ds, v, False{})), SS.ValArgsOk(ds, r1, r2), h)
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Cg.Cg.Arg, r1), List.length(&2, El.Arg, r2), sxp.vlen(ds, r1, r2, hr))
    case Nil{} Con{El.Arg{+vq, +vv}, +vr}:
      K.bool.ff({List.length(&2, Cg.Cg.Arg, Nil{}) == List.length(&2, El.Arg, Con{El.Arg{vq, vv}, vr}) : Nat}, h)
    case Con{Cg.Cg.Arg{+q1, +t1}, +r1} Nil{}:
      K.bool.ff({List.length(&2, Cg.Cg.Arg, Con{Cg.Cg.Arg{q1, t1}, r1}) == List.length(&2, El.Arg, Nil{}) : Nat}, h)

def sxp.bdr.dn(+x: Hp.Cx, +L: List<&2, U32>, bd: SS.Bound, h: SE.BdRoom(x, 8n, L, bd)) -> SE.BdRoom(x, 1n, L, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{+b0, +b1, +cap}:
      SE.se.nat_le_trans(Nat.add(1n, List.length(&2, U32, L)), Nat.add(8n, List.length(&2, U32, L)), cap,
        SE.se.nat_le_add_l(7n, Nat.add(1n, List.length(&2, U32, L))), h)

# a frame that writes ws also writes inside Con{w, ws}
def sxp.fbw(+st: Cr.Cir.State, +st1: Cr.Cir.State, +nr: Nat, +w: Nat, +ws: List<&2, Nat>,
  +h: {SS.FrameBelow(st, st1, nr, ws) == True{} : Bool}) -> {SS.FrameBelow(st, st1, nr, Con{w, ws}) == True{} : Bool}:
  SE.se.op.frame_below_trans(st, st1, st1, nr, nr, ws, Nil{}, Con{w, ws}, SE.se.nat_le_refl(nr),
    K.bool.and_i(SE.se.subset_below(ws, nr, Con{w, ws}), SE.se.subset_below(Nil{}, nr, Con{w, ws}),
      S3.sx3.sub.cons(ws, nr, ws, w, S3.sx3.sub.refl(ws, nr)), {==}), h, SE.se.frame_below.refl(st1, nr, Nil{}))

def sxp.kit.snd(+a: Nat, +b: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  p: SX.sx.Kit(a, x, meta, extra, m0, ctx) & SX.sx.Kit(b, x, meta, extra, m0, ctx)) -> SX.sx.Kit(b, x, meta, extra, m0, ctx):
  (_, q) = p
  q

# the goal of a leaf, as a function of its Out
def sxp.G(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +cfa: Bool, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term,
  +bd: SS.Bound, +st1: Cr.Cir.State, o: Cg.Cg.Out) -> Type:
  match o:
    case Cg.Cg.Out{+s, _, _, +cf, _, +ul, _}:
      SS.Exec(x, bd, R.Funcs(extra), s, st1,
        st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))

def sxp.fb.run(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +mrb: Nat, +cfa: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kod: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx),
  +hfbc: {Cg.Cg.args_all_live(args) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), hk), 1) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk))), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)]), st1,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || False{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  (op, _) = kk
  (ko, kp) = kod
  +ar = Cg.Cg.ctx.arity(ctx)
  +rat = Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk)
  +mr = Cg.Cg.nat_max(mra, mrb)
  +T = El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})
  +hpe = K.bool.and_l(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(ar, nr, dst, es, os), hpre)
  +hdf = K.bool.and_r(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(ar, nr, dst, es, os), hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrl = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos0 = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n),
    SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +hmrl = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hbABC = K.bool.and_l(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb)
  +hD = K.bool.and_r(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb)
  +hbAB = K.bool.and_l(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), hbABC)
  +hC = K.bool.and_r(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), hbABC)
  +hA = K.bool.and_l(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), hbAB)
  +hB = K.bool.and_r(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), hbAB)
  +f123 = K.bool.and_l(Cg.Cg.args_all_live(args) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), hk), 1), hfbc)
  +f12 = K.bool.and_l(Cg.Cg.args_all_live(args) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), f123)
  +hR = K.bool.and_r(Cg.Cg.args_all_live(args) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), f123)
  +hQ = K.bool.and_r(Cg.Cg.args_all_live(args), U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0), f12)
  +hdne = SX.sx.df.ne(ar, nr, dst, es, os, hdf)
  +hdlt = SX.sx.df.lt(ar, nr, dst, es, os, hdf)
  +hdos = SX.sx.df.os(ar, nr, dst, es, os, hdf)
  +hplen : {Nat.is_le(List.length(&2, El.Arg, p_args), ar) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpl)) :
      {Nat.is_le(_, ar) == True{} : Bool}
    SE.se.nat_le_refl(ar)
  +eR : {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>} =
    S3.sx3.fr.roots(ar, nr, dst, st, st1, os, p_args, rs_caller, sxp.fbw(st, st1, nr, dst, SS.Scratch(ar), hC), hdne, har, hos0, hdos, hplen)
  +R1 = List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st1, os, p_args, rs_caller))
  +hcgh1 : {SS.CgH(x, meta, nregs, st1, L2, R1, sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(st1, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), eR) :
      {SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), _), sp, fs, []) == True{} : Bool}
    hB
  +M1 = Lg.St.cells(st1)
  +hag01 = K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), M1), hfa)
  +hag = SE.se.op.img_agree_trans(x, m0, Lg.St.cells(st), M1, SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), hag01)
  rcf : SS.RefCellsOk(x, meta, M1, Cg.Cg.ctx.ref_cells(ctx)) = SX2.sx2.ctx.rc(x, meta, extra, M1, ctx,
    SE.se.op.ctx_ok_frame(x, meta, extra, m0, M1, ctx, SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), hag,
      SX2.sx2.op.ctx(x, meta, extra, m0, ctx, op)))
  +hi3 = SX2.sx2.img.root(x, meta, nregs, st1, L2, R1, sp, fs, rat, Bk.Term.Ref{hk}, hcgh1, rcf(hk, hQ), {==})
  +hm01 = MM.mr.mem.wk(x, st, st1, L2, bd, 8n, hD)
  +hmem = SE.se.mem_ok_self(x, st, st1, L2, bd, hm01)
  +ep01 = SX.sx.prts.eq(st, st1, ar, nr, p_args, sxp.fbw(st, st1, nr, nr, SS.Scratch(ar), hC), hpl, har)
  +e1 = K.nat.is_eq_ok(List.length(&2, Cg.Cg.Arg, args), 1n, hR)
  +ev = sxp.vlen(Hp.Cx.ds(x), args, vargs, hv)
  +ev1 : {List.length(&2, El.Arg, vargs) == 1n : Nat} =
    Equal.trans(Nat, List.length(&2, El.Arg, vargs), List.length(&2, Cg.Cg.Arg, args), 1n, Equal.sym(Nat, List.length(&2, Cg.Cg.Arg, args), List.length(&2, El.Arg, vargs), ev), e1)
  +hrs1 : {Nat.is_eq(List.length(&2, Nat, rs), 1n) == True{} : Bool} =
    %ev1 : {Nat.is_eq(List.length(&2, Nat, rs), _) == True{} : Bool}
    hA
  +hone = K.bool.and_i(Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && Nat.is_eq(List.length(&2, Nat, rs), 1n), SS.ValArgsOk(Hp.Cx.ds(x), args, vargs),
    K.bool.and_i(Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), Nat.is_eq(List.length(&2, Nat, rs), 1n), hR, hrs1), hv)
  +hrrA = K.bool.and_l(SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2), Nat.is_le(nr2, mra), hrr)
  +hnr2 = K.bool.and_r(SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2), Nat.is_le(nr2, mra), hrr)
  +hrir = K.bool.and_l(SS.RegsInRange(rs, nr, nr2), Nat.is_le(nr, nr2), hrrA)
  +hmra = SE.se.nat_le_trans(mra, mr, nregs, MR.sxm.max_l(mra, mra, mrb, SE.se.nat_le_refl(mra)), hmrl)
  +hn2 = SE.se.nat_le_trans(nr2, mra, nregs, hnr2, hmra)
  +hrir3 = sxp.rir.lo(rs, Cg.Cg.r.first(ar), nr, nregs, har, SE.se.regs_in_range_weaken(rs, nr, nr2, nregs, hn2, hrir))
  +hregs = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nregs), SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs),
    K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), dst), Nat.is_lt(dst, nregs), hdne, SE.se.nat_lt_via(dst, nr, nregs, hdlt, hnrl)), hrir3)
  +hvm1 = SX.sx.vm.frame(x, meta, st, st1, hfa, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))
  hroom = sxp.bdr.dn(x, L2, bd, XR.xr.bd_room.mem(x, st, st1, L, L2, Bk.Term.App{aq, af, ax}, bd, 8n, her,
    XR.xr.sz.k1(8n, Nat.mul(4n, Pg.Term.size(SX.sx.args.tm(args))), Nat.mul(4n, Pg.Term.size(Bk.Term.App{aq, af, ax})), sxp.spine.room(aq, af, ax, hk, args, hsp)), hD))
  SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk))), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)]), st1,
    st2 => SS.TailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), False{}, loop_in, st1, p_args, rs_caller, sp, fs, T, bd, st2),
    st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || False{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2),
    +st2 => tp => SE.se.finish_val.tail_compose(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), False{}, loop_in, st, st1, L2, p_args, rs_caller, sp, fs, T, bd,
      hfa, SE.se.kept.app_r(st, st1, SS.ParamRts(st, p_args), rs_caller, SE.se.kept.app_r(st, st1, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), hkept)),
      SX.sx.ep.rc(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hm01, ep01, st2, tp),
    SE.se.op.build_apps_ret(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), False{}, loop_in, dst, Mc.M.c(rat), Bk.Term.Ref{hk}, args, rs, vargs, T,
      st1, L2, os, p_args, rs_caller, sp, fs, bd,
      (rat, ({==}, SE.se.cgh_static_root(x, meta, nregs, st1, L2, R1, sp, fs, [], rat, 0n, Bk.Term.Ref{hk}, hcgh1, hi3))),
      hst, hmem, hone, hregs, hdos, sxp.has_lt(rs, nr, nr2, dst, hrir, hdlt), hpl, SE.se.owned_ok.weaken(ar, nr, nregs, os, hnrl, hos0),
      hroom, SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, ko), SX.sx.kit.decs(ar, x, meta, extra, m0, ctx, kp),
      SX.sx.vm.mp(x, meta, st1, hvm1), SX.sx.vm.rm(x, meta, st1, hvm1), SX.sx.vm.ic(x, meta, st1, hvm1)))

def sxp.fb.c(c: Bool,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +mrb: Nat, +cfa: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +sb: Cr.Cir.Stmt, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +hc: {Cg.Cg.args_all_live(args) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), hk), 1) == c : Bool},
  +hmo: {Mc.Img.maybe_if(Cg.Cg.Out, c, _ => Some{Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk))), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)]), Cg.Cg.nat_max(nr2, 1n+dst), 0, False{}, True{}, False{}, False{}}}, _ => None{}) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1, st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  match c:
    case False{}:
      sxp.nsome(SS.Exec(x, bd, R.Funcs(extra), sb, st1, st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)), Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}, hmo)
    case True{}:
      +E = sxp.some_inj(Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk))), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), dst)]), Cg.Cg.nat_max(nr2, 1n+dst), 0, False{}, True{}, False{}, False{}}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}, hmo)
      %E : sxp.G(x, meta, extra, nregs, ctx, nr, dst, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st1, _)
      sxp.fb.run(x, meta, extra, nregs, m0, ctx, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, mrb, cfa, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, L2, vargs, hb, hkept, hv, hst, her, kk,
        SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx,
          sxp.kit.snd(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx, SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx, kd))), hc)


# --- br.self: the self tail call ---

def sxp.HS(+ds: List<&2, Bk.Def>, +T: Bk.Term, +vargs: List<&2, El.Arg>, +bd: SS.Bound, +k: List<&2, Word(8n)>) -> Type:
  Or(SS.Steps0B(ds, T, SS.CallTerm(k, vargs), bd), SS.Eval.stuck(ds, T) & SS.Eval.stuck(ds, SS.CallTerm(k, vargs)))

def sxp.ctx.ar4(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, ctx: Cg.Cg.Ctx,
  h: SS.CtxOk(x, meta, extra, m, ctx)) -> {Nat.is_le(Cg.Cg.ctx.arity(ctx), 4n) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +s2, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (+sbody, p1) = h
      (_, p2) = p1
      (+hb, _) = p2
      +B1 = Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n)
      +B2 = B1 && U32.is_lt(qm, 16)
      +B3 = B2 && Cg.Cg.takes_term(sbody)
      +B4 = B3 && U32.is_eq(sat, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), sk))
      +h4 = K.bool.and_l(B4, SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, sat, sbody), hb)
      +h3 = K.bool.and_l(B3, U32.is_eq(sat, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), sk)), h4)
      +h2 = K.bool.and_l(B2, Cg.Cg.takes_term(sbody), h3)
      +h1 = K.bool.and_l(B1, U32.is_lt(qm, 16), h2)
      K.bool.and_r(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h1)

def sxp.self.run(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +mrb: Nat, +cfa: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kod: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx),
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hsb: {True{} && Sd.Name.is_eq(hk, SE.se.ctx.self_k(ctx)) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.ctx.arity(ctx)) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), SE.se.ctx.qmask(ctx)) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), SE.se.ctx.self_k(ctx)), 0) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Cg.Cg.dec_list(SS.OwnItems.regs(os)), Cg.Cg.dec_params(Cg.Cg.ctx.arity(ctx)), Cg.Cg.assign_params(rs, 0n), Mc.M.set(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), Mc.M.c(U32.or(1, U32.shln(Cg.Cg.args_q2mask(args, 0n, 0), 1n)))), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(1))]), st1,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || False{}, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  (op, _) = kk
  (ko, kp) = kod
  +ar = Cg.Cg.ctx.arity(ctx)
  +mr = Cg.Cg.nat_max(mra, mrb)
  +T = El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})
  +hpe = K.bool.and_l(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(ar, nr, dst, es, os), hpre)
  +hdf = K.bool.and_r(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(ar, nr, dst, es, os), hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrl = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos0 = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n),
    SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +hmrl = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hbABC = K.bool.and_l(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb)
  +hD = K.bool.and_r(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb)
  +hbAB = K.bool.and_l(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), hbABC)
  +hC = K.bool.and_r(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), hbABC)
  +hA = K.bool.and_l(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), hbAB)
  +hB = K.bool.and_r(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), hbAB)
  +s4 = K.bool.and_l(True{} && Sd.Name.is_eq(hk, SE.se.ctx.self_k(ctx)) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.ctx.arity(ctx)) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), SE.se.ctx.qmask(ctx)), U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), SE.se.ctx.self_k(ctx)), 0), hsb)
  +s3 = K.bool.and_l(True{} && Sd.Name.is_eq(hk, SE.se.ctx.self_k(ctx)) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.ctx.arity(ctx)), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), SE.se.ctx.qmask(ctx)), s4)
  +hQE = K.bool.and_r(True{} && Sd.Name.is_eq(hk, SE.se.ctx.self_k(ctx)) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.ctx.arity(ctx)), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), SE.se.ctx.qmask(ctx)), s4)
  +s2 = K.bool.and_l(True{} && Sd.Name.is_eq(hk, SE.se.ctx.self_k(ctx)), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.ctx.arity(ctx)), s3)
  +hLE = K.bool.and_r(True{} && Sd.Name.is_eq(hk, SE.se.ctx.self_k(ctx)), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.ctx.arity(ctx)), s3)
  +hNE = K.bool.and_r(True{}, Sd.Name.is_eq(hk, SE.se.ctx.self_k(ctx)), s2)
  +hdne = SX.sx.df.ne(ar, nr, dst, es, os, hdf)
  +hdos = SX.sx.df.os(ar, nr, dst, es, os, hdf)
  +hplen : {Nat.is_le(List.length(&2, El.Arg, p_args), ar) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpl)) :
      {Nat.is_le(_, ar) == True{} : Bool}
    SE.se.nat_le_refl(ar)
  +eR : {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>} =
    S3.sx3.fr.roots(ar, nr, dst, st, st1, os, p_args, rs_caller, sxp.fbw(st, st1, nr, dst, SS.Scratch(ar), hC), hdne, har, hos0, hdos, hplen)
  +hcgh1 : {SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st1, os, p_args, rs_caller)), sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(st1, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), eR) :
      {SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), _), sp, fs, []) == True{} : Bool}
    hB
  +hm01 = MM.mr.mem.wk(x, st, st1, L2, bd, 8n, hD)
  +hmem = SE.se.mem_ok_self(x, st, st1, L2, bd, hm01)
  +ep01 = SX.sx.prts.eq(st, st1, ar, nr, p_args, sxp.fbw(st, st1, nr, nr, SS.Scratch(ar), hC), hpl, har)
  +eLA : {List.length(&2, Cg.Cg.Arg, args) == ar : Nat} = K.nat.is_eq_ok(List.length(&2, Cg.Cg.Arg, args), ar, hLE)
  +ev = sxp.vlen(Hp.Cx.ds(x), args, vargs, hv)
  +evA : {List.length(&2, El.Arg, vargs) == ar : Nat} = Equal.trans(Nat, List.length(&2, El.Arg, vargs), List.length(&2, Cg.Cg.Arg, args), ar, Equal.sym(Nat, List.length(&2, Cg.Cg.Arg, args), List.length(&2, El.Arg, vargs), ev), eLA)
  +h4 = sxp.ctx.ar4(x, meta, extra, m0, ctx, SX2.sx2.op.ctx(x, meta, extra, m0, ctx, op))
  +hla4 : {Nat.is_le(List.length(&2, Cg.Cg.Arg, args), 4n) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, Cg.Cg.Arg, args), ar, eLA) : {Nat.is_le(_, 4n) == True{} : Bool}
    h4
  +hva4 : {Nat.is_le(List.length(&2, El.Arg, vargs), 4n) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, vargs), ar, evA) : {Nat.is_le(_, 4n) == True{} : Bool}
    h4
  +hlva : {Nat.is_eq(List.length(&2, El.Arg, vargs), ar) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, vargs), ar, evA) : {Nat.is_eq(_, ar) == True{} : Bool}
    K.nat.is_eq_refl(ar)
  +hrsa : {Nat.is_eq(List.length(&2, Nat, rs), ar) == True{} : Bool} =
    %evA : {Nat.is_eq(List.length(&2, Nat, rs), _) == True{} : Bool}
    hA
  +eQ = SE.se.u32_eq_ok(Cg.Cg.args_qmask(args, 0n, 0), SE.se.ctx.qmask(ctx), hQE)
  +hamm : {SS.ArgsMatchMask(Hp.Cx.ds(x), vargs, SE.se.ctx.qmask(ctx), 0n) == True{} : Bool} =
    %eQ : {SS.ArgsMatchMask(Hp.Cx.ds(x), vargs, _, 0n) == True{} : Bool}
    sxp.amm(Hp.Cx.ds(x), args, vargs, hv, hla4)
  +hp2 = K.bool.and_i(SS.ParamsOk(Hp.Cx.ds(x), ar, SE.se.ctx.qmask(ctx), vargs), Nat.is_eq(List.length(&2, Nat, rs), ar),
    K.bool.and_i(Nat.is_eq(List.length(&2, El.Arg, vargs), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), vargs, SE.se.ctx.qmask(ctx), 0n), hlva, hamm), hrsa)
  +eq2 = SS.Q2Mask.of_val(Hp.Cx.ds(x), args, vargs, 0n, 0, hv)
  +hlv : {SS.LoopOk(True{}, U32.or(1, U32.shln(Cg.Cg.args_q2mask(args, 0n, 0), 1n)), vargs) == True{} : Bool} =
    %Equal.sym(U32, Cg.Cg.args_q2mask(args, 0n, 0), SS.Q2Mask(vargs, 0n, 0), eq2) :
      {SS.LoopOk(True{}, U32.or(1, U32.shln(_, 1n)), vargs) == True{} : Bool}
    SS.LoopOk.init(vargs, hva4)
  +ek = CP.canon.name.is_eq.ok(hk, SE.se.ctx.self_k(ctx), hNE)
  hs : sxp.HS(Hp.Cx.ds(x), T, vargs, bd, SE.se.ctx.self_k(ctx)) =
    %ek : sxp.HS(Hp.Cx.ds(x), T, vargs, bd, _)
    hst
  +hrrA = K.bool.and_l(SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2), Nat.is_le(nr2, mra), hrr)
  +hnr2 = K.bool.and_r(SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2), Nat.is_le(nr2, mra), hrr)
  +hrir = K.bool.and_l(SS.RegsInRange(rs, nr, nr2), Nat.is_le(nr, nr2), hrrA)
  +hmra = SE.se.nat_le_trans(mra, mr, nregs, MR.sxm.max_l(mra, mra, mrb, SE.se.nat_le_refl(mra)), hmrl)
  +hn2 = SE.se.nat_le_trans(nr2, mra, nregs, hnr2, hmra)
  +hrir3 = sxp.rir.lo(rs, Cg.Cg.r.first(ar), nr, nregs, har, SE.se.regs_in_range_weaken(rs, nr, nr2, nregs, hn2, hrir))
  +hvm1 = SX.sx.vm.frame(x, meta, st, st1, hfa, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))
  SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.do([Cg.Cg.dec_list(SS.OwnItems.regs(os)), Cg.Cg.dec_params(Cg.Cg.ctx.arity(ctx)), Cg.Cg.assign_params(rs, 0n), Mc.M.set(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), Mc.M.c(U32.or(1, U32.shln(Cg.Cg.args_q2mask(args, 0n, 0), 1n)))), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(1))]), st1,
    st2 => SS.TailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), True{}, loop_in, st1, p_args, rs_caller, sp, fs, T, bd, st2),
    st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || False{}, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2),
    +st2 => tp => SE.se.finish_val.tail_compose(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), True{}, loop_in, st, st1, L2, p_args, rs_caller, sp, fs, T, bd,
      hfa, SE.se.kept.app_r(st, st1, SS.ParamRts(st, p_args), rs_caller, SE.se.kept.app_r(st, st1, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), hkept)),
      SX.sx.ep.rc(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hm01, ep01, st2, tp),
    SE.se.op.self_call(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), loop_in, rs, vargs, U32.or(1, U32.shln(Cg.Cg.args_q2mask(args, 0n, 0), 1n)), T, st1, L2, os, p_args, rs_caller, sp, fs, bd,
      hz, hp2, hlv, hcgh1, hs, hmem, SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, nregs, har, hnrl), hpl,
      SE.se.owned_ok.weaken(ar, nr, nregs, os, hnrl, hos0), hrir3,
      SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, ko), SX.sx.kit.decs(ar, x, meta, extra, m0, ctx, kp),
      SX.sx.vm.mp(x, meta, st1, hvm1), SX.sx.vm.rm(x, meta, st1, hvm1), SX.sx.vm.ic(x, meta, st1, hvm1)))

def sxp.br.self(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +hsb: {tail && Sd.Name.is_eq(hk, SE.se.ctx.self_k(ctx)) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.ctx.arity(ctx)) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), SE.se.ctx.qmask(ctx)) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), SE.se.ctx.self_k(ctx)), 0) == True{} : Bool},
  +hmo: {Cg.Cg.ref_call.self(True{}, tail, ctx, SS.OwnItems.regs(os), hk, List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  match tail:
    case False{}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), sb, st1, st2 => SE.ExprPost(False{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)), hsb)
    case True{}:
      +E = sxp.some_inj(Cg.Cg.Out{Mc.M.do([Cg.Cg.dec_list(SS.OwnItems.regs(os)), Cg.Cg.dec_params(Cg.Cg.ctx.arity(ctx)), Cg.Cg.assign_params(rs, 0n), Mc.M.set(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), Mc.M.c(U32.or(1, U32.shln(Cg.Cg.args_q2mask(args, 0n, 0), 1n)))), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(1))]), nr2, 0, False{}, False{}, True{}, False{}}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}, hmo)
      %E : sxp.G(x, meta, extra, nregs, ctx, nr, dst, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st1, _)
      sxp.self.run(x, meta, extra, nregs, m0, ctx, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, mrb, cfa, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, L2, vargs, hb, hkept, hv, hst, her, kk,
        SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx, sxp.kit.snd(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx, SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx, kd))), hz, hsb)

def sxp.br.p1(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +r0: Nat, +rr: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(Con{r0, rr}, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, Con{r0, rr}), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, rr}, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +p2: Bool,
  +hp1: {U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1) == True{} : Bool},
  +hmo: {Cg.Cg.ref_call.prim(True{}, p2, Con{r0, rr}, tail, ctx, SS.OwnItems.regs(os), hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  SP.sxpp.br.p1(x, meta, extra, nregs, m0, ctx, tail, aq, af, ax, hk, args, hsp, r0, rr, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, kk, kd, p2, hp1, hmo)

def sxp.br.p2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +r0: Nat, +r1: Nat, +rr: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(Con{r0, Con{r1, rr}}, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, Con{r0, Con{r1, rr}}), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, Con{r0, Con{r1, rr}}, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +hp1: {U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1) == False{} : Bool},
  +hp2: {U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3) == True{} : Bool},
  +hmo: {Cg.Cg.ref_call.prim(False{}, True{}, Con{r0, Con{r1, rr}}, tail, ctx, SS.OwnItems.regs(os), hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  SP.sxpp.br.p2(x, meta, extra, nregs, m0, ctx, tail, aq, af, ax, hk, args, hsp, r0, r1, rr, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, kk, kd, hp1, hp2, hmo)

# --- br.direct: the direct tail call of a compiled def ---

# the cg trie of a good context
def sxp.ctx.cgt(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, ctx: Cg.Cg.Ctx,
  h: SS.CtxOk(x, meta, extra, m, ctx)) -> SS.CgTrieOk(x, meta, extra, SE.se.ctx.cg(ctx)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +s2, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (_, p1) = h
      (_, p2) = p1
      (_, p3) = p2
      (_, p4) = p3
      (_, p5) = p4
      (_, p6) = p5
      (_, p7) = p6
      (_, p8) = p7
      (_, p9) = p8
      p9

# a compiled callee takes at most 4 arguments
def sxp.cg.ar4.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +hk: List<&2, Word(8n)>, +info: U32,
  w: SXPE.sxpe.DirW(x, meta, extra, hk, info)) -> {Nat.is_le(Cg.Cg.info.arity(info), 4n) == True{} : Bool}:
  (_, w1) = w
  (_, w2) = w1
  (_, w3) = w2
  (_, w4) = w3
  (_, w5) = w4
  (_, w6) = w5
  (_, w7) = w6
  w7

def sxp.cg.ar4(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +hk: List<&2, Word(8n)>, +info: U32,
  w: SS.CgTrieOk.at(x, meta, extra, hk, info), +hid: {U32.is_ne(Cg.Cg.info.id(info), 0) == True{} : Bool}) ->
  {Nat.is_le(Cg.Cg.info.arity(info), 4n) == True{} : Bool}:
  sxp.cg.ar4.go(x, meta, extra, hk, info, w(hid))

def sxp.dir.run(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +mrb: Nat, +cfa: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  kod: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx),
  +hcd: {U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0) && True{} == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([
      Cg.Cg.dec_list(SS.OwnItems.regs(os)),
      Cg.Cg.dec_params(Cg.Cg.ctx.arity(ctx)),
      Mc.M.fn_call(U32.add(7, Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), dst], True{}),
      Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(1)), [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk))),
          Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)),
          Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(2)),
          Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))])],
        Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0)))]), st1,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || False{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  (op, k3) = kk
  (op2, _) = k3
  (ko, kp) = kod
  +ar = Cg.Cg.ctx.arity(ctx)
  +rat = Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk)
  +cid = Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))
  +mr = Cg.Cg.nat_max(mra, mrb)
  +T = El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})
  +hpe = K.bool.and_l(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(ar, nr, dst, es, os), hpre)
  +hdf = K.bool.and_r(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(ar, nr, dst, es, os), hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrl = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos0 = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n),
    SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +hmrl = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hbABC = K.bool.and_l(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb)
  +hD = K.bool.and_r(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) && SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)), hb)
  +hbAB = K.bool.and_l(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), hbABC)
  +hC = K.bool.and_r(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))), hbABC)
  +hA = K.bool.and_l(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), hbAB)
  +hB = K.bool.and_r(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []), hbAB)
  +c5 = K.bool.and_l(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0), True{}, hcd)
  +hE = K.bool.and_r(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 10), U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0), c5)
  +c4 = K.bool.and_l(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 10), U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0), c5)
  +c3 = K.bool.and_l(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 10), c4)
  +hCq = K.bool.and_r(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), c3)
  +c2 = K.bool.and_l(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), c3)
  +hAi = K.bool.and_l(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), c2)
  +hBa = K.bool.and_r(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), c2)
  +hdne = SX.sx.df.ne(ar, nr, dst, es, os, hdf)
  +hdlt = SX.sx.df.lt(ar, nr, dst, es, os, hdf)
  +hdos = SX.sx.df.os(ar, nr, dst, es, os, hdf)
  +hplen : {Nat.is_le(List.length(&2, El.Arg, p_args), ar) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpl)) :
      {Nat.is_le(_, ar) == True{} : Bool}
    SE.se.nat_le_refl(ar)
  +eR : {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>} =
    S3.sx3.fr.roots(ar, nr, dst, st, st1, os, p_args, rs_caller, sxp.fbw(st, st1, nr, dst, SS.Scratch(ar), hC), hdne, har, hos0, hdos, hplen)
  +hcgh1 : {SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st1, os, p_args, rs_caller)), sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(st1, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), eR) :
      {SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), _), sp, fs, []) == True{} : Bool}
    hB
  +M1 = Lg.St.cells(st1)
  +hag01 = K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), M1), hfa)
  +hag = SE.se.op.img_agree_trans(x, m0, Lg.St.cells(st), M1, SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), hag01)
  hctx = SE.se.op.ctx_ok_frame(x, meta, extra, m0, M1, ctx, SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), hag,
    SX2.sx2.op.ctx(x, meta, extra, m0, ctx, op))
  +h4 = sxp.cg.ar4(x, meta, extra, hk, Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk), sxp.ctx.cgt(x, meta, extra, m0, ctx, SX2.sx2.op.ctx(x, meta, extra, m0, ctx, op2))(hk), hAi)
  +eB : {List.length(&2, Cg.Cg.Arg, args) == Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)) : Nat} = K.nat.is_eq_ok(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), hBa)
  +ev = sxp.vlen(Hp.Cx.ds(x), args, vargs, hv)
  +hla4 : {Nat.is_le(List.length(&2, Cg.Cg.Arg, args), 4n) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), eB) : {Nat.is_le(_, 4n) == True{} : Bool}
    h4
  +hlv : {Nat.is_eq(List.length(&2, El.Arg, vargs), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) == True{} : Bool} =
    %ev : {Nat.is_eq(_, Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) == True{} : Bool}
    hBa
  +eQ = SE.se.u32_eq_ok(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), hCq)
  +hamm : {SS.ArgsMatchMask(Hp.Cx.ds(x), vargs, Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0n) == True{} : Bool} =
    %eQ : {SS.ArgsMatchMask(Hp.Cx.ds(x), vargs, _, 0n) == True{} : Bool}
    sxp.amm(Hp.Cx.ds(x), args, vargs, hv, hla4)
  +hpo = K.bool.and_i(Nat.is_eq(List.length(&2, El.Arg, vargs), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), SS.ArgsMatchMask(Hp.Cx.ds(x), vargs, Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0n), hlv, hamm)
  +hi2 = K.bool.and_i(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0), U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), hAi, SE.se.u32_eq_refl(cid))
  +hi3 = K.bool.and_i(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), vargs), hi2, hpo)
  +hi4 = K.bool.and_i(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), vargs), U32.is_ne(rat, 0), hi3, hE)
  +hinfo = K.bool.and_i(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), vargs) && U32.is_ne(rat, 0), U32.is_eq(rat, Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk)), hi4, SE.se.u32_eq_refl(rat))
  +hm01 = MM.mr.mem.wk(x, st, st1, L2, bd, 8n, hD)
  +hmem = SE.se.mem_ok_self(x, st, st1, L2, bd, hm01)
  +ep01 = SX.sx.prts.eq(st, st1, ar, nr, p_args, sxp.fbw(st, st1, nr, nr, SS.Scratch(ar), hC), hpl, har)
  +hval = K.bool.and_i(Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)), SS.ValArgsOk(Hp.Cx.ds(x), args, vargs), hA, hv)
  +hrrA = K.bool.and_l(SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2), Nat.is_le(nr2, mra), hrr)
  +hnr2 = K.bool.and_r(SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2), Nat.is_le(nr2, mra), hrr)
  +hrir = K.bool.and_l(SS.RegsInRange(rs, nr, nr2), Nat.is_le(nr, nr2), hrrA)
  +hmra = SE.se.nat_le_trans(mra, mr, nregs, MR.sxm.max_l(mra, mra, mrb, SE.se.nat_le_refl(mra)), hmrl)
  +hn2 = SE.se.nat_le_trans(nr2, mra, nregs, hnr2, hmra)
  +hrir3 = sxp.rir.lo(rs, Cg.Cg.r.first(ar), nr, nregs, har, SE.se.regs_in_range_weaken(rs, nr, nr2, nregs, hn2, hrir))
  +hregs = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nregs), SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs),
    K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), dst), Nat.is_lt(dst, nregs), hdne, SE.se.nat_lt_via(dst, nr, nregs, hdlt, hnrl)), hrir3)
  +hvm1 = SX.sx.vm.frame(x, meta, st, st1, hfa, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))
  SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.do([
      Cg.Cg.dec_list(SS.OwnItems.regs(os)),
      Cg.Cg.dec_params(Cg.Cg.ctx.arity(ctx)),
      Mc.M.fn_call(U32.add(7, Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), dst], True{}),
      Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(1)), [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk))),
          Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)),
          Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(2)),
          Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))])],
        Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0)))]), st1,
    st2 => SS.TailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), False{}, loop_in, st1, p_args, rs_caller, sp, fs, T, bd, st2),
    st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || False{}, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2),
    +st2 => tp => SE.se.finish_val.tail_compose(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), False{}, loop_in, st, st1, L2, p_args, rs_caller, sp, fs, T, bd,
      hfa, SE.se.kept.app_r(st, st1, SS.ParamRts(st, p_args), rs_caller, SE.se.kept.app_r(st, st1, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), hkept)),
      SX.sx.ep.rc(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hm01, ep01, st2, tp),
    SE.se.op.ref_call_direct_tail(x, meta, extra, nregs, ctx, nr, dst, hk, rat, cid, Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.pure(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), args, rs, vargs,
      T, loop_in, st1, L2, os, p_args, rs_caller, sp, fs, bd, hinfo, hctx, hcgh1, hst, tb, hfr, hmem,
      hregs, sxp.has_lt(rs, nr, nr2, dst, hrir, hdlt), hval, hpl, SE.se.owned_ok.weaken(ar, nr, nregs, os, hnrl, hos0),
      SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, ko), SX.sx.kit.decs(ar, x, meta, extra, m0, ctx, kp),
      SX.sx.vm.mp(x, meta, st1, hvm1), SX.sx.vm.rm(x, meta, st1, hvm1), SX.sx.vm.ic(x, meta, st1, hvm1)))

def sxp.br.direct(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +hcd: {U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0) && True{} == True{} : Bool},
  +hmo: {Cg.Cg.ref_call.direct(True{}, ctx, SS.OwnItems.regs(os), Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), args, rs, dst, nr2, Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.pure(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  +E = sxp.some_inj(Cg.Cg.Out{Mc.M.do([
      Cg.Cg.dec_list(SS.OwnItems.regs(os)),
      Cg.Cg.dec_params(Cg.Cg.ctx.arity(ctx)),
      Mc.M.fn_call(U32.add(7, Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), dst], True{}),
      Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(1)), [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk))),
          Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)),
          Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(2)),
          Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))])],
        Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0)))]), Cg.Cg.nat_max(nr2, 1n+dst), U32.inc(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), False{}, Bool.not(Cg.Cg.info.pure(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))), False{}, Cg.Cg.info.has_nt(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}, hmo)
  %E : sxp.G(x, meta, extra, nregs, ctx, nr, dst, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st1, _)
  sxp.dir.run(x, meta, extra, nregs, m0, ctx, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, mrb, cfa, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, L2, vargs, hb, hkept, hv, hst, her, kk, tb, hfr,
    SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx,
      sxp.kit.snd(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx, SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx, kd))), hcd)

def sxp.br.fb(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +hcd: {U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0) && True{} == False{} : Bool},
  +hmo: {Cg.Cg.ref_call.fallback(True{}, Cg.Cg.ctx.arity(ctx), SS.OwnItems.regs(os), Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), hk), args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  sxp.fb.c(Cg.Cg.args_all_live(args) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), hk), 1),
    x, meta, extra, nregs, m0, ctx, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, mrb, cfa, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, L2, vargs, hb, hkept, hv, hst, her, kk, kd, sb, dpb, cfb, ueb, ulb, hntb, {==}, hmo)

def sxp.d.other(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hfr: SX.sx.FR(tail, x, rs_caller, fs, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  cd: Bool,
  +hcd: {U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0) && tail == cd : Bool},
  +hmo: {Cg.Cg.ref_call.other(cd, tail, ctx, SS.OwnItems.regs(os), Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), hk), args, rs, dst, nr2, Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.pure(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), Cg.Cg.info.has_nt(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  match tail:
    case True{}:
      match cd:
        case True{}:
          sxp.br.direct(x, meta, extra, nregs, m0, ctx, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, hfr, kk, kd, hcd, hmo)
        case False{}:
          sxp.br.fb(x, meta, extra, nregs, m0, ctx, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, kk, kd, hcd, hmo)
    case False{}:
      match cd:
        case True{}:
          K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(False{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)), K.bool.and_r(U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(ctx), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk), 0), False{}, hcd))
        case False{}:
          sxp.nsome(SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(False{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)), Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}, hmo)

def sxp.d.prim(
  p1: Bool, p2: Bool,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hfr: SX.sx.FR(tail, x, rs_caller, fs, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +hp1: {U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1) == p1 : Bool},
  +hp2: {U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3) == p2 : Bool},
  +hmo: {Cg.Cg.ref_call.prim(p1, p2, rs, tail, ctx, SS.OwnItems.regs(os), hk, U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  match p1:
    case True{}:
      match p2:
        case True{}:
          match ctx:
            case Cg.Cg.Ctx{+c0, +c1, +c2, +c3, +c4, +c5, +c6, +c7, +c8, +c9, +c10}:
              match rs:
                case Nil{}:
                  sxp.d.other(x, meta, extra, nregs, m0, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}, tail, aq, af, ax, hk, args, hsp, Nil{}, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, hfr, kk, kd, U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk), 0) && tail, {==}, hmo)
                case Con{+r0, +rr}:
                  sxp.br.p1(x, meta, extra, nregs, m0, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}, tail, aq, af, ax, hk, args, hsp, r0, rr, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, kk, kd, True{}, hp1, hmo)
        case False{}:
          match ctx:
            case Cg.Cg.Ctx{+c0, +c1, +c2, +c3, +c4, +c5, +c6, +c7, +c8, +c9, +c10}:
              match rs:
                case Nil{}:
                  sxp.d.other(x, meta, extra, nregs, m0, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}, tail, aq, af, ax, hk, args, hsp, Nil{}, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, hfr, kk, kd, U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk), 0) && tail, {==}, hmo)
                case Con{+r0, +rr}:
                  sxp.br.p1(x, meta, extra, nregs, m0, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}, tail, aq, af, ax, hk, args, hsp, r0, rr, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, kk, kd, False{}, hp1, hmo)
    case False{}:
      match p2:
        case True{}:
          match ctx:
            case Cg.Cg.Ctx{+c0, +c1, +c2, +c3, +c4, +c5, +c6, +c7, +c8, +c9, +c10}:
              match rs:
                case Nil{}:
                  sxp.d.other(x, meta, extra, nregs, m0, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}, tail, aq, af, ax, hk, args, hsp, Nil{}, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, hfr, kk, kd, U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk), 0) && tail, {==}, hmo)
                case Con{+r0, +rr}:
                  match rr:
                    case Nil{}:
                      sxp.d.other(x, meta, extra, nregs, m0, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}, tail, aq, af, ax, hk, args, hsp, Con{r0, Nil{}}, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, hfr, kk, kd, U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk), 0) && tail, {==}, hmo)
                    case Con{+r1, +rr2}:
                      sxp.br.p2(x, meta, extra, nregs, m0, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}, tail, aq, af, ax, hk, args, hsp, r0, r1, rr2, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, kk, kd, hp1, hp2, hmo)
        case False{}:
          match ctx:
            case Cg.Cg.Ctx{+c0, +c1, +c2, +c3, +c4, +c5, +c6, +c7, +c8, +c9, +c10}:
              sxp.d.other(x, meta, extra, nregs, m0, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}, tail, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, hfr, kk, kd, U32.is_ne(Cg.Cg.info.id(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk)), 0) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.info.arity(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk))) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), Cg.Cg.info.qmask(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk))) && U32.is_lt(Cg.Cg.info.depth(Mc.Img.trie.find(SE.se.ctx.cg(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk)), 10) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), hk), 0) && tail, {==}, hmo)

def sxp.d.self(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hfr: SX.sx.FR(tail, x, rs_caller, fs, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  b: Bool,
  +hsb: {tail && Sd.Name.is_eq(hk, SE.se.ctx.self_k(ctx)) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.ctx.arity(ctx)) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), SE.se.ctx.qmask(ctx)) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), SE.se.ctx.self_k(ctx)), 0) == b : Bool},
  +hmo: {Cg.Cg.ref_call.self(b, tail, ctx, SS.OwnItems.regs(os), hk, List.length(&2, Cg.Cg.Arg, args), Cg.Cg.args_qmask(args, 0n, 0), args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  match b:
    case True{}:
      sxp.br.self(x, meta, extra, nregs, m0, ctx, tail, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, kk, kd, hsb, hmo)
    case False{}:
      sxp.d.prim(U32.is_ne(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 0) && U32.is_le(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 11) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 1), U32.is_ge(U32.and(Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk), 255), 12) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 2n) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), 3), x, meta, extra, nregs, m0, ctx, tail, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, hfr, kk, kd, {==}, {==}, hmo)

def sxp.d.top(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hfr: SX.sx.FR(tail, x, rs_caller, fs, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, SS.OwnItems.regs(os), hk, args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>}
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  match ctx:
    case Cg.Cg.Ctx{+c0, +c1, +c2, +c3, +c4, +c5, +c6, +c7, +c8, +c9, +c10}:
      sxp.d.self(x, meta, extra, nregs, m0, Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}, tail, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, hfr, kk, kd, tail && Sd.Name.is_eq(hk, SE.se.ctx.self_k(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10})) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), Cg.Cg.ctx.arity(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10})) && U32.is_eq(Cg.Cg.args_qmask(args, 0n, 0), SE.se.ctx.qmask(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10})) && U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10}), SE.se.ctx.self_k(Cg.Cg.Ctx{c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10})), 0), {==}, hmo)

def sxp.call(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, SS.OwnItems.regs(os), hk, args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>},
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hv: {SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs))),
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hfr: SX.sx.FR(tail, x, rs_caller, fs, bd),
  kk: SX.sx.Kit(4n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  sxp.d.top(x, meta, extra, nregs, m0, ctx, tail, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hrr, hpre, st1, hfa, hz, L2, vargs, hb, hkept, hv, hst, tb, her, hfr, kk, kd, hmo)

def sxp.ref.k1(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, SS.OwnItems.regs(os), hk, args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>},
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +L2: List<&2, U32>, +vargs: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st1, rs, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st1, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st1, L2, SS.BdShrink(bd, 8n)) == True{} : Bool},
  +hkept: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  kk: SX.sx.Kit(6n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  vs: sxp.VS(Hp.Cx.ds(x), SS.EnvItems.terms(es), args, vargs, SS.BdShrink(bd, 8n)),
  tbp: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd) & SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hfr: SX.sx.FR(tail, x, rs_caller, fs, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  (op1, kk5) = kk
  (op2, kk4) = kk5
  (+hv, hsteps) = vs
  (tb1, tb2) = tbp
  +ds = Hp.Cx.ds(x)
  +ets = SS.EnvItems.terms(es)
  +OW = SS.OwnItems.regs(os)
  +O : Cg.Cg.Out = Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}
  +hval = sxp.rc.val(x, meta, extra, m0, ctx, tail, OW, hk, args, rs, dst, nr2, O, op1, hmo)
  +hpf = sxp.rc.pfx(x, meta, extra, m0, ctx, tail, OW, hk, args, rs, dst, nr2, O, op2, hmo, vargs, hv)
  sxp.call(x, meta, extra, nregs, m0, ctx, tail, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, cfa,
    sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hmo, hrr, hpre, st1, hfa, hz,
    L2, vargs, hb, hkept, hv,
    SE.se.spine.eval_args(ds, ets, args, vargs, Bk.Term.Ref{hk}, bd, hpf, Inl{hval},
      PM.pm.asteps(ds, ets, args, vargs, bd, 8n, hsteps), tb1),
    tb2, her, hfr, kk4, kd)

def sxp.ref.k0(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +nr2: Nat, +mra: Nat, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, SS.OwnItems.regs(os), hk, args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>},
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hfr: SX.sx.FR(tail, x, rs_caller, fs, bd),
  kk: SX.sx.Kit(6n, x, meta, extra, m0, ctx),
  kd: SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  of0: SX.sx.ArgsPost.of(0n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, rs, cfa, loop_in, st, os, p_args, rs_caller, sp, fs,
    SS.EnvItems.terms(es), args, SS.BdShrink(bd, 8n), st1)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cfa || cfb, ulb,
         loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  (+L2, p1) = of0
  (+vargs, p2) = p1
  (+hb, p3) = p2
  (hsteps, hkr) = p3
  +hkept : {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} = hkr
  sxp.ref.k1(x, meta, extra, nregs, m0, ctx, tail, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, cfa,
    sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hmo, hrr, hpre, st1, hfa, hz,
    L2, vargs, hb, hkept, kk, kd,
    sxp.asteps.val(Hp.Cx.ds(x), SS.EnvItems.terms(es), args, vargs, SS.BdShrink(bd, 8n), hsteps),
    SX.sx.tb.dup(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, tb), her, hfr)

def sxp.ref.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +sa: Cr.Cir.Stmt, +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +dpa: U32, +cfa: Bool, +hnta: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>},
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  ih: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, args, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.App{aq, af, ax}) && SS.LiveVarsOk(es, Bk.Term.App{aq, af, ax}, 0n) == True{} : Bool},
  tbp: SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd) & SS.TermBound(Hp.Cx.ds(x), El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd),
  herp: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd) & (SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd) & SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd)),
  hfr: SX.sx.FR(tail, x, rs_caller, fs, bd),
  hroot: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  kkd: SX.sx.Kit(8n, x, meta, extra, m0, ctx) & SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), st,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
         nr, dst, cfa || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk}), bd, st2)):
  (tb1, tb2) = tbp
  (herA, hrr0) = herp
  (herB, herC) = hrr0
  (kk, kd) = kkd
  (op1, kk7) = kk
  (op2, kk6) = kk7
  +E : Bk.Term = Bk.Term.App{aq, af, ax}
  +ets = SS.EnvItems.terms(es)
  +ds = Hp.Cx.ds(x)
  +ks = Hp.Cx.ks(x)
  +ar = Cg.Cg.ctx.arity(ctx)
  +MX = Cg.Cg.nat_max(mra, mrb)
  +bdA = SS.BdShrink(bd, 8n)
  +TA : Bk.Term = El.Term.spine(SS.ArgsToEl(args, ets), Bk.Term.Ref{hk})
  +hP = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, MX, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, E, hpre)
  +hDF = SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, MX, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, E, hpre)
  +hN0 = SX.sx.pe.names(x, meta, nregs, m0, ctx, nr, MX, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, E, hpre)
  +hL0 = SX.sx.pe.lvo(x, meta, nregs, m0, ctx, nr, MX, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, E, hpre)
  +hN : {SE.ArgsNamesOk(ks, args) == True{} : Bool} =
    %hsp : {SE.ArgsNamesOk(ks, sxp.sp.as(_)) == True{} : Bool};
    sxp.spine.names(ks, E, hN0)
  +hL : {SE.ArgsLiveVarsOk(es, args) == True{} : Bool} =
    %hsp : {SE.ArgsLiveVarsOk(es, sxp.sp.as(_)) == True{} : Bool};
    sxp.spine.lv(es, E, hL0)
  +hmx = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, MX, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hmra = MR.sxm.le_trans(mra, MX, nregs, MR.sxm.max_l(mra, mra, mrb, MR.sxm.le_refl(mra)), hmx)
  +hPa = sxp.pre.mr(x, meta, nregs, m0, ctx, nr, MX, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP, hmra)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, MX, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +harn = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, nregs, SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +hsz = sxp.spine.room(aq, af, ax, hk, args, hsp)
  +hmo2 : {Cg.Cg.expr.ref_call(tail, ctx, SS.OwnItems.regs(os), hk, args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>} =
    %Equal.sym(List<&2, Nat>, SS.OwnItems.regs(os), owned, ho) :
      {Cg.Cg.expr.ref_call(tail, ctx, _, hk, args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>};
    hmo
  +O : Cg.Cg.Out = Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}
  +OW = SS.OwnItems.regs(os)
  +hPs = SX.sx.pre.shrink(x, meta, nregs, m0, ctx, nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, 8n,
    SX.sx.args.tm(args), hPa, PM.pm.eroom.child(L, E, SX.sx.args.tm(args), bd, 8n, herA, hsz))
  +PRA = SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdA)
  +hpA = K.bool.and_i(PRA && SE.ArgsNamesOk(ks, args), SE.ArgsLiveVarsOk(es, args),
    K.bool.and_i(PRA, SE.ArgsNamesOk(ks, args), hPs, hN), hL)
  sxp.seq(cfa, tail, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), nr, rs, dst, cfa || cfb, ulb, loop_in,
    st, os, p_args, rs_caller, sp, fs, ets, args, TA, bd, 8n, sa, sb, sxp.hcf(cfa, cfb), harn,
    hs => sxp.rc.lift(x, meta, extra, m0, ctx, tail, OW, hk, args, rs, dst, nr2, O, op1, hmo2, ets, bdA, hs),
    ih(st, L, es, os, p_args, rs_caller, sp, fs, bdA, loop_in, he, ho, hpA,
      sxp.rc.tb(x, meta, extra, m0, ctx, tail, OW, hk, args, rs, dst, nr2, O, op2, hmo2, ets, bdA,
        MM.mr.tb.shrink(ds, TA, bd, 8n, tb1)),
      sxp.room.args(L, args, bdA, PM.pm.eroom.child(L, E, SX.sx.args.tm(args), bd, 8n, herB, hsz)),
      hroot),
    +st1 => hfa => +hz => of0 => sxp.ref.k0(x, meta, extra, nregs, m0, ctx, tail, aq, af, ax, hk, args, hsp, rs, dst, nr, nr2, mra, cfa,
      sb, mrb, dpb, cfb, ueb, ulb, hntb, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hmo2, hrr,
      K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, MX, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd),
        SE.DstFresh(ar, nr, dst, es, os), hP, hDF),
      tb2, herC, hfr, kk6, kd, st1, hfa, hz, of0))

def sxp.ref.run(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +sa: Cr.Cir.Stmt, +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +dpa: U32, +cfa: Bool, +hnta: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == Some{Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}} : Maybe<&2, Cg.Cg.Out>},
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  ih: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, args, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mra, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.App{aq, af, ax}) && SS.LiveVarsOk(es, Bk.Term.App{aq, af, ax}, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.App{aq, af, ax}), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hfr: SX.sx.FR(tail, x, rs_caller, fs, bd),
  hroot: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), st,
       st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
         nr, dst, cfa || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, Bk.Term.App{aq, af, ax}), bd, st2)):
  +ET = sxp.tgt(aq, af, ax, hk, args, SS.EnvItems.terms(es), hsp)
  +TA : Bk.Term = El.Term.spine(SS.ArgsToEl(args, SS.EnvItems.terms(es)), Bk.Term.Ref{hk})
  tbT : SS.TermBound(Hp.Cx.ds(x), TA, bd) = %ET : SS.TermBound(Hp.Cx.ds(x), _, bd); tb
  %Equal.sym(Bk.Term, SX.sx.Tgt(es, Bk.Term.App{aq, af, ax}), TA, ET) :
    SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), st,
      st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
        nr, dst, cfa || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, _, bd, st2))
  sxp.ref.go(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, aq, af, ax, dst, hk, args, hsp,
    sa, rs, nr2, mra, dpa, cfa, hnta, sb, mrb, dpb, cfb, ueb, ulb, hntb, hmo, hrr, ih,
    st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre,
    SX.sx.tb.dup(Hp.Cx.ds(x), TA, bd, tbT), sxp.eroom.dup3(L, Bk.Term.App{aq, af, ax}, bd, her), hfr, hroot,
    SX.sx.kit.split(8n, Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx, kit(Nat.add(8n, Nat.add(List.length(&2, SS.OwnItem, os), Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)))))))

def sxp.ref.c(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  +sa: Cr.Cir.Stmt, +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +dpa: U32, +cfa: Bool, +hnta: Bool,
  mo: Maybe<&2, Cg.Cg.Out>,
  +hmo: {Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2) == mo : Maybe<&2, Cg.Cg.Out>},
  +hrr: {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  ih: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, args, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.App{aq, af, ax}, dst,
       Cg.Cg.args_out.then(Cg.Cg.ctx.arity(ctx), Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}, mo)):
  match mo:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
      +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
        sxp.ref.run(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, aq, af, ax, dst, hk, args, hsp,
          sa, rs, nr2, mra, dpa, cfa, hnta, sb, mrb, dpb, cfb, ueb, ulb, hntb, hmo, hrr, ih, kit,
          st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her, hfr, hroot)

def sxp.ref.a(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  ao: Cg.Cg.ArgsOut,
  har: sxp.AR(nr, Some{ao}),
  ih: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, args, ao),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.App{aq, af, ax}, dst,
       Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao)):
  match ao:
    case Cg.Cg.ArgsOut{+sa, +rs, +nr2, +mra, +dpa, +cfa, +hnta}:
      sxp.ref.c(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, aq, af, ax, dst, hk, args, hsp,
        sa, rs, nr2, mra, dpa, cfa, hnta, Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2), {==}, har, ih, kit)

def sxp.ref.m(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine},
  m: Maybe<&2, Cg.Cg.ArgsOut>,
  har: sxp.AR(nr, m),
  ih: SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, args, m),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.App{aq, af, ax}, dst,
       Cg.Cg.bind_args(m, ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao))):
  match m:
    case None{}:
      Unit{}
    case Some{ao}:
      sxp.ref.a(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, aq, af, ax, dst, hk, args, hsp, ao, har, ih, kit)

# the Ref head: arguments, then Cg.expr.ref_call
def sxp.ref(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +f: Nat, res: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (@+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx))),
  +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.App{aq, af, ax}, dst, Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao))):
  (rec1, r2) = res
  (_, kit) = r2
  sxp.ref.m(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, aq, af, ax, dst, hk, args, hsp,
    Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})),
    sxp.ar.go(f, ctx, env, owned, nr, args),
    rec1(env, owned, nr, Cg.Cg.ETask.args{args}), kit)

# any other head (tail only): head into nr, arguments, then build the apps and return
def sxp.gen(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +f: Nat, res: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (@+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx))),
  +head: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{head, args} : Cg.Cg.Spine}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst,
          Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), oh =>
            Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
              ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa =>
              Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa)))):
  SXPG.sxpg.gen(x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, af, ax, dst, f, res, head, args, hsp)

def sxp.case.app(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.App{aq, af, ax}, dst,
       Cg.Cg.ebr.spine(Cg.Cg.spine(Bk.Term.App{aq, af, ax}), tail,
        hk => +args =>
          Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao)),
        head => +args =>
          Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), oh =>
            Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
              ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa =>
              Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa))))):
  sxp.spine(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.App{aq, af, ax}, dst, Cg.Cg.spine(Bk.Term.App{aq, af, ax}), {==},
    hk => +args => Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao)),
    head => +args => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), oh =>
            Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
              ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa =>
              Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa))),
    SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (@+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx))),
    (rec1, (rec2, kit)),
    +hk => +args => +hsp => r => sxp.ref(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, aq, af, ax, dst, f, r, hk, args, hsp),
    +head => +args => +hsp => r => sxp.gen(x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, af, ax, dst, f, r, head, args, hsp))
