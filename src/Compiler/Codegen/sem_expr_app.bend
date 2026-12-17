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
) -> SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2):
  match code_n h:
    case 0n h0:
      h0
    case 1n he:
      Empty.absurd(SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2), he)
    case 2n Tuple{+L1, hb}:
      K.bool.ff(SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2),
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
      K.bool.ff(SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2),
        K.bool.and_l(False{}, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
          K.bool.and_l(False{} && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
            SS.CgH(x, meta, nregs, st2, L1, rs_caller, sp, fs, []),
            K.bool.and_l(False{} && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
              SS.CgH(x, meta, nregs, st2, L1, rs_caller, sp, fs, []), SS.MemOk(x, st, st2, L1, bd), hb))))
    case 4n Tuple{+L1, hb}:
      K.bool.ff(SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2),
        K.bool.and_l(False{}, Bool.not(loop_in),
          K.bool.and_l(False{} && Bool.not(loop_in), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
            K.bool.and_l(False{} && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
              SS.CgH(x, meta, nregs, st2, L1, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
              K.bool.and_l(False{} && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
                SS.CgH(x, meta, nregs, st2, L1, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
                SS.MemOk(x, st, st2, L1, bd), hb)))))
    case 5n+p he:
      Empty.absurd(SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2), he)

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
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +bd: SS.Bound, +st2: Cr.Cir.State,
  +dst: Nat, +T: Bk.Term,
  +hne0: {Nat.is_eq(code_n, 0n) == False{} : Bool},
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, bd) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  h: SX.sx.ArgsPost.of(code_n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2)
) -> SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  match code_n h:
    case 0n _:
      K.bool.tf(SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2), hne0)
    case 1n he:
      he
    case 2n h2:
      h2
    case 3n h3:
      (+L1, p1) = h3
      (+hb, hs) = p1
      (L1, (hb, lift(hs)))
    case 4n h4:
      h4
    case 5n+p he:
      he

def sxp.seq.f(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +bd: SS.Bound,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  q1: SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2)
) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2):
  (+hfa, hp) = q1
  k0(st1, hfa, sxp.a.nf(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, loop_in,
    st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1, hp))

def sxp.seq.pick(
  b: Bool, tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +rs_out: List<&2, Nat>, +dst: Nat, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +T: Bk.Term, +bd: SS.Bound,
  +s2: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  hp: SX.sx.ArgsPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in,
    st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1),
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, bd) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1,
      st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
) -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == b : Bool} ->
     Bool.pick(Type, b, SS.Exec(x, bd, R.Funcs(extra), s2, st1,
       st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)),
       SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)):
  match b:
    case True{}:
      +hz => k0(st1, hfa,
        (%SE.se.u32_to_nat_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hz) :
          SX.sx.ArgsPost.of(_, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1);
          hp))
    case False{}:
      +hnz =>
        +hne0 = SE.se.u32_to_nat_ne_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hnz)
        SX.sx.fail.post(tail, x, meta, nregs, self_k, ar, qm, nr, dst, nr, dst, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
          T, T, bd, st1, hfa, hne0, h => h,
          sxp.a.fail(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, loop_in,
            st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1, dst, T, hne0, lift, hp))


def sxp.seq.t2(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +rs_out: List<&2, Nat>, +dst: Nat, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +T: Bk.Term, +bd: SS.Bound,
  +s2: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  pair: {Nat.is_le(nregs, Lg.St.nregs(st1)) == True{} : Bool} &
    SX.sx.ArgsPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1),
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, bd) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1) ->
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
        st, os, p_args, rs_caller, sp, fs, env_ts, args, T, bd, s2, st1, hfa, hp, lift, k0, {==})))

def sxp.seq.t(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +rs_out: List<&2, Nat>, +dst: Nat, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +T: Bk.Term, +bd: SS.Bound,
  +s2: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  q1: SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1),
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, bd) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1,
      st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(ar)) == Some{v} : Maybe<&2, U32>} &
       Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), s2, st1,
         st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)),
         SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)):
  (+hfa, hp0) = q1
  sxp.seq.t2(tail, x, meta, extra, nregs, self_k, ar, qm, nr, rs_out, dst, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
    env_ts, args, T, bd, s2, st1, harn, hfa,
    sxp.a.nregs(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1, hp0), lift, k0)

# the arguments (statement sa, post sx.ArgsPost), then s2; the parent's post is an ExprPost with target T
def sxp.seq(
  cfa: Bool, +tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +rs_out: List<&2, Nat>, +dst: Nat, +cf: Bool, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +T: Bk.Term, +bd: SS.Bound,
  +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt,
  +hcf: {Bool.not(cfa) || cf == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, bd) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  h1: SS.Exec(x, bd, R.Funcs(extra), s1, st,
    st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1)),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1,
      st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, ar, s1, s2), st,
       st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  match cfa:
    case False{}:
      SE.se.exec.seq_if(False{}, x, bd, R.Funcs(extra), ar, s1, s2, st,
        st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1),
        st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
        h1,
        +st1 => q1 => sxp.seq.f(x, meta, extra, nregs, self_k, ar, nr, rs_out, loop_in, st, os, p_args, rs_caller, sp, fs,
          env_ts, args, bd, s2, st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
          st1, q1, k0))
    case True{}:
      %Equal.sym(Bool, cf, True{}, hcf) :
        SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(True{}, ar, s1, s2), st,
          st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, _, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
      SE.se.exec.seq_if(True{}, x, bd, R.Funcs(extra), ar, s1, s2, st,
        st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1),
        st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
        h1,
        +st1 => q1 => sxp.seq.t(tail, x, meta, extra, nregs, self_k, ar, qm, nr, rs_out, dst, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
          env_ts, args, T, bd, s2, st1, harn, q1, lift,
          (%hcf : @st1:Cr.Cir.State ->
            {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
            SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st1) ->
            SS.Exec(x, bd, R.Funcs(extra), s2, st1,
              st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, _, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2));
          k0)))

# the Ref head: arguments, then Cg.expr.ref_call
def sxp.ref(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +f: Nat, res: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (@+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx))),
  +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{Bk.Term.Ref{hk}, args} : Cg.Cg.Spine}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.App{aq, af, ax}, dst, Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao))):
  ?TODO

# any other head (tail only): head into nr, arguments, then build the apps and return
def sxp.gen(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +f: Nat, res: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (@+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx))),
  +head: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{head, args} : Cg.Cg.Spine}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst,
          Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), oh =>
            Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
              ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa =>
              Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa)))):
  ?TODO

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
