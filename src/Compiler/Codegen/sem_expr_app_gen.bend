# compiler: the App case of Cg.expr with a head that is not a Ref (sxp.gen), prefix sxpg.
# =======================================================================================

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
import ./sem_img_root.bend as SIR
import ./sem_unit_root.bend as UR
import ./sem_expr_main3.bend as S3
import ./sem_bapps.bend as BAPPS
import ./sem_expr_args.bend as SXA

# =============================================================================
# Copies of sem_expr_app helpers (sxp.seq takes a start state st0 apart from the post's st)
# =============================================================================

def sxpg.a.nf(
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
def sxpg.a.nregs(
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
def sxpg.a.fail(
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

def sxpg.seq.f2(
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

def sxpg.seq.f(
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
  sxpg.seq.f2(x, meta, extra, nregs, self_k, ar, nr, rs_out, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, k, s2, Q2, st1, hfa,
    sxpg.a.nf(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, loop_in,
      st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1, hp), k0)

def sxpg.seq.pick(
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
          sxpg.a.fail(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, loop_in,
            st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, k, st1, dst, T, hne0, lift, hp))


def sxpg.seq.t2(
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
      sxpg.seq.pick(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))), tail, x, meta, extra, nregs, self_k, ar, qm, nr, rs_out, dst, ul, loop_in,
        st, os, p_args, rs_caller, sp, fs, env_ts, args, T, bd, k, s2, st1, hfa, hp, lift, k0, {==})))

def sxpg.seq.t(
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
  sxpg.seq.t2(tail, x, meta, extra, nregs, self_k, ar, qm, nr, rs_out, dst, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
    env_ts, args, T, bd, k, s2, st1, harn, hfa,
    sxpg.a.nregs(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1, hp0), lift, k0)

# the arguments (statement sa, post sx.ArgsPost), then s2; the parent's post is an ExprPost with target T
def sxpg.seq(
  cfa: Bool, +tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +rs_out: List<&2, Nat>, +dst: Nat, +cf: Bool, +ul: Bool, +loop_in: Bool,
  +st0: Cr.Cir.State, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>, +T: Bk.Term, +bd: SS.Bound, +k: Nat,
  +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt,
  +hcf: {Bool.not(cfa) || cf == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  lift: SX.sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, SS.BdShrink(bd, k)) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  h1: SS.Exec(x, SS.BdShrink(bd, k), R.Funcs(extra), s1, st0,
    st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1)),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} ->
    SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1,
      st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, ar, s1, s2), st0,
       st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  match cfa:
    case False{}:
      SE.se.exec.seq_if(False{}, x, bd, R.Funcs(extra), ar, s1, s2, st0,
        st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1),
        st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
        MM.mr.exec.shrink(x, bd, k, R.Funcs(extra), s1, st0, st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1), st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1), st1 => q => q, h1),
        +st1 => q1 => sxpg.seq.f(x, meta, extra, nregs, self_k, ar, nr, rs_out, loop_in, st, os, p_args, rs_caller, sp, fs,
          env_ts, args, bd, k, s2, st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
          st1, q1, k0))
    case True{}:
      %Equal.sym(Bool, cf, True{}, hcf) :
        SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(True{}, ar, s1, s2), st0,
          st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, _, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
      SE.se.exec.seq_if(True{}, x, bd, R.Funcs(extra), ar, s1, s2, st0,
        st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1),
        st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
        MM.mr.exec.shrink(x, bd, k, R.Funcs(extra), s1, st0, st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1), st1 => SX.sx.ArgsPost(x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1), st1 => q => q, h1),
        +st1 => q1 => sxpg.seq.t(tail, x, meta, extra, nregs, self_k, ar, qm, nr, rs_out, dst, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
          env_ts, args, T, bd, k, s2, st1, harn, q1, lift,
          (%hcf : @st1:Cr.Cir.State ->
            {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
            {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} ->
            SX.sx.ArgsPost.of(0n, x, meta, nregs, self_k, ar, nr, rs_out, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, SS.BdShrink(bd, k), st1) ->
            SS.Exec(x, bd, R.Funcs(extra), s2, st1,
              st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, _, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2));
          k0)))

# =============================================================================

def sxpg.sp.as(sp: Cg.Cg.Spine) -> List<&2, Cg.Cg.Arg>:
  match sp:
    case Cg.Cg.Spine{_, as}:
      as

def sxpg.sp.hd(sp: Cg.Cg.Spine) -> Bk.Term:
  match sp:
    case Cg.Cg.Spine{h, _}:
      h

def sxpg.lv.fq(q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat,
  +h: {Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d)) == True{} : Bool}) -> {Bool.not(Cg.Cg.free_in(f, d)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q1{}:
      K.bool.and_l(Bool.not(Cg.Cg.free_in(f, d)), Bool.not(Cg.Cg.free_in(x, d)), S3.sx3.not_or(Cg.Cg.free_in(f, d), Cg.Cg.free_in(x, d), h))
    case Bk.Quan.Q2{}:
      K.bool.and_l(Bool.not(Cg.Cg.free_in(f, d)), Bool.not(Cg.Cg.free_in(x, d)), S3.sx3.not_or(Cg.Cg.free_in(f, d), Cg.Cg.free_in(x, d), h))

def sxpg.lv.xq(q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat, +hq: {El.Quan.live(q) == True{} : Bool},
  +h: {Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d)) == True{} : Bool}) -> {Bool.not(Cg.Cg.free_in(x, d)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({Bool.not(Cg.Cg.free_in(x, d)) == True{} : Bool}, hq)
    case Bk.Quan.Q1{}:
      K.bool.and_r(Bool.not(Cg.Cg.free_in(f, d)), Bool.not(Cg.Cg.free_in(x, d)), S3.sx3.not_or(Cg.Cg.free_in(f, d), Cg.Cg.free_in(x, d), h))
    case Bk.Quan.Q2{}:
      K.bool.and_r(Bool.not(Cg.Cg.free_in(f, d)), Bool.not(Cg.Cg.free_in(x, d)), S3.sx3.not_or(Cg.Cg.free_in(f, d), Cg.Cg.free_in(x, d), h))

def sxpg.lv.fa(live: Bool, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat,
  +h: {live || Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d)) == True{} : Bool}) -> {live || Bool.not(Cg.Cg.free_in(f, d)) == True{} : Bool}:
  match live:
    case True{}:
      {==}
    case False{}:
      sxpg.lv.fq(q, f, x, d, h)

def sxpg.lv.xa(live: Bool, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat, +hq: {El.Quan.live(q) == True{} : Bool},
  +h: {live || Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d)) == True{} : Bool}) -> {live || Bool.not(Cg.Cg.free_in(x, d)) == True{} : Bool}:
  match live:
    case True{}:
      {==}
    case False{}:
      sxpg.lv.xq(q, f, x, d, hq, h)

def sxpg.lv.f(es: List<&2, SS.EnvItem>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat,
  +h: {SS.LiveVarsOk(es, Bk.Term.App{q, f, x}, d) == True{} : Bool}) -> {SS.LiveVarsOk(es, f, d) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, rest}:
      +A = live || Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d))
      K.bool.and_i(live || Bool.not(Cg.Cg.free_in(f, d)), SS.LiveVarsOk(rest, f, 1n+d),
        sxpg.lv.fa(live, q, f, x, d, K.bool.and_l(A, SS.LiveVarsOk(rest, Bk.Term.App{q, f, x}, 1n+d), h)),
        sxpg.lv.f(rest, q, f, x, 1n+d, K.bool.and_r(A, SS.LiveVarsOk(rest, Bk.Term.App{q, f, x}, 1n+d), h)))

def sxpg.lv.x(es: List<&2, SS.EnvItem>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +d: Nat, +hq: {El.Quan.live(q) == True{} : Bool},
  +h: {SS.LiveVarsOk(es, Bk.Term.App{q, f, x}, d) == True{} : Bool}) -> {SS.LiveVarsOk(es, x, d) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, rest}:
      +A = live || Bool.not(Cg.Cg.free_in(Bk.Term.App{q, f, x}, d))
      K.bool.and_i(live || Bool.not(Cg.Cg.free_in(x, d)), SS.LiveVarsOk(rest, x, 1n+d),
        sxpg.lv.xa(live, q, f, x, d, hq, K.bool.and_l(A, SS.LiveVarsOk(rest, Bk.Term.App{q, f, x}, 1n+d), h)),
        sxpg.lv.x(rest, q, f, x, 1n+d, hq, K.bool.and_r(A, SS.LiveVarsOk(rest, Bk.Term.App{q, f, x}, 1n+d), h)))


def sxpg.pre.mr(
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
  K.bool.and_i(EP && LE && AG && IM && RM && MO, VF,
    K.bool.and_i(EP && LE && AG && IM && RM, MO,
      K.bool.and_i(EP && LE && AG && IM, RM,
        K.bool.and_i(EP && LE && AG, IM,
          K.bool.and_i(EP && LE, AG,
            K.bool.and_i(EP, LE, SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h), h2),
            SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)),
          SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)),
        SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)),
      SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)),
    SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h))

# the names of a spine's arguments
def sxpg.AR(+nr: Nat, m: Maybe<&2, Cg.Cg.ArgsOut>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.ArgsOut{_, +rs, +nr2, +mr, _, _, _}}:
      {SS.RegsInRange(rs, nr, nr2) && Nat.is_le(nr, nr2) && Nat.is_le(nr2, mr) == True{} : Bool}

def sxpg.rir.lo(rs: List<&2, Nat>, +lo1: Nat, +lo2: Nat, +hi: Nat,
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
        sxpg.rir.lo(rest, lo1, lo2, hi, hle, h2))

def sxpg.ar.cons(+k: Nat, +nr: Nat, o1: Cg.Cg.Out, m2: Maybe<&2, Cg.Cg.ArgsOut>, h2: sxpg.AR(1n+nr, m2)) ->
  sxpg.AR(nr, Cg.Cg.args_out.cons(k, nr, o1, m2)):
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
            sxpg.rir.lo(rs, nr, 1n+nr, nr2, hle, hr)),
          SE.se.nat_le_trans(nr, 1n+nr, nr2, hle, hs)),
        MR.sxm.max_r(nr2, mr1, mr2, hm))

def sxpg.ar.one(mo: Maybe<&2, Cg.Cg.Out>, +k: Nat, +nr: Nat, m2: Maybe<&2, Cg.Cg.ArgsOut>, h2: sxpg.AR(1n+nr, m2)) ->
  sxpg.AR(nr, Cg.Cg.ebr.args_one(mo, o1 => Cg.Cg.args_out.cons(k, nr, o1, m2))):
  match mo:
    case None{}:
      Unit{}
    case Some{o}:
      sxpg.ar.cons(k, nr, o, m2, h2)

def sxpg.ar.go(f: Nat, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, args: List<&2, Cg.Cg.Arg>) ->
  sxpg.AR(nr, Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args}))):
  match f args:
    case 0n _:
      Unit{}
    case 1n+(+g) Nil{}:
      K.bool.and_i(True{} && Nat.is_le(nr, nr), Nat.is_le(nr, nr),
        K.bool.and_i(True{}, Nat.is_le(nr, nr), {==}, SE.se.nat_le_refl(nr)), SE.se.nat_le_refl(nr))
    case 1n+(+g) Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +rest}:
      sxpg.ar.one(Cg.Cg.expr.q0_arg(t, Cg.Cg.ctx.arity(ctx), env, owned, nr, 1n+nr), Cg.Cg.ctx.arity(ctx), nr,
        Cg.Cg.eres.args(Cg.Cg.expr(g, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
        sxpg.ar.go(g, ctx, env, Con{nr, owned}, 1n+nr, rest))
    case 1n+(+g) Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +rest}:
      sxpg.ar.one(Cg.Cg.eres.out(Cg.Cg.expr(g, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})), Cg.Cg.ctx.arity(ctx), nr,
        Cg.Cg.eres.args(Cg.Cg.expr(g, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
        sxpg.ar.go(g, ctx, env, Con{nr, owned}, 1n+nr, rest))
    case 1n+(+g) Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +rest}:
      sxpg.ar.one(Cg.Cg.eres.out(Cg.Cg.expr(g, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})), Cg.Cg.ctx.arity(ctx), nr,
        Cg.Cg.eres.args(Cg.Cg.expr(g, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
        sxpg.ar.go(g, ctx, env, Con{nr, owned}, 1n+nr, rest))

def sxpg.has_lt(rs: List<&2, Nat>, +lo: Nat, +hi: Nat, +r: Nat,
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
      K.bool.or_f(Nat.is_eq(x0, r), K.Has(rest, r), hne, sxpg.has_lt(rest, lo, hi, r, h2, hlt))

# ValArgsOk pairs the lists one to one
def sxpg.fbw(+st: Cr.Cir.State, +st1: Cr.Cir.State, +nr: Nat, +w: Nat, +ws: List<&2, Nat>,
  +h: {SS.FrameBelow(st, st1, nr, ws) == True{} : Bool}) -> {SS.FrameBelow(st, st1, nr, Con{w, ws}) == True{} : Bool}:
  SE.se.op.frame_below_trans(st, st1, st1, nr, nr, ws, Nil{}, Con{w, ws}, SE.se.nat_le_refl(nr),
    K.bool.and_i(SE.se.subset_below(ws, nr, Con{w, ws}), SE.se.subset_below(Nil{}, nr, Con{w, ws}),
      S3.sx3.sub.cons(ws, nr, ws, w, S3.sx3.sub.refl(ws, nr)), {==}), h, SE.se.frame_below.refl(st1, nr, Nil{}))


# =============================================================================
# Small facts
# =============================================================================

# the target of the App task
def sxpg.T(+es: List<&2, SS.EnvItem>, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term) -> Bk.Term:
  Bk.Term.App{aq, El.Term.subst(af, SS.EnvItems.terms(es), 0n), El.Term.subst(ax, SS.EnvItems.terms(es), 0n)}

# the statement after the arguments
def sxpg.SG(+ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +ax: Bk.Term, +rs: List<&2, Nat>, +dst: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(dst, Mc.M.g(nr)), Cg.Cg.build_apps_regs(Con{Cg.Cg.Arg{aq, ax}, Nil{}}, rs, dst), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), owned, dst)])

# the post of the App task
def sxpg.Q(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +cf: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +T: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State) -> Type:
  SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cf, False{}, loop_in,
    st, os, p_args, rs_caller, sp, fs, T, bd, st2)

def sxpg.sub0(c: Nat) -> {Nat.sub(c, 0n) == c : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      {==}

def sxpg.sub1(c: Nat, +m: Nat) -> {Nat.sub(c, Nat.add(1n, m)) == Nat.sub(Nat.sub(c, 1n), m) : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.sub(z, m), p, Nat.sub(p, 0n), Equal.sym(Nat, Nat.sub(p, 0n), p, sxpg.sub0(p)))

# shrinking by 1 + m is shrinking by 1, then by m
def sxpg.bd.eq(bd: SS.Bound, +m: Nat) -> {SS.BdShrink(bd, Nat.add(1n, m)) == SS.BdShrink(SS.BdShrink(bd, 1n), m) : SS.Bound}:
  match bd:
    case SS.Bound.any{}:
      {==}
    case SS.Bound.fin{+n, +s, +cap}:
      Equal.cong(Nat, SS.Bound, z => SS.Bound.fin{n, s, z}, Nat.sub(cap, Nat.add(1n, m)), Nat.sub(Nat.sub(cap, 1n), m), sxpg.sub1(cap, m))

def sxpg.max_le(+a: Nat, +b: Nat, +c: Nat, +ha: {Nat.is_le(a, c) == True{} : Bool}, +hb: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Cg.Cg.nat_max(a, b), c) == True{} : Bool}:
  MR.sxm.case(Nat.is_ge(a, b), {Nat.is_le(Cg.Cg.nat_max(a, b), c) == True{} : Bool},
    +ht => (%Equal.sym(Bool, Nat.is_ge(a, b), True{}, ht) : {Nat.is_le(Bool.pick(Nat, _, a, b), c) == True{} : Bool}; ha),
    +hf => (%Equal.sym(Bool, Nat.is_ge(a, b), False{}, hf) : {Nat.is_le(Bool.pick(Nat, _, a, b), c) == True{} : Bool}; hb))

def sxpg.hcf(cfa: Bool, cfh: Bool) -> {Bool.not(cfa) || (cfh || (cfa || False{})) == True{} : Bool}:
  match cfa:
    case False{}:
      {==}
    case True{}:
      match cfh:
        case False{}:
          {==}
        case True{}:
          {==}

# =============================================================================
# The spine of App{aq, af, ax} with one argument has head af
# =============================================================================

def sxpg.Two(l: List<&2, Cg.Cg.Arg>) -> Bool:
  match l:
    case Nil{}:
      False{}
    case Con{_, r}:
      match r:
        case Nil{}:
          False{}
        case Con{_, _}:
          True{}

def sxpg.two(t: Bk.Term, +a: Cg.Cg.Arg, +b: Cg.Cg.Arg, +r: List<&2, Cg.Cg.Arg>) ->
  {sxpg.Two(sxpg.sp.as(Cg.Cg.spine.go(t, Con{a, Con{b, r}}))) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x0}:
      sxpg.two(f, Cg.Cg.Arg{q, x0}, a, Con{b, r})
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+x0, +T0}:
      {==}
    case Bk.Term.Let{+q, +v, +b}:
      {==}
    case Bk.Term.Typ{+q}:
      {==}
    case Bk.Term.Min{+a0, +b0}:
      {==}
    case Bk.Term.All{+q, +A0, +B0}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      {==}
    case Bk.Term.Sig{+q, +A0, +B0}:
      {==}
    case Bk.Term.Tup{+q, +a0, +b0}:
      {==}
    case Bk.Term.Prj{+h}:
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a0, +b0, +T0}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      {==}

def sxpg.two_ne(l: List<&2, Cg.Cg.Arg>, +h: {sxpg.Two(l) == True{} : Bool}) ->
  {Nat.is_eq(List.length(&2, Cg.Cg.Arg, l), 1n) == False{} : Bool}:
  match l:
    case Nil{}:
      MR.sxm.ff({Nat.is_eq(List.length(&2, Cg.Cg.Arg, Nil{}), 1n) == False{} : Bool}, h)
    case Con{+a, r}:
      match r:
        case Nil{}:
          MR.sxm.ff({Nat.is_eq(List.length(&2, Cg.Cg.Arg, Con{a, Nil{}}), 1n) == False{} : Bool}, h)
        case Con{+b, +r2}:
          {==}

def sxpg.sh.nb(+t: Bk.Term, +a: Cg.Cg.Arg, +hd: Bk.Term, +as: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.Spine{t, Con{a, Nil{}}} == Cg.Cg.Spine{hd, as} : Cg.Cg.Spine}) ->
  {hd == t : Bk.Term} & {as == Con{a, Nil{}} : List<&2, Cg.Cg.Arg>}:
  (Equal.sym(Bk.Term, t, hd, Equal.cong(Cg.Cg.Spine, Bk.Term, s => sxpg.sp.hd(s), Cg.Cg.Spine{t, Con{a, Nil{}}}, Cg.Cg.Spine{hd, as}, hsp)),
   Equal.sym(List<&2, Cg.Cg.Arg>, Con{a, Nil{}}, as, Equal.cong(Cg.Cg.Spine, List<&2, Cg.Cg.Arg>, s => sxpg.sp.as(s), Cg.Cg.Spine{t, Con{a, Nil{}}}, Cg.Cg.Spine{hd, as}, hsp)))

def sxpg.sh(t: Bk.Term, +a: Cg.Cg.Arg, +hd: Bk.Term, +as: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine.go(t, Con{a, Nil{}}) == Cg.Cg.Spine{hd, as} : Cg.Cg.Spine},
  +hc: {Nat.is_eq(List.length(&2, Cg.Cg.Arg, as), 1n) == True{} : Bool}) ->
  {hd == t : Bk.Term} & {as == Con{a, Nil{}} : List<&2, Cg.Cg.Arg>}:
  match t:
    case Bk.Term.App{+q, +f, +x0}:
      +e1 : {sxpg.sp.as(Cg.Cg.spine.go(f, Con{Cg.Cg.Arg{q, x0}, Con{a, Nil{}}})) == as : List<&2, Cg.Cg.Arg>} =
        Equal.cong(Cg.Cg.Spine, List<&2, Cg.Cg.Arg>, s => sxpg.sp.as(s), Cg.Cg.spine.go(f, Con{Cg.Cg.Arg{q, x0}, Con{a, Nil{}}}), Cg.Cg.Spine{hd, as}, hsp)
      +h2 : {sxpg.Two(as) == True{} : Bool} =
        %e1 : {sxpg.Two(_) == True{} : Bool};
        sxpg.two(f, Cg.Cg.Arg{q, x0}, a, Nil{})
      MR.sxm.ff({hd == Bk.Term.App{q, f, x0} : Bk.Term} & {as == Con{a, Nil{}} : List<&2, Cg.Cg.Arg>},
        Equal.trans(Bool, False{}, Nat.is_eq(List.length(&2, Cg.Cg.Arg, as), 1n), True{},
          Equal.sym(Bool, Nat.is_eq(List.length(&2, Cg.Cg.Arg, as), 1n), False{}, sxpg.two_ne(as, h2)), hc))
    case Bk.Term.Var{+i}:
      sxpg.sh.nb(Bk.Term.Var{i}, a, hd, as, hsp)
    case Bk.Term.Ref{+k}:
      sxpg.sh.nb(Bk.Term.Ref{k}, a, hd, as, hsp)
    case Bk.Term.Ann{+x0, +T0}:
      sxpg.sh.nb(Bk.Term.Ann{x0, T0}, a, hd, as, hsp)
    case Bk.Term.Let{+q, +v, +b}:
      sxpg.sh.nb(Bk.Term.Let{q, v, b}, a, hd, as, hsp)
    case Bk.Term.Typ{+q}:
      sxpg.sh.nb(Bk.Term.Typ{q}, a, hd, as, hsp)
    case Bk.Term.Min{+a0, +b0}:
      sxpg.sh.nb(Bk.Term.Min{a0, b0}, a, hd, as, hsp)
    case Bk.Term.All{+q, +A0, +B0}:
      sxpg.sh.nb(Bk.Term.All{q, A0, B0}, a, hd, as, hsp)
    case Bk.Term.Lam{+q, +f}:
      sxpg.sh.nb(Bk.Term.Lam{q, f}, a, hd, as, hsp)
    case Bk.Term.Sig{+q, +A0, +B0}:
      sxpg.sh.nb(Bk.Term.Sig{q, A0, B0}, a, hd, as, hsp)
    case Bk.Term.Tup{+q, +a0, +b0}:
      sxpg.sh.nb(Bk.Term.Tup{q, a0, b0}, a, hd, as, hsp)
    case Bk.Term.Prj{+h}:
      sxpg.sh.nb(Bk.Term.Prj{h}, a, hd, as, hsp)
    case Bk.Term.Enu{+ks}:
      sxpg.sh.nb(Bk.Term.Enu{ks}, a, hd, as, hsp)
    case Bk.Term.Lab{+k}:
      sxpg.sh.nb(Bk.Term.Lab{k}, a, hd, as, hsp)
    case Bk.Term.Mat{+k, +h, +m}:
      sxpg.sh.nb(Bk.Term.Mat{k, h, m}, a, hd, as, hsp)
    case Bk.Term.Efq{}:
      sxpg.sh.nb(Bk.Term.Efq{}, a, hd, as, hsp)
    case Bk.Term.Eql{+a0, +b0, +T0}:
      sxpg.sh.nb(Bk.Term.Eql{a0, b0, T0}, a, hd, as, hsp)
    case Bk.Term.Rfl{}:
      sxpg.sh.nb(Bk.Term.Rfl{}, a, hd, as, hsp)
    case Bk.Term.Rwt{+e, +P, +f}:
      sxpg.sh.nb(Bk.Term.Rwt{e, P, f}, a, hd, as, hsp)

# =============================================================================
# The one live argument
# =============================================================================

def sxpg.alv(aq: Bk.Quan, +hl: {El.Quan.live(aq) == True{} : Bool}, +es: List<&2, SS.EnvItem>, +ax: Bk.Term,
  +h: {SS.LiveVarsOk(es, ax, 0n) == True{} : Bool}) -> {SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{aq, ax}, Nil{}}) == True{} : Bool}:
  match aq:
    case Bk.Quan.Q0{}:
      MR.sxm.ff({SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, ax}, Nil{}}) == True{} : Bool}, hl)
    case Bk.Quan.Q1{}:
      K.bool.and_i(SS.LiveVarsOk(es, ax, 0n), True{}, h, {==})
    case Bk.Quan.Q2{}:
      K.bool.and_i(SS.LiveVarsOk(es, ax, 0n), True{}, h, {==})

def sxpg.tbr(aq: Bk.Quan, +hl: {El.Quan.live(aq) == True{} : Bool}, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +ax: Bk.Term,
  +bd: SS.Bound, tb: SS.TermBound(ds, El.Term.subst(ax, ets, 0n), bd)) -> SX.sx.ArgsTB(ds, ets, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, bd):
  match aq:
    case Bk.Quan.Q0{}:
      MR.sxm.ff(SX.sx.ArgsTB(ds, ets, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, ax}, Nil{}}, bd), hl)
    case Bk.Quan.Q1{}:
      (tb, Unit{})
    case Bk.Quan.Q2{}:
      (tb, Unit{})

def sxpg.F1(+ds: List<&2, Bk.Def>, +aq: Bk.Quan, +ax: Bk.Term, +r2: List<&2, El.Arg>, +h: Bk.Term) -> Bool:
  SS.ValArgsOk(ds, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, r2) && Nat.is_eq(List.length(&2, El.Arg, r2), 1n) && SE.PrefixNoStep(ds, r2, h)

def sxpg.oneq(q: Bk.Quan, r2: List<&2, El.Arg>, +hl: {El.Quan.live(q) == True{} : Bool}, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>,
  +ax: Bk.Term, +bd: SS.Bound, +h: Bk.Term,
  hr: SS.ArgsSteps(ds, ets, Con{Cg.Cg.Arg{q, ax}, Nil{}}, r2, bd), -R: Type,
  k: @+fx:{sxpg.F1(ds, q, ax, r2, h) == True{} : Bool} -> SS.ArgsSteps(ds, ets, Con{Cg.Cg.Arg{q, ax}, Nil{}}, r2, bd) -> R) -> R:
  match q r2:
    case Bk.Quan.Q0{} _:
      MR.sxm.ff(R, hl)
    case Bk.Quan.Q1{} Nil{}:
      Empty.absurd(R, hr)
    case Bk.Quan.Q1{} Con{El.Arg{+q3, +v}, Nil{}}:
      (+hb, rest) = hr
      +A = C.Quan.is_eq(Bk.Quan.Q1{}, q3)
      +hA = K.bool.and_l(A, True{}, K.bool.and_l(A && True{}, El.Eval.vals(ds, v, False{}), hb))
      +hv = K.bool.and_r(A && True{}, El.Eval.vals(ds, v, False{}), hb)
      k(K.bool.and_i(SS.ValArgsOk(ds, Con{Cg.Cg.Arg{Bk.Quan.Q1{}, ax}, Nil{}}, Con{El.Arg{q3, v}, Nil{}}) && True{}, True{},
         K.bool.and_i(SS.ValArgsOk(ds, Con{Cg.Cg.Arg{Bk.Quan.Q1{}, ax}, Nil{}}, Con{El.Arg{q3, v}, Nil{}}), True{},
           K.bool.and_i(A && El.Eval.vals(ds, v, False{}), True{}, K.bool.and_i(A, El.Eval.vals(ds, v, False{}), hA, hv), {==}), {==}), {==}),
       (hb, rest))
    case Bk.Quan.Q1{} Con{El.Arg{+q3, +v}, Con{+a4, +r4}}:
      (_, rest) = hr
      (_, e) = rest
      Empty.absurd(R, e)
    case Bk.Quan.Q2{} Nil{}:
      Empty.absurd(R, hr)
    case Bk.Quan.Q2{} Con{El.Arg{+q3, +v}, Nil{}}:
      (+hb, rest) = hr
      +A = C.Quan.is_eq(Bk.Quan.Q2{}, q3)
      +hA = K.bool.and_l(A, True{}, K.bool.and_l(A && True{}, El.Eval.vals(ds, v, False{}), hb))
      +hv = K.bool.and_r(A && True{}, El.Eval.vals(ds, v, False{}), hb)
      k(K.bool.and_i(SS.ValArgsOk(ds, Con{Cg.Cg.Arg{Bk.Quan.Q2{}, ax}, Nil{}}, Con{El.Arg{q3, v}, Nil{}}) && True{}, True{},
         K.bool.and_i(SS.ValArgsOk(ds, Con{Cg.Cg.Arg{Bk.Quan.Q2{}, ax}, Nil{}}, Con{El.Arg{q3, v}, Nil{}}), True{},
           K.bool.and_i(A && El.Eval.vals(ds, v, False{}), True{}, K.bool.and_i(A, El.Eval.vals(ds, v, False{}), hA, hv), {==}), {==}), {==}),
       (hb, rest))
    case Bk.Quan.Q2{} Con{El.Arg{+q3, +v}, Con{+a4, +r4}}:
      (_, rest) = hr
      (_, e) = rest
      Empty.absurd(R, e)

# a stuck argument (the head first) makes the App stuck
def sxpg.lift2(aq: Bk.Quan, +hl: {El.Quan.live(aq) == True{} : Bool}, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +Th: Bk.Term, +ax: Bk.Term,
  +bd: SS.Bound, +v: Bk.Term, +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}, +k: Nat,
  +hk: {El.Eval.steps(k, ds, Th) == Some{v} : Maybe<Bk.Term>},
  h: SX.sx.ArgsStuck(ds, ets, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, bd)) ->
  SS.Eval.stuck(ds, Bk.Term.App{aq, Th, El.Term.subst(ax, ets, 0n)}):
  match aq:
    case Bk.Quan.Q0{}:
      MR.sxm.ff(SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q0{}, Th, El.Term.subst(ax, ets, 0n)}), hl)
    case Bk.Quan.Q1{}:
      match h:
        case Inl{s}:
          SE.se.eval_stuck.of_steps0(ds, Bk.Term.App{Bk.Quan.Q1{}, Th, El.Term.subst(ax, ets, 0n)}, Bk.Term.App{Bk.Quan.Q1{}, v, El.Term.subst(ax, ets, 0n)},
            (k, SE.se.steps.app_f(k, ds, Bk.Quan.Q1{}, Th, v, El.Term.subst(ax, ets, 0n), hk)),
            SE.se.stuck.app_x(ds, Bk.Quan.Q1{}, v, El.Term.subst(ax, ets, 0n), hv, {==}, s))
        case Inr{p}:
          (_, p1) = p
          (_, p2) = p1
          (_, e) = p2
          Empty.absurd(SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q1{}, Th, El.Term.subst(ax, ets, 0n)}), e)
    case Bk.Quan.Q2{}:
      match h:
        case Inl{s}:
          SE.se.eval_stuck.of_steps0(ds, Bk.Term.App{Bk.Quan.Q2{}, Th, El.Term.subst(ax, ets, 0n)}, Bk.Term.App{Bk.Quan.Q2{}, v, El.Term.subst(ax, ets, 0n)},
            (k, SE.se.steps.app_f(k, ds, Bk.Quan.Q2{}, Th, v, El.Term.subst(ax, ets, 0n), hk)),
            SE.se.stuck.app_x(ds, Bk.Quan.Q2{}, v, El.Term.subst(ax, ets, 0n), hv, {==}, s))
        case Inr{p}:
          (_, p1) = p
          (_, p2) = p1
          (_, e) = p2
          Empty.absurd(SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q2{}, Th, El.Term.subst(ax, ets, 0n)}), e)

def sxpg.lift(aq: Bk.Quan, +hl: {El.Quan.live(aq) == True{} : Bool}, +ds: List<&2, Bk.Def>, +ets: List<&2, Bk.Term>, +af: Bk.Term, +ax: Bk.Term,
  +bd: SS.Bound,
  h: SX.sx.ArgsStuck(ds, ets, Con{Cg.Cg.Arg{Bk.Quan.Q1{}, af}, Con{Cg.Cg.Arg{aq, ax}, Nil{}}}, bd)) ->
  SS.Eval.stuck(ds, Bk.Term.App{aq, El.Term.subst(af, ets, 0n), El.Term.subst(ax, ets, 0n)}):
  match h:
    case Inl{s}:
      SE.se.stuck.app_f(ds, aq, El.Term.subst(af, ets, 0n), El.Term.subst(ax, ets, 0n), s)
    case Inr{p}:
      (+v, p1) = p
      (+hv, p2) = p1
      (s0, rest) = p2
      SE.se.steps0.with_steps(ds, El.Term.subst(af, ets, 0n), v, bd, s0, SS.Eval.stuck(ds, Bk.Term.App{aq, El.Term.subst(af, ets, 0n), El.Term.subst(ax, ets, 0n)}),
        +k => +hk => sxpg.lift2(aq, hl, ds, ets, El.Term.subst(af, ets, 0n), ax, bd, v, hv, k, hk, rest))

# =============================================================================
# After the arguments: build the apps and return (se.op.build_apps_ret)
# =============================================================================

def sxpg.fin3(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +nr: Nat,
  +aq: Bk.Quan, +hl: {El.Quan.live(aq) == True{} : Bool}, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +MRT: Nat,
  +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +cfh: Bool, +cfa: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hDF: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmra: {Nat.is_le(mra, nregs) == True{} : Bool},
  +har: {SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  tb1: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tb2: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  tb3: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tb4: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kop: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx),
  +st2: Cr.Cir.State,
  +hfa02: {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
  +L2: List<&2, U32>, +q2: Bk.Quan, +vh: Bk.Term, +r2: List<&2, El.Arg>,
  +hb: {Nat.is_eq(List.length(&2, Nat, Con{nr, rs}), List.length(&2, El.Arg, Con{El.Arg{q2, vh}, r2})) &&
    SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st2, Con{nr, rs}, Con{El.Arg{q2, vh}, r2}), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st2, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st2, L2, SS.BdShrink(bd, 1n)) == True{} : Bool},
  +hq2: {C.Quan.is_eq(Bk.Quan.Q1{}, q2) && El.Quan.live(Bk.Quan.Q1{}) && El.Eval.vals(Hp.Cx.ds(x), vh, False{}) == True{} : Bool},
  +k: Nat,
  +hk: {El.Eval.steps(k, Hp.Cx.ds(x), El.Term.subst(af, SS.EnvItems.terms(es), 0n)) == Some{vh} : Maybe<Bk.Term>},
  +fx: {sxpg.F1(Hp.Cx.ds(x), aq, ax, r2, vh) == True{} : Bool},
  hr2: SS.ArgsSteps(Hp.Cx.ds(x), SS.EnvItems.terms(es), Con{Cg.Cg.Arg{aq, ax}, Nil{}}, r2, SS.BdShrink(bd, 1n)),
  +hkA: {SS.Kept(st, st2, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), sxpg.SG(ctx, owned, nr, aq, ax, rs, dst), st2,
       st3 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st3)):
  (ko, kp) = kop
  +ds : List<&2, Bk.Def> = Hp.Cx.ds(x)
  +ar = Cg.Cg.ctx.arity(ctx)
  +ets : List<&2, Bk.Term> = SS.EnvItems.terms(es)
  +Th : Bk.Term = El.Term.subst(af, ets, 0n)
  +Tx : Bk.Term = El.Term.subst(ax, ets, 0n)
  +T : Bk.Term = Bk.Term.App{aq, Th, Tx}
  +bd1 : SS.Bound = SS.BdShrink(bd, 1n)
  +hvh = K.bool.and_r(C.Quan.is_eq(Bk.Quan.Q1{}, q2) && El.Quan.live(Bk.Quan.Q1{}), El.Eval.vals(ds, vh, False{}), hq2)
  +V = SS.ValArgsOk(ds, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, r2)
  +E1 = Nat.is_eq(List.length(&2, El.Arg, r2), 1n)
  +P1 = SE.PrefixNoStep(ds, r2, vh)
  +hVE = K.bool.and_l(V && E1, P1, fx)
  +hPfx = K.bool.and_r(V && E1, P1, fx)
  +hV = K.bool.and_l(V, E1, hVE)
  +hE = K.bool.and_r(V, E1, hVE)
  +BA = Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, r2))
  +RTS0 : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.ArgsRts(st2, Con{nr, rs}, Con{El.Arg{q2, vh}, r2}), SX.sx.Roots(st, os, p_args, rs_caller))
  +BC = SS.CgH(x, meta, nregs, st2, L2, RTS0, sp, fs, [])
  +BF = SS.FrameBelow(st, st2, nr, SS.Scratch(ar))
  +BM = SS.MemOk(x, st, st2, L2, bd1)
  +hABC = K.bool.and_l(BA && BC && BF, BM, hb)
  +hM = K.bool.and_r(BA && BC && BF, BM, hb)
  +hAB = K.bool.and_l(BA && BC, BF, hABC)
  +hF = K.bool.and_r(BA && BC, BF, hABC)
  +hA = K.bool.and_l(BA, BC, hAB)
  +hB = K.bool.and_r(BA, BC, hAB)
  +e1 = K.nat.is_eq_ok(List.length(&2, El.Arg, r2), 1n, hE)
  +hrs1 : {Nat.is_eq(List.length(&2, Nat, rs), 1n) == True{} : Bool} =
    %e1 : {Nat.is_eq(List.length(&2, Nat, rs), _) == True{} : Bool};
    hA
  +hone = K.bool.and_i(Nat.is_eq(List.length(&2, Cg.Cg.Arg, Con{Cg.Cg.Arg{aq, ax}, Nil{}}), 1n) && Nat.is_eq(List.length(&2, Nat, rs), 1n), V,
    K.bool.and_i(Nat.is_eq(List.length(&2, Cg.Cg.Arg, Con{Cg.Cg.Arg{aq, ax}, Nil{}}), 1n), Nat.is_eq(List.length(&2, Nat, rs), 1n), {==}, hrs1), hV)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +har0 = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrl = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos0 = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, SE.se.ctx.qmask(ctx), 0n),
    SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +hplen : {Nat.is_le(List.length(&2, El.Arg, p_args), ar) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpl)) :
      {Nat.is_le(_, ar) == True{} : Bool};
    SE.se.nat_le_refl(ar)
  +hdne = SX.sx.df.ne(ar, nr, dst, es, os, hDF)
  +hdlt = SX.sx.df.lt(ar, nr, dst, es, os, hDF)
  +hdos = SX.sx.df.os(ar, nr, dst, es, os, hDF)
  +eR : {SX.sx.Roots(st2, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>} =
    S3.sx3.fr.roots(ar, nr, dst, st, st2, os, p_args, rs_caller, sxpg.fbw(st, st2, nr, dst, SS.Scratch(ar), hF), hdne, har0, hos0, hdos, hplen)
  +hcgh1 : {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st2, Con{nr, rs}, Con{El.Arg{q2, vh}, r2}), SX.sx.Roots(st2, os, p_args, rs_caller)), sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(st2, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), eR) :
      {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st2, Con{nr, rs}, Con{El.Arg{q2, vh}, r2}), _), sp, fs, []) == True{} : Bool};
    hB
  +hn2 = SE.se.op.cgh_nregs(x, meta, nregs, st2, L2, RTS0, sp, fs, hB)
  +hlt = SE.se.nat_lt_via(nr, nregs, Lg.St.nregs(st2), SE.se.nat_lt_of_succ_le(nr, nregs, h1n), hn2)
  +hm02 = MM.mr.mem.wk(x, st, st2, L2, bd, 1n, hM)
  +hmem = SE.se.mem_ok_self(x, st, st2, L2, bd, hm02)
  +ep02 = SX.sx.prts.eq(st, st2, ar, nr, p_args, sxpg.fbw(st, st2, nr, nr, SS.Scratch(ar), hF), hpl, har0)
  +hrA = K.bool.and_l(SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2), Nat.is_le(nr2, mra), har)
  +hnr2 = K.bool.and_r(SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2), Nat.is_le(nr2, mra), har)
  +hrir = K.bool.and_l(SS.RegsInRange(rs, 1n+nr, nr2), Nat.is_le(1n+nr, nr2), hrA)
  +hn2r = SE.se.nat_le_trans(nr2, mra, nregs, hnr2, hmra)
  +hrir3 = sxpg.rir.lo(rs, Cg.Cg.r.first(ar), 1n+nr, nregs, SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, 1n+nr, har0, S3.sx3.le_s(nr)),
    SE.se.regs_in_range_weaken(rs, 1n+nr, nr2, nregs, hn2r, hrir))
  +hregs = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nregs), SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs),
    K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), dst), Nat.is_lt(dst, nregs), hdne, SE.se.nat_lt_via(dst, nr, nregs, hdlt, hnrl)), hrir3)
  +hdrs = sxpg.has_lt(rs, 1n+nr, nr2, dst, hrir, SE.se.nat_lt_via(dst, nr, 1n+nr, hdlt, S3.sx3.le_s(nr)))
  +hvm2 = SX.sx.vm.frame(x, meta, st, st2, hfa02, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP))
  hroom = XR.xr.bd_room.mem(x, st, st2, L, L2, Bk.Term.App{aq, af, ax}, bd, 1n, her,
    XR.xr.sz.n1(Nat.add(Nat.mul(4n, Pg.Term.size(ax)), Nat.mul(4n, Pg.Term.size(af))), Nat.mul(4n, Pg.Term.size(Bk.Term.App{aq, af, ax})),
      XR.xr.sz.two(1n, Pg.Term.size(af), Pg.Term.size(ax), XR.xr.le14())), hM)
  +AV : Bk.Term = Bk.Term.App{aq, vh, Tx}
  s1a = SE.se.steps0.of_steps(ds, T, AV, bd, (k, SE.se.steps.app_f(k, ds, aq, Th, vh, Tx, hk)), tb1)
  s1b = SE.se.steps0.of_steps(ds, T, AV, bd, (k, SE.se.steps.app_f(k, ds, aq, Th, vh, Tx, hk)), tb2)
  tbAp = SE.se.termbound.step0(ds, T, AV, bd, tb3, s1a)
  eva = SE.se.spine.eval_args(ds, ets, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, r2, vh, bd, hPfx, Inl{hvh},
    PM.pm.asteps(ds, ets, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, r2, bd, 1n, hr2), tbAp)
  hs = SE.se.spine.combine_live(ds, T, AV, El.Term.spine(r2, vh), bd, s1b, tb4, eva)
  lawE = SE.se.op.build_apps_ret(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), False{}, loop_in, dst, Mc.M.g(nr), vh,
    Con{Cg.Cg.Arg{aq, ax}, Nil{}}, rs, r2, T, st2, L2, os, p_args, rs_caller, sp, fs, bd,
    (Lg.St.reg(st2, nr), (Lg.reg.some(st2, nr, hlt), hcgh1)),
    hs, hmem, hone, hregs, hdos, hdrs, hpl, SE.se.owned_ok.weaken(ar, nr, nregs, os, hnrl, hos0),
    hroom, SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, ko), SX.sx.kit.decs(ar, x, meta, extra, m0, ctx, kp),
    SX.sx.vm.mp(x, meta, st2, hvm2), SX.sx.vm.rm(x, meta, st2, hvm2), SX.sx.vm.ic(x, meta, st2, hvm2))
  SE.se.exec.wk(x, bd, R.Funcs(extra), sxpg.SG(ctx, owned, nr, aq, ax, rs, dst), st2,
    st3 => SS.TailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), False{}, loop_in, st2, p_args, rs_caller, sp, fs, T, bd, st3),
    st3 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st3),
    +st3 => tp => SE.se.finish_val.tail_compose(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), False{}, loop_in, st, st2, L2, p_args, rs_caller, sp, fs, T, bd,
      hfa02, SE.se.kept.app_r(st, st2, SS.ParamRts(st, p_args), rs_caller, SE.se.kept.app_r(st, st2, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), hkA)),
      SX.sx.ep.rc(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hm02, ep02, st3, tp),
    (%ho : SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.g(nr)), Cg.Cg.build_apps_regs(Con{Cg.Cg.Arg{aq, ax}, Nil{}}, rs, dst), Cg.Cg.ret_eval(ar, _, dst)]), st2,
        st3 => SS.TailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), False{}, loop_in, st2, p_args, rs_caller, sp, fs, T, bd, st3));
      lawE))

def sxpg.fin2(vargs: List<&2, El.Arg>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +nr: Nat,
  +aq: Bk.Quan, +hl: {El.Quan.live(aq) == True{} : Bool}, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +MRT: Nat,
  +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +cfh: Bool, +cfa: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hDF: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmra: {Nat.is_le(mra, nregs) == True{} : Bool},
  +har: {SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  tb1: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tb2: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  tb3: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tb4: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx),
  +st2: Cr.Cir.State,
  +hfa02: {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
  +L2: List<&2, U32>,
  +hb: {Nat.is_eq(List.length(&2, Nat, Con{nr, rs}), List.length(&2, El.Arg, vargs)) &&
    SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ArgsRts(st2, Con{nr, rs}, vargs), SX.sx.Roots(st, os, p_args, rs_caller)), sp, fs, []) &&
    SS.FrameBelow(st, st2, nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))) && SS.MemOk(x, st, st2, L2, SS.BdShrink(bd, 1n)) == True{} : Bool},
  hst: SS.ArgsSteps(Hp.Cx.ds(x), SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q1{}, af}, Con{Cg.Cg.Arg{aq, ax}, Nil{}}}, vargs, SS.BdShrink(bd, 1n)),
  +hkA: {SS.Kept(st, st2, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), sxpg.SG(ctx, owned, nr, aq, ax, rs, dst), st2,
       st3 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st3)):
  match vargs:
    case Nil{}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), sxpg.SG(ctx, owned, nr, aq, ax, rs, dst), st2,
       st3 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st3)), hst)
    case Con{El.Arg{+q2, +vh}, +r2}:
      (+hq2, hp) = hst
      (sH, hr) = hp
      +ds : List<&2, Bk.Def> = Hp.Cx.ds(x)
      +ets : List<&2, Bk.Term> = SS.EnvItems.terms(es)
      +bd1 : SS.Bound = SS.BdShrink(bd, 1n)
      SE.se.steps0.with_steps(ds, El.Term.subst(af, ets, 0n), vh, bd1, sH, SS.Exec(x, bd, R.Funcs(extra), sxpg.SG(ctx, owned, nr, aq, ax, rs, dst), st2,
       st3 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st3)),
        +k => +hk => sxpg.oneq(aq, r2, hl, ds, ets, ax, bd1, vh, hr, SS.Exec(x, bd, R.Funcs(extra), sxpg.SG(ctx, owned, nr, aq, ax, rs, dst), st2,
       st3 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st3)),
          +fx => hr2 => sxpg.fin3(x, meta, extra, nregs, m0, ctx, owned, nr, aq, hl, af, ax, dst, MRT, rs, nr2, mra, cfh, cfa,
    st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, ho, hP, hDF, h1n, hmra, har, tb1, tb2, tb3, tb4, her,
            SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx, kit(Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)))),
            st2, hfa02, L2, q2, vh, r2, hb, hq2, k, hk, fx, hr2, hkA)))

def sxpg.fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +nr: Nat,
  +aq: Bk.Quan, +hl: {El.Quan.live(aq) == True{} : Bool}, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +MRT: Nat,
  +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +cfh: Bool, +cfa: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hDF: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmra: {Nat.is_le(mra, nregs) == True{} : Bool},
  +har: {SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  tb1: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tb2: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  tb3: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tb4: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  her: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx),
  +st2: Cr.Cir.State,
  +hfa02: {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
  ap: SX.sx.ArgsPost.of(0n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Con{nr, rs}, cfa, loop_in, st, os, p_args, rs_caller, sp, fs,
    SS.EnvItems.terms(es), Con{Cg.Cg.Arg{Bk.Quan.Q1{}, af}, Con{Cg.Cg.Arg{aq, ax}, Nil{}}}, SS.BdShrink(bd, 1n), st2)
) -> SS.Exec(x, bd, R.Funcs(extra), sxpg.SG(ctx, owned, nr, aq, ax, rs, dst), st2,
       st3 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st3)):
  (+L2, p1) = ap
  (vargs, p2) = p1
  (+hb, p3) = p2
  (hst, hkA) = p3
  sxpg.fin2(vargs, x, meta, extra, nregs, m0, ctx, owned, nr, aq, hl, af, ax, dst, MRT, rs, nr2, mra, cfh, cfa,
    st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, ho, hP, hDF, h1n, hmra, har, tb1, tb2, tb3, tb4, her, kit, st2, hfa02, L2, hb, hst, hkA)

# =============================================================================
# The head fails
# =============================================================================

def sxpg.fl(cfh: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +cfa: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +aq: Bk.Quan, +Th: Bk.Term, +Tx: Bk.Term, +bd: SS.Bound, +KH: Nat) ->
  Bool.pick(Type, cfh,
    @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, Th, SS.BdShrink(bd, KH), st1) ->
    sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.App{aq, Th, Tx}, bd, st1), Unit):
  match cfh:
    case False{}:
      Unit{}
    case True{}:
      +st1 => +hfa => +hne => h =>
        SX.sx.fail.post(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), 1n+nr, nr, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, Th, Bk.Term.App{aq, Th, Tx}, bd, st1, hfa, hne,
          s => SE.se.stuck.app_f(Hp.Cx.ds(x), aq, Th, Tx, s),
          PM.pm.ntp.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, True{}, loop_in,
            st, os, p_args, rs_caller, sp, fs, Th, bd, KH, st1, h))

# =============================================================================
# After the head: the arguments, then build and return
# =============================================================================

def sxpg.k0b(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +aq: Bk.Quan, +hl: {El.Quan.live(aq) == True{} : Bool}, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +MRT: Nat,
  +mrh: Nat, +cfh: Bool, +sa: Cr.Cir.Stmt, +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +dpa: U32, +cfa: Bool, +hnta: Bool,
  ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hDF: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +hNa: {SE.ExprNamesOk(Hp.Cx.ks(x), af) == True{} : Bool},
  +hNx: {SE.ExprNamesOk(Hp.Cx.ks(x), ax) == True{} : Bool},
  +hLa: {SS.LiveVarsOk(es, af, 0n) == True{} : Bool},
  +hLx: {SS.LiveVarsOk(es, ax, 0n) == True{} : Bool},
  +hm1: {Nat.is_le(1n+nr, mrh) == True{} : Bool},
  +hmrh: {Nat.is_le(mrh, nregs) == True{} : Bool},
  +hmra: {Nat.is_le(mra, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +har: {SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  tB: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tC: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tE: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  tF1: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tF2: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tF3: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tF4: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  eK: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd), eF: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hH3: SS.ERoom(L, af, SS.BdShrink(bd, Nat.add(1n, Nat.mul(4n, Pg.Term.size(ax))))),
  hrB: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx),
  +st1: Cr.Cir.State,
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +L1: List<&2, U32>, +v1: Bk.Term,
  +hbS: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) &&
    SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) &&
    SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.add(1n, Nat.mul(4n, Pg.Term.size(ax))))) == True{} : Bool},
  +hk1: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +k: Nat,
  +hk: {El.Eval.steps(k, Hp.Cx.ds(x), El.Term.subst(af, SS.EnvItems.terms(es), 0n)) == Some{v1} : Maybe<Bk.Term>}
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sxpg.SG(ctx, owned, nr, aq, ax, rs, dst)), st1,
       st2 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st2)):
  +ds : List<&2, Bk.Def> = Hp.Cx.ds(x)
  +ar = Cg.Cg.ctx.arity(ctx)
  +ets : List<&2, Bk.Term> = SS.EnvItems.terms(es)
  +Th : Bk.Term = El.Term.subst(af, ets, 0n)
  +Tx : Bk.Term = El.Term.subst(ax, ets, 0n)
  +T : Bk.Term = Bk.Term.App{aq, Th, Tx}
  +E : Bk.Term = Bk.Term.App{aq, af, ax}
  +M = Nat.mul(4n, Pg.Term.size(ax))
  +KH = Nat.add(1n, M)
  +bd1 : SS.Bound = SS.BdShrink(bd, 1n)
  +ARGS2 : List<&2, Cg.Cg.Arg> = Con{Cg.Cg.Arg{Bk.Quan.Q1{}, af}, Con{Cg.Cg.Arg{aq, ax}, Nil{}}}
  +R0 : List<&2, Hp.Rt> = SX.sx.Roots(st, os, p_args, rs_caller)
  +R1 : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, R0}
  +CG1 = SS.CgH(x, meta, nregs, st1, L1, R1, sp, fs, [])
  +FR1 = SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(ar)})
  +VV = El.Eval.vals(ds, v1, False{})
  +MS = SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, KH))
  +hmS = K.bool.and_r(CG1 && FR1 && VV, MS, hbS)
  +hCFV = K.bool.and_l(CG1 && FR1 && VV, MS, hbS)
  +hmS1 : {SS.MemOk(x, st, st1, L1, SS.BdShrink(bd1, M)) == True{} : Bool} =
    %sxpg.bd.eq(bd, M) : {SS.MemOk(x, st, st1, L1, _) == True{} : Bool};
    hmS
  +hD = MM.mr.mem.wk(x, st, st1, L1, bd1, M, hmS1)
  +hb = K.bool.and_i(CG1 && FR1 && VV, SS.MemOk(x, st, st1, L1, bd1), hCFV, hD)
  +hVV = K.bool.and_r(CG1 && FR1, VV, hCFV)
  +hFR1 = K.bool.and_r(CG1, FR1, K.bool.and_l(CG1 && FR1, VV, hCFV))
  +hCG1 = K.bool.and_l(CG1, FR1, K.bool.and_l(CG1 && FR1, VV, hCFV))
  +AV1 : Bk.Term = Bk.Term.App{aq, v1, Tx}
  s0 = SE.se.steps0.of_steps(ds, Th, v1, bd1, (k, hk), MM.mr.tb.shrink(ds, Th, bd, 1n, SE.se.tb.app_f(ds, aq, Th, Tx, bd, tE)))
  sT = SE.se.steps0.of_steps(ds, T, AV1, bd1, (k, SE.se.steps.app_f(k, ds, aq, Th, v1, Tx, hk)), MM.mr.tb.shrink(ds, T, bd, 1n, tB))
  tbAp = SE.se.termbound.step0(ds, T, AV1, bd1, MM.mr.tb.shrink(ds, T, bd, 1n, tC), sT)
  tbr = sxpg.tbr(aq, hl, ds, ets, ax, bd1, SE.se.tb.app_x(ds, aq, v1, Tx, bd1, hVV, hl, tbAp))
  herR = PM.pm.eroom.next(x, st, st1, L, L1, E, ax, bd, KH, 1n, eK,
    XR.xr.sz.k1(KH, Nat.mul(4n, Pg.Term.size(af)), Nat.mul(4n, Pg.Term.size(E)), XR.xr.sz.two(1n, Pg.Term.size(af), Pg.Term.size(ax), XR.xr.le14())),
    hmS, N.le_refl(KH))
  +mr12 = Cg.Cg.nat_max(mrh, mra)
  +hpm = sxpg.pre.mr(x, meta, nregs, m0, ctx, nr, MRT, mr12, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP, sxpg.max_le(mrh, mra, nregs, hmrh, hmra))
  herP = PM.pm.eroom.wk(L, af, bd1, M, (%sxpg.bd.eq(bd, M) : SS.ERoom(L, af, _); hH3))
  +hpS = SX.sx.pre.shrink(x, meta, nregs, m0, ctx, nr, mr12, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, 1n, af, hpm, herP)
  +PA = SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr12, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd1)
  +NA = SE.ArgsNamesOk(Hp.Cx.ks(x), ARGS2)
  +LA = SE.ArgsLiveVarsOk(es, ARGS2)
  +hpreA = K.bool.and_i(PA && NA, LA,
    K.bool.and_i(PA, NA, hpS,
      K.bool.and_i(SE.ExprNamesOk(Hp.Cx.ks(x), af), SE.ExprNamesOk(Hp.Cx.ks(x), ax) && True{}, hNa,
        K.bool.and_i(SE.ExprNamesOk(Hp.Cx.ks(x), ax), True{}, hNx, {==}))),
    K.bool.and_i(SS.LiveVarsOk(es, af, 0n), SE.ArgsLiveVarsOk(es, Con{Cg.Cg.Arg{aq, ax}, Nil{}}), hLa, sxpg.alv(aq, hl, es, ax, hLx)))
  +LUU : U32 = Mc.I.lab(Mc.N.unit())
  +LTU : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
  +hU = K.bool.and_r(Hp.V.img(x, Lg.St.cells(st1), LUU), SS.V.held.at(x, meta, st1, LUU, 0n, LTU),
    K.bool.and_l(Hp.V.img(x, Lg.St.cells(st1), LUU) && SS.V.held.at(x, meta, st1, LUU, 0n, LTU),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), LUU), x, st1, L1),
      UR.ur.unit(x, meta, nregs, st1, L1, R1, sp, fs, hCG1)))
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hvm = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  hrB2 = SX.sx.er.dup(es, st1, R1, x, meta,
    SE.se.env_rooted.cons(es, st1, Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, R0, x, meta,
      SE.se.env_rooted.kept(es, x, meta, nregs, st, st1, L, nr, Con{nr, SS.Scratch(ar)}, R0, sp, fs,
        SX.sx.vm.mp(x, meta, st, hvm), SX.sx.vm.rm(x, meta, st1, SX.sx.vm.frame(x, meta, st, st1, hfa01, hvm)),
        SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
        S3.sx3.fr.weak1(st, st1, nr, Con{nr, SS.Scratch(ar)}, hFR1),
        S3.sx3.env_disj(es, x, meta, ar, nr, st, L, nr, SE.se.nat_le_refl(nr), hfirst, henv),
        S3.sx3.env_lt(es, x, meta, ar, nr, st, L, hfirst, henv), hk1, hU,
        K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01), hrB)))
  hA1 = SXA.sxa.k1(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Quan.Q1{}, {==}, af, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, mrh, False{}, sa, rs, nr2, mra, dpa, cfa, hnta,
    ih2, st, L, es, os, p_args, rs_caller, sp, fs, bd1, loop_in, he, ho, hpreA, hm1, tbr, st1, hfa01, L1, v1, hb, hk1, s0, herR, hrB2)
  sxpg.seq(cfa, True{}, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), nr, Con{nr, rs}, dst, cfh || (cfa || False{}), False{}, loop_in,
    st1, st, os, p_args, rs_caller, sp, fs, ets, ARGS2, T, bd, 1n, sa, sxpg.SG(ctx, owned, nr, aq, ax, rs, dst),
    sxpg.hcf(cfa, cfh), harn,
    h => sxpg.lift(aq, hl, ds, ets, af, ax, bd1, h),
    hA1,
    +st2 => +hfa02 => +hz => ap =>
      sxpg.fin(x, meta, extra, nregs, m0, ctx, owned, nr, aq, hl, af, ax, dst, MRT, rs, nr2, mra, cfh, cfa,
        st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, ho, hP, hDF, h1n, hmra, har, tF1, tF2, tF3, tF4, eF, kit, st2, hfa02, ap))

def sxpg.k0(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +aq: Bk.Quan, +hl: {El.Quan.live(aq) == True{} : Bool}, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +MRT: Nat,
  +mrh: Nat, +cfh: Bool, +sa: Cr.Cir.Stmt, +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +dpa: U32, +cfa: Bool, +hnta: Bool,
  ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hP: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hDF: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +hNa: {SE.ExprNamesOk(Hp.Cx.ks(x), af) == True{} : Bool},
  +hNx: {SE.ExprNamesOk(Hp.Cx.ks(x), ax) == True{} : Bool},
  +hLa: {SS.LiveVarsOk(es, af, 0n) == True{} : Bool},
  +hLx: {SS.LiveVarsOk(es, ax, 0n) == True{} : Bool},
  +hm1: {Nat.is_le(1n+nr, mrh) == True{} : Bool},
  +hmrh: {Nat.is_le(mrh, nregs) == True{} : Bool},
  +hmra: {Nat.is_le(mra, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +har: {SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  tB: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tC: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tE: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  tF1: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tF2: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tF3: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd), tF4: SS.TermBound(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  eK: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd), eF: SS.ERoom(L, Bk.Term.App{aq, af, ax}, bd),
  hH3: SS.ERoom(L, af, SS.BdShrink(bd, Nat.add(1n, Nat.mul(4n, Pg.Term.size(ax))))),
  hrB: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx),
  +st1: Cr.Cir.State,
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  of0: SS.NonTailPost.of(0n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, cfh, loop_in, st, os, p_args, rs_caller, sp, fs,
    El.Term.subst(af, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.add(1n, Nat.mul(4n, Pg.Term.size(ax)))), st1)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sxpg.SG(ctx, owned, nr, aq, ax, rs, dst)), st1,
       st2 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st2)):
  (+L1, p1) = of0
  (+v1, p2) = p1
  (hbSr, p3) = p2
  (hsS, hk1r) = p3
  SE.se.steps0.with_steps(Hp.Cx.ds(x), El.Term.subst(af, SS.EnvItems.terms(es), 0n), v1, SS.BdShrink(bd, Nat.add(1n, Nat.mul(4n, Pg.Term.size(ax)))), hsS,
    SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sxpg.SG(ctx, owned, nr, aq, ax, rs, dst)), st1,
       st2 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st2)),
    +k => +hk => sxpg.k0b(x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, hl, af, ax, dst, MRT, mrh, cfh, sa, rs, nr2, mra, dpa, cfa, hnta, ih2, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hP, hDF, hNa, hNx, hLa, hLx, hm1, hmrh, hmra, h1n, har, harn, tB, tC, tE, tF1, tF2, tF3, tF4, eK, eF, hH3, hrB, kit, st1, hfa01, L1, v1, hbSr, hk1r, k, hk))


# =============================================================================
# The body of the case: copies of the facts, the head, then the rest
# =============================================================================

def sxpg.TB8(+ds: List<&2, Bk.Def>, +t: Bk.Term, bd: SS.Bound) -> Type:
  SS.TermBound(ds, t, bd) & (SS.TermBound(ds, t, bd) & (SS.TermBound(ds, t, bd) & (SS.TermBound(ds, t, bd) & (SS.TermBound(ds, t, bd) & (SS.TermBound(ds, t, bd) & (SS.TermBound(ds, t, bd) & SS.TermBound(ds, t, bd)))))))

def sxpg.tb8(+ds: List<&2, Bk.Def>, +t: Bk.Term, +bd: SS.Bound, tb: SS.TermBound(ds, t, bd)) -> sxpg.TB8(ds, t, bd):
  SE.se.termbound.with_dup(ds, t, bd, tb, sxpg.TB8(ds, t, bd), a => b =>
    SE.se.termbound.with_dup(ds, t, bd, a, sxpg.TB8(ds, t, bd), a1 => a2 =>
      SE.se.termbound.with_dup(ds, t, bd, b, sxpg.TB8(ds, t, bd), b1 => b2 =>
        SE.se.termbound.with_dup(ds, t, bd, a1, sxpg.TB8(ds, t, bd), c1 => c2 =>
          SE.se.termbound.with_dup(ds, t, bd, a2, sxpg.TB8(ds, t, bd), c3 => c4 =>
            SE.se.termbound.with_dup(ds, t, bd, b1, sxpg.TB8(ds, t, bd), c5 => c6 =>
              SE.se.termbound.with_dup(ds, t, bd, b2, sxpg.TB8(ds, t, bd), c7 => c8 =>
                (c1, (c2, (c3, (c4, (c5, (c6, (c7, c8))))))))))))))

# two ERooms of e, three of its child c under BdShrink(bd, k)
def sxpg.ER5(+L: List<&2, U32>, +e: Bk.Term, +c: Bk.Term, bd: SS.Bound, +k: Nat) -> Type:
  SS.ERoom(L, e, bd) & (SS.ERoom(L, e, bd) & (SS.ERoom(L, c, SS.BdShrink(bd, k)) & (SS.ERoom(L, c, SS.BdShrink(bd, k)) & SS.ERoom(L, c, SS.BdShrink(bd, k)))))

def sxpg.er5(+L: List<&2, U32>, +e: Bk.Term, +c: Bk.Term, bd: SS.Bound, +k: Nat, h: SS.ERoom(L, e, bd),
  hk: N.Le(Nat.add(k, Nat.mul(4n, Pg.Term.size(c))), Nat.mul(4n, Pg.Term.size(e)))) -> sxpg.ER5(L, e, c, bd, k):
  match bd h:
    case SS.Bound.any{} _:
      (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))
    case SS.Bound.fin{+n, +s, +cap} h0:
      +e0 : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(e))), cap) == True{} : Bool} = h0
      +c0 : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(c))), Nat.sub(cap, k)) == True{} : Bool} =
        PM.pm.eroom.child(L, e, c, SS.Bound.fin{n, s, cap}, k, e0, hk)
      (e0, (e0, (c0, (c0, c0))))

def sxpg.run(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat,
  +hl: {El.Quan.live(aq) == True{} : Bool},
  +sh: Cr.Cir.Stmt, +mrh: Nat, +dph: U32, +cfh: Bool, +ueh: Bool, +ulh: Bool, +hnth: Bool, +sa: Cr.Cir.Stmt, +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +dpa: U32, +cfa: Bool, +hnta: Bool,
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, af, nr, Cg.Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth}),
  ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}),
  +hm1: {Nat.is_le(1n+nr, mrh) == True{} : Bool},
  +har: {SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrh, Cg.Cg.nat_max(mra, Cg.Cg.nat_max(nr2, 1n+dst))), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.App{aq, af, ax}) && SS.LiveVarsOk(es, Bk.Term.App{aq, af, ax}, 0n) == True{} : Bool},
  t8: sxpg.TB8(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd),
  ers: sxpg.ER5(L, Bk.Term.App{aq, af, ax}, af, bd, Nat.add(1n, Nat.mul(4n, Pg.Term.size(ax)))),
  hrs: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) & SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfh, Cg.Cg.ctx.arity(ctx), sh, Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sxpg.SG(ctx, owned, nr, aq, ax, rs, dst))), st,
       st2 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st2)):
  (tA, r1) = t8
  (tB, r2) = r1
  (tC, r3) = r2
  (tE, r4) = r3
  (tF1, r5) = r4
  (tF2, r6) = r5
  (tF3, tF4) = r6
  (eK, q1) = ers
  (eF, q2) = q1
  (hH1, q3) = q2
  (hH2, hH3) = q3
  (hrA, hrB) = hrs
  +ds : List<&2, Bk.Def> = Hp.Cx.ds(x)
  +ar = Cg.Cg.ctx.arity(ctx)
  +ets : List<&2, Bk.Term> = SS.EnvItems.terms(es)
  +Th : Bk.Term = El.Term.subst(af, ets, 0n)
  +Tx : Bk.Term = El.Term.subst(ax, ets, 0n)
  +KH = Nat.add(1n, Nat.mul(4n, Pg.Term.size(ax)))
  +MRT = Cg.Cg.nat_max(mrh, Cg.Cg.nat_max(mra, Cg.Cg.nat_max(nr2, 1n+dst)))
  +PP = SX.sx.Pre(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +DF = SE.DstFresh(ar, nr, dst, es, os)
  +NM = SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.App{aq, af, ax})
  +LV = SS.LiveVarsOk(es, Bk.Term.App{aq, af, ax}, 0n)
  +h3 = K.bool.and_l(PP && DF && NM, LV, hpre)
  +hLV = K.bool.and_r(PP && DF && NM, LV, hpre)
  +h2 = K.bool.and_l(PP && DF, NM, h3)
  +hNM = K.bool.and_r(PP && DF, NM, h3)
  +hP = K.bool.and_l(PP, DF, h2)
  +hDF = K.bool.and_r(PP, DF, h2)
  +hNa = K.bool.and_l(SE.ExprNamesOk(Hp.Cx.ks(x), af), SE.ExprNamesOk(Hp.Cx.ks(x), ax), hNM)
  +hNx = K.bool.and_r(SE.ExprNamesOk(Hp.Cx.ks(x), af), SE.ExprNamesOk(Hp.Cx.ks(x), ax), hNM)
  +hLa = sxpg.lv.f(es, aq, af, ax, 0n, hLV)
  +hLx = sxpg.lv.x(es, aq, af, ax, 0n, hl, hLV)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hmx = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, MRT, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP)
  +hmrh = MR.sxm.le_trans(mrh, MRT, nregs, MR.sxm.max_l(mrh, mrh, Cg.Cg.nat_max(mra, Cg.Cg.nat_max(nr2, 1n+dst)), MR.sxm.le_refl(mrh)), hmx)
  +hmra = MR.sxm.le_trans(mra, MRT, nregs, MR.sxm.max_r(mra, mrh, Cg.Cg.nat_max(mra, Cg.Cg.nat_max(nr2, 1n+dst)),
    MR.sxm.max_l(mra, mra, Cg.Cg.nat_max(nr2, 1n+dst), MR.sxm.le_refl(mra))), hmx)
  +h1n = MR.sxm.le_trans(1n+nr, mrh, nregs, hm1, hmrh)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrl = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harn = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, nregs, hfirst, hnrl)
  +hvp = SXA.sxa.vpre(x, meta, nregs, m0, ctx, nr, MRT, mrh, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, af, hP, hNa, hLa, hmrh, h1n)
  +hvpS = SX.sx.pre4.shrink(x, meta, nregs, m0, ctx, 1n+nr, mrh, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, KH, af,
    SE.DstFresh(ar, 1n+nr, nr, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), af), SS.LiveVarsOk(es, af, 0n), hvp, hH1)
  XR.xr.seq.gs(cfh, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), ar, 1n+nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, Th, bd, KH,
    sh, Cg.Cg.seq_if(cfa, ar, sa, sxpg.SG(ctx, owned, nr, aq, ax, rs, dst)),
    st2 => sxpg.Q(x, meta, nregs, ctx, nr, dst, cfh || (cfa || False{}), loop_in, st, os, p_args, rs_caller, sp, fs, sxpg.T(es, aq, af, ax), bd, st2),
    harn,
    ih1(st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, KH), loop_in, Unit{}, he, ho, hvpS,
      MM.mr.tb.shrink(ds, Th, bd, KH, SE.se.tb.app_f(ds, aq, Th, Tx, bd, tA)), hH2, hrA),
    +st1 => +hfa01 => of0 => sxpg.k0(x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, hl, af, ax, dst, MRT, mrh, cfh, sa, rs, nr2, mra, dpa, cfa, hnta,
      ih2, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hP, hDF, hNa, hNx, hLa, hLx, hm1, hmrh, hmra, h1n, har, harn,
      tB, tC, tE, tF1, tF2, tF3, tF4, eK, eF, hH3, hrB, kit, st1, hfa01, of0),
    sxpg.fl(cfh, x, meta, nregs, ctx, nr, dst, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, aq, Th, Tx, bd, KH))

def sxpg.core(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat,
  +hl: {El.Quan.live(aq) == True{} : Bool},
  +sh: Cr.Cir.Stmt, +mrh: Nat, +dph: U32, +cfh: Bool, +ueh: Bool, +ulh: Bool, +hnth: Bool, +sa: Cr.Cir.Stmt, +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +dpa: U32, +cfa: Bool, +hnta: Bool,
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, af, nr, Cg.Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth}),
  ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}),
  +hm1: {Nat.is_le(1n+nr, mrh) == True{} : Bool},
  +har: {SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst, Cg.Cg.Out{Cg.Cg.seq_if(cfh, Cg.Cg.ctx.arity(ctx), sh, Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, Mc.M.do([Mc.M.set(dst, Mc.M.g(nr)), Cg.Cg.build_apps_regs(Con{Cg.Cg.Arg{aq, ax}, Nil{}}, rs, dst), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), owned, dst)]))), Cg.Cg.nat_max(mrh, Cg.Cg.nat_max(mra, Cg.Cg.nat_max(nr2, 1n+dst))), U32.max(dph, U32.max(dpa, 0)), cfh || (cfa || False{}), True{}, False{}, hnth || (hnta || False{})}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
    sxpg.run(x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, af, ax, dst, hl, sh, mrh, dph, cfh, ueh, ulh, hnth, sa, rs, nr2, mra, dpa, cfa, hnta, ih1, ih2, hm1, har, kit, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre,
      sxpg.tb8(Hp.Cx.ds(x), sxpg.T(es, aq, af, ax), bd, tb),
      sxpg.er5(L, Bk.Term.App{aq, af, ax}, af, bd, Nat.add(1n, Nat.mul(4n, Pg.Term.size(ax))), her, XR.xr.sz.two(1n, Pg.Term.size(af), Pg.Term.size(ax), XR.xr.le14())),
      SX.sx.er.dup(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta, hroot))

# the shape of the spine: the head is af, the arguments are [aq ax]
def sxpg.l5(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +head: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{head, args} : Cg.Cg.Spine},
  +sh: Cr.Cir.Stmt, +mrh: Nat, +dph: U32, +cfh: Bool, +ueh: Bool, +ulh: Bool, +hnth: Bool, +sa: Cr.Cir.Stmt, +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +dpa: U32, +cfa: Bool, +hnta: Bool,
  ep: {head == af : Bk.Term} & {args == Con{Cg.Cg.Arg{aq, ax}, Nil{}} : List<&2, Cg.Cg.Arg>},
  +hcl: {Cg.Cg.args_all_live(args) == True{} : Bool},
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, head, nr, Cg.Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth}),
  ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, args, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}),
  +hm1: {Nat.is_le(1n+nr, mrh) == True{} : Bool},
  +har: {SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst, Cg.Cg.Out{Cg.Cg.seq_if(cfh, Cg.Cg.ctx.arity(ctx), sh, Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, Mc.M.do([Mc.M.set(dst, Mc.M.g(nr)), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), owned, dst)]))), Cg.Cg.nat_max(mrh, Cg.Cg.nat_max(mra, Cg.Cg.nat_max(nr2, 1n+dst))), U32.max(dph, U32.max(dpa, 0)), cfh || (cfa || False{}), True{}, False{}, hnth || (hnta || False{})}):
  (+eh, +ea) = ep
  +hla : {Cg.Cg.args_all_live(Con{Cg.Cg.Arg{aq, ax}, Nil{}}) == True{} : Bool} =
    %ea : {Cg.Cg.args_all_live(_) == True{} : Bool}
    hcl
  +hl = K.bool.and_l(El.Quan.live(aq), True{}, hla)
  %Equal.sym(List<&2, Cg.Cg.Arg>, args, Con{Cg.Cg.Arg{aq, ax}, Nil{}}, ea) : SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst, Cg.Cg.Out{Cg.Cg.seq_if(cfh, Cg.Cg.ctx.arity(ctx), sh, Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, Mc.M.do([Mc.M.set(dst, Mc.M.g(nr)), Cg.Cg.build_apps_regs(_, rs, dst), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), owned, dst)]))), Cg.Cg.nat_max(mrh, Cg.Cg.nat_max(mra, Cg.Cg.nat_max(nr2, 1n+dst))), U32.max(dph, U32.max(dpa, 0)), cfh || (cfa || False{}), True{}, False{}, hnth || (hnta || False{})})
  sxpg.core(x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, af, ax, dst, hl, sh, mrh, dph, cfh, ueh, ulh, hnth, sa, rs, nr2, mra, dpa, cfa, hnta,
    (%eh : SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, _, nr, Cg.Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth}); ih1),
    (%ea : SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, _, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}); ih2),
    hm1, har, kit)

def sxpg.l4(c: Bool,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +head: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{head, args} : Cg.Cg.Spine},
  +sh: Cr.Cir.Stmt, +mrh: Nat, +dph: U32, +cfh: Bool, +ueh: Bool, +ulh: Bool, +hnth: Bool, +sa: Cr.Cir.Stmt, +rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, +dpa: U32, +cfa: Bool, +hnta: Bool,
  +hc: {Cg.Cg.args_all_live(args) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) == c : Bool},
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, head, nr, Cg.Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth}),
  ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, args, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}),
  +hm1: {Nat.is_le(1n+nr, mrh) == True{} : Bool},
  +har: {SS.RegsInRange(rs, 1n+nr, nr2) && Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst,
       Cg.Cg.bind_out(Mc.Img.maybe_if(Cg.Cg.Out, c, _ => Cg.Cg.args_out.then(Cg.Cg.ctx.arity(ctx), Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}, Some{Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.g(nr)), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), owned, dst)]), Cg.Cg.nat_max(nr2, 1n+dst), 0, False{}, True{}, False{}, False{}}}), _ => None{}), oa => Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), Cg.Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth}, oa))):
  match c:
    case False{}:
      Unit{}
    case True{}:
      +hcl = K.bool.and_l(Cg.Cg.args_all_live(args), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), hc)
      +hc1 = K.bool.and_r(Cg.Cg.args_all_live(args), Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), hc)
      sxpg.l5(x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, af, ax, dst, head, args, hsp, sh, mrh, dph, cfh, ueh, ulh, hnth, sa, rs, nr2, mra, dpa, cfa, hnta, sxpg.sh(af, Cg.Cg.Arg{aq, ax}, head, args, hsp, hc1), hcl, ih1, ih2, hm1, har, kit)

def sxpg.l3(ao: Cg.Cg.ArgsOut,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +head: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{head, args} : Cg.Cg.Spine},
  +sh: Cr.Cir.Stmt, +mrh: Nat, +dph: U32, +cfh: Bool, +ueh: Bool, +ulh: Bool, +hnth: Bool,
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, head, nr, Cg.Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth}),
  ih2: SX.sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, args, ao),
  har: sxpg.AR(1n+nr, Some{ao}),
  +hm1: {Nat.is_le(1n+nr, mrh) == True{} : Bool},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst,
       Cg.Cg.bind_out(Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao), oa => Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), Cg.Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth}, oa))):
  match ao:
    case Cg.Cg.ArgsOut{+sa, +rs, +nr2, +mra, +dpa, +cfa, +hnta}:
      sxpg.l4(Cg.Cg.args_all_live(args) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n), x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, af, ax, dst, head, args, hsp, sh, mrh, dph, cfh, ueh, ulh, hnth, sa, rs, nr2, mra, dpa, cfa, hnta, {==}, ih1, ih2, hm1, har, kit)

def sxpg.l2(m2: Maybe<&2, Cg.Cg.ArgsOut>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +head: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{head, args} : Cg.Cg.Spine},
  +sh: Cr.Cir.Stmt, +mrh: Nat, +dph: U32, +cfh: Bool, +ueh: Bool, +ulh: Bool, +hnth: Bool,
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, head, nr, Cg.Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth}),
  ih2: SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, args, m2),
  har: sxpg.AR(1n+nr, m2),
  +hm1: {Nat.is_le(1n+nr, mrh) == True{} : Bool},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst,
       Cg.Cg.bind_out(Cg.Cg.bind_args(m2, ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa => Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), Cg.Cg.Out{sh, mrh, dph, cfh, ueh, ulh, hnth}, oa))):
  match m2:
    case None{}:
      Unit{}
    case Some{ao}:
      sxpg.l3(ao, x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, af, ax, dst, head, args, hsp, sh, mrh, dph, cfh, ueh, ulh, hnth, ih1, ih2, har, hm1, kit)

def sxpg.l1b(o1: Cg.Cg.Out,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +head: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{head, args} : Cg.Cg.Spine},
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, head, nr, o1),
  hm1: MR.sxm.MrE(1n+nr, Some{o1}),
  m2: Maybe<&2, Cg.Cg.ArgsOut>,
  ih2: SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, args, m2),
  har: sxpg.AR(1n+nr, m2),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst,
       Cg.Cg.bind_out(Cg.Cg.bind_args(m2, ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa => Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), o1, oa))):
  match o1:
    case Cg.Cg.Out{+sh, +mrh, +dph, +cfh, +ueh, +ulh, +hnth}:
      sxpg.l2(m2, x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, af, ax, dst, head, args, hsp, sh, mrh, dph, cfh, ueh, ulh, hnth, ih1, ih2, har, hm1, kit)

def sxpg.l1(m1: Maybe<&2, Cg.Cg.Out>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +head: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{head, args} : Cg.Cg.Spine},
  ih1: SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, head, nr, m1),
  hm1: MR.sxm.MrE(1n+nr, m1),
  m2: Maybe<&2, Cg.Cg.ArgsOut>,
  ih2: SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 1n+nr, args, m2),
  har: sxpg.AR(1n+nr, m2),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst,
       Cg.Cg.bind_out(m1, oh => Cg.Cg.bind_out(Cg.Cg.bind_args(m2, ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa => Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa)))):
  match m1:
    case None{}:
      Unit{}
    case Some{o1}:
      sxpg.l1b(o1, x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, af, ax, dst, head, args, hsp, ih1, hm1, m2, ih2, har, kit)

def sxpg.gen(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +f: Nat, res: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx) & (@+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx))),
  +head: Bk.Term, +args: List<&2, Cg.Cg.Arg>,
  +hsp: {Cg.Cg.spine(Bk.Term.App{aq, af, ax}) == Cg.Cg.Spine{head, args} : Cg.Cg.Spine}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.App{aq, af, ax}, dst,
          Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), oh =>
            Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
              ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa =>
              Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa)))):
  (rec1, r2) = res
  (rec2, kit) = r2
  sxpg.l1(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})),
    x, meta, extra, nregs, m0, ctx, env, owned, nr, aq, af, ax, dst, head, args, hsp,
    rec1(env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr}),
    MR.sxm.main(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr}),
    Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
    rec2(env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args}),
    sxpg.ar.go(f, ctx, env, Con{nr, owned}, 1n+nr, args), kit)
