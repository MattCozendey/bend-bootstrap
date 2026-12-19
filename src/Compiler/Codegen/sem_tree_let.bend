# tree Let node and the App seq branch (tlet.*): a non-tail value into nr, then the child tree
# ==============================================================================================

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
import ./sem_expr_top.bend as SXT
import ./sem_post_mono.bend as PM
import ./sem_expr_room.bend as XR
import ./sem_expr_mr.bend as MR
import ./sem_tree_eval.bend as STE
import ./sem_tree_exit.bend as STX
import ./sem_tree_g5s.bend as SG
import ./sem_tree_main.bend as STM
import ./sem_bit_root.bend as SBR
import ./sem_tree_ann.bend as TANN
import ./sem_tree_g2.bend as G2
import ./sem_tree_g4.bend as G4
import ./sem_mem_room.bend as MRM
import ./sem_vm.bend as VM
import ./sem_tree_mk.bend as TMK
import ../Machine/prims/impl.bend as PrI

# =============================================================================
# 1. TreePost from the child's state back to the node's state
# =============================================================================

def tlet.tp.compose_of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +uses_loop: Bool, +loop_in: Bool,
  +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L1: List<&2, U32>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +st2: Cr.Cir.State,
  +hm01: {SS.MemOk(x, st0, st1, L1, bd) == True{} : Bool},
  +hk01: {SS.Kept(st0, st1, rs_caller) == True{} : Bool},
  +hrc: {SS.Rts(rs_caller, x, meta, st0) == True{} : Bool},
  +ep01: {SS.ParamRts(st1, p_args) == SS.ParamRts(st0, p_args) : List<&2, Hp.Rt>},
  h: ST.TreePost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
       st1, p_args, rs_caller, sp, fs, bd, st2)
) -> ST.TreePost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
       st0, p_args, rs_caller, sp, fs, bd, st2):
  match code_n h:
    case 0n h0:
      (+L2, p1) = h0
      (+pa2, p2) = p1
      (+hbk, hst) = p2
      +hb = K.bool.and_l(uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) && SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) && SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []) && SS.MemOk(x, st1, st2, L2, bd), SS.Kept(st1, st2, rs_caller), hbk)
      +hk12 = K.bool.and_r(uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) && SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) && SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []) && SS.MemOk(x, st1, st2, L2, bd), SS.Kept(st1, st2, rs_caller), hbk)
      +p1 = K.bool.and_l(uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm12 = K.bool.and_r(uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      (L2, (pa2, (K.bool.and_i(uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) && SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) && SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []) && SS.MemOk(x, st0, st2, L2, bd), SS.Kept(st0, st2, rs_caller), K.bool.and_i(uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []),
        SS.MemOk(x, st0, st2, L2, bd), p1, SE.se.op.mem_ok_trans(x, st0, st1, st2, L1, L2, bd, hm01, hm12)), SE.se.kept.trans_r(x, meta, st0, st1, st2, rs_caller, hrc, hk01, hk12)), hst)))
    case 1n h1:
      (+L2, p1) = h1
      (+v, p2) = p1
      (+hbk, hst) = p2
      +hb = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st1, st2, L2, bd), SS.Kept(st1, st2, rs_caller), hbk)
      +hk12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st1, st2, L2, bd), SS.Kept(st1, st2, rs_caller), hbk)
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb)
      (L2, (v, (K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st0, st2, L2, bd), SS.Kept(st0, st2, rs_caller), K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st0, st2, L2, bd), p1,
        SE.se.op.mem_ok_trans(x, st0, st1, st2, L1, L2, bd, hm01, hm12)), SE.se.kept.trans_r(x, meta, st0, st1, st2, rs_caller, hrc, hk01, hk12)), hst)))
    case 2n h2:
      (+L2, p1) = h2
      (+u, p2) = p1
      (+hb, hst) = p2
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      (L2, (u, (K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st0, st2, L2, bd), p1, SE.se.op.mem_ok_trans(x, st0, st1, st2, L1, L2, bd, hm01, hm12)), hst)))
    case 3n h3:
      (+L2, p1) = h3
      (+hb, hst) = p1
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), hb)
      (L2, (K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st0, st2, L2, bd),
        p1, SE.se.op.mem_ok_trans(x, st0, st1, st2, L1, L2, bd, hm01, hm12)), hst))
    case 4n Tuple{+L2, hb_raw}:
      +hb : {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []) &&
        SS.MemOk(x, st1, st2, L2, bd) == True{} : Bool} = hb_raw
      +p1 = K.bool.and_l(Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm12 = K.bool.and_r(Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +p1b : {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st0, p_args), rs_caller), sp, fs, []) == True{} : Bool} =
        %ep01 :
          {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
            SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
        p1
      (L2, K.bool.and_i(Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st0, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st0, st2, L2, bd), p1b, SE.se.op.mem_ok_trans(x, st0, st1, st2, L1, L2, bd, hm01, hm12)))
    case 5n+_ he:
      he

def tlet.tp.compose(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +ul: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound,
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hm01: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, rs_caller) == True{} : Bool},
  +hrc: {SS.Rts(rs_caller, x, meta, st) == True{} : Bool},
  +ep01: {SS.ParamRts(st1, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>},
  +st2: Cr.Cir.State,
  tp2: ST.TreePost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st1, p_args, rs_caller, sp, fs, bd, st2)
) -> ST.TreePost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  (+hfa2, htp2) = tp2
  +hfa02 : {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} =
    K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
       SE.se.same_fixed.trans(st, st1, st2,
        K.bool.and_l(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa1),
        K.bool.and_l(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa2)),
      SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
        K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa1),
        K.bool.and_r(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa2)))
  (hfa02, tlet.tp.compose_of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, qm, ul, loop_in,
    st, st1, L1, p_args, rs_caller, sp, fs, bd, st2, hm01, hk01, hrc, ep01, htp2))

# =============================================================================
# 2. MidP: the value's target lifted under the spine of args
# =============================================================================

def tlet.midof.lift(code_n: Nat, +c: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +ys: List<&2, El.Arg>, +T: Bk.Term, +bd: SS.Bound, -S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  h: SX.sx.MidP.of(code_n, c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1)) ->
  SX.sx.MidP.of(code_n, c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(ys, T), bd, S0, st1):
  match code_n h:
    case 0n h0:
      h0
    case 1n h1:
      h1
    case 2n h2:
      h2
    case 3n h3:
      (+L2, p) = h3
      (+hb, hst) = p
      (L2, (hb, SE.se.stuck.spine_head(ys, Hp.Cx.ds(x), T, hst)))
    case 4n h4:
      h4
    case 5n+_ he:
      he

def tlet.mid.lift(+c: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +ys: List<&2, El.Arg>, +T: Bk.Term, +bd: SS.Bound, -S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  h: SX.sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1)) ->
  SX.sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(ys, T), bd, S0, st1):
  (+hf, hm) = h
  (hf, tlet.midof.lift(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, ys, T, bd, S0, st1, hm))

def tlet.exec.lift(+c: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +ys: List<&2, El.Arg>, +T: Bk.Term, +bd: SS.Bound, -S0: Cr.Cir.State -> Type, +s1: Cr.Cir.Stmt,
  h: SS.Exec(x, bd, R.Funcs(extra), s1, st, st1 => SX.sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1))) ->
  SS.Exec(x, bd, R.Funcs(extra), s1, st, st1 => SX.sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(ys, T), bd, S0, st1)):
  SE.se.exec.wk(x, bd, R.Funcs(extra), s1, st,
    st1 => SX.sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1),
    st1 => SX.sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.spine(ys, T), bd, S0, st1),
    +st1 => p => tlet.mid.lift(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, ys, T, bd, S0, st1, p), h)

# =============================================================================
# 3. Eval: the Fwd of the Let node, and its run past the value
# =============================================================================

def tlet.fwd.adv(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +ys: List<&2, El.Arg>, +q: Bk.Quan, +V: Bk.Term, +v1: Bk.Term, +B1: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool}, +hv: {El.Eval.vals(ds, v1, False{}) == True{} : Bool},
  +hf: {El.Quan.fits(q, v1) == True{} : Bool},
  h: Pr.Steps(ds, ct, El.Term.spine(ys, Bk.Term.Let{q, V, B1})), hs: Pr.Steps0(ds, V, v1)) ->
  Pr.Steps(ds, ct, El.Term.spine(ys, El.Term.inst(B1, v1))):
  (+k, hk) = hs
  +e2 = SE.se.steps.spine_head(k, ys, ds, Bk.Term.Let{q, V, B1}, Bk.Term.Let{q, v1, B1}, SE.se.steps.let_v(k, ds, q, V, v1, B1, hl, hk))
  G2.tg2.steps_snoc(ds, ct, El.Term.spine(ys, Bk.Term.Let{q, v1, B1}), El.Term.spine(ys, El.Term.inst(B1, v1)),
    PrI.e.steps.trans0(ds, ct, El.Term.spine(ys, Bk.Term.Let{q, V, B1}), El.Term.spine(ys, Bk.Term.Let{q, v1, B1}), h, (k, e2)),
    SE.se.step.spine_head(ys, ds, Bk.Term.Let{q, v1, B1}, El.Term.inst(B1, v1), SE.se.step.let_beta(ds, q, v1, B1, hl, hv, hf)))

# the Fwd of the Let node from its W2 (the Let is a leaf of the walk)
def tlet.fwd0(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term,
  +o: Bool, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +next_p: Nat,
  +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  wf: Or(STM.stm.W(ds, Bk.Term.Let{q, v, body}, es, ss, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.Let{q, v, body}, es, ss, next_p, p_args, sk))) ->
  STM.stm.Fwd(ds, Bk.Term.Let{q, v, body}, es, ss, next_p, p_args, sk):
  match wf:
    case Inl{w}:
      TANN.tann.call_rch(ds, sk, n, T, sbody, o, p_args,
        El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args)), El.Term.subst(Bk.Term.Let{q, v, body}, SS.EnvItems.terms(es), 0n)), hg, hv, w)
    case Inr{f}:
      f

def tlet.bpre(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +dst: Nat, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +v1: Bk.Term,
  +hpe: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hlv: {SS.LiveVarsOk(es, body, 1n) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool}, +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool}, +hC: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool}, +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  hroot2: SX.sx.ER(Con{SS.EnvItem{nr, True{}, v1}, es}, st1, SX.sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller), x, meta)
) -> {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st1), ctx, 1n+nr, mrb, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, bd) == True{} : Bool}:
  (_, hrt2) = hroot2
  (_, hbase) = hrt2
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hlt_loop : {Nat.is_lt(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), nr, SE.se.nat_le_trans(1n+Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr,
      SE.se.nat_le_add_l(3n, 1n+Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), har))
  +hlnh : {K.Has(Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))) == False{} : Bool} =
    K.bool.or_f(Nat.is_eq(nr, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), K.Has(SS.Scratch(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))),
      SE.se.nat_ne_gt(nr, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), hlt_loop), SX.sx.scr.loop(Cg.Cg.ctx.arity(ctx)))
  +eloop = SE.se.frame_below.reg(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), hF01, hlt_loop, hlnh)
  +h4 : {SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), eloop) :
      {SS.LoopOk(loop_in, _, p_args) == True{} : Bool}
    SX.sx.ep.loop(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnd = K.bool.and_l(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho)
  +hle1 = SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr))
  +h7 : {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), 1n+nr, Con{SS.OwnItem{nr, v1}, os}) == True{} : Bool} =
    K.bool.and_i(SS.RegsNodup(Con{nr, SS.OwnItems.regs(os)}), SS.RegsInRange(Con{nr, SS.OwnItems.regs(os)}, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), 1n+nr),
      K.bool.and_i(Bool.not(K.Has(SS.OwnItems.regs(os), nr)), SS.RegsNodup(SS.OwnItems.regs(os)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), SX.sx.has.out(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, hin)), hnd),
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), 1n+nr),
        K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 1n+nr), har, SX.sx.nat.lt_succ(nr)),
        SE.se.regs_in_range_weaken(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, 1n+nr, hle1, hin)))
  +he0 = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +R1 = SX.sx.Roots(st1, os, p_args, rs_caller)
  +RS2 : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, R1}
  +hag01 = K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01)
  +he1 = SX.sx.env.frame(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, st, st1, L, L1, es, RS2, sp, fs, hle1, he0, hF01, hag01, hA,
    SX.sx.env.dj(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, he0, har), hbase)
  +hr : {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), 1n+nr, nr) == True{} : Bool} =
    K.bool.or_r(Nat.is_lt(nr, Cg.Cg.ctx.arity(ctx)), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr),
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 1n+nr), har, SX.sx.nat.lt_succ(nr)))
  +h8 = SE.se.op.env_ok_cons(x, meta, nregs, Cg.Cg.ctx.arity(ctx), 1n+nr, nr, True{}, v1, st1, L1, es, R1, sp, fs, hr, hC, he1, hA)
  +hEP = SX.sx.ep.mk(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs,
    SE.se.nat_le_succ_r(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, har), h1n, hz1, h4, SX.sx.ep.lref(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), h7, h8, hA)
  +hPre = K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st1)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(Con{SS.OwnItem{nr, v1}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) && SS.MemOk(x, st1, st1, L1, bd), SX.sx.VmF(x, meta, st1), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st1)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(Con{SS.OwnItem{nr, v1}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), SS.MemOk(x, st1, st1, L1, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st1)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(Con{SS.OwnItem{nr, v1}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st1)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st1)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs), Nat.is_le(mrb, nregs), hEP, hmrb), SE.se.op.img_agree_refl(x, Lg.St.cells(st1))), SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SE.se.mem_ok_self(x, st, st1, L1, bd, hD)), SX.sx.vm.frame(x, meta, st, st1, hfa01, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)))

# the Let's value: its precondition (register nr, at the same state)
  hPre

# =============================================================================
# 4. The body phase: the child tree at the state after the value
# =============================================================================

# STUB: to be replaced by G1a2's tmk.scs.frame (sem_tree_mk.bend), same statement
def tlet.scs.frame(ss: List<&2, STM.STM.Sc>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +v1: Bk.Term,
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool},
  +hss: {STM.stm.ScsOk(x, meta, ar, nr, st, L, ss) == True{} : Bool},
  +hsr: {STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool}) ->
  {STM.stm.ScsOk(x, meta, ar, 1n+nr, st1, L1, ss) && STM.stm.ScRt(ss, st1, SX.sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller)) == True{} : Bool}:
  TMK.tmk.scs.frame(ss, x, meta, nregs, ar, nr, st, st1, L, L1, os, p_args, rs_caller, sp, fs, v1, hfn, hin, hpl, hF01, mp, rm1, hh0, hk01, hA, hss, hsr, hag)

def tlet.k0(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +mrb: Nat, +ulb: Bool,
  hb: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +hs: {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp1: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hscs: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hlvb: {SS.LiveVarsOk(es, body, 1n) == True{} : Bool},
  +hsv: {STM.stm.ScVals(Hp.Cx.ds(x), ss) == True{} : Bool},
  +hnmb: {STM.stm.NamesOk(Hp.Cx.ks(x), body) == True{} : Bool},
  +hle: {Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hrt: {STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hal: {STM.stm.AllLive(ss) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  fwd: STM.stm.Fwd(Hp.Cx.ds(x), Bk.Term.Let{q, v, body}, es, ss, next_p, p_args, SE.se.ctx.self_k(ctx)),
  hroot: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  herL: SS.ERoom(L, Bk.Term.Let{q, v, body}, bd),
  +st1: Cr.Cir.State,
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  cv: SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), st1)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  (+L1, cp1) = cv
  (+v1, cp2) = cp1
  (+hcv, hsk) = cp2
  (hs0, hk01x) = hsk
  +hk01 : {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} = hk01x
  +ds = Hp.Cx.ds(x)
  +sk = SE.se.ctx.self_k(ctx)
  +ar = Cg.Cg.ctx.arity(ctx)
  +qm = SE.se.ctx.qmask(ctx)
  +E = SS.EnvItems.terms(es)
  +V = El.Term.subst(v, E, 0n)
  +B1 = El.Term.subst(body, E, 1n)
  +ys = List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))
  +bdS = SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))
  +R1 = SX.sx.Roots(st1, os, p_args, rs_caller)
  +A1 = SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, R1}, sp, fs, [])
  +A2 = SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)})
  +A3 = El.Eval.vals(ds, v1, False{})
  +A4 = SS.MemOk(x, st, st1, L1, bdS)
  +A5 = El.Quan.fits(q, v1)
  +g4 = K.bool.and_l(A1 && A2 && A3 && A4, A5, hcv)
  +hf = K.bool.and_r(A1 && A2 && A3 && A4, A5, hcv)
  +g3 = K.bool.and_l(A1 && A2 && A3, A4, g4)
  +hDs = K.bool.and_r(A1 && A2 && A3, A4, g4)
  +g2 = K.bool.and_l(A1 && A2, A3, g3)
  +hC = K.bool.and_r(A1 && A2, A3, g3)
  +hA = K.bool.and_l(A1, A2, g2)
  +hF01 = K.bool.and_r(A1, A2, g2)
  +hD = MRM.mr.mem.wk(x, st, st1, L1, bd, Nat.mul(4n, Pg.Term.size(body)), hDs)
  +hep = SX.sx.pp.ep(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +hvm = SX.sx.pp.vm(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho0 = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), ho0)
  +hpo = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +mp = SX.sx.vm.mp(x, meta, st, hvm)
  +rm1 = SX.sx.vm.rm(x, meta, st1, SX.sx.vm.frame(x, meta, st, st1, hfa01, hvm))
  +heq1 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{nr, z}, SS.EnvItems.regs(es), env, he)
  +hoq1 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{nr, z}, SS.OwnItems.regs(os), owned, ho)
  +es1 : List<&2, SS.EnvItem> = Con{SS.EnvItem{nr, True{}, v1}, es}
  +os1 : List<&2, SS.OwnItem> = Con{SS.OwnItem{nr, v1}, os}
  +RS1 = SX.sx.Roots(st1, os1, p_args, rs_caller)
  +hfr2 = tlet.scs.frame(ss, x, meta, nregs, ar, nr, st, st1, L, L1, os, p_args, rs_caller, sp, fs, v1, har, hin, hpl, hF01, mp, rm1, hcgh, hk01, hA, hscs, hrt, K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01))
  +hscs1 = K.bool.and_l(STM.stm.ScsOk(x, meta, ar, 1n+nr, st1, L1, ss), STM.stm.ScRt(ss, st1, RS1), hfr2)
  +hrt1 = K.bool.and_r(STM.stm.ScsOk(x, meta, ar, 1n+nr, st1, L1, ss), STM.stm.ScRt(ss, st1, RS1), hfr2)
  +hlv1 : {SS.LiveVarsOk(es1, body, 0n) == True{} : Bool} = hlvb
  fwd1 : STM.stm.Fwd(ds, body, es1, ss, next_p, p_args, sk) =
    (%SE.se.subst.inst(body, E, v1) : Pr.Steps(ds, SS.CallTerm(sk, p_args), El.Term.spine(ys, _));
      tlet.fwd.adv(ds, SS.CallTerm(sk, p_args), ys, q, V, v1, B1, hl, hC, hf, fwd, SE.se.steps0.to_steps(ds, V, v1, bdS, hs0)))
  hw21 : STM.stm.W2(ds, body, es1, ss, next_p, p_args, sbody, sk) =
    Inl{(Inr{fwd1}, K.bool.and_i(SS.LiveVarsOk(es1, body, 0n), STM.stm.ScVals(ds, ss), hlv1, hsv))}
  +hhd1 = K.bool.or_l(STM.stm.AllLive(ss), SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss)), hal)
  herB = SX.sx.let.erb(x, st, st1, L, L1, q, v, body, bd, herL, hDs)
  SX.sx.er.use2(es1, st1, RS1, x, meta,
    SS.Exec(x, bd, R.Funcs(extra), sb, st1,
      st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
    SX.sx.er.dup(es1, st1, RS1, x, meta,
      SX.sx.er.child(es, x, meta, nregs, ar, nr, st, st1, L, L1, os, p_args, rs_caller, sp, fs, v1, hF01, har, hin, hpl,
        henv, mp, rm1, hcgh, hk01, hA, K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01), hroot)),
    ra => rb =>
      +hpb = tlet.bpre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, mrb, loop_in, st, st1, L, L1, es, os, p_args, rs_caller, sp, fs, bd, nr, q, v, body, v1,
        hp1, hlvb, hmrb, h1n, hfa01, hz1, hA, hF01, hC, hD, ra)
      +P1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st1), ctx, 1n+nr, mrb, loop_in, st1, L1, es1, os1, p_args, rs_caller, sp, fs, bd)
      +P2 = STM.stm.ScsOk(x, meta, ar, 1n+nr, st1, L1, ss)
      +P3 = Nat.is_le(next_p, ar)
      +P4 = (SS.LiveVarsOk(es1, body, 0n) && STM.stm.ScVals(ds, ss)) || SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss))
      +P5 = STM.stm.NamesOk(Hp.Cx.ks(x), body)
      +P6 = SG.tg5.Sg(body, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
      +P7 = STM.stm.ScRt(ss, st1, RS1)
      +h4 = K.bool.or_l(SS.LiveVarsOk(es1, body, 0n) && STM.stm.ScVals(ds, ss), SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss)),
        K.bool.and_i(SS.LiveVarsOk(es1, body, 0n), STM.stm.ScVals(ds, ss), hlv1, hsv))
      +h6 = K.bool.or_r(SG.tg5.Sg(body, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)), Nat.is_le(ar, next_p), hle)
      +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, 1n+nr, mrb, next_p, loop_in, st1, L1, es1, ss, os1, p_args, rs_caller, sp, fs, bd, body) == True{} : Bool} =
        K.bool.and_i(P1 && P2 && P3 && P4 && P5 && P6, P7,
          K.bool.and_i(P1 && P2 && P3 && P4 && P5, P6,
            K.bool.and_i(P1 && P2 && P3 && P4, P5,
              K.bool.and_i(P1 && P2 && P3, P4,
                K.bool.and_i(P1 && P2, P3, K.bool.and_i(P1, P2, hpb, hscs1), hnp), h4), hnmb), h6), hrt1)
      SE.se.exec.wk(x, bd, R.Funcs(extra), sb, st1,
        st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st1, p_args, rs_caller, sp, fs, bd, st2),
        st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
        +st2 => p => tlet.tp.compose(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, st1, L1, p_args, rs_caller, sp, fs, bd, hfa01, hD, SE.se.kept.app_r(st, st1, SS.ParamRts(st, p_args), rs_caller, SE.se.kept.app_r(st, st1, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), hk01)), SX.sx.ep.rc(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
          SX.sx.prts.eq(st, st1, ar, nr, p_args, hF01, hpl, har), st2, p),
        hb(st1, L1, es1, ss, os1, p_args, rs_caller, sp, fs, bd, loop_in, heq1, hs, hoq1, hpre1, hhd1, hw21, rb, tb, hfr, herB)))
def tlet.val1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpe: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hvpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), v) && SS.LiveVarsOk(es, v, 0n) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  tbV: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd),
  herV: SS.ERoom(L, v, bd),
  hrootV: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), st, st1 => SX.sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), st1)):
  +e : Bk.Term = Bk.Term.Let{Bk.Quan.Q1{}, v, body}
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harg = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, hnrle)
  +ho0 = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho0)
  +hpo = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  SX.sx.mid.seq(cfv, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s),
    sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop()), st1 => SX.sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), st1), harg,
    SX.sx.mid.of_nt(cfv, cfv, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, 1n+nr, nr, El.Term.subst(v, SS.EnvItems.terms(es), 0n), s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), sv,
      SX.sx.bool.nor(cfv),
      hst => SE.se.stuck.let_v(Hp.Cx.ds(x), Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n), {==}, hst),
      +st1 => h => SX.sx.cv.of(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, cfv, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, hin, hpl, har, st1, h),
      ih1(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, Unit{}, he, ho, hvpre, tbV, herV, hrootV)),
    +st1 => +hfa => +hz => cv => SX.sx.let.chk1(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, bd, cfv, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n), st1, hfa, hz, cv),
    SX.sx.mid.flm(cfv, (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s),
      SX.sx.bool.nor2(cfv, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2))))

# the Let's value part (q = Bk.Quan.Q2{}): the value, then its check

def tlet.val2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpe: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hvpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), v) && SS.LiveVarsOk(es, v, 0n) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  tbV: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd),
  herV: SS.ERoom(L, v, bd),
  hrootV: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  kd: SE.DecSSs(1n+List.length(&2, SS.OwnItem, os), extra) & SE.DecSSs(Cg.Cg.ctx.arity(ctx), extra)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), st, st1 => SX.sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), st1)):
  (hdo, hdp) = kd
  +e : Bk.Term = Bk.Term.Let{Bk.Quan.Q2{}, v, body}
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harg = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, hnrle)
  +ho0 = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho0)
  +hpo = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  +hrv = SE.se.nat_lt_of_succ_le(nr, nregs, h1n)
  +hos = SE.se.owned_ok.weaken(Cg.Cg.ctx.arity(ctx), nr, nregs, os, hnrle, ho0)
  +hvm = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  SX.sx.mid.seq(cfv, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s),
    sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop()), st1 => SX.sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), st1), harg,
    SX.sx.mid.of_nt(cfv, cfv, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, 1n+nr, nr, El.Term.subst(v, SS.EnvItems.terms(es), 0n), s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), sv,
      SX.sx.bool.nor(cfv),
      hst => SE.se.stuck.let_v(Hp.Cx.ds(x), Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n), {==}, hst),
      +st1 => h => SX.sx.cv.of(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, cfv, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, hin, hpl, har, st1, h),
      ih1(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, Unit{}, he, ho, hvpre, tbV, herV, hrootV)),
    +st1 => +hfa => +hz => cv =>
      %ho : SS.Exec(x, bd, R.Funcs(extra), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, _})), st1, st2 => SX.sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), st2));
      SX.sx.let.chk2(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, bd, cfv, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n),
        hrv, harg, har, hin, hpl, hos, hvm, L, SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hdo, hdp, st1, hfa, hz, cv),
    SX.sx.mid.flm(cfv, (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s),
      SX.sx.bool.nor2(cfv, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2))))

# =============================================================================
# 5. The value phase
# =============================================================================

def tlet.pre.mr(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mr2: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hm: {Nat.is_le(mr2, nregs) == True{} : Bool}) ->
  {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr2, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}:
  +P1 = SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs)
  +P2 = Nat.is_le(mr, nregs)
  +Q2 = Nat.is_le(mr2, nregs)
  +P3 = I.ImgOK.agree(x, m0, Lg.St.cells(st))
  +P4 = U32.is_le(307, Hp.Cx.im(x))
  +P5 = SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr)
  +P6 = SS.MemOk(x, st, st, L, bd)
  +P7 = SX.sx.VmF(x, meta, st)
  +g6 = K.bool.and_l(P1 && P2 && P3 && P4 && P5 && P6, P7, h)
  +h7 = K.bool.and_r(P1 && P2 && P3 && P4 && P5 && P6, P7, h)
  +g5 = K.bool.and_l(P1 && P2 && P3 && P4 && P5, P6, g6)
  +h6 = K.bool.and_r(P1 && P2 && P3 && P4 && P5, P6, g6)
  +g4 = K.bool.and_l(P1 && P2 && P3 && P4, P5, g5)
  +h5 = K.bool.and_r(P1 && P2 && P3 && P4, P5, g5)
  +g3 = K.bool.and_l(P1 && P2 && P3, P4, g4)
  +h4 = K.bool.and_r(P1 && P2 && P3, P4, g4)
  +g2 = K.bool.and_l(P1 && P2, P3, g3)
  +h3 = K.bool.and_r(P1 && P2, P3, g3)
  +h1 = K.bool.and_l(P1, P2, g2)
  K.bool.and_i(P1 && Q2 && P3 && P4 && P5 && P6, P7,
    K.bool.and_i(P1 && Q2 && P3 && P4 && P5, P6,
      K.bool.and_i(P1 && Q2 && P3 && P4, P5,
        K.bool.and_i(P1 && Q2 && P3, P4,
          K.bool.and_i(P1 && Q2, P3, K.bool.and_i(P1, Q2, h1, hm), h3), h4), h5), h6), h7)

def tlet.vphase(q: Bk.Quan,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +ys: List<&2, El.Arg>,
  +heqv: {Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})) : Maybe<&2, Cg.Cg.Out>},
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpeS: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) == True{} : Bool},
  +hvpre: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), v) && SS.LiveVarsOk(es, v, 0n) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  tbL: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  herV: SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))),
  hrootV: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra),
    Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(q), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), st,
    st1 => SX.sx.MidP(cfv || U32.is_eq(Mc.Img.quan(q), 2), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs,
      El.Term.spine(ys, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}), bd,
      s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s), st1)):
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra),
        Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q0{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), st,
        st1 => SX.sx.MidP(cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q0{}), 2), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs,
          El.Term.spine(ys, Bk.Term.Let{Bk.Quan.Q0{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}), bd,
          s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q0{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s), st1)), hl)
    case Bk.Quan.Q1{}:
      +E = SS.EnvItems.terms(es)
      +bdS = SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))
      +LE : Bk.Term = Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, E, 0n), El.Term.subst(body, E, 1n)}
      +c = cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)
      +s1 = Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop()))
      +hep = SX.sx.pp.ep(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS, hpeS)
      +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
      +hvmk = SX.sx.pp.vm(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS, hpeS)
      ih1 : SX.sx.MOk(x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, 1n+nr, False{}, v, nr, Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}}) =
        (%Equal.sym(Maybe<&2, Cg.Cg.Out>, Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}}, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), heqv) :
          SX.sx.MOk(x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, 1n+nr, False{}, v, nr, _);
          SXT.sxt.main(128n, x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr},
            G4.tg4.res(128n, x, meta, extra, ctx, STM.stm.kl.res(x, meta, extra, ctx, kb), st, nregs, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hcgh, hvmk)))
      tlet.exec.lift(c, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, ys, LE, bd,
        s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, E, 0n), bdS, s), s1,
        SX.sx.let.vwk(c, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, LE, bd, Nat.mul(4n, Pg.Term.size(body)),
          s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, E, 0n), bdS, s), s1,
          tlet.val1(x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, nr, nr, v, body, sv, mrv, dpv, cfv, uev, ulv, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS,
            ih1, he, ho, hpeS, hvpre, h1n,
            MRM.mr.tb.shrink(Hp.Cx.ds(x), El.Term.subst(v, E, 0n), bd, Nat.mul(4n, Pg.Term.size(body)), SE.se.tb.let_v(Hp.Cx.ds(x), Bk.Quan.Q1{}, El.Term.subst(v, E, 0n), El.Term.subst(body, E, 1n), bd, {==}, tbL)),
            herV, hrootV)))
    case Bk.Quan.Q2{}:
      +E = SS.EnvItems.terms(es)
      +bdS = SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))
      +LE : Bk.Term = Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, E, 0n), El.Term.subst(body, E, 1n)}
      +c = cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)
      +s1 = Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop()))
      +hep = SX.sx.pp.ep(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS, hpeS)
      +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
      +hvmk = SX.sx.pp.vm(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS, hpeS)
      ST.st.pair_elim(STM.stm.Sup(STM.STM.Kit<x, meta, extra, ctx>, 129n), ST.st.Copies(STM.STM.Kit<x, meta, extra, ctx>, Nat.add(1n+List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))),
        SS.Exec(x, bd, R.Funcs(extra),
          Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), st,
          st1 => SX.sx.MidP(cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs,
            El.Term.spine(ys, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}), bd,
            s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s), st1)),
        STM.stm.kl.res_kits(x, meta, extra, ctx, Nat.add(1n+List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), kb), ka => kc =>
        ih1 : SX.sx.MOk(x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, 1n+nr, False{}, v, nr, Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}}) =
          (%Equal.sym(Maybe<&2, Cg.Cg.Out>, Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}}, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), heqv) :
            SX.sx.MOk(x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, 1n+nr, False{}, v, nr, _);
            SXT.sxt.main(128n, x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr},
              G4.tg4.res(128n, x, meta, extra, ctx, ka, st, nregs, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hcgh, hvmk)))
        tlet.exec.lift(c, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, ys, LE, bd,
          s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, E, 0n), bdS, s), s1,
          SX.sx.let.vwk(c, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, LE, bd, Nat.mul(4n, Pg.Term.size(body)),
            s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, E, 0n), bdS, s), s1,
            tlet.val2(x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, nr, nr, v, body, sv, mrv, dpv, cfv, uev, ulv, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS,
              ih1, he, ho, hpeS, hvpre, h1n,
              MRM.mr.tb.shrink(Hp.Cx.ds(x), El.Term.subst(v, E, 0n), bd, Nat.mul(4n, Pg.Term.size(body)), SE.se.tb.let_v(Hp.Cx.ds(x), Bk.Quan.Q2{}, El.Term.subst(v, E, 0n), El.Term.subst(body, E, 1n), bd, {==}, tbL)),
              herV, hrootV,
              SX.sx.let.kd2(x, meta, extra, Lg.St.cells(st), ctx, 1n+List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx),
          G4.tg4.kit(Nat.add(1n+List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, ctx, kc, st, nregs, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hcgh, hvmk))))))

# =============================================================================
# 6. The node
# =============================================================================

def tlet.s0of(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, h: Pr.Steps(ds, t, u)) -> Pr.Steps0(ds, t, u):
  (+k, ek) = h
  (1n+k, ek)

def tlet.lvo(q: Bk.Quan, es: List<&2, SS.EnvItem>, +v: Bk.Term, +b: Bk.Term, +d: Nat,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +h: {SS.LiveVarsOk(es, Bk.Term.Let{q, v, b}, d) == True{} : Bool}) ->
  {SS.LiveVarsOk(es, v, d) && SS.LiveVarsOk(es, b, 1n+d) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({SS.LiveVarsOk(es, v, d) && SS.LiveVarsOk(es, b, 1n+d) == True{} : Bool}, hl)
    case Bk.Quan.Q1{}:
      SX.sx.lvo.let1(es, v, b, d, h)
    case Bk.Quan.Q2{}:
      SX.sx.lvo.let2(es, v, b, d, h)

def tlet.fl(c: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +ul: Bool, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T2: Bk.Term, +bd: SS.Bound,
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd),
  h1: SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), T2, bd)) ->
  Bool.pick(Type, c, @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} -> SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, nr, nr, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T2, bd, st1) -> ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st1), Unit):
  match c:
    case False{}:
      Unit{}
    case True{}:
      +st1 => +hfa => +hne0 => h =>
        G4.tg4.tp2tree(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, T2, bd, st1, tb, h1,
          SX.sx.seq.fl(True{}, True{}, x, meta, nregs, sk, ar, qm, nr, nr, nr, nr, True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
            T2, T2, bd, {==}, s => s)(st1, hfa, hne0, h))

def tlet.sok3(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +heqv: {Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})) : Maybe<&2, Cg.Cg.Out>},
  +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hb: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +hl: {El.Quan.live(q) == True{} : Bool},
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +hs: {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrv, mrb), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Let{q, v, body}) == True{} : Bool},
  +hhd: {STM.stm.AllLive(ss) || SG.tg5.Ef(Bk.Term.Let{q, v, body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  wf: Or(STM.stm.W(Hp.Cx.ds(x), Bk.Term.Let{q, v, body}, es, ss, next_p, p_args, sbody), STM.stm.Fwd(Hp.Cx.ds(x), Bk.Term.Let{q, v, body}, es, ss, next_p, p_args, SE.se.ctx.self_k(ctx))),
  +lv: {SS.LiveVarsOk(es, Bk.Term.Let{q, v, body}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss) == True{} : Bool},
  hr2: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) & SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  her3: SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & (SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & SS.ERoom(L, Bk.Term.Let{q, v, body}, bd)),
  tb5: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd) & SX.sx.TB4(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd)
) -> SS.Exec(x, bd, R.Funcs(extra),
    Cg.Cg.seq_if(cfv || U32.is_eq(Mc.Img.quan(q), 2), Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(q), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), sb), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  (hrV, hrB) = hr2
  (herP, herQ) = her3
  (herV, herL) = herQ
  (tbA, t4) = tb5
  (tbB, t3) = t4
  (tbC, t2) = t3
  (tbD, tbE) = t2
  +ds = Hp.Cx.ds(x)
  +sk = SE.se.ctx.self_k(ctx)
  +ar = Cg.Cg.ctx.arity(ctx)
  +qm = SE.se.ctx.qmask(ctx)
  +E = SS.EnvItems.terms(es)
  +V = El.Term.subst(v, E, 0n)
  +B1 = El.Term.subst(body, E, 1n)
  +LE : Bk.Term = Bk.Term.Let{q, V, B1}
  +ys = List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))
  +T2 = El.Term.spine(ys, LE)
  +CT = SS.CallTerm(sk, p_args)
  +k4 = Nat.mul(4n, Pg.Term.size(body))
  +bdS = SS.BdShrink(bd, k4)
  +mr = Cg.Cg.nat_max(mrv, mrb)
  +m0 = Lg.St.cells(st)
  +tl : Bk.Term = Bk.Term.Let{q, v, body}
  +p1 = SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +p2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss)
  +p3 = Nat.is_le(next_p, ar)
  +p4 = (SS.LiveVarsOk(es, tl, 0n) && STM.stm.ScVals(ds, ss)) || SG.tg5.Ef(tl, List.length(&2, STM.STM.Sc, ss))
  +p5 = STM.stm.NamesOk(Hp.Cx.ks(x), tl)
  +p6 = SG.tg5.Sg(tl, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +p7 = STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
  +h6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, hpre)
  +hrt = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, hpre)
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +hsg = K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
  +g4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h5)
  +hnm = K.bool.and_r(p1 && p2 && p3 && p4, p5, h5)
  +g3 = K.bool.and_l(p1 && p2 && p3, p4, g4)
  +g2 = K.bool.and_l(p1 && p2, p3, g3)
  +hnp = K.bool.and_r(p1 && p2, p3, g3)
  +hp1 = K.bool.and_l(p1, p2, g2)
  +hscs = K.bool.and_r(p1, p2, g2)
  +hnv = K.bool.and_l(SE.ExprNamesOk(Hp.Cx.ks(x), v), STM.stm.NamesOk(Hp.Cx.ks(x), body), hnm)
  +hnmb = K.bool.and_r(SE.ExprNamesOk(Hp.Cx.ks(x), v), STM.stm.NamesOk(Hp.Cx.ks(x), body), hnm)
  +hlvL = K.bool.and_l(SS.LiveVarsOk(es, tl, 0n), STM.stm.ScVals(ds, ss), lv)
  +hsv = K.bool.and_r(SS.LiveVarsOk(es, tl, 0n), STM.stm.ScVals(ds, ss), lv)
  +hlvs = tlet.lvo(q, es, v, body, 0n, hl, hlvL)
  +hlvv = K.bool.and_l(SS.LiveVarsOk(es, v, 0n), SS.LiveVarsOk(es, body, 1n), hlvs)
  +hlvb = K.bool.and_r(SS.LiveVarsOk(es, v, 0n), SS.LiveVarsOk(es, body, 1n), hlvs)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harn = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, nregs, har, hnrle)
  +hpo = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
  +hamm = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
  +hle = TANN.tann.leaf_le(next_p, p_args, ar, List.length(&2, STM.STM.Sc, ss), hpl, hsg)
  +hal = G4.tg4.or_l_of(STM.stm.AllLive(ss), SG.tg5.Ef(tl, List.length(&2, STM.STM.Sc, ss)), hhd, {==})
  +hmr = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +hmrv = SE.se.nat_le_trans(mrv, mr, nregs, MR.sxm.max_l(mrv, mrv, mrb, SE.se.nat_le_refl(mrv)), hmr)
  +hmrb = SE.se.nat_le_trans(mrb, mr, nregs, MR.sxm.max_r(mrb, mrv, mrb, SE.se.nat_le_refl(mrb)), hmr)
  +hm1 : {Nat.is_le(1n+nr, mrv) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, Cg.Cg.Out>, Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}}, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), heqv) : MR.sxm.MrE(1n+nr, _);
      MR.sxm.main(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}))
  +h1n = SE.se.nat_le_trans(1n+nr, mrv, nregs, hm1, hmrv)
  +hv = STE.ste.ct_vals(ds, sk, p_args, qm, hamm)
  +hpeS = SX.sx.pre.shrink(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, k4, v, hp1, herP)
  +hvpre = G4.tg4.xpre(x, meta, nregs, m0, ctx, nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS, v,
    tlet.pre.mr(x, meta, nregs, m0, ctx, nr, mr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS, hpeS, hmrv), hnv, hlvv, hm1)
  +cf1 = cfv || U32.is_eq(Mc.Img.quan(q), 2)
  +s1 = Cg.Cg.seq_if(cfv, ar, sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(q), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(ar, Con{nr, owned})), Mc.M.nop()))
  G4.tg4.steps_dup(ds, CT, T2, tlet.fwd0(ds, sk, n, T, sbody, o, q, v, body, es, ss, next_p, p_args, hdef, hv, wf),
    SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf1, ar, s1, sb), st,
      st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
    fA => fR => G4.tg4.steps_dup(ds, CT, T2, fR,
      SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf1, ar, s1, sb), st,
        st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
      fB => fK =>
        SX.sx.mid.seq(cf1, extra, x, meta, nregs, sk, ar, nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, T2, bd,
          s => SX.sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, q, V, bdS, s),
          s1, sb, st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), harn,
          tlet.vphase(q, x, meta, extra, nregs, ctx, kb, env, owned, nr, v, body, sv, mrv, dpv, cfv, uev, ulv, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, ys,
            heqv, he, ho, hpeS, hvpre, h1n, hl,
            SE.se.tb.spine_head(ys, ds, LE, bd,
              SE.se.termbound.step0(ds, CT, T2, bd, tbA, SE.se.steps0.of_steps(ds, CT, T2, bd, tlet.s0of(ds, CT, T2, fA), tbB))),
            herV, hrV),
          +st1 => +hfa => +hz => cv =>
            tlet.k0(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, q, v, body, sb, mr, mrb, ulb, hb,
              st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, he, hs, ho, hp1, hscs, hnp, hlvb, hsv, hnmb, hle, hrt, hal,
              hmrb, h1n, hl, fK, hrB, tbC, hfr, herL, st1, hfa, hz, cv),
          tlet.fl(cf1, x, meta, nregs, sk, ar, qm, nr, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, T2, bd, tbD,
            SE.se.steps1.of_steps(ds, CT, T2, bd, fB, tbE)))))

def tlet.sok2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +heqv: {Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})) : Maybe<&2, Cg.Cg.Out>},
  +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hb: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +hl: {El.Quan.live(q) == True{} : Bool},
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +hs: {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrv, mrb), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Let{q, v, body}) == True{} : Bool},
  +hhd: {STM.stm.AllLive(ss) || SG.tg5.Ef(Bk.Term.Let{q, v, body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw2: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Let{q, v, body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  her: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  herm: SS.ERoom(L, Bk.Term.Let{q, v, body}, bd)
) -> SS.Exec(x, bd, R.Funcs(extra),
    Cg.Cg.seq_if(cfv || U32.is_eq(Mc.Img.quan(q), 2), Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(q), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), sb), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match hw2:
    case Inl{p}:
      (wf, lv) = p
      tlet.sok3(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, q, v, body,
        sv, mrv, dpv, cfv, uev, ulv, heqv, sb, mrb, ulb, hb, hl, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in,
        he, hs, ho, hpre, hhd, wf, lv,
        SX.sx.er.dup(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta, her),
        SX.sx.let.er2(L, q, v, body, bd, herm),
        SX.sx.tb.five(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd, tb), hfr)
    case Inr{p}:
      (stk, ef) = p
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra),
        Cg.Cg.seq_if(cfv || U32.is_eq(Mc.Img.quan(q), 2), Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(q), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), sb), st,
        st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), ef)

def tlet.sok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +heqv: {Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})) : Maybe<&2, Cg.Cg.Out>},
  +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hb: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +hl: {El.Quan.live(q) == True{} : Bool}
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Let{q, v, body},
    Cg.Cg.seq_if(cfv || U32.is_eq(Mc.Img.quan(q), 2), Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(q), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), sb),
    Cg.Cg.nat_max(mrv, mrb), ulb, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +he => +hs => +ho => +hpre => +hhd => hw2 => her => tb => hfr => herm =>
    tlet.sok2(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, q, v, body,
      sv, mrv, dpv, cfv, uev, ulv, heqv, sb, mrb, ulb, hb, hl, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in,
      he, hs, ho, hpre, hhd, hw2, her, tb, hfr, herm)

def tlet.mok.j(hntv: Bool,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +heqv: {Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})) : Maybe<&2, Cg.Cg.Out>},
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  hb: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +hl: {El.Quan.live(q) == True{} : Bool}
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Let{q, v, body}, False{},
    Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), q, nr, owned, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  match hntv:
    case True{}:
      Unit{}
    case False{}:
      tlet.sok(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, q, v, body,
        sv, mrv, dpv, cfv, uev, ulv, heqv, sb, mrb, ulb, hb, hl)

def tlet.mok.b(m2: Maybe<&2, Cg.Cg.Out>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool, +hntv: Bool,
  +heqv: {Some{Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})) : Maybe<&2, Cg.Cg.Out>},
  hm2: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, False{}, m2),
  +hl: {El.Quan.live(q) == True{} : Bool}
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Let{q, v, body}, False{},
    Cg.Cg.bind_out(m2, ob => Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), q, nr, owned, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}, ob))):
  match m2:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
      tlet.mok.j(hntv, x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, q, v, body,
        sv, mrv, dpv, cfv, uev, ulv, heqv, sb, mrb, dpb, cfb, ueb, ulb, hntb, hm2, hl)

def tlet.ihb(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +f: Nat,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, False{},
    Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t}))):
  match ih:
    case STM.STM.IH{g}:
      g(env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t})

def tlet.mok.v(m1: Maybe<&2, Cg.Cg.Out>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx), +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +e1: {m1 == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})) : Maybe<&2, Cg.Cg.Out>},
  +hl: {El.Quan.live(q) == True{} : Bool}
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Let{q, v, body}, False{},
    Cg.Cg.bind_out(m1, ov =>
      Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})), ob =>
        Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob)))):
  match m1:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sv, +mrv, +dpv, +cfv, +uev, +ulv, +hntv}}:
      tlet.mok.b(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, q, v, body,
        sv, mrv, dpv, cfv, uev, ulv, hntv, e1,
        tlet.ihb(x, meta, extra, nregs, ctx, sbody, f, ih, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body), hl)

def tlet.mok.l(lq: Bool,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx), +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +hlq: {lq == El.Quan.live(q) : Bool}
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Let{q, v, body}, False{},
    Cg.Cg.ebr.live(lq, _ =>
      Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), ov =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})), ob =>
          Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob))))):
  match lq:
    case False{}:
      Unit{}
    case True{}:
      tlet.mok.v(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})),
        x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, q, v, body, ih, {==},
        Equal.sym(Bool, True{}, El.Quan.live(q), hlq))

def tlet.case.let(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +v: Bk.Term,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, v, body}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, v, body}})):
  match fx:
    case STM.STM.Fx{+n, +T, +o, +hdef, _, _}:
      tlet.mok.l(El.Quan.live(q), x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, q, v, body, ih, {==})

# =============================================================================
# 7. The App seq branch (live arg into a fresh cell nr, then fn's tree on it)
# =============================================================================

def tapp.walk(+aq: Bk.Quan, +fn: Bk.Term, arg: Bk.Term, +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +e: List<&2, Bk.Term>, +ys: List<&2, El.Arg>) ->
  {El.Eval.walk(Bk.Term.App{aq, fn, arg}, e, ys) == Some{Some{El.Term.spine(ys, El.Term.subst(Bk.Term.App{aq, fn, arg}, e, 0n))}} : Maybe<Maybe<Bk.Term>>}:
  match arg:
    case Bk.Term.Var{+i}:
      K.bool.ff({El.Eval.walk(Bk.Term.App{aq, fn, Bk.Term.Var{i}}, e, ys) == Some{Some{El.Term.spine(ys, El.Term.subst(Bk.Term.App{aq, fn, Bk.Term.Var{i}}, e, 0n))}} : Maybe<Maybe<Bk.Term>>}, Equal.sym(Bool, True{}, False{}, hnv))
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      {==}
    case Bk.Term.Let{+q, +a, +b}:
      {==}
    case Bk.Term.Typ{+a}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +a, +b}:
      {==}
    case Bk.Term.Lam{+q, +b}:
      {==}
    case Bk.Term.App{+q, +a, +b}:
      {==}
    case Bk.Term.Sig{+q, +a, +b}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+b}:
      {==}
    case Bk.Term.Enu{+k}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +c}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +c}:
      {==}

def tapp.fvals(fn: Bk.Term, +E: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +ht: {Cg.Cg.takes_term(fn) == True{} : Bool}) ->
  {El.Eval.vals(ds, El.Term.subst(fn, E, 0n), False{}) == True{} : Bool}:
  match fn:
    case Bk.Term.Lam{+q, +b}:
      {==}
    case Bk.Term.Prj{+b}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{+i}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Var{i}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Ref{+k}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Ref{k}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Ann{+a, +b}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Ann{a, b}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Let{+q, +a, +b}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Let{q, a, b}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Typ{+a}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Typ{a}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Min{+a, +b}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Min{a, b}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.All{+q, +a, +b}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.All{q, a, b}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.App{+q, +a, +b}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.App{q, a, b}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Sig{+q, +a, +b}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Sig{q, a, b}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Tup{+q, +a, +b}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Tup{q, a, b}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Enu{+k}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Enu{k}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Lab{+k}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Lab{k}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Eql{+a, +b, +c}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Eql{a, b, c}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Rfl{}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Rfl{}, E, 0n), False{}) == True{} : Bool}, ht)
    case Bk.Term.Rwt{+a, +b, +c}:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(Bk.Term.Rwt{a, b, c}, E, 0n), False{}) == True{} : Bool}, ht)

def tapp.fwd0(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term,
  +o: Bool, +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +es: List<&2, SS.EnvItem>, +next_p: Nat, +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  wf: Or(STM.stm.W(ds, Bk.Term.App{aq, fn, arg}, es, Nil{}, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.App{aq, fn, arg}, es, Nil{}, next_p, p_args, sk))) ->
  STM.stm.Fwd(ds, Bk.Term.App{aq, fn, arg}, es, Nil{}, next_p, p_args, sk):
  match wf:
    case Inl{w}:
      +D = SS.ArgsDrop(next_p, p_args)
      +E = SS.EnvItems.terms(es)
      TANN.tann.call_rch(ds, sk, n, T, sbody, o, p_args, El.Term.spine(D, El.Term.subst(Bk.Term.App{aq, fn, arg}, E, 0n)), hg, hv,
        (%tapp.walk(aq, fn, arg, hnv, E, D) : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), _); w))
    case Inr{f}:
      f

def tapp.fwd.adv(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +D: List<&2, El.Arg>, +aq: Bk.Quan, +Fs: Bk.Term, +As: Bk.Term, +v1: Bk.Term,
  +hvf: {El.Eval.vals(ds, Fs, False{}) == True{} : Bool}, +hl: {El.Quan.live(aq) == True{} : Bool},
  h: Pr.Steps(ds, ct, El.Term.spine(D, Bk.Term.App{aq, Fs, As})), hs: Pr.Steps0(ds, As, v1)) ->
  Pr.Steps(ds, ct, El.Term.spine(D, Bk.Term.App{aq, Fs, v1})):
  (+k, hk) = hs
  +e2 = SE.se.steps.spine_head(k, D, ds, Bk.Term.App{aq, Fs, As}, Bk.Term.App{aq, Fs, v1}, SE.se.steps.app_x(k, ds, aq, Fs, As, v1, hvf, hl, hk))
  PrI.e.steps.trans0(ds, ct, El.Term.spine(D, Bk.Term.App{aq, Fs, As}), El.Term.spine(D, Bk.Term.App{aq, Fs, v1}), h, (k, e2))

def tapp.er3(+L: List<&2, U32>, +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +bd: SS.Bound,
  c: SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))), b: SS.ERoom(L, Bk.Term.App{aq, fn, arg}, bd)) ->
  SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) & (SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) & SS.ERoom(L, Bk.Term.App{aq, fn, arg}, bd)):
  XR.xr.eroom.dup(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn))), c, SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) & (SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) & SS.ERoom(L, Bk.Term.App{aq, fn, arg}, bd)),
    a1 => a2 => (a1, (a2, b)))

def tapp.er2(+L: List<&2, U32>, +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +bd: SS.Bound,
  her: SS.ERoom(L, Bk.Term.App{aq, fn, arg}, bd)) ->
  SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) & (SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) & SS.ERoom(L, Bk.Term.App{aq, fn, arg}, bd)):
  +sf = Pg.Term.size(fn)
  +sa = Pg.Term.size(arg)
  +hk0 = XR.xr.sz.two(0n, sf, sa, N.le_zero(4n))
  +hk = N.le_rw_l(Nat.add(Nat.mul(4n, sa), Nat.mul(4n, sf)), Nat.add(Nat.mul(4n, sf), Nat.mul(4n, sa)), Nat.mul(4n, 1n+Nat.add(sf, sa)),
    PM.pm.add_comm(Nat.mul(4n, sa), Nat.mul(4n, sf)), hk0)
  XR.xr.eroom.dup(L, Bk.Term.App{aq, fn, arg}, bd, her, SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, sf))) & (SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, sf))) & SS.ERoom(L, Bk.Term.App{aq, fn, arg}, bd)),
    a => b => tapp.er3(L, aq, fn, arg, bd,
      PM.pm.eroom.child(L, Bk.Term.App{aq, fn, arg}, arg, bd, Nat.mul(4n, sf), a, hk), b))

def tapp.erb(+x: Hp.Cx, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +bd: SS.Bound,
  her: SS.ERoom(L, Bk.Term.App{aq, fn, arg}, bd),
  +hDs: {SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) == True{} : Bool}) -> SS.ERoom(L1, fn, bd):
  PM.pm.eroom.wk(L1, fn, bd, 0n,
    PM.pm.eroom.next(x, st, st1, L, L1, Bk.Term.App{aq, fn, arg}, fn, bd, Nat.mul(4n, Pg.Term.size(fn)), 0n, her,
      XR.xr.q.mono(Pg.Term.size(fn), Pg.Term.size(Bk.Term.App{aq, fn, arg}),
        N.le_succ(Pg.Term.size(fn), Nat.add(Pg.Term.size(fn), Pg.Term.size(arg)), N.le_add_r(Pg.Term.size(fn), Pg.Term.size(arg)))),
      hDs, N.le_refl(Nat.mul(4n, Pg.Term.size(fn)))))

def tapp.er.tl(+r: Nat, +l: Bool, +t: Bk.Term, es: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie,
  h: SX.sx.ER(Con{SS.EnvItem{r, l, t}, es}, st, rs, x, meta)) -> SX.sx.ER(es, st, rs, x, meta):
  (_, h2) = h
  (_, h3) = h2
  h3

def tapp.bpre(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +v1: Bk.Term,
  +hpe: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool}, +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool}, +hC: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool}, +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  hbase: SX.sx.ER(es, st1, SX.sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller), x, meta)
) -> {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st1), ctx, 1n+nr, mrb, loop_in, st1, L1, es, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, bd) && SS.EnvOk(x, meta, Cg.Cg.ctx.arity(ctx), 1n+nr, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}) == True{} : Bool}:
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hlt_loop : {Nat.is_lt(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), nr, SE.se.nat_le_trans(1n+Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr,
      SE.se.nat_le_add_l(3n, 1n+Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), har))
  +hlnh : {K.Has(Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))) == False{} : Bool} =
    K.bool.or_f(Nat.is_eq(nr, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), K.Has(SS.Scratch(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))),
      SE.se.nat_ne_gt(nr, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), hlt_loop), SX.sx.scr.loop(Cg.Cg.ctx.arity(ctx)))
  +eloop = SE.se.frame_below.reg(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), hF01, hlt_loop, hlnh)
  +h4 : {SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), eloop) :
      {SS.LoopOk(loop_in, _, p_args) == True{} : Bool}
    SX.sx.ep.loop(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnd = K.bool.and_l(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho)
  +hle1 = SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr))
  +h7 : {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), 1n+nr, Con{SS.OwnItem{nr, v1}, os}) == True{} : Bool} =
    K.bool.and_i(SS.RegsNodup(Con{nr, SS.OwnItems.regs(os)}), SS.RegsInRange(Con{nr, SS.OwnItems.regs(os)}, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), 1n+nr),
      K.bool.and_i(Bool.not(K.Has(SS.OwnItems.regs(os), nr)), SS.RegsNodup(SS.OwnItems.regs(os)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), SX.sx.has.out(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, hin)), hnd),
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), 1n+nr),
        K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 1n+nr), har, SX.sx.nat.lt_succ(nr)),
        SE.se.regs_in_range_weaken(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, 1n+nr, hle1, hin)))
  +he0 = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +R1 = SX.sx.Roots(st1, os, p_args, rs_caller)
  +RS2 : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, R1}
  +hag01 = K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01)
  +he1 = SX.sx.env.frame(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, st, st1, L, L1, es, RS2, sp, fs, hle1, he0, hF01, hag01, hA,
    SX.sx.env.dj(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, he0, har), hbase)
  +hr : {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), 1n+nr, nr) == True{} : Bool} =
    K.bool.or_r(Nat.is_lt(nr, Cg.Cg.ctx.arity(ctx)), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr),
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 1n+nr), har, SX.sx.nat.lt_succ(nr)))
  +h8 = SE.se.op.env_ok_cons(x, meta, nregs, Cg.Cg.ctx.arity(ctx), 1n+nr, nr, True{}, v1, st1, L1, es, R1, sp, fs, hr, hC, he1, hA)
  +hEP = SX.sx.ep.mk(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, es, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs,
    SE.se.nat_le_succ_r(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, har), h1n, hz1, h4, SX.sx.ep.lref(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), h7, he1, hA)
  +hPre = K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, es, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st1)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(Con{SS.OwnItem{nr, v1}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) && SS.MemOk(x, st1, st1, L1, bd), SX.sx.VmF(x, meta, st1), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, es, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st1)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(Con{SS.OwnItem{nr, v1}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), SS.MemOk(x, st1, st1, L1, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, es, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st1)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(Con{SS.OwnItem{nr, v1}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, es, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st1)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, es, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st1)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, es, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs), Nat.is_le(mrb, nregs), hEP, hmrb), SE.se.op.img_agree_refl(x, Lg.St.cells(st1))), SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SE.se.mem_ok_self(x, st, st1, L1, bd, hD)), SX.sx.vm.frame(x, meta, st, st1, hfa01, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)))
  K.bool.and_i(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st1), ctx, 1n+nr, mrb, loop_in, st1, L1, es, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, bd), SS.EnvOk(x, meta, Cg.Cg.ctx.arity(ctx), 1n+nr, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}), hPre, h8)

# the arg's cell, as a scrutinee: ScOk from the EnvOk of the env with the arg pushed
def tapp.scok(+x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr1: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +r: Nat, +v1: Bk.Term, +aq: Bk.Quan, +es: List<&2, SS.EnvItem>,
  +h: {SS.EnvOk(x, meta, ar, nr1, st, L, Con{SS.EnvItem{r, True{}, v1}, es}) == True{} : Bool}) ->
  {STM.stm.ScOk(x, meta, ar, nr1, st, L, Cg.Cg.Scrut.cell{r}, aq, v1) == True{} : Bool}:
  +c = Lg.St.reg(st, r)
  +A = SS.EnvRegValid(ar, nr1, r)
  +B = Hp.V.in(x, st, L, c)
  +C = SS.V.held.at(x, meta, st, c, 0n, v1)
  +D = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
  +E = Bool.not(True{}) || El.Eval.vals(Hp.Cx.ds(x), v1, False{})
  +F = SS.EnvOk(x, meta, ar, nr1, st, L, es)
  K.bool.and_l(A && B && C && D, E, K.bool.and_l(A && B && C && D && E, F, h))

# the arg's cell is the head root
def tapp.rt(+st1: Cr.Cir.State, +nr: Nat, +aq: Bk.Quan, +v1: Bk.Term, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>) ->
  {STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{nr}, aq, v1}, Nil{}}, st1, SX.sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller)) == True{} : Bool}:
  +c = Lg.St.reg(st1, nr)
  +cs = Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c)
  +RS1 = SX.sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller)
  +LUe = STM.stm.StB(st1, c)
  +h1 = K.bool.or_l(SE.se.Sub(cs, cs), STM.stm.RtInB(SX.sx.Roots(st1, os, p_args, rs_caller), st1, c), SE.se.sub.refl(cs))
  K.bool.and_i(STM.stm.RtInB(RS1, st1, c) || LUe, True{}, K.bool.or_l(STM.stm.RtInB(RS1, st1, c), LUe, h1), {==})

def tapp.k0(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +mrb: Nat, +ulb: Bool,
  hb: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, fn, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hp1: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hlvf: {SS.LiveVarsOk(es, fn, 0n) == True{} : Bool},
  +hnmf: {STM.stm.NamesOk(Hp.Cx.ks(x), fn) == True{} : Bool},
  +hle: {Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hl: {El.Quan.live(aq) == True{} : Bool},
  +hvf: {El.Eval.vals(Hp.Cx.ds(x), El.Term.subst(fn, SS.EnvItems.terms(es), 0n), False{}) == True{} : Bool},
  fwd: STM.stm.Fwd(Hp.Cx.ds(x), Bk.Term.App{aq, fn, arg}, es, Nil{}, next_p, p_args, SE.se.ctx.self_k(ctx)),
  hroot: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  herL: SS.ERoom(L, Bk.Term.App{aq, fn, arg}, bd),
  +st1: Cr.Cir.State,
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  cv: SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(arg, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn))), st1)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  (+L1, cp1) = cv
  (+v1, cp2) = cp1
  (+hcv, hsk) = cp2
  (hs0, hk01x) = hsk
  +hk01 : {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} = hk01x
  +ds = Hp.Cx.ds(x)
  +sk = SE.se.ctx.self_k(ctx)
  +ar = Cg.Cg.ctx.arity(ctx)
  +qm = SE.se.ctx.qmask(ctx)
  +E = SS.EnvItems.terms(es)
  +F = El.Term.subst(fn, E, 0n)
  +Av = El.Term.subst(arg, E, 0n)
  +D = SS.ArgsDrop(next_p, p_args)
  +bdS = SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))
  +R1 = SX.sx.Roots(st1, os, p_args, rs_caller)
  +A1 = SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, R1}, sp, fs, [])
  +A2 = SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)})
  +A3 = El.Eval.vals(ds, v1, False{})
  +A4 = SS.MemOk(x, st, st1, L1, bdS)
  +A5 = El.Quan.fits(Bk.Quan.Q1{}, v1)
  +g4 = K.bool.and_l(A1 && A2 && A3 && A4, A5, hcv)
  +g3 = K.bool.and_l(A1 && A2 && A3, A4, g4)
  +hDs = K.bool.and_r(A1 && A2 && A3, A4, g4)
  +g2 = K.bool.and_l(A1 && A2, A3, g3)
  +hC = K.bool.and_r(A1 && A2, A3, g3)
  +hA = K.bool.and_l(A1, A2, g2)
  +hF01 = K.bool.and_r(A1, A2, g2)
  +hD = MRM.mr.mem.wk(x, st, st1, L1, bd, Nat.mul(4n, Pg.Term.size(fn)), hDs)
  +hep = SX.sx.pp.ep(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +hvm = SX.sx.pp.vm(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho0 = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), ho0)
  +hpo = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +mp = SX.sx.vm.mp(x, meta, st, hvm)
  +rm1 = SX.sx.vm.rm(x, meta, st1, SX.sx.vm.frame(x, meta, st, st1, hfa01, hvm))
  +hoq1 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{nr, z}, SS.OwnItems.regs(os), owned, ho)
  +ss1 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{nr}, aq, v1}, Nil{}}
  +os1 : List<&2, SS.OwnItem> = Con{SS.OwnItem{nr, v1}, os}
  +RS1 = SX.sx.Roots(st1, os1, p_args, rs_caller)
  +hsv1 : {STM.stm.ScVals(ds, ss1) == True{} : Bool} =
    K.bool.and_i(Bool.not(El.Quan.live(aq)) || El.Eval.vals(ds, v1, False{}), True{}, K.bool.or_r(Bool.not(El.Quan.live(aq)), El.Eval.vals(ds, v1, False{}), hC), {==})
  +hal1 : {STM.stm.AllLive(ss1) == True{} : Bool} = K.bool.and_i(El.Quan.live(aq), True{}, hl, {==})
  fwd1 : STM.stm.Fwd(ds, fn, es, ss1, next_p, p_args, sk) =
    tapp.fwd.adv(ds, SS.CallTerm(sk, p_args), D, aq, F, Av, v1, hvf, hl, fwd, SE.se.steps0.to_steps(ds, Av, v1, bdS, hs0))
  hw21 : STM.stm.W2(ds, fn, es, ss1, next_p, p_args, sbody, sk) =
    Inl{(Inr{fwd1}, K.bool.and_i(SS.LiveVarsOk(es, fn, 0n), STM.stm.ScVals(ds, ss1), hlvf, hsv1))}
  +hhd1 = K.bool.or_l(STM.stm.AllLive(ss1), SG.tg5.Ef(fn, 1n), hal1)
  herB = tapp.erb(x, st, st1, L, L1, aq, fn, arg, bd, herL, hDs)
  SX.sx.er.use2(es, st1, RS1, x, meta,
    SS.Exec(x, bd, R.Funcs(extra), sb, st1,
      st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
    SX.sx.er.dup(es, st1, RS1, x, meta,
      tapp.er.tl(nr, True{}, v1, es, st1, RS1, x, meta,
        SX.sx.er.child(es, x, meta, nregs, ar, nr, st, st1, L, L1, os, p_args, rs_caller, sp, fs, v1, hF01, har, hin, hpl,
          henv, mp, rm1, hcgh, hk01, hA, K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01), hroot))),
    ra => rb =>
      +hpbe = tapp.bpre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, mrb, loop_in, st, st1, L, L1, es, os, p_args, rs_caller, sp, fs, bd, v1,
        hp1, hmrb, h1n, hfa01, hz1, hA, hF01, hC, hD, ra)
      +P1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st1), ctx, 1n+nr, mrb, loop_in, st1, L1, es, os1, p_args, rs_caller, sp, fs, bd)
      +EO = SS.EnvOk(x, meta, ar, 1n+nr, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es})
      +hpb = K.bool.and_l(P1, EO, hpbe)
      +hsc1 = tapp.scok(x, meta, ar, 1n+nr, st1, L1, nr, v1, aq, es, K.bool.and_r(P1, EO, hpbe))
      +P2 = STM.stm.ScsOk(x, meta, ar, 1n+nr, st1, L1, ss1)
      +P3 = Nat.is_le(next_p, ar)
      +P4 = (SS.LiveVarsOk(es, fn, 0n) && STM.stm.ScVals(ds, ss1)) || SG.tg5.Ef(fn, 1n)
      +P5 = STM.stm.NamesOk(Hp.Cx.ks(x), fn)
      +P6 = SG.tg5.Sg(fn, 1n, SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
      +P7 = STM.stm.ScRt(ss1, st1, RS1)
      +h2 = K.bool.and_i(STM.stm.ScOk(x, meta, ar, 1n+nr, st1, L1, Cg.Cg.Scrut.cell{nr}, aq, v1), True{}, hsc1, {==})
      +h4 = K.bool.or_l(SS.LiveVarsOk(es, fn, 0n) && STM.stm.ScVals(ds, ss1), SG.tg5.Ef(fn, 1n),
        K.bool.and_i(SS.LiveVarsOk(es, fn, 0n), STM.stm.ScVals(ds, ss1), hlvf, hsv1))
      +h6 = K.bool.or_r(SG.tg5.Sg(fn, 1n, SS.ArgsDrop(next_p, p_args)), Nat.is_le(ar, next_p), hle)
      +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, 1n+nr, mrb, next_p, loop_in, st1, L1, es, ss1, os1, p_args, rs_caller, sp, fs, bd, fn) == True{} : Bool} =
        K.bool.and_i(P1 && P2 && P3 && P4 && P5 && P6, P7,
          K.bool.and_i(P1 && P2 && P3 && P4 && P5, P6,
            K.bool.and_i(P1 && P2 && P3 && P4, P5,
              K.bool.and_i(P1 && P2 && P3, P4,
                K.bool.and_i(P1 && P2, P3, K.bool.and_i(P1, P2, hpb, h2), hnp), h4), hnmf), h6), tapp.rt(st1, nr, aq, v1, os, p_args, rs_caller))
      SE.se.exec.wk(x, bd, R.Funcs(extra), sb, st1,
        st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st1, p_args, rs_caller, sp, fs, bd, st2),
        st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
        +st2 => p => tlet.tp.compose(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, st1, L1, p_args, rs_caller, sp, fs, bd, hfa01, hD, SE.se.kept.app_r(st, st1, SS.ParamRts(st, p_args), rs_caller, SE.se.kept.app_r(st, st1, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), hk01)), SX.sx.ep.rc(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
          SX.sx.prts.eq(st, st1, ar, nr, p_args, hF01, hpl, har), st2, p),
        hb(st1, L1, es, ss1, os1, p_args, rs_caller, sp, fs, bd, loop_in, he, {==}, hoq1, hpre1, hhd1, hw21, rb, tb, hfr, herB)))

# the arg's value into cell nr (as a Q1 value: the arg cell needs no data check)
def tapp.val(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  ih1: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, arg, nr, Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, False{}}),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpe: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hvpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), arg) && SS.LiveVarsOk(es, arg, 0n) == True{} : Bool},
  +hvf: {El.Eval.vals(Hp.Cx.ds(x), El.Term.subst(fn, SS.EnvItems.terms(es), 0n), False{}) == True{} : Bool},
  +hl: {El.Quan.live(aq) == True{} : Bool},
  tbV: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(arg, SS.EnvItems.terms(es), 0n), bd),
  herV: SS.ERoom(L, arg, bd),
  hrootV: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), sa, st, st1 => SX.sx.MidP(cfa, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs,
    Bk.Term.App{aq, El.Term.subst(fn, SS.EnvItems.terms(es), 0n), El.Term.subst(arg, SS.EnvItems.terms(es), 0n)}, bd,
    s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(arg, SS.EnvItems.terms(es), 0n), bd, s), st1)):
  +E = SS.EnvItems.terms(es)
  +F = El.Term.subst(fn, E, 0n)
  +Av = El.Term.subst(arg, E, 0n)
  +ar = Cg.Cg.ctx.arity(ctx)
  +sk = SE.se.ctx.self_k(ctx)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho0 = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), ho0)
  +hpo = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  SX.sx.mid.of_nt(cfa, cfa, extra, x, meta, nregs, sk, ar, nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.App{aq, F, Av}, bd, 1n+nr, nr, Av,
    s => SX.sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, Av, bd, s), sa,
    SX.sx.bool.nor(cfa),
    hst => SE.se.stuck.app_x(Hp.Cx.ds(x), aq, F, Av, hvf, hl, hst),
    +st1 => h => SX.sx.cv.of(x, meta, nregs, sk, ar, nr, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, Av, bd, hin, hpl, har, st1, h),
    ih1(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, Unit{}, he, ho, hvpre, tbV, herV, hrootV))

def tapp.vphase(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +ys: List<&2, El.Arg>,
  +heqa: {Some{Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, False{}}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})) : Maybe<&2, Cg.Cg.Out>},
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpeS: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) == True{} : Bool},
  +hvpre: {SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, 1n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), arg) && SS.LiveVarsOk(es, arg, 0n) == True{} : Bool},
  +hvf: {El.Eval.vals(Hp.Cx.ds(x), El.Term.subst(fn, SS.EnvItems.terms(es), 0n), False{}) == True{} : Bool},
  +hl: {El.Quan.live(aq) == True{} : Bool},
  tbT: SS.TermBound(Hp.Cx.ds(x), Bk.Term.App{aq, El.Term.subst(fn, SS.EnvItems.terms(es), 0n), El.Term.subst(arg, SS.EnvItems.terms(es), 0n)}, bd),
  herV: SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))),
  hrootV: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), sa, st,
    st1 => SX.sx.MidP(cfa, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs,
      El.Term.spine(ys, Bk.Term.App{aq, El.Term.subst(fn, SS.EnvItems.terms(es), 0n), El.Term.subst(arg, SS.EnvItems.terms(es), 0n)}), bd,
      s => SX.sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(arg, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn))), s), st1)):
  +E = SS.EnvItems.terms(es)
  +F = El.Term.subst(fn, E, 0n)
  +Av = El.Term.subst(arg, E, 0n)
  +ds = Hp.Cx.ds(x)
  +sk = SE.se.ctx.self_k(ctx)
  +ar = Cg.Cg.ctx.arity(ctx)
  +k4 = Nat.mul(4n, Pg.Term.size(fn))
  +bdS = SS.BdShrink(bd, k4)
  +AT : Bk.Term = Bk.Term.App{aq, F, Av}
  +hep = SX.sx.pp.ep(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS, hpeS)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hvmk = SX.sx.pp.vm(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS, hpeS)
  ih1 : SX.sx.MOk(x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, 1n+nr, False{}, arg, nr, Some{Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, False{}}}) =
    (%Equal.sym(Maybe<&2, Cg.Cg.Out>, Some{Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, False{}}}, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})), heqa) :
      SX.sx.MOk(x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, 1n+nr, False{}, arg, nr, _);
      SXT.sxt.main(128n, x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr},
        G4.tg4.res(128n, x, meta, extra, ctx, STM.stm.kl.res(x, meta, extra, ctx, kb), st, nregs, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hcgh, hvmk)))
  tlet.exec.lift(cfa, extra, x, meta, nregs, sk, ar, nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, ys, AT, bd,
    s => SX.sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, Av, bdS, s), sa,
    SX.sx.let.vwk(cfa, extra, x, meta, nregs, sk, ar, nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, AT, bd, k4,
      s => SX.sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, Av, bdS, s), sa,
      tapp.val(x, meta, extra, nregs, Lg.St.cells(st), ctx, env, owned, nr, aq, fn, arg, sa, mra, dpa, cfa, uea, ula, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS,
        ih1, he, ho, hpeS, hvpre, hvf, hl,
        MRM.mr.tb.shrink(ds, Av, bd, k4, SE.se.tb.app_x(ds, aq, F, Av, bd, hvf, hl, tbT)),
        herV, hrootV)))

def tapp.sok3(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool,
  +heqa: {Some{Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, False{}}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})) : Maybe<&2, Cg.Cg.Out>},
  +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hb: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, fn, sb, mrb, ulb, False{}),
  +hl: {El.Quan.live(aq) == True{} : Bool},
  +ht: {Cg.Cg.takes_term(fn) == True{} : Bool},
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrb), next_p, loop_in, st, L, es, Nil{}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.App{aq, fn, arg}) == True{} : Bool},
  +hnpe: {Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  wf: Or(STM.stm.W(Hp.Cx.ds(x), Bk.Term.App{aq, fn, arg}, es, Nil{}, next_p, p_args, sbody), STM.stm.Fwd(Hp.Cx.ds(x), Bk.Term.App{aq, fn, arg}, es, Nil{}, next_p, p_args, SE.se.ctx.self_k(ctx))),
  +lv: {SS.LiveVarsOk(es, Bk.Term.App{aq, fn, arg}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Nil{}) == True{} : Bool},
  hr2: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) & SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  her3: SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) & (SS.ERoom(L, arg, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(fn)))) & SS.ERoom(L, Bk.Term.App{aq, fn, arg}, bd)),
  tb5: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd) & SX.sx.TB4(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  (hrV, hrB) = hr2
  (herP, herQ) = her3
  (herV, herL) = herQ
  (tbA, t4) = tb5
  (tbB, t3) = t4
  (tbC, t2) = t3
  (tbD, tbE) = t2
  +ds = Hp.Cx.ds(x)
  +sk = SE.se.ctx.self_k(ctx)
  +ar = Cg.Cg.ctx.arity(ctx)
  +qm = SE.se.ctx.qmask(ctx)
  +E = SS.EnvItems.terms(es)
  +F = El.Term.subst(fn, E, 0n)
  +Av = El.Term.subst(arg, E, 0n)
  +AT : Bk.Term = Bk.Term.App{aq, F, Av}
  +D = SS.ArgsDrop(next_p, p_args)
  +T2 = El.Term.spine(D, AT)
  +CT = SS.CallTerm(sk, p_args)
  +k4 = Nat.mul(4n, Pg.Term.size(fn))
  +bdS = SS.BdShrink(bd, k4)
  +mr = Cg.Cg.nat_max(mra, mrb)
  +m0 = Lg.St.cells(st)
  +tl : Bk.Term = Bk.Term.App{aq, fn, arg}
  +p1 = SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +p2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, Nil{})
  +p3 = Nat.is_le(next_p, ar)
  +p4 = (SS.LiveVarsOk(es, tl, 0n) && STM.stm.ScVals(ds, Nil{})) || SG.tg5.Ef(tl, 0n)
  +p5 = STM.stm.NamesOk(Hp.Cx.ks(x), tl)
  +p6 = SG.tg5.Sg(tl, 0n, SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +p7 = STM.stm.ScRt(Nil{}, st, SX.sx.Roots(st, os, p_args, rs_caller))
  +h6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, hpre)
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +g4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h5)
  +hnm = K.bool.and_r(p1 && p2 && p3 && p4, p5, h5)
  +g3 = K.bool.and_l(p1 && p2 && p3, p4, g4)
  +g2 = K.bool.and_l(p1 && p2, p3, g3)
  +hnp = K.bool.and_r(p1 && p2, p3, g3)
  +hp1 = K.bool.and_l(p1, p2, g2)
  +hnmf = K.bool.and_l(STM.stm.NamesOk(Hp.Cx.ks(x), fn), SE.ExprNamesOk(Hp.Cx.ks(x), arg), hnm)
  +hnma = K.bool.and_r(STM.stm.NamesOk(Hp.Cx.ks(x), fn), SE.ExprNamesOk(Hp.Cx.ks(x), arg), hnm)
  +hlvL = K.bool.and_l(SS.LiveVarsOk(es, tl, 0n), STM.stm.ScVals(ds, Nil{}), lv)
  +hlvf = G4.tg4.mp(SS.LiveVarsOk(es, tl, 0n), SS.LiveVarsOk(es, fn, 0n), G4.tg4.lvo_appl(es, aq, fn, arg, 0n, hl), hlvL)
  +hlva = G4.tg4.mp(SS.LiveVarsOk(es, tl, 0n), SS.LiveVarsOk(es, arg, 0n), G4.tg4.lvo_appr(es, aq, fn, arg, 0n, hl), hlvL)
  +hvf = tapp.fvals(fn, E, ds, ht)
  +enp = SG.tg5.nat_eq_ok(next_p, ar, hnpe)
  +hle : {Nat.is_le(ar, next_p) == True{} : Bool} = (%Equal.sym(Nat, next_p, ar, enp) : {Nat.is_le(ar, _) == True{} : Bool}; SE.se.nat_le_refl(ar))
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +har = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harn = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, nregs, har, hnrle)
  +hpo = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hamm = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
  +hmr = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +hmra = SE.se.nat_le_trans(mra, mr, nregs, MR.sxm.max_l(mra, mra, mrb, SE.se.nat_le_refl(mra)), hmr)
  +hmrb = SE.se.nat_le_trans(mrb, mr, nregs, MR.sxm.max_r(mrb, mra, mrb, SE.se.nat_le_refl(mrb)), hmr)
  +hm1 : {Nat.is_le(1n+nr, mra) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, Cg.Cg.Out>, Some{Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, False{}}}, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})), heqa) : MR.sxm.MrE(1n+nr, _);
      MR.sxm.main(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr}))
  +h1n = SE.se.nat_le_trans(1n+nr, mra, nregs, hm1, hmra)
  +hv = STE.ste.ct_vals(ds, sk, p_args, qm, hamm)
  +hpeS = SX.sx.pre.shrink(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, k4, arg, hp1, herP)
  +hvpre = G4.tg4.xpre(x, meta, nregs, m0, ctx, nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS, arg,
    tlet.pre.mr(x, meta, nregs, m0, ctx, nr, mr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bdS, hpeS, hmra), hnma, hlva, hm1)
  G4.tg4.steps_dup(ds, CT, T2, tapp.fwd0(ds, sk, n, T, sbody, o, aq, fn, arg, hnv, es, next_p, p_args, hdef, hv, wf),
    SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, ar, sa, sb), st,
      st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
    fA => fR => G4.tg4.steps_dup(ds, CT, T2, fR,
      SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, ar, sa, sb), st,
        st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
      fB => fK =>
        SX.sx.mid.seq(cfa, extra, x, meta, nregs, sk, ar, nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, T2, bd,
          s => SX.sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, Av, bdS, s),
          sa, sb, st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), harn,
          tapp.vphase(x, meta, extra, nregs, ctx, kb, env, owned, nr, aq, fn, arg, sa, mra, dpa, cfa, uea, ula, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, D,
            heqa, he, ho, hpeS, hvpre, hvf, hl,
            SE.se.tb.spine_head(D, ds, AT, bd,
              SE.se.termbound.step0(ds, CT, T2, bd, tbA, SE.se.steps0.of_steps(ds, CT, T2, bd, tlet.s0of(ds, CT, T2, fA), tbB))),
            herV, hrV),
          +st1 => +hfa => +hz => cv =>
            tapp.k0(x, meta, extra, nregs, ctx, sbody, env, owned, next_p, nr, aq, fn, arg, sb, mr, mrb, ulb, hb,
              st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hp1, hnp, hlvf, hnmf, hle, hmrb, h1n, hl, hvf,
              fK, hrB, tbC, hfr, herL, st1, hfa, hz, cv),
          tlet.fl(cfa, x, meta, nregs, sk, ar, qm, nr, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, T2, bd, tbD,
            SE.se.steps1.of_steps(ds, CT, T2, bd, fB, tbE)))))

def tapp.sok2(ss: List<&2, STM.STM.Sc>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool,
  +heqa: {Some{Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, False{}}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})) : Maybe<&2, Cg.Cg.Out>},
  +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hb: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, fn, sb, mrb, ulb, False{}),
  +hl: {El.Quan.live(aq) == True{} : Bool},
  +ht: {Cg.Cg.takes_term(fn) == True{} : Bool},
  +hB: {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +hs: {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mra, mrb), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.App{aq, fn, arg}) == True{} : Bool},
  hw2: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.App{aq, fn, arg}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  her: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  herm: SS.ERoom(L, Bk.Term.App{aq, fn, arg}, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match ss:
    case Nil{}:
      match hw2:
        case Inl{p}:
          (wf, lv) = p
          tapp.sok3(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, owned, next_p, nr, aq, fn, arg, hnv,
            sa, mra, dpa, cfa, uea, ula, heqa, sb, mrb, ulb, hb, hl, ht, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
            he, ho, hpre, K.bool.and_r(List.is_empty(&2, Cg.Cg.Scrut, scruts), Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)), hB), wf, lv,
            SX.sx.er.dup(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta, her),
            tapp.er2(L, aq, fn, arg, bd, herm),
            SX.sx.tb.five(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd, tb), hfr)
        case Inr{p}:
          (stk, ef) = p
          K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), st,
            st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
            (%G4.tg4.ef_app(aq, fn, arg, hnv, 0n) : {_ == True{} : Bool}; ef))
    case Con{STM.STM.Sc{+s0, +q0, +v0}, +rest}:
      K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), st,
        st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        (%Equal.sym(List<&2, Cg.Cg.Scrut>, STM.stm.scs(Con{STM.STM.Sc{s0, q0, v0}, rest}), scruts, hs) :
          {List.is_empty(&2, Cg.Cg.Scrut, _) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool}; hB))

def tapp.sok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool,
  +heqa: {Some{Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, False{}}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})) : Maybe<&2, Cg.Cg.Out>},
  +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hb: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, fn, sb, mrb, ulb, False{}),
  +hl: {El.Quan.live(aq) == True{} : Bool},
  +ht: {Cg.Cg.takes_term(fn) == True{} : Bool},
  +hB: {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool}
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, arg},
    Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), Cg.Cg.nat_max(mra, mrb), ulb, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +he => +hs => +ho => +hpre => +hhd => hw2 => her => tb => hfr => herm =>
    tapp.sok2(ss, x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, aq, fn, arg, hnv,
      sa, mra, dpa, cfa, uea, ula, heqa, sb, mrb, ulb, hb, hl, ht, hB, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
      he, hs, ho, hpre, hw2, her, tb, hfr, herm)

def tapp.mok.j(hnta: Bool,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool,
  +heqa: {Some{Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, hnta}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})) : Maybe<&2, Cg.Cg.Out>},
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  hb: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, fn, sb, mrb, ulb, False{}),
  +hl: {El.Quan.live(aq) == True{} : Bool},
  +ht: {Cg.Cg.takes_term(fn) == True{} : Bool},
  +hB: {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool}
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, arg}, False{},
    Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, hnta}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  match hnta:
    case True{}:
      Unit{}
    case False{}:
      tapp.sok(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, aq, fn, arg, hnv,
        sa, mra, dpa, cfa, uea, ula, heqa, sb, mrb, ulb, hb, hl, ht, hB)

def tapp.mok.b(m2: Maybe<&2, Cg.Cg.Out>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool, +hnta: Bool,
  +heqa: {Some{Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, hnta}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})) : Maybe<&2, Cg.Cg.Out>},
  hm2: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, fn, False{}, m2),
  +hl: {El.Quan.live(aq) == True{} : Bool},
  +ht: {Cg.Cg.takes_term(fn) == True{} : Bool},
  +hB: {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool}
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, arg}, False{},
    Cg.Cg.bind_out(m2, ob => Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, hnta}, ob))):
  match m2:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
      tapp.mok.j(hnta, x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, aq, fn, arg, hnv,
        sa, mra, dpa, cfa, uea, ula, heqa, sb, mrb, dpb, cfb, ueb, ulb, hntb, hm2, hl, ht, hB)

def tapp.mok.v(m1: Maybe<&2, Cg.Cg.Out>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx), +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term, +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +e1: {m1 == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})) : Maybe<&2, Cg.Cg.Out>},
  +hl: {El.Quan.live(aq) == True{} : Bool},
  +ht: {Cg.Cg.takes_term(fn) == True{} : Bool},
  +hB: {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool}
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, arg}, False{},
    Cg.Cg.bind_out(m1, oa =>
      Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})), ob =>
        Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), oa, ob)))):
  match m1:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sa, +mra, +dpa, +cfa, +uea, +ula, +hnta}}:
      tapp.mok.b(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})),
        x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, aq, fn, arg, hnv,
        sa, mra, dpa, cfa, uea, ula, hnta, e1,
        tlet.ihb(x, meta, extra, nregs, ctx, sbody, f, ih, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, fn), hl, ht, hB)

def tapp.app.inner(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  c: Bool
) -> {c == El.Quan.live(aq) && Cg.Cg.takes_term(fn) : Bool} -> {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, arg}, False{},
    Cg.Cg.tbr.bool(c, _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})), oa =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})), ob =>
          Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), oa, ob))), _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr})))):
  match c:
    case True{}:
      +hc => +hB =>
        +hc2 = Equal.sym(Bool, True{}, El.Quan.live(aq) && Cg.Cg.takes_term(fn), hc)
        tapp.mok.v(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})),
          x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, arg, hnv, ih, {==},
          K.bool.and_l(El.Quan.live(aq), Cg.Cg.takes_term(fn), hc2), K.bool.and_r(El.Quan.live(aq), Cg.Cg.takes_term(fn), hc2), hB)
    case False{}:
      +hc => +hB => G4.tg4.tail.mok(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, arg}, +e => G4.tg4.walk_app(aq, fn, arg, hnv, e), +n => G4.tg4.ef_app(aq, fn, arg, hnv, n), Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr})))({==}, hB)

def tapp.app.sel(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  b: Bool
) -> {b == List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) : Bool} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, arg}, False{},
    Cg.Cg.tbr.bool(b, _ => Cg.Cg.tbr.bool(El.Quan.live(aq) && Cg.Cg.takes_term(fn), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})), oa =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})), ob =>
          Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), oa, ob))), _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}))), _ => None{})):
  match b:
    case True{}:
      +hb => tapp.app.inner(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, arg, hnv, ih, El.Quan.live(aq) && Cg.Cg.takes_term(fn))({==}, Equal.sym(Bool, True{}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)), hb))
    case False{}:
      +hb => Unit{}

def tapp.app.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  kb: STM.stm.KL(x, meta, extra, ctx),
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, arg: Bk.Term,
  +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}})):
  match arg:
    case Bk.Term.Var{+i}:
      K.bool.ff(STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{i}}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{i}}})), Equal.sym(Bool, True{}, False{}, hnv))
    case Bk.Term.Ref{+k}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ref{k}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Ann{+a, +b}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ann{a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Let{+q, +a, +b}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Let{q, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Typ{+a}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Typ{a}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Min{+a, +b}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Min{a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.All{+q, +a, +b}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.All{q, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Lam{+q, +b}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lam{q, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.App{+q, +a, +b}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.App{q, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Sig{+q, +a, +b}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Sig{q, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Tup{+q, +a, +b}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Tup{q, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Prj{+b}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Prj{b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Enu{+k}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Enu{k}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Lab{+k}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lab{k}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Mat{+k, +a, +b}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Mat{k, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Efq{}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Efq{}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Eql{+a, +b, +c}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Eql{a, b, c}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Rfl{}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rfl{}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Rwt{+a, +b, +c}:
      tapp.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rwt{a, b, c}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})

def tapp.app.fx(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}})):
  match fx:
    case STM.STM.Fx{+n, +T, +o, +hdef, +har4, +hnm}:
      tapp.app.go(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, arg, hnv, ih)

def tapp.case.app(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan,
  +fn: Bk.Term,
  +arg: Bk.Term,
  +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}})):
  tapp.app.fx(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, aq, fn, arg, hnv, ih, fx, kb)

