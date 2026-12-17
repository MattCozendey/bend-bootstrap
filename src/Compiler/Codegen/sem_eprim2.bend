# compiler: helpers for sem_expr's se.op.emit_prim2 (filled in sem_expr_ops3)
# ==========================================================================
# Does not import sem_expr_ops3, so that sem_expr_ops3 can import it.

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
import ../Machine/header/spec.bend as Hs
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/am/impl.bend as AP
import ../Machine/heap/spec.bend as Hp
import ../Machine/heap/view.bend as HpV
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CS
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_vm.bend as VM
import ./sem_vm_make.bend as VMK
import ./sem_tree_bail.bend as STB
import ./sem_tree_makeapp.bend as SMA
import ./sem_img_root.bend as SIR
import ../Machine/routines/prims.bend as RP
import ../Cir/simulation_numbers.bend as Z
import ./sem_inline_prims.bend as IPr

def ep2.file() -> Unit:
  Unit{}

# =============================================================================
# Section 1: small facts
# =============================================================================

# the roots of the law, after the arguments
def ep2.RR(+st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>) -> List<&2, Hp.Rt>:
  List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))

# room for no new cell, from MemOk
def ep2.room0(+x: Hp.Cx, +st: Cr.Cir.State, +s: Cr.Cir.State, +L: List<&2, U32>, bd: SS.Bound,
  +hm: {SS.MemOk(x, st, s, L, bd) == True{} : Bool}) -> SE.BdRoom(x, 0n, L, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +p = K.bool.and_l(Nat.is_le(List.length(&2, U32, L), cap) && R.Hw(st, s, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s), R.Stat(st)), hm)
      K.bool.and_l(Nat.is_le(List.length(&2, U32, L), cap), R.Hw(st, s, Hp.Cx.fi(x), cap), p)

# FrameBelow carries over to a state with the same registers
def ep2.fb_regs(+st: Cr.Cir.State, +s1: Cr.Cir.State, +s3: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>,
  +hfb: {SS.FrameBelow(st, s1, nr, ws) == True{} : Bool},
  +he: {Lg.St.regs(s3) == Lg.St.regs(s1) : List<&2, U32>},
  +hsf: {SS.SameFixed(st, s3) == True{} : Bool}) -> {SS.FrameBelow(st, s3, nr, ws) == True{} : Bool}:
  +hk1 = K.bool.and_l(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s1), nr, ws, 0n), SS.SameFixed(st, s1), hfb)
  +hk3 : {SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s3), nr, ws, 0n) == True{} : Bool} =
    %Equal.sym(List<&2, U32>, Lg.St.regs(s3), Lg.St.regs(s1), he) :
      {SS.RegsKeptBelow(Lg.St.regs(st), _, nr, ws, 0n) == True{} : Bool}
    hk1
  K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s3), nr, ws, 0n), SS.SameFixed(st, s3), hk3, hsf)

def ep2.reg_regs(+s1: Cr.Cir.State, +s3: Cr.Cir.State, +r: Nat,
  +he: {Lg.St.regs(s3) == Lg.St.regs(s1) : List<&2, U32>}) -> {Lg.St.reg(s3, r) == Lg.St.reg(s1, r) : U32}:
  match s1 s3:
    case Cr.Cir.State{+r1, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{+r3, _, _, _, _, _, _, _, _, _, _}:
      Equal.cong(List<&2, U32>, U32, z => Maybe.default(&2, U32, List.get(&2, U32, z, r), 0), r3, r1, he)

# KEPT GAP: SE.DecB (the post of one dec) and VMK.MakeSSB's post do not say that the
# other roots' cells are kept (SS.Kept), so the two lemmas below cannot be proven
# from them. Fix: add {SS.Kept(st, s1, rs)} to DecB and to the MakeSSB post.
def ep2.kept.dec(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rt: Hp.Rt, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{rt, rs}, sp, fs, []) == True{} : Bool},
  +hdb: {SE.DecB(x, meta, nregs, st, L, rs, sp, fs, s1, L2) == True{} : Bool}) ->
  {SS.Kept(st, s1, rs) == True{} : Bool}:
  SE.se.gap.dec_kept(x, meta, nregs, st, L, L2, rs, sp, fs, s1, hdb)

def ep2.kept.make(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +dst: Nat, +t: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hmb: {VMK.vmk.MakeB(x, meta, nregs, st, L, rs, sp, fs, dst, t, R.Alloc.cell(st), s1) == True{} : Bool}) ->
  {SS.Kept(st, s1, rs) == True{} : Bool}:
  +A = R.Alloc.cell(st)
  K.bool.and_r(SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) &&
    Lg.St.kept(st, s1, [dst]) && U32.is_eq(Lg.St.reg(s1, dst), A) &&
    Nat.is_le(R.Stat(s1), R.Stat(st)) && R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    SS.Kept(st, s1, rs), hmb)

# Kept is transitive (V.cells reads only the fields that KCells keeps; fuel next does not go down).
# Like SE.se.kept.trans, but without its CgH premise.
def ep2.kept.trans(+x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +hrts: {SS.Rts(rs, x, meta, st1) == True{} : Bool},
  +h12: {SS.Kept(st1, st2, rs) == True{} : Bool},
  +h23: {SS.Kept(st2, st3, rs) == True{} : Bool}) -> {SS.Kept(st1, st3, rs) == True{} : Bool}:
  SE.se.kept.trans_r(x, meta, st1, st2, st3, rs, hrts, h12, h23)

# copies of sem_expr_ops3 helpers (ops3c. = ops3.)
def ops3c.bdroom_mono(+x: Hp.Cx, +n: Nat, +L: List<&2, U32>, +L2: List<&2, U32>, bd: SS.Bound,
  hr: SE.BdRoom(x, n, L, bd),
  +hle: {Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) == True{} : Bool}) -> SE.BdRoom(x, n, L2, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      SE.se.nat_le_trans(Nat.add(n, List.length(&2, U32, L2)), Nat.add(n, List.length(&2, U32, L)), cap,
        SE.se.nat_le_add_both(n, n, List.length(&2, U32, L2), List.length(&2, U32, L), SE.se.nat_le_refl(n), hle), hr)

# one dec of a root at the head, keeping the room

def ops3c.dec1.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State, +s1: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +n: Nat, +rt: Hp.Rt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{rt, rs}, sp, fs, []) == True{} : Bool},
  +hsa0: {SS.SameFixed(st0, st) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool},
  +hmem0: {SS.MemOk(x, st0, st, L, bd) == True{} : Bool},
  +hreg: {Lg.St.regs(st) == Lg.St.regs(st0) : List<&2, U32>},
  hroom: SE.BdRoom(x, n, L, bd),
  q1: SE.se.DecPost(x, meta, nregs, st, L, rs, sp, fs, s1),
  -G: Type,
  k: @+L2:List<&2, U32> -> @+hcg:{SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) == True{} : Bool} ->
    @hacc2:SE.se.DecAcc(x, meta, st0, s1, L2, bd) -> @+hreg2:{Lg.St.regs(s1) == Lg.St.regs(st0) : List<&2, U32>} ->
    @hroom2:SE.BdRoom(x, n, L2, bd) -> @+hk:{SS.Kept(st, s1, rs) == True{} : Bool} -> G) -> G:
  (+L2, (+hdb, +hregs1)) = q1
  +hshr = SE.se.decb.shrunk(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  +hle = K.bool.and_r(R.Live.sub(L2, L), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), hshr)
  hroom2 = ops3c.bdroom_mono(x, n, L, L2, bd, hroom, hle)
  +hcg = SE.se.decb.cgh(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  hacc2 = SE.se.dec_acc.step(x, meta, nregs, st0, st, s1, L, L2, rs, sp, fs, bd, (hsa0, hmem0), hdb)
  +hreg2 = Equal.trans(List<&2, U32>, Lg.St.regs(s1), Lg.St.regs(st), Lg.St.regs(st0), hregs1, hreg)
  k(L2, hcg, hacc2, hreg2, hroom2, ep2.kept.dec(x, meta, nregs, st, s1, L, L2, rt, rs, sp, fs, hh, hdb))

def ops3c.dec1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +n: Nat, +r: Nat, +t: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st0, r), 0n, t}, rs}, sp, fs, []) == True{} : Bool},
  hacc: SE.se.DecAcc(x, meta, st0, st, L, bd),
  +hreg: {Lg.St.regs(st) == Lg.St.regs(st0) : List<&2, U32>},
  +hlt: {Nat.is_lt(r, Lg.St.nregs(st0)) == True{} : Bool},
  hroom: SE.BdRoom(x, n, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(st0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool},
  +kit: STB.stb.Kit<extra>,
  -Q: Cr.Cir.State -> Type,
  k: @+s1:Cr.Cir.State -> @+L2:List<&2, U32> -> @+hcg:{SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) == True{} : Bool} ->
    @hacc2:SE.se.DecAcc(x, meta, st0, s1, L2, bd) -> @+hreg2:{Lg.St.regs(s1) == Lg.St.regs(st0) : List<&2, U32>} ->
    @hroom2:SE.BdRoom(x, n, L2, bd) -> @+hk:{SS.Kept(st, s1, rs) == True{} : Bool} -> Q(s1)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.dec(r), st, Q):
  (+hsa0, +hmem0) = hacc
  +hr = SE.se.da.reg(st, st0, r, hreg, hlt)
  SE.se.dec.exec(x, meta, extra, nregs, st, L, rs, sp, fs, r, Lg.St.reg(st0, r), 0n, t, bd, hh, hr, mp,
    SE.se.g.rm(x, meta, st0, st, rm0, hsa0), SE.se.g.ic(x, meta, st0, st, rm0, hic0, hsa0), STB.stb.kdec(extra, kit), Q,
    +s1 => q1 => ops3c.dec1.k(x, meta, extra, nregs, st0, st, s1, L, rs, sp, fs, bd, n, Hp.Rt{Lg.St.reg(st0, r), 0n, t}, hh,
      hsa0, hmem0, hreg, hroom, q1, Q(s1),
      +L2 => +hcg => hacc2 => +hreg2 => hroom2 => +hk => k(s1, L2, hcg, hacc2, hreg2, hroom2, hk)))

# code 2 (loop_in): Cg.bail rebuilds CallTerm(sk, MaskArgs(p_args, qm, 0)); NonTailPost asks for
# CallTerm(sk, p_args). They differ when a param is Q2 (MaskArgs gives it Q1): the same gap as
# sem_tree_main's stm.bail_post.of code 2.

# =============================================================================
# Section 2: the end of a success path: dec(r0), dec(r1), with dst holding v
# =============================================================================

def ep2.post0(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +s1: Cr.Cir.State, +s3: Cr.Cir.State, +L3: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +v: Bk.Term, +bd: SS.Bound, +L1: List<&2, U32>,
  +hcg3: {SS.CgH(x, meta, nregs, s3, L3, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, v}, ep2.RR(st, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool},
  +hsa1: {SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool},
  +hm1: {SS.MemOk(x, st, s1, L1, bd) == True{} : Bool},
  hacc3: SE.se.DecAcc(x, meta, s1, s3, L3, bd),
  +hreg3: {Lg.St.regs(s3) == Lg.St.regs(s1) : List<&2, U32>},
  +hfb: {SS.FrameBelow(st, s1, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, v, bd),
  +hk: {SS.Kept(st, s3, ep2.RR(st, os, p_args, rs_caller)) == True{} : Bool}) ->
  SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s3):
  (+hsa13, +hm13) = hacc3
  +RR = ep2.RR(st, os, p_args, rs_caller)
  +hsf1 = K.bool.and_l(SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)), hsa1)
  +hag1 = K.bool.and_r(SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)), hsa1)
  +hsf3 = K.bool.and_l(SS.SameFixed(s1, s3), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s3)), hsa13)
  +hag3 = K.bool.and_r(SS.SameFixed(s1, s3), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s3)), hsa13)
  +hsf = SE.se.same_fixed.trans(st, s1, s3, hsf1, hsf3)
  +hag = SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s1), Lg.St.cells(s3), hag1, hag3)
  +hm = SE.se.op.mem_ok_trans(x, st, s1, s3, L1, L3, bd, hm1, hm13)
  +ws : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +hfb3 = ep2.fb_regs(st, s1, s3, nr, ws, hfb, hreg3, hsf)
  +erd = ep2.reg_regs(s1, s3, dst, hreg3)
  +era = ep2.reg_regs(s1, s3, ar, hreg3)
  +hc3 : {SS.CgH(x, meta, nregs, s3, L3, Con{Hp.Rt{Lg.St.reg(s3, dst), 0n, v}, RR}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s3, dst), Lg.St.reg(s1, dst), erd) : {SS.CgH(x, meta, nregs, s3, L3, Con{Hp.Rt{_, 0n, v}, RR}, sp, fs, []) == True{} : Bool}; hcg3)
  +ecode : {U32.to_nat(Lg.St.reg(s3, ar)) == 0n : Nat} =
    (%Equal.sym(U32, Lg.St.reg(s3, ar), Lg.St.reg(s1, ar), era) : {U32.to_nat(_) == 0n : Nat};
      SE.se.u32_to_nat_zero(Lg.St.reg(s1, ar), hz))
  +g1 = SS.CgH(x, meta, nregs, s3, L3, Con{Hp.Rt{Lg.St.reg(s3, dst), 0n, v}, RR}, sp, fs, [])
  +gf = SS.FrameBelow(st, s3, nr, ws)
  +gv = El.Eval.vals(Hp.Cx.ds(x), v, False{})
  +gm = SS.MemOk(x, st, s3, L3, bd)
  post0 : SS.NonTailPost.of(0n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, s3) =
    (L3, (v, (K.bool.and_i(g1 && gf && gv, gm, K.bool.and_i(g1 && gf, gv, K.bool.and_i(g1, gf, hc3, hfb3), hv), hm), (hs, hk))))
  (K.bool.and_i(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)), hsf, hag),
    (%Equal.sym(Nat, U32.to_nat(Lg.St.reg(s3, ar)), 0n, ecode) :
      SS.NonTailPost.of(_, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, s3); post0))

def ep2.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term, +v: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +s1: Cr.Cir.State, +L1: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hcg: {SS.CgH(x, meta, nregs, s1, L1,
    Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, v}, Con{Hp.Rt{Lg.St.reg(s1, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, r1), 0n, v1},
      ep2.RR(st, os, p_args, rs_caller)}}}, sp, fs, []) == True{} : Bool},
  +hsa1: {SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool},
  +hm1: {SS.MemOk(x, st, s1, L1, bd) == True{} : Bool},
  +hfb: {SS.FrameBelow(st, s1, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, v, bd),
  +hk1: {SS.Kept(st, s1, ep2.RR(st, os, p_args, rs_caller)) == True{} : Bool},
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hrts: {SS.Rts(ep2.RR(st, os, p_args, rs_caller), x, meta, st) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), s1,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +F = R.Funcs(extra)
  +RR = ep2.RR(st, os, p_args, rs_caller)
  +a0 : Hp.Rt = Hp.Rt{Lg.St.reg(s1, r0), 0n, v0}
  +a1 : Hp.Rt = Hp.Rt{Lg.St.reg(s1, r1), 0n, v1}
  +ad : Hp.Rt = Hp.Rt{Lg.St.reg(s1, dst), 0n, v}
  Qn : Cr.Cir.State -> Type =
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
  +hrot = SE.se.da.rot([a0, a1], [], [ad], RR, x, meta, nregs, s1, L1, sp, fs, hcg)
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, s1, L1, Con{a0, Con{a1, Con{ad, RR}}}, sp, fs, hrot)
  +hlt0 = SE.se.nat_lt_via(r0, nregs, Lg.St.nregs(s1), hr0, hn)
  +hlt1 = SE.se.nat_lt_via(r1, nregs, Lg.St.nregs(s1), hr1, hn)
  +rm1 = SE.se.g.rm(x, meta, st, s1, rm, hsa1)
  +hic1 = SE.se.g.ic(x, meta, st, s1, rm, hic, hsa1)
  hroom = ep2.room0(x, st, s1, L1, bd, hm1)
  +hm11 = SE.se.mem_ok_self(x, st, s1, L1, bd, hm1)
  ex = ops3c.dec1(x, meta, extra, nregs, s1, s1, L1, Con{a1, Con{ad, RR}}, sp, fs, bd, 0n, r0, v0, hrot,
    SE.se.dec_acc.refl(x, meta, s1, L1, bd, hm11), {==}, hlt0, hroom, mp, rm1, hic1, kit,
    s2 => SS.Exec(x, bd, F, Mc.M.do([Mc.M.dec(r1)]), s2, Qn),
    +s2 => +L2 => +hcg2 => hacc2 => +hreg2 => hroom2 => +hk2 =>
      SE.se.exec.seq(x, bd, F, Mc.M.dec(r1), Mc.M.do([]), s2, Qn,
        ops3c.dec1(x, meta, extra, nregs, s1, s2, L2, Con{ad, RR}, sp, fs, bd, 0n, r1, v1, hcg2, hacc2, hreg2, hlt1, hroom2,
          mp, rm1, hic1, kit,
          s3 => SS.Exec(x, bd, F, Mc.M.do([]), s3, Qn),
          +s3 => +L3 => +hcg3 => hacc3 => +hreg3 => hroom3 => +hk3 =>
            SE.se.exec.nop(x, bd, F, s3, Qn,
              ep2.post0(x, meta, nregs, sk, ar, nr, dst, loop_in, st, s1, s3, L3, os, p_args, rs_caller, sp, fs,
                target, v, bd, L1, hcg3, hsa1, hm1, hacc3, hreg3, hfb, hz, hv, hs,
                ep2.kept.trans(x, meta, st, s2, s3, RR, hrts,
                  ep2.kept.trans(x, meta, st, s1, s2, RR, hrts, hk1, SE.se.kept.app_r(s1, s2, [a1, ad], RR, hk2)),
                  SE.se.kept.tail(s2, s3, ad, RR, hk3)))))))
  SE.se.exec.seq(x, bd, F, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1)]), s1, Qn, ex)

# =============================================================================
# Section 3: the eval steps of a call that a prim law covers
# =============================================================================

def ep2.v_is_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)

# a stuck term does not step to a value
def ep2.stuck_val(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, -G: Type,
  hs: SS.Eval.stuck(ds, t), hp: Pr.Steps(ds, t, v),
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) -> G:
  (+k1, p1) = hs
  (+u1, p2) = p1
  (+hk1, p3) = p2
  (hnv1, hns1) = p3
  (+k2, hk2) = hp
  +hns2 = AP.am.ev.stops(ds, v, hv)
  +eu = SE.se.eval_nf.unique(k1, 1n+k2, ds, t, u1, v, hk1, hk2, hns1, hns2)
  +hv1 : {El.Eval.vals(ds, u1, False{}) == True{} : Bool} =
    %Equal.sym(Bk.Term, u1, v, eu) : {El.Eval.vals(ds, _, False{}) == True{} : Bool}
    hv
  K.bool.tf(G, Equal.trans(Bool, True{}, El.Eval.vals(ds, u1, False{}), False{},
    Equal.sym(Bool, El.Eval.vals(ds, u1, False{}), True{}, hv1), hnv1))

# the target steps to the call (or both are stuck), the call steps to v: the target steps to v
def ep2.steps(+ds: List<&2, Bk.Def>, +target: Bk.Term, +ct: Bk.Term, +v: Bk.Term, +bd: SS.Bound,
  hst: Or(SS.Steps0B(ds, target, ct, bd), SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, ct)),
  hp: Pr.Steps(ds, ct, v),
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  tb: SS.TermBound(ds, target, bd)) -> SS.Steps0B(ds, target, v, bd):
  match hst:
    case Inl{h}:
      (+k, hk) = hp
      SE.se.steps0.trans.go(ds, target, ct, v, bd, SE.se.steps0.to_steps(ds, target, ct, bd, h), (1n+k, hk), tb)
    case Inr{hp2}:
      (hs1, hs2) = hp2
      ep2.stuck_val(ds, ct, v, SS.Steps0B(ds, target, v, bd), hs2, hp, hv)

# =============================================================================
# Section 4: the value of an argument cell from its tag
# =============================================================================

def ep2.keep_ok(zero: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.keep(zero, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match zero r:
    case False{} Some{+u}:
      K.bool.case(SS.V.chk(x, meta, m, c, d, u), {Some{u} == Some{t} : Maybe<&2, Bk.Term>},
        ht => (%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e),
        hf => HpV.view.maybe.absurd(Bk.Term, {Some{u} == Some{t} : Maybe<&2, Bk.Term>}, t,
          (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case False{} None{}:
      HpV.view.maybe.absurd(Bk.Term, {None{} == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case True{} _:
      HpV.view.maybe.absurd(Bk.Term, {r == Some{t} : Maybe<&2, Bk.Term>}, t, e)

# a cell of tag T whose build ignores its parts (u32 20, nat 21, word 19) reads as that build
def ep2.view(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +T: U32,
  +e: {SS.V.tm(g, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +et: {Hp.Tg(m, c) == T : U32},
  hb: @f: Nat -> {Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e2 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(2n, m, c), e2), e3 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(3n, m, c), e3),
      tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, SS.V.tm(f, x, meta, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        SS.V.tm(f, x, meta, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)) ==
    Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}) :
    Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{t} :
    Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      HpV.view.maybe.absurd(Bk.Term, {Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{t} :
        Maybe<&2, Bk.Term>}, t, e)
    case 1n:
      +eb = ep2.keep_ok(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => None{}, e3 => None{}, tg => d1 => d2 => k => None{}), x, meta, m, c, d, t, e)
      (%et : {Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e2 => None{}, e3 => None{}, tg => d1 => d2 => k => None{}) == Some{t} :
        Maybe<&2, Bk.Term>}; eb)
    case 2n++f:
      +p = Hp.Fd(3n, m, c)
      +eb = ep2.keep_ok(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(2n, m, c), e2), e3 => SS.V.tm(1n+f, x, meta, m, p, e3),
        tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f, x, meta, m, Hp.Fd(3n, m, p), d2), k)),
        x, meta, m, c, d, t, e)
      +eb2 : {Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(2n, m, c), e2), e3 => SS.V.tm(1n+f, x, meta, m, p, e3),
        tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f, x, meta, m, Hp.Fd(3n, m, p), d2), k)) == Some{t} :
        Maybe<&2, Bk.Term>} = (%et : {Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(2n, m, c), e2), e3 => SS.V.tm(1n+f, x, meta, m, p, e3),
        tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f, x, meta, m, Hp.Fd(3n, m, p), d2), k)) == Some{t} :
        Maybe<&2, Bk.Term>}; eb)
      Equal.trans(Maybe<&2, Bk.Term>,
        Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
        Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e2 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(2n, m, c), e2), e3 => SS.V.tm(1n+f, x, meta, m, p, e3),
          tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f, x, meta, m, Hp.Fd(3n, m, p), d2), k)),
        Some{t}, Equal.sym(Maybe<&2, Bk.Term>,
          Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e2 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(2n, m, c), e2), e3 => SS.V.tm(1n+f, x, meta, m, p, e3),
            tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f, x, meta, m, Hp.Fd(3n, m, p), d2), k)),
          Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), hb(f)), eb2)

def ep2.view_u32(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +e: {SS.V.tm(g, x, meta, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +et: {Hp.Tg(m, c) == 20 : U32}) -> {t == Pr.T.u32(Hp.Fd(2n, m, c)) : Bk.Term}:
  +eb = ep2.view(g, x, meta, m, c, 0n, t, 20, e, et, f => {==})
  Equal.trans(Bk.Term, t, Hp.V.u32(Hp.Fd(2n, m, c)), Pr.T.u32(Hp.Fd(2n, m, c)),
    Equal.sym(Bk.Term, Hp.V.u32(Hp.Fd(2n, m, c)), t, IPr.ip.some_inj(Bk.Term, Hp.V.u32(Hp.Fd(2n, m, c)), t, eb)),
    IPr.ip.v_u32_eq(Hp.Fd(2n, m, c)))

def ep2.view_nat(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +e: {SS.V.tm(g, x, meta, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +et: {Hp.Tg(m, c) == 21 : U32}) -> {t == Pr.T.nat(U32.to_nat(Hp.Fd(2n, m, c))) : Bk.Term}:
  +eb = ep2.view(g, x, meta, m, c, 0n, t, 21, e, et, f => {==})
  Equal.trans(Bk.Term, t, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), Pr.T.nat(U32.to_nat(Hp.Fd(2n, m, c))),
    Equal.sym(Bk.Term, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), t, IPr.ip.some_inj(Bk.Term, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), t, eb)),
    IPr.ip.v_nat_eq(U32.to_nat(Hp.Fd(2n, m, c))))

# the head root of a CgH: its cell is a cell and holds its term
def ep2.root(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, []) == True{} : Bool}) ->
  {SS.V.at(x, meta, st, c, 0n) == Some{t} : Maybe<&2, Bk.Term>} & {Lg.St.is_cell(st, c) == True{} : Bool}:
  +r0 = {Con{Hp.Rt{c, 0n, t}, rs} : List<&2, Hp.Rt>}
  +m = Lg.St.cells(st)
  +c1 = SS.Room(x, meta, nregs, st, L)
  +c2 = Hp.Cnt(m, L, r0)
  +c3 = Hp.Clo(x, st, L)
  +c4 = SS.Rts(r0, x, meta, st)
  +c5 = SS.Frs(fs, x, meta, st, sp)
  +c6 = SS.Chs([], x, meta, st)
  +c7 = SS.Cov(x, st, L, r0, sp, fs, [])
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +hrts = K.bool.and_r(c1 && c2 && c3, c4, g4)
  +o1 = Hp.V.own(x, st, c) || Hp.V.img(x, m, c)
  +o2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +o3 = SS.V.held.at(x, meta, st, c, 0n, t)
  +h1 = K.bool.and_l(o1 && o2 && o3, SS.Rts(rs, x, meta, st), hrts)
  +hheld = K.bool.and_r(o1 && o2, o3, h1)
  +hcell = K.bool.and_r(o1, o2, K.bool.and_l(o1 && o2, o3, h1))
  +his = K.bool.and_l(Hp.V.is(SS.V.at(x, meta, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n), hheld)
  (ep2.v_is_some(SS.V.at(x, meta, st, c, 0n), t, his), hcell)

# =============================================================================
# Section 5: the type check of the two arguments (Cg.emit_prim2.u32 / u32_nat / nat)
# =============================================================================

def ep2.reg_set_miss(st: Cr.Cir.State, +i: Nat, +j: Nat, +v: U32, +c: U32,
  +hne: {Nat.is_eq(i, j) == False{} : Bool},
  +h: {Lg.Reg(st, j) == Some{c} : Maybe<&2, U32>}) -> {Lg.Reg(Lg.St.set(st, i, v), j) == Some{c} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, _, _, _, _, _, _, _, _, _, _}:
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, regs, i, v), j), List.get(&2, U32, regs, j), Some{c},
        SE.se.tr.regs_set_miss(regs, i, j, v, hne), h)

def ep2.reg_set_hit(st: Cr.Cir.State, +i: Nat, +v: U32,
  +h: {Nat.is_lt(i, Lg.St.nregs(st)) == True{} : Bool}) -> {Lg.Reg(Lg.St.set(st, i, v), i) == Some{v} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, _, _, _, _, _, _, _, _, _, _}:
      SE.se.tr.regs_set_hit(regs, i, v, h)

def ep2.nregs_set(st: Cr.Cir.State, +i: Nat, +v: U32) -> {Lg.St.nregs(Lg.St.set(st, i, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{+regs, _, _, _, _, _, _, _, _, _, _}:
      SE.se.tr.regs_set_len(regs, i, v)

def ep2.cell_set(st: Cr.Cir.State, +i: Nat, +v: U32, +c: U32,
  +h: {Lg.St.is_cell(st, c) == True{} : Bool}) -> {Lg.St.is_cell(Lg.St.set(st, i, v), c) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def ep2.cells_set(st: Cr.Cir.State, +i: Nat, +v: U32) -> {Lg.St.cells(Lg.St.set(st, i, v)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ep2.lt_set(st: Cr.Cir.State, +i: Nat, +v: U32, +r: Nat,
  +h: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) -> {Nat.is_lt(r, Lg.St.nregs(Lg.St.set(st, i, v))) == True{} : Bool}:
  (%Equal.sym(Nat, Lg.St.nregs(Lg.St.set(st, i, v)), Lg.St.nregs(st), ep2.nregs_set(st, i, v)) : {Nat.is_lt(r, _) == True{} : Bool}; h)

def ep2.wrap.pick(b0: Bool, b1: Bool, +x: Hp.Cx, bd: SS.Bound, +F: List<&2, Cr.Cir.Func>, +tt: Cr.Cir.Stmt, +bl: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  hb: SS.Exec(x, bd, F, bl, st, Q),
  hok: {b0 == True{} : Bool} -> {b1 == True{} : Bool} -> SS.Exec(x, bd, F, tt, st, Q)) ->
  SS.Exec(x, bd, F, Bool.pick(Cr.Cir.Stmt, U32.is_zero(U32.and(Bool.to_u32(b0), Bool.to_u32(b1))), bl, tt), st, Q):
  match b0 b1:
    case True{} True{}:
      hok({==}, {==})
    case True{} False{}:
      hb
    case False{} True{}:
      hb
    case False{} False{}:
      hb

def ep2.wrap(+x: Hp.Cx, +bd: SS.Bound, +F: List<&2, Cr.Cir.Func>, +r0: Nat, +r1: Nat, +ta: Nat, +tb: Nat, +TA: U32, +TB: U32,
  +bail: Cr.Cir.Stmt, +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +c0: U32, +c1: U32, -Q: Cr.Cir.State -> Type,
  +h0: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +h1: {Lg.Reg(st, r1) == Some{c1} : Maybe<&2, U32>},
  +hk0: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +hk1: {Lg.St.is_cell(st, c1) == True{} : Bool},
  +hta: {Nat.is_lt(ta, Lg.St.nregs(st)) == True{} : Bool},
  +htb: {Nat.is_lt(tb, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(ta, r1) == False{} : Bool},
  hb: SS.Exec(x, bd, F, bail, st, Q),
  hok: {Hp.Tg(Lg.St.cells(st), c0) == TA : U32} -> {Hp.Tg(Lg.St.cells(st), c1) == TB : U32} ->
    SS.Exec(x, bd, F, Mc.M.do([body, Mc.M.dec(r0), Mc.M.dec(r1)]),
      Lg.St.set(Lg.St.set(st, ta, Hp.Fd(2n, Lg.St.cells(st), c0)), tb, Hp.Fd(2n, Lg.St.cells(st), c1)), Q)) ->
  SS.Exec(x, bd, F, Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(TA)), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(TB))),
    Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), body, Mc.M.dec(r0), Mc.M.dec(r1)]),
    bail), st, Q):
  +m = Lg.St.cells(st)
  +g0 = Hp.Tg(m, c0)
  +g1 = Hp.Tg(m, c1)
  +e0 = IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(r0)), Mc.M.c(TA), st, g0, TA,
    IPr.ip.eval_tag(Mc.M.g(r0), st, c0, h0, hk0), {==})
  +e1 = IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(r1)), Mc.M.c(TB), st, g1, TB,
    IPr.ip.eval_tag(Mc.M.g(r1), st, c1, h1, hk1), {==})
  +cnd = Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(TA)), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(TB)))
  +b0 = U32.is_eq(g0, TA)
  +b1 = U32.is_eq(g1, TB)
  +ec = IPr.ip.eval_op(Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(TA)), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(TB)), st,
    Bool.to_u32(b0), Bool.to_u32(b1), e0, e1)
  +v0 = Hp.Fd(2n, m, c0)
  +v1 = Hp.Fd(2n, m, c1)
  +s1 = Lg.St.set(st, ta, v0)
  +rest2 = Mc.M.do([body, Mc.M.dec(r0), Mc.M.dec(r1)])
  +rest1 = Mc.M.do([Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), body, Mc.M.dec(r0), Mc.M.dec(r1)])
  +tt = Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), body, Mc.M.dec(r0), Mc.M.dec(r1)])
  +ef0 = IPr.ip.eval_field(2n, Mc.M.g(r0), st, c0, h0, hk0)
  +h1s = ep2.reg_set_miss(st, ta, r1, v0, c1, hne, h1)
  +ef1a = IPr.ip.eval_field(2n, Mc.M.g(r1), s1, c1, h1s, ep2.cell_set(st, ta, v0, c1, hk1))
  +ef1 : {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(r1)), s1) == Some{v1} : Maybe<&2, U32>} =
    (%ep2.cells_set(st, ta, v0) : {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(r1)), s1) == Some{Hp.Fd(2n, _, c1)} : Maybe<&2, U32>}; ef1a)
  SE.se.exec.if(x, bd, F, cnd, tt, bail, st, U32.and(Bool.to_u32(b0), Bool.to_u32(b1)), Q, ec,
    ep2.wrap.pick(b0, b1, x, bd, F, tt, bail, st, Q, hb,
      eb0 => eb1 =>
        SE.se.exec.seq(x, bd, F, Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), rest1, st, Q,
          SE.se.exec.set(x, bd, F, ta, Mc.M.f(2n, Mc.M.g(r0)), st, v0, z => SS.Exec(x, bd, F, rest1, z, Q), ef0, hta,
            SE.se.exec.seq(x, bd, F, Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), rest2, s1, Q,
              SE.se.exec.set(x, bd, F, tb, Mc.M.f(2n, Mc.M.g(r1)), s1, v1, z => SS.Exec(x, bd, F, rest2, z, Q), ef1,
                ep2.lt_set(st, ta, v0, tb, htb),
                hok(IPr.ip.u32_cmp_eq(g0, TA, eb0), IPr.ip.u32_cmp_eq(g1, TB, eb1))))))))

# =============================================================================
# Section 6: frame facts
# =============================================================================

def ep2.or_wk(a: Bool, +b: Bool, +c: Bool, +h: {Bool.or(a, c) == True{} : Bool}) -> {Bool.or(a, Bool.or(b, c)) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      IPr.ip.or_r(b, c, h)

def ep2.sub_mono(ws: List<&2, Nat>, +nr: Nat, +y: Nat, +ws3: List<&2, Nat>,
  +h: {SE.se.subset_below(ws, nr, ws3) == True{} : Bool}) -> {SE.se.subset_below(ws, nr, Con{y, ws3}) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +h1 = K.bool.and_l(Nat.is_ge(r, nr) || K.Has(ws3, r), SE.se.subset_below(rest, nr, ws3), h)
      +h2 = K.bool.and_r(Nat.is_ge(r, nr) || K.Has(ws3, r), SE.se.subset_below(rest, nr, ws3), h)
      K.bool.and_i(Nat.is_ge(r, nr) || K.Has(Con{y, ws3}, r), SE.se.subset_below(rest, nr, Con{y, ws3}),
        ep2.or_wk(Nat.is_ge(r, nr), Nat.is_eq(y, r), K.Has(ws3, r), h1), ep2.sub_mono(rest, nr, y, ws3, h2))

def ep2.sub_refl(ws: List<&2, Nat>, +nr: Nat) -> {SE.se.subset_below(ws, nr, ws) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      K.bool.and_i(Nat.is_ge(r, nr) || K.Has(Con{r, rest}, r), SE.se.subset_below(rest, nr, Con{r, rest}),
        IPr.ip.or_r(Nat.is_ge(r, nr), Nat.is_eq(r, r) || K.Has(rest, r),
          IPr.ip.or_l(Nat.is_eq(r, r), K.Has(rest, r), IPr.ip.nat_eq_refl(r))),
        ep2.sub_mono(rest, nr, r, rest, ep2.sub_refl(rest, nr)))

# FrameBelow over a make into dst (dst in ws)
def ep2.fb_make(+st: Cr.Cir.State, +s: Cr.Cir.State, +s1: Cr.Cir.State, +nr: Nat, +dst: Nat, +S: List<&2, Nat>,
  +hfb: {SS.FrameBelow(st, s, nr, Con{dst, S}) == True{} : Bool},
  +hk: {Lg.St.kept(s, s1, [dst]) == True{} : Bool},
  +hsf: {SS.SameFixed(s, s1) == True{} : Bool}) -> {SS.FrameBelow(st, s1, nr, Con{dst, S}) == True{} : Bool}:
  +ws : List<&2, Nat> = Con{dst, S}
  +hkr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s), Lg.St.regs(s1), [dst], 0n), U32.is_le(Lg.St.next(s), Lg.St.next(s1)), hk)
  +hfb2 = K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(s), Lg.St.regs(s1), nr, ws, 0n), SS.SameFixed(s, s1),
    SE.se.mk.rkb(Lg.St.regs(s), Lg.St.regs(s1), nr, dst, S, 0n, hkr), hsf)
  SE.se.op.frame_below_trans(st, s, s1, nr, nr, ws, ws, ws, IPr.ip.nat_le_refl(nr),
    K.bool.and_i(SE.se.subset_below(ws, nr, ws), SE.se.subset_below(ws, nr, ws), ep2.sub_refl(ws, nr), ep2.sub_refl(ws, nr)),
    hfb, hfb2)

# =============================================================================
# Section 7: a success path that makes the result cell, then decs both arguments
# =============================================================================

# after the make: the post of MakeSSB, then the two decs
def ep2.mk.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +s: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +t: Bk.Term,
  hr2: SE.BdRoom(x, 1n, L, bd),
  +hcg0: {SS.CgH(x, meta, nregs, s, L,
    Con{Hp.Rt{Lg.St.reg(s, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hsa: {SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) == True{} : Bool},
  +hm: {SS.MemOk(x, st, s, L, bd) == True{} : Bool},
  +hfb: {SS.FrameBelow(st, s, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(s, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hk: {SS.Kept(st, s, ep2.RR(st, os, p_args, rs_caller)) == True{} : Bool},
  +hnd: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hd0: {Nat.is_eq(dst, r0) == False{} : Bool},
  +hd1: {Nat.is_eq(dst, r1) == False{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, t, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +s1: Cr.Cir.State,
  +mb: {VMK.vmk.MakeB(x, meta, nregs, s, L,
    Con{Hp.Rt{Lg.St.reg(s, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, dst, t, R.Alloc.cell(s), s1) == True{} : Bool},
  +hrts: {SS.Rts(ep2.RR(st, os, p_args, rs_caller), x, meta, st) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), s1,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = ep2.RR(st, os, p_args, rs_caller)
  +a0 : Hp.Rt = Hp.Rt{Lg.St.reg(s, r0), 0n, v0}
  +a1 : Hp.Rt = Hp.Rt{Lg.St.reg(s, r1), 0n, v1}
  +rs : List<&2, Hp.Rt> = Con{a0, Con{a1, RR}}
  +A = R.Alloc.cell(s)
  +c1 = SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, t}, rs}, sp, fs, [])
  +c2 = SS.SameFixed(s, s1)
  +c3 = I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s1))
  +c4 = Lg.St.kept(s, s1, [dst])
  +c5 = U32.is_eq(Lg.St.reg(s1, dst), A)
  +c6 = Nat.is_le(R.Stat(s1), R.Stat(s))
  +c7 = R.Hw(s, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +ck8 = SS.Kept(s, s1, rs)
  +mb_k = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, ck8, mb)
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, mb_k)
  +hw = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, mb_k)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +hst = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +hrd = K.bool.and_r(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +hk4 = K.bool.and_r(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +hag = K.bool.and_r(c1 && c2, c3, g3)
  +hcg = K.bool.and_l(c1, c2, g2)
  +hsf = K.bool.and_r(c1, c2, g2)
  +erd = SE.se.u32_eq_ok(Lg.St.reg(s1, dst), A, hrd)
  +e0 = SE.se.mk.kept_reg(s, s1, dst, r0, hk4, hd0)
  +e1 = SE.se.mk.kept_reg(s, s1, dst, r1, hk4, hd1)
  +ez = SE.se.mk.kept_reg(s, s1, dst, Cg.Cg.r.st(ar), hk4, hnd)
  +hc2 : {SS.CgH(x, meta, nregs, s1, Con{A, L},
      Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, t}, Con{Hp.Rt{Lg.St.reg(s1, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, r1), 0n, v1}, RR}}},
      sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, dst), A, erd) :
      {SS.CgH(x, meta, nregs, s1, Con{A, L},
        Con{Hp.Rt{_, 0n, t}, Con{Hp.Rt{Lg.St.reg(s1, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, r1), 0n, v1}, RR}}}, sp, fs, []) == True{} : Bool}
     %Equal.sym(U32, Lg.St.reg(s1, r0), Lg.St.reg(s, r0), e0) :
      {SS.CgH(x, meta, nregs, s1, Con{A, L},
        Con{Hp.Rt{A, 0n, t}, Con{Hp.Rt{_, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, r1), 0n, v1}, RR}}}, sp, fs, []) == True{} : Bool}
     %Equal.sym(U32, Lg.St.reg(s1, r1), Lg.St.reg(s, r1), e1) :
      {SS.CgH(x, meta, nregs, s1, Con{A, L},
        Con{Hp.Rt{A, 0n, t}, Con{Hp.Rt{Lg.St.reg(s, r0), 0n, v0}, Con{Hp.Rt{_, 0n, v1}, RR}}}, sp, fs, []) == True{} : Bool}
     hcg)
  +hsf0 = K.bool.and_l(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
  +hag0 = K.bool.and_r(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
  +hsa1 = K.bool.and_i(SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)),
    SE.se.same_fixed.trans(st, s, s1, hsf0, hsf),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s), Lg.St.cells(s1), hag0, hag))
  +hm1 = SE.se.op.mem_ok_trans(x, st, s, s1, L, Con{A, L}, bd, hm, SE.se.mk.memok(x, s, s1, L, A, bd, hr2, hst, hw))
  +hfb1 = ep2.fb_make(st, s, s1, nr, dst, SS.Scratch(ar), hfb, hk4, hsf)
  +hz1 : {U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.st(ar))) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, Cg.Cg.r.st(ar)), Lg.St.reg(s, Cg.Cg.r.st(ar)), ez) : {U32.is_zero(_) == True{} : Bool}; hz)
  +hkm = ep2.kept.make(x, meta, nregs, s, s1, L, rs, sp, fs, dst, t, hcg0, mb)
  +hk1 = ep2.kept.trans(x, meta, st, s, s1, RR, hrts, hk, SE.se.kept.app_r(s, s1, [a0, a1], RR, hkm))
  ep2.fin(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, t, loop_in, st, s1, Con{A, L}, os, p_args, rs_caller, sp, fs,
    target, bd, hc2, hsa1, hm1, hfb1, hz1, hr0, hr1, hvt, hs, hk1, kit, mp, rm, hic, hrts)

# make(dst, H, e, 0); dec r0; dec r1 — the result cell is a leaf node of t
def ep2.mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +s: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +t: Bk.Term, +H: U32, +e: Cr.Cir.Expr, +av: U32,
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +hcg: {SS.CgH(x, meta, nregs, s, L,
    Con{Hp.Rt{Lg.St.reg(s, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hsa: {SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) == True{} : Bool},
  +hm: {SS.MemOk(x, st, s, L, bd) == True{} : Bool},
  +hfb: {SS.FrameBelow(st, s, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(s, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hk: {SS.Kept(st, s, ep2.RR(st, os, p_args, rs_caller)) == True{} : Bool},
  +hea: {Cr.Cir.eval.in(True{}, e, s) == Some{av} : Maybe<&2, U32>},
  +htr: {U32.is_eq(U32.and(H, 63), Mc.T.ref()) == False{} : Bool},
  +htf: {U32.is_eq(U32.and(H, 63), Mc.K.free()) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(s)) == True{} : Bool},
  +hnd: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hd0: {Nat.is_eq(dst, r0) == False{} : Bool},
  +hd1: {Nat.is_eq(dst, r1) == False{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, t, bd),
  +hnode: {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{H, 1, av, 0}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, 0n, Cr.Cir.Cell{H, 1, av, 0}), R.Alloc.cell(s), [], t) == True{} : Bool},
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hrts: {SS.Rts(ep2.RR(st, os, p_args, rs_caller), x, meta, st) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.make(dst, Mc.M.c(H), e, Mc.M.c(0)), Mc.M.dec(r0), Mc.M.dec(r1)]), s,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = ep2.RR(st, os, p_args, rs_caller)
  +rs : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(s, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s, r1), 0n, v1}, RR}}
  +F = R.Funcs(extra)
  +mk = Mc.M.make(dst, Mc.M.c(H), e, Mc.M.c(0))
  +rest = Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)])
  Qn : Cr.Cir.State -> Type =
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
  +rms = SE.se.g.rm(x, meta, st, s, rm, hsa)
  +hics = SE.se.g.ic(x, meta, st, s, rm, hic, hsa)
  +hnregs = SE.se.op.cgh_nregs(x, meta, nregs, s, L, rs, sp, fs, hcg)
  SE.se.mk.room2_k(x, 1n, L, bd, hroom, SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{mk, rest}, s, Qn),
    hq1 => hq2 =>
      td = hmk(x, meta, nregs, s, L, rs, [], sp, fs, dst, Mc.M.c(H), e, Mc.M.c(0), H, av, 0, t, mp, rms, hics, hdst, hnregs, hcg,
        {==}, hea, {==}, htr, htf, hnode)
      ex1 = SE.se.exec.of_tot(x, bd, F, mk, s, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
        s1 => SE.MakePost(x, meta, nregs, s, L, rs, sp, fs, dst, H, av, 0, t, R.Alloc.cell(s), s1),
        SE.se.mk.bdle(x, L, bd, hq1), td)
      SE.se.exec.seq(x, bd, F, mk, rest, s, Qn,
        SE.se.exec.wk(x, bd, F, mk, s,
          s1 => SE.MakePost(x, meta, nregs, s, L, rs, sp, fs, dst, H, av, 0, t, R.Alloc.cell(s), s1),
          s1 => SS.Exec(x, bd, F, rest, s1, Qn),
          +s1 => mb => ep2.mk.k(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, s, L, os, p_args, rs_caller,
            sp, fs, target, bd, t, hq2, hcg, hsa, hm, hfb, hz, hk, hnd, hd0, hd1, hr0, hr1, hvt, hs, kit, mp, rm, hic, s1, mb, hrts),
          ex1)))

# =============================================================================
# Section 8: result nodes (copies of sem_expr_ops3, ops3c. = ops3.)
# =============================================================================

def ops3c.node_leaf(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +t: Bk.Term,
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +htg0: {U32.is_zero(Hp.Tg(Lg.St.cells(st2), n)) == False{} : Bool},
  +hmk: {Hp.V.mask(Lg.St.cells(st2), n) == 0 : U32},
  +htm: {Hp.V.tm(1n, x, Lg.St.cells(st2), n, 0n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {R.Node.ok(x, st2, n, [], t) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +nn = U32.to_nat(Lg.St.next(st2))
  +epred = SE.se.mk.nat_pred_succ(nn, hnpos)
  +p = Nat.sub(nn, 1n)
  +htmn = IP.st.vtm.raise(1n, nn, x, m, n, 0n, t, hnpos, htm)
  +hrc : {Hp.V.rc(nn, m, n, 0n) == True{} : Bool} =
    (%epred : {Hp.V.rc(_, m, n, 0n) == True{} : Bool}; SE.se.mk.v_rc_leaf(p, m, n, 0n, htg0, hmk))
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 0, hmk) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq([], Hp.Ptrs(m, n)),
    K.bool.and_i(Hp.V.is(Hp.V.tm(nn, x, m, n, 0n), t), Hp.V.rc(nn, m, n, 0n),
      SE.se.mk.v_is_of(Hp.V.tm(nn, x, m, n, 0n), t, htmn), hrc),
    hptrs)

def ops3c.node_lit(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +tg: U32, +a: U32, +b: U32, +t: Bk.Term,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.Img.header(tg, 1, 768, 0), 1, a, b} : Cr.Cir.Cell},
  +hfits: {Hs.Hd.fits(tg, 1, 768, 0) == True{} : Bool},
  +htz: {U32.is_zero(tg) == False{} : Bool},
  +hncon: {U32.is_eq(tg, Mc.T.con()) == False{} : Bool},
  +hm0: {Hs.Tbl.mask(tg) == 0 : U32},
  +hdat: {El.Term.is_data(t) == True{} : Bool},
  +hval: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  +hqk: {Hp.V.q.ok(1, t) == True{} : Bool},
  +hlf: {Hp.V.leaf.ok(x, True{}, a, b, 0n, t) == True{} : Bool},
  +eb: {Hp.V.build(U32.to_nat(tg), x, Lg.St.cells(st2), n, 0n, Hp.V.quan(1), e => None{}, e => None{},
    tg0 => d1 => d2 => k0 => None{}) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {R.Node.ok(x, st2, n, [], t) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +H = Mc.Img.header(tg, 1, 768, 0)
  +e0 = IP.st.fd0(m, n, H, 1, a, b, hc)
  +e2 = IP.st.fd2(m, n, H, 1, a, b, hc)
  +e3 = IP.st.fd3(m, n, H, 1, a, b, hc)
  +etg = IP.st.tg_of(m, n, tg, 1, 768, 0, e0, hfits)
  +eqn = IP.st.qn_of(m, n, tg, 1, 768, 0, e0, hfits)
  +efv = IP.st.fv_of(m, n, tg, 1, 768, 0, e0, hfits)
  +hnb = IP.st.fl_of(m, n, tg, 1, 768, 0, 4096, e0, hfits, {==})
  +hdt = Equal.trans(Bool, Hp.Fl(m, n, 512), True{}, El.Term.is_data(t), IP.st.fl_of(m, n, tg, 1, 768, 0, 512, e0, hfits, {==}),
    Equal.sym(Bool, El.Term.is_data(t), True{}, hdat))
  +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, n, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hval)
  +hcv = IP.st.ncon(m, n, tg, etg, hncon)
  +hqk2 = Equal.trans(Bool, Hp.V.q.ok(Hp.Qn(m, n), t), Hp.V.q.ok(1, t), True{},
    Equal.cong(U32, Bool, q => Hp.V.q.ok(q, t), Hp.Qn(m, n), 1, eqn), hqk)
  +emk = IP.st.mask_of(m, n, tg, etg, hnb)
  +hmk = Equal.trans(U32, Hp.V.mask(m, n), Hs.Tbl.mask(tg), 0, emk, hm0)
  +hfv = IP.st.fvok.nz(m, n, tg, 0, etg, htz, efv, IP.st.fvkids.m0(m, n, tg, etg, hm0))
  +hst = IP.st.stok.nz(m, n, tg, etg, htz, IP.st.ptrs.m0(m, n, hmk))
  +hlf2 : {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, n)), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fv(m, n), 0, efv) : {Hp.V.leaf.ok(x, U32.is_zero(_), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) == True{} : Bool}
     %Equal.sym(U32, Hp.Fd(2n, m, n), a, e2) : {Hp.V.leaf.ok(x, True{}, _, Hp.Fd(3n, m, n), 0n, t) == True{} : Bool}
     %Equal.sym(U32, Hp.Fd(3n, m, n), b, e3) : {Hp.V.leaf.ok(x, True{}, a, _, 0n, t) == True{} : Bool}
     hlf)
  +hchk = IP.st.vchk.mk(x, m, n, 0n, t, hnb, hdt, hvl, hcv, hqk2, hlf2, hfv, hst)
  +eqv = Equal.cong(U32, Bk.Quan, q => Hp.V.quan(q), Hp.Qn(m, n), 1, eqn)
  +htm = IP.st.vtm.mk1(x, m, n, 0n, t, hn0, IP.st.build.tg1(x, m, n, 0n, tg, Hp.V.quan(1), t, etg, eqv, eb), hchk)
  +htg0 : {U32.is_zero(Hp.Tg(m, n)) == False{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m, n), tg, etg) : {U32.is_zero(_) == False{} : Bool}; htz)
  ops3c.node_leaf(x, st2, n, t, hnpos, htg0, hmk, htm)

def ops3c.node_u32(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +v: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{852, 1, v, 0} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.u32(v)) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +e2 = IP.st.fd2(m, n, 852, 1, v, 0, hc)
  ops3c.node_lit(x, st2, n, 20, v, 0, Hp.V.u32(v), hn0, hnpos, hc, {==}, {==}, {==}, {==},
    IP.st.vu32.data(v), IP.st.vu32.vals(Hp.Cx.ds(x), v), {==}, {==},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Some{Hp.V.u32(z)}, Hp.Fd(2n, m, n), v, e2))

def ops3c.node_nat(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +k: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{853, 1, k, 0} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.nat(U32.to_nat(k))) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +e2 = IP.st.fd2(m, n, 853, 1, k, 0, hc)
  ops3c.node_lit(x, st2, n, 21, k, 0, Hp.V.nat(U32.to_nat(k)), hn0, hnpos, hc, {==}, {==}, {==}, {==},
    IP.st.vnat.data(U32.to_nat(k)), IP.st.vnat.vals(Hp.Cx.ds(x), U32.to_nat(k)), IP.st.vnat.qok(U32.to_nat(k)),
    IP.st.vnat.leaf(x, True{}, k, 0, 0n, U32.to_nat(k)),
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Some{Hp.V.nat(U32.to_nat(z))}, Hp.Fd(2n, m, n), k, e2))

def ops3c.node_word(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +w: U32, +v: U32,
  +hok: {Hp.V.word.ok(w, v) == True{} : Bool},
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{851, 1, w, v} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.word(U32.to_nat(w), v)) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +t = Hp.V.word(U32.to_nat(w), v)
  +e2 = IP.st.fd2(m, n, 851, 1, w, v, hc)
  +e3 = IP.st.fd3(m, n, 851, 1, w, v, hc)
  +eb : {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(Hp.Fd(2n, m, n), Hp.Fd(3n, m, n)),
      Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, n)), Hp.Fd(3n, m, n))}, None{}) == Some{t} : Maybe<&2, Bk.Term>} =
    (%Equal.sym(U32, Hp.Fd(2n, m, n), w, e2) :
      {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, n)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, n))}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
     %Equal.sym(U32, Hp.Fd(3n, m, n), v, e3) :
      {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
     %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hok) :
      {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
     {==})
  ops3c.node_lit(x, st2, n, 19, w, v, t, hn0, hnpos, hc, {==}, {==}, {==}, {==},
    IP.st.vword.data(U32.to_nat(w), v), IP.st.vword.vals(Hp.Cx.ds(x), U32.to_nat(w), v), IP.st.vword.qok(U32.to_nat(w), v),
    IP.st.vword.leaf(x, True{}, w, v, 0n, U32.to_nat(w), v), eb)

# the make facts of a leaf result cell {H, 1, w, 0} that reads as t
def ep2.node(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +s: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +H: U32, +w: U32, +t: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, s, L, rs, sp, fs, []) == True{} : Bool},
  +hcnt: {U32.is_lt(U32.and(H, 63), 25) && Bool.not(U32.is_ne(U32.and(H, Mc.F.static()), 0)) &&
    Bool.not(U32.is_ne(U32.and(H, Mc.F.build()), 0)) == True{} : Bool},
  nd: @+hn0: {U32.is_zero(R.Alloc.cell(s)) == False{} : Bool} ->
    @+hnpos: N.Le(1n, U32.to_nat(Lg.St.next(R.Make.st(s, 0n, Cr.Cir.Cell{H, 1, w, 0})))) ->
    @+hc: {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(s, 0n, Cr.Cir.Cell{H, 1, w, 0})), R.Alloc.cell(s)) == Cr.Cir.Cell{H, 1, w, 0} : Cr.Cir.Cell} ->
    {R.Node.ok(x, R.Make.st(s, 0n, Cr.Cir.Cell{H, 1, w, 0}), R.Alloc.cell(s), [], t) == True{} : Bool}) ->
  {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{H, 1, w, 0}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, 0n, Cr.Cir.Cell{H, 1, w, 0}), R.Alloc.cell(s), [], t) == True{} : Bool}:
  +cell : Cr.Cir.Cell = Cr.Cir.Cell{H, 1, w, 0}
  +A = R.Alloc.cell(s)
  +fp = SE.se.mk.fix_parts(x, meta, nregs, s, SE.se.mk.room(x, meta, nregs, s, L, rs, sp, fs, hh))
  +hcn = SE.se.mk.counted_of(Cr.Cir.Cells.set(Lg.St.cells(s), A, cell), A, H, 1, w, 0,
    RP.pr.cells_get_set_same(Lg.St.cells(s), A, cell), hcnt)
  K.bool.and_i(Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), A, cell), A), R.Node.ok(x, R.Make.st(s, 0n, cell), A, [], t),
    hcn, nd(SE.se.mk.alloc_nz(x, s, fp), SE.se.mk.next_make_pos(x, s, 0n, cell, fp), SE.se.mk.cell_at(s, 0n, cell)))

# =============================================================================
# Section 9: small Nat/Bool facts about the scratch registers
# =============================================================================

def ep2.or_fl(a: Bool, +b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def ep2.or_fr(a: Bool, +b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)
    case False{}:
      h

def ep2.neq_lt(a: Nat, d: Nat, +h: {Nat.is_lt(a, d) == True{} : Bool}) -> {Nat.is_eq(d, a) == False{} : Bool}:
  match a d:
    case 0n 0n:
      K.bool.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      ep2.neq_lt(p, q, h)

def ep2.lt47(a: Nat) -> {Nat.is_lt(4n+a, 7n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ep2.lt47(p)

def ep2.lt57(a: Nat) -> {Nat.is_lt(5n+a, 7n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ep2.lt57(p)

def ep2.lt07(a: Nat) -> {Nat.is_lt(a, 7n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ep2.lt07(p)

def ep2.neq4(a: Nat) -> {Nat.is_eq(4n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ep2.neq4(p)

def ep2.neq5(a: Nat) -> {Nat.is_eq(5n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ep2.neq5(p)

def ep2.neq54(a: Nat) -> {Nat.is_eq(5n+a, 4n+a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ep2.neq54(p)

def ep2.next_set(st: Cr.Cir.State, +i: Nat, +v: U32) -> {Lg.St.next(Lg.St.set(st, i, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# =============================================================================
# Section 10: the two-tag wrapper with a make body (u32 / u32_nat / nat families)
# =============================================================================

def ep2.mkw(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +TA: U32, +TB: U32, +H: U32, +e: Cr.Cir.Expr, +bail: Cr.Cir.Stmt,
  +w: U32, +t: Bk.Term,
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +htr: {U32.is_eq(U32.and(H, 63), Mc.T.ref()) == False{} : Bool},
  +htf: {U32.is_eq(U32.and(H, 63), Mc.K.free()) == False{} : Bool},
  +hcnt: {U32.is_lt(U32.and(H, 63), 25) && Bool.not(U32.is_ne(U32.and(H, Mc.F.static()), 0)) &&
    Bool.not(U32.is_ne(U32.and(H, Mc.F.build()), 0)) == True{} : Bool},
  hb: SS.Exec(x, bd, R.Funcs(extra), bail, st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
  he: {Lg.Reg(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))), Cg.Cg.r.ta(ar)) == Some{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))} : Maybe<&2, U32>} ->
    {Lg.Reg(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))), Cg.Cg.r.tb(ar)) == Some{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))} : Maybe<&2, U32>} ->
    {Cr.Cir.eval.in(True{}, e, Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1)))) == Some{w} : Maybe<&2, U32>},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  nd: @+hn0: {U32.is_zero(R.Alloc.cell(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))))) == False{} : Bool} ->
    @+hnpos: N.Le(1n, U32.to_nat(Lg.St.next(R.Make.st(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))), 0n, Cr.Cir.Cell{H, 1, w, 0})))) ->
    @+hc: {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))), 0n, Cr.Cir.Cell{H, 1, w, 0})), R.Alloc.cell(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))))) == Cr.Cir.Cell{H, 1, w, 0} : Cr.Cir.Cell} ->
    {R.Node.ok(x, R.Make.st(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))), 0n, Cr.Cir.Cell{H, 1, w, 0}), R.Alloc.cell(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1)))), [], t) == True{} : Bool},
  hres: {SS.V.at(x, meta, st, Lg.St.reg(st, r0), 0n) == Some{v0} : Maybe<&2, Bk.Term>} ->
    {SS.V.at(x, meta, st, Lg.St.reg(st, r1), 0n) == Some{v1} : Maybe<&2, Bk.Term>} ->
    {Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r0)) == TA : U32} -> {Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r1)) == TB : U32} ->
    SS.Steps0B(Hp.Cx.ds(x), target, t, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(TA)), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(TB))),
      Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(Cg.Cg.r.tb(ar), Mc.M.f(2n, Mc.M.g(r1))),
        Mc.M.make(dst, Mc.M.c(H), e, Mc.M.c(0)), Mc.M.dec(r0), Mc.M.dec(r1)]),
      bail), st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = ep2.RR(st, os, p_args, rs_caller)
  +F = R.Funcs(extra)
  +m = Lg.St.cells(st)
  +c0 = Lg.St.reg(st, r0)
  +c1 = Lg.St.reg(st, r1)
  +a0 : Hp.Rt = Hp.Rt{c0, 0n, v0}
  +a1 : Hp.Rt = Hp.Rt{c1, 0n, v1}
  +ta = Cg.Cg.r.ta(ar)
  +tb = Cg.Cg.r.tb(ar)
  +tc = Cg.Cg.r.tc(ar)
  +fa = Cg.Cg.r.first(ar)
  +ws : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +body = Mc.M.make(dst, Mc.M.c(H), e, Mc.M.c(0))
  Qn : Cr.Cir.State -> Type =
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
  +d1 = Nat.is_le(fa, dst)
  +d2 = Nat.is_lt(dst, nr)
  +d3 = Nat.is_le(nr, nregs)
  +d4 = Nat.is_le(fa, r0)
  +d5 = Nat.is_lt(r0, nregs)
  +d6 = Bool.not(Nat.is_eq(dst, r0))
  +d7 = Nat.is_le(fa, r1)
  +d8 = Nat.is_lt(r1, nregs)
  +d9 = Bool.not(Nat.is_eq(dst, r1))
  +g8 = K.bool.and_l(d1 && d2 && d3 && d4 && d5 && d6 && d7 && d8, d9, hregs)
  +hd1n = K.bool.and_r(d1 && d2 && d3 && d4 && d5 && d6 && d7 && d8, d9, hregs)
  +g7 = K.bool.and_l(d1 && d2 && d3 && d4 && d5 && d6 && d7, d8, g8)
  +hr1 = K.bool.and_r(d1 && d2 && d3 && d4 && d5 && d6 && d7, d8, g8)
  +g6 = K.bool.and_l(d1 && d2 && d3 && d4 && d5 && d6, d7, g7)
  +hf1 = K.bool.and_r(d1 && d2 && d3 && d4 && d5 && d6, d7, g7)
  +g5 = K.bool.and_l(d1 && d2 && d3 && d4 && d5, d6, g6)
  +hd0n = K.bool.and_r(d1 && d2 && d3 && d4 && d5, d6, g6)
  +g4 = K.bool.and_l(d1 && d2 && d3 && d4, d5, g5)
  +hr0 = K.bool.and_r(d1 && d2 && d3 && d4, d5, g5)
  +g3 = K.bool.and_l(d1 && d2 && d3, d4, g4)
  +hf0 = K.bool.and_r(d1 && d2 && d3, d4, g4)
  +g2 = K.bool.and_l(d1 && d2, d3, g3)
  +hnr = K.bool.and_r(d1 && d2, d3, g3)
  +hdf = K.bool.and_l(d1, d2, g2)
  +hdn = K.bool.and_r(d1, d2, g2)
  +hnregs = SE.se.op.cgh_nregs(x, meta, nregs, st, L, Con{a0, Con{a1, RR}}, sp, fs, hh)
  +hlt0 = SE.se.nat_lt_via(r0, nregs, Lg.St.nregs(st), hr0, hnregs)
  +hlt1 = SE.se.nat_lt_via(r1, nregs, Lg.St.nregs(st), hr1, hnregs)
  +hlta = SE.se.nat_lt_via(ta, nregs, Lg.St.nregs(st), SE.se.nat_lt_via(ta, fa, nregs, ep2.lt47(ar), hfn), hnregs)
  +hltb = SE.se.nat_lt_via(tb, nregs, Lg.St.nregs(st), SE.se.nat_lt_via(tb, fa, nregs, ep2.lt57(ar), hfn), hnregs)
  +hltd = SE.se.nat_lt_via(dst, nregs, Lg.St.nregs(st), SE.se.nat_lt_via(dst, nr, nregs, hdn, hnr), hnregs)
  +hs0 = SE.se.has_scratch_false(ar, r0, IPr.ip.or_r(Nat.is_lt(r0, ar), Nat.is_le(fa, r0), hf0))
  +hs1 = SE.se.has_scratch_false(ar, r1, IPr.ip.or_r(Nat.is_lt(r1, ar), Nat.is_le(fa, r1), hf1))
  +nta0 = ep2.or_fl(Nat.is_eq(ta, r0), Nat.is_eq(tb, r0) || (Nat.is_eq(tc, r0) || False{}), hs0)
  +ntb0 = ep2.or_fl(Nat.is_eq(tb, r0), Nat.is_eq(tc, r0) || False{},
    ep2.or_fr(Nat.is_eq(ta, r0), Nat.is_eq(tb, r0) || (Nat.is_eq(tc, r0) || False{}), hs0))
  +nta1 = ep2.or_fl(Nat.is_eq(ta, r1), Nat.is_eq(tb, r1) || (Nat.is_eq(tc, r1) || False{}), hs1)
  +ntb1 = ep2.or_fl(Nat.is_eq(tb, r1), Nat.is_eq(tc, r1) || False{},
    ep2.or_fr(Nat.is_eq(ta, r1), Nat.is_eq(tb, r1) || (Nat.is_eq(tc, r1) || False{}), hs1))
  +va = Hp.Fd(2n, m, c0)
  +vb = Hp.Fd(2n, m, c1)
  +s1 = Lg.St.set(st, ta, va)
  +s2 = Lg.St.set(s1, tb, vb)
  +er0 = Equal.trans(U32, Lg.St.reg(s2, r0), Lg.St.reg(s1, r0), c0,
    SE.se.tr.st_set_reg_miss(s1, tb, r0, vb, ntb0), SE.se.tr.st_set_reg_miss(st, ta, r0, va, nta0))
  +er1 = Equal.trans(U32, Lg.St.reg(s2, r1), Lg.St.reg(s1, r1), c1,
    SE.se.tr.st_set_reg_miss(s1, tb, r1, vb, ntb1), SE.se.tr.st_set_reg_miss(st, ta, r1, va, nta1))
  +erz = Equal.trans(U32, Lg.St.reg(s2, ar), Lg.St.reg(s1, ar), Lg.St.reg(st, ar),
    SE.se.tr.st_set_reg_miss(s1, tb, ar, vb, ep2.neq5(ar)), SE.se.tr.st_set_reg_miss(st, ta, ar, va, ep2.neq4(ar)))
  +hc2a = SE.se.tr.cgh_set(x, meta, nregs, s1, tb, vb, L, Con{a0, Con{a1, RR}}, sp, fs, [],
    SE.se.tr.cgh_set(x, meta, nregs, st, ta, va, L, Con{a0, Con{a1, RR}}, sp, fs, [], hh))
  +hcg2 : {SS.CgH(x, meta, nregs, s2, L,
      Con{Hp.Rt{Lg.St.reg(s2, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s2, r1), 0n, v1}, RR}}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s2, r0), c0, er0) :
      {SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{_, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s2, r1), 0n, v1}, RR}}, sp, fs, []) == True{} : Bool}
     %Equal.sym(U32, Lg.St.reg(s2, r1), c1, er1) :
      {SS.CgH(x, meta, nregs, s2, L, Con{a0, Con{Hp.Rt{_, 0n, v1}, RR}}, sp, fs, []) == True{} : Bool}
     hc2a)
  +hsa2 = K.bool.and_i(SS.SameFixed(st, s2), I.ImgOK.agree(x, m, Lg.St.cells(s2)),
    SE.se.tr.same_fixed_set_r(st, s1, tb, vb, SE.se.tr.same_fixed_set_r(st, st, ta, va, SE.se.same_fixed.refl(st))),
    SE.se.tr.img_agree_set_r(x, m, s1, tb, vb, SE.se.tr.img_agree_set_r(x, m, st, ta, va, SE.se.op.img_agree_refl(x, m))))
  +hm2 = SE.se.tr.memok_set_r(x, st, s1, tb, vb, L, bd, SE.se.tr.memok_set_r(x, st, st, ta, va, L, bd, hmem))
  +hasA = IPr.ip.or_r(Nat.is_eq(dst, ta), K.Has(SS.Scratch(ar), ta),
    IPr.ip.or_l(Nat.is_eq(ta, ta), K.Has([tb, tc], ta), IPr.ip.nat_eq_refl(ta)))
  +hasB = IPr.ip.or_r(Nat.is_eq(dst, tb), K.Has(SS.Scratch(ar), tb),
    IPr.ip.or_r(Nat.is_eq(ta, tb), K.Has([tb, tc], tb), IPr.ip.or_l(Nat.is_eq(tb, tb), K.Has([tc], tb), IPr.ip.nat_eq_refl(tb))))
  +hfb2 = SE.se.op.frame_below_trans(st, s1, s2, nr, nr, ws, ws, ws, IPr.ip.nat_le_refl(nr),
    K.bool.and_i(SE.se.subset_below(ws, nr, ws), SE.se.subset_below(ws, nr, ws), ep2.sub_refl(ws, nr), ep2.sub_refl(ws, nr)),
    SE.se.frame_below.set(st, ta, va, nr, ws, hasA), SE.se.frame_below.set(s1, tb, vb, nr, ws, hasB))
  +hz2 : {U32.is_zero(Lg.St.reg(s2, Cg.Cg.r.st(ar))) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s2, ar), Lg.St.reg(st, ar), erz) : {U32.is_zero(_) == True{} : Bool}; hz)
  +hk2 = SE.se.kept.same(st, s2, RR,
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), m, ep2.cells_set(s1, tb, vb), ep2.cells_set(st, ta, va)),
    Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st), ep2.next_set(s1, tb, vb), ep2.next_set(st, ta, va)))
  +hdst2 = ep2.lt_set(s1, tb, vb, dst, ep2.lt_set(st, ta, va, dst, hltd))
  +hgta = ep2.reg_set_miss(s1, tb, ta, vb, va, ep2.neq54(ar), ep2.reg_set_hit(st, ta, va, hlta))
  +hgtb = ep2.reg_set_hit(s1, tb, vb, ep2.lt_set(st, ta, va, tb, hltb))
  +hnd = ep2.neq_lt(ar, dst, SE.se.nat_lt_via(ar, fa, dst, ep2.lt07(ar), hdf))
  +hd0 = SE.se.bool_not_t(Nat.is_eq(dst, r0), hd0n)
  +hd1 = SE.se.bool_not_t(Nat.is_eq(dst, r1), hd1n)
  +hat0 = Pair.fst({SS.V.at(x, meta, st, c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>}, {Lg.St.is_cell(st, c0) == True{} : Bool},
    ep2.root(x, meta, nregs, st, L, c0, v0, Con{a1, RR}, sp, fs, hh))
  +hcell0 = Pair.snd({SS.V.at(x, meta, st, c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>}, {Lg.St.is_cell(st, c0) == True{} : Bool},
    ep2.root(x, meta, nregs, st, L, c0, v0, Con{a1, RR}, sp, fs, hh))
  +hat1 = Pair.fst({SS.V.at(x, meta, st, c1, 0n) == Some{v1} : Maybe<&2, Bk.Term>}, {Lg.St.is_cell(st, c1) == True{} : Bool},
    ep2.root(x, meta, nregs, st, L, c1, v1, Con{a0, RR}, sp, fs, SE.se.cgh_rts_swap(x, meta, nregs, st, L, [], a0, a1, RR, sp, fs, [], hh)))
  +hcell1 = Pair.snd({SS.V.at(x, meta, st, c1, 0n) == Some{v1} : Maybe<&2, Bk.Term>}, {Lg.St.is_cell(st, c1) == True{} : Bool},
    ep2.root(x, meta, nregs, st, L, c1, v1, Con{a0, RR}, sp, fs, SE.se.cgh_rts_swap(x, meta, nregs, st, L, [], a0, a1, RR, sp, fs, [], hh)))
  +rs2 : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(s2, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s2, r1), 0n, v1}, RR}}
  ep2.wrap(x, bd, F, r0, r1, ta, tb, TA, TB, bail, body, st, c0, c1, Qn,
    SE.se.da.reg(st, st, r0, {==}, hlt0), SE.se.da.reg(st, st, r1, {==}, hlt1), hcell0, hcell1, hlta, hltb, nta1, hb,
    et0 => et1 =>
      ep2.mk(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, s2, L, os, p_args, rs_caller, sp, fs,
        target, bd, t, H, e, w, hmk, hroom, hcg2, hsa2, hm2, hfb2, hz2, hk2, he(hgta, hgtb), htr, htf, hdst2,
        hnd, hd0, hd1, hr0, hr1, hvt, hres(hat0, hat1, et0, et1),
        ep2.node(x, meta, nregs, s2, L, rs2, sp, fs, H, w, t, hcg2, hcnt, nd),
        kit, mp, rm, hic, SE.se.rts.tail(Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller), x, meta, st,
          SE.se.rts.tail(Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}, x, meta, st,
            SE.se.cgh.rts(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}}, sp, fs, [], hh)))))

# copies of Machine/moves/ret.bend (rtc. = rt.)
def rtc.w_subadd(+n: Nat, +x: Word(n), +p: Word(n), c: Bool) ->
  {Word.adc(n, Word.adc(n, x, p, True{}, c), p, False{}, Bool.not(c)) == x : Word(n)}:
  match n:
    case 0n:
      match x p:
        case WNil{} WNil{}:
          {==}
    case 1n+q:
      match x p c:
        case WCon{False{}, +xt} WCon{False{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, rtc.w_subadd(q, xt, pt, False{}))
        case WCon{False{}, +xt} WCon{False{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, rtc.w_subadd(q, xt, pt, True{}))
        case WCon{False{}, +xt} WCon{True{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, rtc.w_subadd(q, xt, pt, False{}))
        case WCon{False{}, +xt} WCon{True{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, rtc.w_subadd(q, xt, pt, False{}))
        case WCon{True{}, +xt} WCon{False{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, rtc.w_subadd(q, xt, pt, True{}))
        case WCon{True{}, +xt} WCon{False{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, rtc.w_subadd(q, xt, pt, True{}))
        case WCon{True{}, +xt} WCon{True{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, rtc.w_subadd(q, xt, pt, False{}))
        case WCon{True{}, +xt} WCon{True{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, rtc.w_subadd(q, xt, pt, True{}))

def rtc.u32_subadd(+x: U32, +p: U32) -> {U32.add(U32.sub(x, p), p) == x : U32}:
  match x p:
    case U32{+xw} U32{+pw}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, Word.adc(32n, xw, pw, True{}, True{}), pw, False{}, False{}), xw, rtc.w_subadd(32n, xw, pw, True{}))

# =============================================================================
# Section 11: the u32 x u32 -> u32 prims (u32_add, u32_sub, u32_and, u32_or)
# =============================================================================

def ep2.c_op(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +o: Cr.Cir.Op, +bail: Cr.Cir.Stmt,
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hb: SS.Exec(x, bd, R.Funcs(extra), bail, st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  hlaw: @a:U32 -> @b:U32 -> Pr.Steps(Hp.Cx.ds(x),
    Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(Cr.Cir.op.eval(o, a, b)))) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.u32()))),
      Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(Cg.Cg.r.tb(ar), Mc.M.f(2n, Mc.M.g(r1))),
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Cr.Cir.Expr.op{o, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.g(Cg.Cg.r.tb(ar))}, Mc.M.c(0)),
        Mc.M.dec(r0), Mc.M.dec(r1)]),
      bail), st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(st)
  +c0 = Lg.St.reg(st, r0)
  +c1 = Lg.St.reg(st, r1)
  +va = Hp.Fd(2n, m, c0)
  +vb = Hp.Fd(2n, m, c1)
  +w = Cr.Cir.op.eval(o, va, vb)
  +ta = Cg.Cg.r.ta(ar)
  +tb2 = Cg.Cg.r.tb(ar)
  +s2 = Lg.St.set(Lg.St.set(st, ta, va), tb2, vb)
  +e : Cr.Cir.Expr = Cr.Cir.Expr.op{o, Mc.M.g(ta), Mc.M.g(tb2)}
  ep2.mkw(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd,
    Mc.T.u32(), Mc.T.u32(), Mc.M.h.u32(), e, bail, w, Hp.V.u32(w),
    hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, {==}, {==}, {==}, hb,
    hga => hgb => IPr.ip.eval_op(o, Mc.M.g(ta), Mc.M.g(tb2), s2, va, vb, hga, hgb),
    IP.st.vu32.vals(ds, w),
    hn0 => hnpos => hc => ops3c.node_u32(x, R.Make.st(s2, 0n, Cr.Cir.Cell{852, 1, w, 0}), R.Alloc.cell(s2), w, hn0, hnpos, hc),
    hat0 => hat1 => et0 => et1 =>
      +ev0 = ep2.view_u32(U32.to_nat(Lg.St.next(st)), x, meta, m, c0, v0, hat0, et0)
      +ev1 = ep2.view_u32(U32.to_nat(Lg.St.next(st)), x, meta, m, c1, v1, hat1, et1)
      +ct = SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, Pr.T.u32(va)}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}])
      hst2 : Or(SS.Steps0B(ds, target, ct, bd), SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, ct)) =
        (%ev0 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}])));
         %ev1 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}])));
         hst)
      +evr = IPr.ip.v_u32_eq(w)
      (%Equal.sym(Bk.Term, Hp.V.u32(w), Pr.T.u32(w), evr) : SS.Steps0B(ds, target, _, bd);
        ep2.steps(ds, target, ct, Pr.T.u32(w), bd, hst2, hlaw(va, vb),
          (%evr : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; IP.st.vu32.vals(ds, w)), tb)))

# =============================================================================
# Section 12: the dispatch on the prim id
# =============================================================================

def ep2.st2(+r0: Nat, +r1: Nat, +ta: Nat, +tb: Nat, +TA: U32, +TB: U32, bail: Cr.Cir.Stmt, body: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(TA)), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(TB))),
    Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), body, Mc.M.dec(r0), Mc.M.dec(r1)]),
    bail)

# a prim id whose offset from 12 reads as m is 12 + m
def ep2.pid(+pid: U32, +m: Nat, +lit: U32, +el: {U32.to_nat(lit) == m : Nat},
  +em: {U32.to_nat(U32.sub(pid, 12)) == m : Nat}) -> {pid == U32.add(lit, 12) : U32}:
  +eu = IPr.ip.u32_to_nat_inj(U32.sub(pid, 12), lit,
    Equal.trans(Nat, U32.to_nat(U32.sub(pid, 12)), m, U32.to_nat(lit), em, Equal.sym(Nat, U32.to_nat(lit), m, el)))
  Equal.trans(U32, pid, U32.add(U32.sub(pid, 12), 12), U32.add(lit, 12),
    Equal.sym(U32, U32.add(U32.sub(pid, 12), 12), pid, rtc.u32_subadd(pid, 12)),
    Equal.cong(U32, U32, z => U32.add(z, 12), U32.sub(pid, 12), lit, eu))

# the bail states: st, or st after writes of the scratch registers
type ep2.BW is Data:
  ep2.BW.at{}
  ep2.BW.ab{a: U32, b: U32}
  ep2.BW.abc{a: U32, b: U32, c: U32}

def ep2.bst(+st: Cr.Cir.State, +ar: Nat, w: ep2.BW) -> Cr.Cir.State:
  match w:
    case ep2.BW.at{}:
      st
    case ep2.BW.ab{a, b}:
      Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b)
    case ep2.BW.abc{a, b, c}:
      Lg.St.set(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b), Cg.Cg.r.tc(ar), c)

def ep2.Bail(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +bail: Cr.Cir.Stmt) -> Type:
  @+w:ep2.BW -> SS.Exec(x, bd, R.Funcs(extra), bail, ep2.bst(st, ar, w), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))

def ep2.unwrap(m: Maybe<&2, Cr.Cir.Stmt>) -> Cr.Cir.Stmt:
  match m:
    case None{}:
      Mc.M.nop()
    case Some{s}:
      s

def ep2.is_none(m: Maybe<&2, Cr.Cir.Stmt>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

def ep2.get(m: Maybe<&2, Cr.Cir.Stmt>, +x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  +e: {m == Some{s} : Maybe<&2, Cr.Cir.Stmt>},
  h: SS.Exec(x, bd, funcs, ep2.unwrap(m), st, Q)) -> SS.Exec(x, bd, funcs, s, st, Q):
  match m:
    case None{}:
      K.bool.tf(SS.Exec(x, bd, funcs, s, st, Q), Equal.cong(Maybe<&2, Cr.Cir.Stmt>, Bool, z => ep2.is_none(z), None{}, Some{s}, e))
    case Some{a}:
      (%IPr.ip.some_inj(Cr.Cir.Stmt, a, s, e) : SS.Exec(x, bd, funcs, _, st, Q); h)

# =============================================================================
# Section 12a: static image roots (bools, the nat zero, cmp values)
# =============================================================================

type ep2.SI is Data:
  ep2.SI.t{}
  ep2.SI.f{}
  ep2.SI.z{}
  ep2.SI.lt{}
  ep2.SI.eq{}
  ep2.SI.gt{}

def ep2.SI.c(i: ep2.SI) -> U32:
  match i:
    case ep2.SI.t{}:
      Mc.I.true()
    case ep2.SI.f{}:
      Mc.I.false()
    case ep2.SI.z{}:
      Mc.I.zero()
    case ep2.SI.lt{}:
      Mc.I.lt()
    case ep2.SI.eq{}:
      Mc.I.eq()
    case ep2.SI.gt{}:
      Mc.I.gt()

def ep2.SI.v(i: ep2.SI) -> Bk.Term:
  match i:
    case ep2.SI.t{}:
      Pg.Program.bit(True{})
    case ep2.SI.f{}:
      Pg.Program.bit(False{})
    case ep2.SI.z{}:
      Hp.V.nat(0n)
    case ep2.SI.lt{}:
      Pg.Program.ctor(Mc.Img.name.lt(), [])
    case ep2.SI.eq{}:
      Pg.Program.ctor(Mc.Img.name.eq(), [])
    case ep2.SI.gt{}:
      Pg.Program.ctor(Mc.Img.name.gt(), [])

def ep2.SI.vals(+ds: List<&2, Bk.Def>, i: ep2.SI) -> {El.Eval.vals(ds, ep2.SI.v(i), False{}) == True{} : Bool}:
  match i:
    case ep2.SI.t{}:
      {==}
    case ep2.SI.f{}:
      {==}
    case ep2.SI.z{}:
      IP.st.vnat.vals(ds, 0n)
    case ep2.SI.lt{}:
      {==}
    case ep2.SI.eq{}:
      {==}
    case ep2.SI.gt{}:
      {==}

def ep2.SI.ofb(b: Bool) -> ep2.SI:
  match b:
    case True{}:
      ep2.SI.t{}
    case False{}:
      ep2.SI.f{}

def ep2.SI.ofb_c(b: Bool) -> {ep2.SI.c(ep2.SI.ofb(b)) == Bool.pick(U32, b, Mc.I.true(), Mc.I.false()) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ep2.SI.ofb_v(b: Bool) -> {ep2.SI.v(ep2.SI.ofb(b)) == Pr.T.bool(b) : Bk.Term}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ep2.SI.ofc(c: Cmp) -> ep2.SI:
  match c:
    case LT{}:
      ep2.SI.lt{}
    case EQ{}:
      ep2.SI.eq{}
    case GT{}:
      ep2.SI.gt{}

def ep2.SI.ofc_c(c: Cmp) -> {ep2.SI.c(ep2.SI.ofc(c)) == Bool.pick(U32, Cmp.is_lt(c), Mc.I.lt(), Bool.pick(U32, Cmp.is_eq(c), Mc.I.eq(), Mc.I.gt())) : U32}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def ep2.SI.ofc_v(c: Cmp) -> {ep2.SI.v(ep2.SI.ofc(c)) == Pr.T.cmp(c) : Bk.Term}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# a static image root, at every state with a CgH (sem_expr_ops3 gives it)
def ep2.Img(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sp: U32, +fs: List<&2, A.AF>) -> Type:
  @+i:ep2.SI -> @+s:Cr.Cir.State -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> ->
    @+hh:{SS.CgH(x, meta, nregs, s, L, rs, sp, fs, []) == True{} : Bool} ->
    {Hp.V.img(x, Lg.St.cells(s), ep2.SI.c(i)) && SS.V.held.at(x, meta, s, ep2.SI.c(i), 0n, ep2.SI.v(i)) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), ep2.SI.c(i)), x, s, L) == True{} : Bool}

# a set of dst to a static root at s2 (after the scratch writes), then the decs of the args
def ep2.sset(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +e: Cr.Cir.Expr, +cv: U32, +T: Bk.Term,
  +hcg2: {SS.CgH(x, meta, nregs, s2, L,
      Con{Hp.Rt{Lg.St.reg(s2, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s2, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool},
  +hsa2: {SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) == True{} : Bool},
  +hm2: {SS.MemOk(x, st, s2, L, bd) == True{} : Bool},
  +hfb2: {SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz2: {U32.is_zero(Lg.St.reg(s2, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hk2: {SS.Kept(st, s2, ep2.RR(st, os, p_args, rs_caller)) == True{} : Bool},
  +he: {Cr.Cir.eval.in(True{}, e, s2) == Some{cv} : Maybe<&2, U32>},
  +hdst2: {Nat.is_lt(dst, Lg.St.nregs(s2)) == True{} : Bool},
  +hnd: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hd0: {Nat.is_eq(dst, r0) == False{} : Bool},
  +hd1: {Nat.is_eq(dst, r1) == False{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hvT: {El.Eval.vals(Hp.Cx.ds(x), T, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, T, bd),
  +himg: {Hp.V.img(x, Lg.St.cells(s2), cv) && SS.V.held.at(x, meta, s2, cv, 0n, T) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cv), x, s2, L) == True{} : Bool},
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hrts: {SS.Rts(ep2.RR(st, os, p_args, rs_caller), x, meta, st) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, e), Mc.M.dec(r0), Mc.M.dec(r1)]), s2, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = ep2.RR(st, os, p_args, rs_caller)
  +m = Lg.St.cells(st)
  +s3 = Lg.St.set(s2, dst, cv)
  +ws : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +rs2 : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(s2, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s2, r1), 0n, v1}, RR}}
  +cg0 = SE.se.cgh_static_root(x, meta, nregs, s2, L, rs2, sp, fs, [], cv, 0n, T, hcg2, himg)
  +hc3 = SE.se.tr.cgh_set(x, meta, nregs, s2, dst, cv, L, Con{Hp.Rt{cv, 0n, T}, rs2}, sp, fs, [], cg0)
  +ed = SE.se.tr.st_set_reg_hit(s2, dst, cv, hdst2)
  +e0 = SE.se.tr.st_set_reg_miss(s2, dst, r0, cv, hd0)
  +e1 = SE.se.tr.st_set_reg_miss(s2, dst, r1, cv, hd1)
  +hcg3 : {SS.CgH(x, meta, nregs, s3, L,
      Con{Hp.Rt{Lg.St.reg(s3, dst), 0n, T}, Con{Hp.Rt{Lg.St.reg(s3, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s3, r1), 0n, v1}, RR}}}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s3, dst), cv, ed) :
       {SS.CgH(x, meta, nregs, s3, L, Con{Hp.Rt{_, 0n, T}, Con{Hp.Rt{Lg.St.reg(s3, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s3, r1), 0n, v1}, RR}}}, sp, fs, []) == True{} : Bool};
     %Equal.sym(U32, Lg.St.reg(s3, r0), Lg.St.reg(s2, r0), e0) :
       {SS.CgH(x, meta, nregs, s3, L, Con{Hp.Rt{cv, 0n, T}, Con{Hp.Rt{_, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s3, r1), 0n, v1}, RR}}}, sp, fs, []) == True{} : Bool};
     %Equal.sym(U32, Lg.St.reg(s3, r1), Lg.St.reg(s2, r1), e1) :
       {SS.CgH(x, meta, nregs, s3, L, Con{Hp.Rt{cv, 0n, T}, Con{Hp.Rt{Lg.St.reg(s2, r0), 0n, v0}, Con{Hp.Rt{_, 0n, v1}, RR}}}, sp, fs, []) == True{} : Bool};
     hc3)
  +hsf2 = K.bool.and_l(SS.SameFixed(st, s2), I.ImgOK.agree(x, m, Lg.St.cells(s2)), hsa2)
  +hag2 = K.bool.and_r(SS.SameFixed(st, s2), I.ImgOK.agree(x, m, Lg.St.cells(s2)), hsa2)
  +hsa3 = K.bool.and_i(SS.SameFixed(st, s3), I.ImgOK.agree(x, m, Lg.St.cells(s3)),
    SE.se.tr.same_fixed_set_r(st, s2, dst, cv, hsf2), SE.se.tr.img_agree_set_r(x, m, s2, dst, cv, hag2))
  +hm3 = SE.se.tr.memok_set_r(x, st, s2, dst, cv, L, bd, hm2)
  +hasD = IPr.ip.or_l(Nat.is_eq(dst, dst), K.Has(SS.Scratch(ar), dst), IPr.ip.nat_eq_refl(dst))
  +hfb3 = SE.se.op.frame_below_trans(st, s2, s3, nr, nr, ws, ws, ws, IPr.ip.nat_le_refl(nr),
    K.bool.and_i(SE.se.subset_below(ws, nr, ws), SE.se.subset_below(ws, nr, ws), ep2.sub_refl(ws, nr), ep2.sub_refl(ws, nr)),
    hfb2, SE.se.frame_below.set(s2, dst, cv, nr, ws, hasD))
  +ez = SE.se.tr.st_set_reg_miss(s2, dst, ar, cv, hnd)
  +hz3 : {U32.is_zero(Lg.St.reg(s3, Cg.Cg.r.st(ar))) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s3, ar), Lg.St.reg(s2, ar), ez) : {U32.is_zero(_) == True{} : Bool}; hz2)
  +hk3 = ep2.kept.trans(x, meta, st, s2, s3, RR, hrts, hk2, SE.se.kept.set(s2, dst, cv, RR))
  SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(dst, e), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), s2, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
    SE.se.exec.set(x, bd, R.Funcs(extra), dst, e, s2, cv, s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), he, hdst2,
      ep2.fin(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, T, loop_in, st, s3, L, os, p_args, rs_caller, sp, fs, target, bd,
        hcg3, hsa3, hm3, hfb3, hz3, hr0, hr1, hvT, hs, hk3, kit, mp, rm, hic, hrts)))

# a typed wrapper whose body sets dst to a static root (copy of ep2.mkw)
def ep2.sw(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +TA: U32, +TB: U32, +e: Cr.Cir.Expr, +bail: Cr.Cir.Stmt,
  +i: ep2.SI,
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: SS.Exec(x, bd, R.Funcs(extra), bail, st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
  he: {Lg.Reg(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))), Cg.Cg.r.ta(ar)) == Some{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))} : Maybe<&2, U32>} ->
    {Lg.Reg(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))), Cg.Cg.r.tb(ar)) == Some{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1))} : Maybe<&2, U32>} ->
    {Cr.Cir.eval.in(True{}, e, Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r0))), Cg.Cg.r.tb(ar), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r1)))) == Some{ep2.SI.c(i)} : Maybe<&2, U32>},
  hres: {SS.V.at(x, meta, st, Lg.St.reg(st, r0), 0n) == Some{v0} : Maybe<&2, Bk.Term>} ->
    {SS.V.at(x, meta, st, Lg.St.reg(st, r1), 0n) == Some{v1} : Maybe<&2, Bk.Term>} ->
    {Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r0)) == TA : U32} -> {Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r1)) == TB : U32} ->
    SS.Steps0B(Hp.Cx.ds(x), target, ep2.SI.v(i), bd)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(TA)), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(TB))),
      Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(Cg.Cg.r.tb(ar), Mc.M.f(2n, Mc.M.g(r1))),
        Mc.M.set(dst, e), Mc.M.dec(r0), Mc.M.dec(r1)]),
      bail), st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = ep2.RR(st, os, p_args, rs_caller)
  +F = R.Funcs(extra)
  +m = Lg.St.cells(st)
  +c0 = Lg.St.reg(st, r0)
  +c1 = Lg.St.reg(st, r1)
  +a0 : Hp.Rt = Hp.Rt{c0, 0n, v0}
  +a1 : Hp.Rt = Hp.Rt{c1, 0n, v1}
  +ta = Cg.Cg.r.ta(ar)
  +tb = Cg.Cg.r.tb(ar)
  +tc = Cg.Cg.r.tc(ar)
  +fa = Cg.Cg.r.first(ar)
  +ws : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +body = Mc.M.set(dst, e)
  Qn : Cr.Cir.State -> Type =
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
  +d1 = Nat.is_le(fa, dst)
  +d2 = Nat.is_lt(dst, nr)
  +d3 = Nat.is_le(nr, nregs)
  +d4 = Nat.is_le(fa, r0)
  +d5 = Nat.is_lt(r0, nregs)
  +d6 = Bool.not(Nat.is_eq(dst, r0))
  +d7 = Nat.is_le(fa, r1)
  +d8 = Nat.is_lt(r1, nregs)
  +d9 = Bool.not(Nat.is_eq(dst, r1))
  +g8 = K.bool.and_l(d1 && d2 && d3 && d4 && d5 && d6 && d7 && d8, d9, hregs)
  +hd1n = K.bool.and_r(d1 && d2 && d3 && d4 && d5 && d6 && d7 && d8, d9, hregs)
  +g7 = K.bool.and_l(d1 && d2 && d3 && d4 && d5 && d6 && d7, d8, g8)
  +hr1 = K.bool.and_r(d1 && d2 && d3 && d4 && d5 && d6 && d7, d8, g8)
  +g6 = K.bool.and_l(d1 && d2 && d3 && d4 && d5 && d6, d7, g7)
  +hf1 = K.bool.and_r(d1 && d2 && d3 && d4 && d5 && d6, d7, g7)
  +g5 = K.bool.and_l(d1 && d2 && d3 && d4 && d5, d6, g6)
  +hd0n = K.bool.and_r(d1 && d2 && d3 && d4 && d5, d6, g6)
  +g4 = K.bool.and_l(d1 && d2 && d3 && d4, d5, g5)
  +hr0 = K.bool.and_r(d1 && d2 && d3 && d4, d5, g5)
  +g3 = K.bool.and_l(d1 && d2 && d3, d4, g4)
  +hf0 = K.bool.and_r(d1 && d2 && d3, d4, g4)
  +g2 = K.bool.and_l(d1 && d2, d3, g3)
  +hnr = K.bool.and_r(d1 && d2, d3, g3)
  +hdf = K.bool.and_l(d1, d2, g2)
  +hdn = K.bool.and_r(d1, d2, g2)
  +hnregs = SE.se.op.cgh_nregs(x, meta, nregs, st, L, Con{a0, Con{a1, RR}}, sp, fs, hh)
  +hlt0 = SE.se.nat_lt_via(r0, nregs, Lg.St.nregs(st), hr0, hnregs)
  +hlt1 = SE.se.nat_lt_via(r1, nregs, Lg.St.nregs(st), hr1, hnregs)
  +hlta = SE.se.nat_lt_via(ta, nregs, Lg.St.nregs(st), SE.se.nat_lt_via(ta, fa, nregs, ep2.lt47(ar), hfn), hnregs)
  +hltb = SE.se.nat_lt_via(tb, nregs, Lg.St.nregs(st), SE.se.nat_lt_via(tb, fa, nregs, ep2.lt57(ar), hfn), hnregs)
  +hltd = SE.se.nat_lt_via(dst, nregs, Lg.St.nregs(st), SE.se.nat_lt_via(dst, nr, nregs, hdn, hnr), hnregs)
  +hs0 = SE.se.has_scratch_false(ar, r0, IPr.ip.or_r(Nat.is_lt(r0, ar), Nat.is_le(fa, r0), hf0))
  +hs1 = SE.se.has_scratch_false(ar, r1, IPr.ip.or_r(Nat.is_lt(r1, ar), Nat.is_le(fa, r1), hf1))
  +nta0 = ep2.or_fl(Nat.is_eq(ta, r0), Nat.is_eq(tb, r0) || (Nat.is_eq(tc, r0) || False{}), hs0)
  +ntb0 = ep2.or_fl(Nat.is_eq(tb, r0), Nat.is_eq(tc, r0) || False{},
    ep2.or_fr(Nat.is_eq(ta, r0), Nat.is_eq(tb, r0) || (Nat.is_eq(tc, r0) || False{}), hs0))
  +nta1 = ep2.or_fl(Nat.is_eq(ta, r1), Nat.is_eq(tb, r1) || (Nat.is_eq(tc, r1) || False{}), hs1)
  +ntb1 = ep2.or_fl(Nat.is_eq(tb, r1), Nat.is_eq(tc, r1) || False{},
    ep2.or_fr(Nat.is_eq(ta, r1), Nat.is_eq(tb, r1) || (Nat.is_eq(tc, r1) || False{}), hs1))
  +va = Hp.Fd(2n, m, c0)
  +vb = Hp.Fd(2n, m, c1)
  +s1 = Lg.St.set(st, ta, va)
  +s2 = Lg.St.set(s1, tb, vb)
  +er0 = Equal.trans(U32, Lg.St.reg(s2, r0), Lg.St.reg(s1, r0), c0,
    SE.se.tr.st_set_reg_miss(s1, tb, r0, vb, ntb0), SE.se.tr.st_set_reg_miss(st, ta, r0, va, nta0))
  +er1 = Equal.trans(U32, Lg.St.reg(s2, r1), Lg.St.reg(s1, r1), c1,
    SE.se.tr.st_set_reg_miss(s1, tb, r1, vb, ntb1), SE.se.tr.st_set_reg_miss(st, ta, r1, va, nta1))
  +erz = Equal.trans(U32, Lg.St.reg(s2, ar), Lg.St.reg(s1, ar), Lg.St.reg(st, ar),
    SE.se.tr.st_set_reg_miss(s1, tb, ar, vb, ep2.neq5(ar)), SE.se.tr.st_set_reg_miss(st, ta, ar, va, ep2.neq4(ar)))
  +hc2a = SE.se.tr.cgh_set(x, meta, nregs, s1, tb, vb, L, Con{a0, Con{a1, RR}}, sp, fs, [],
    SE.se.tr.cgh_set(x, meta, nregs, st, ta, va, L, Con{a0, Con{a1, RR}}, sp, fs, [], hh))
  +hcg2 : {SS.CgH(x, meta, nregs, s2, L,
      Con{Hp.Rt{Lg.St.reg(s2, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s2, r1), 0n, v1}, RR}}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s2, r0), c0, er0) :
      {SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{_, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s2, r1), 0n, v1}, RR}}, sp, fs, []) == True{} : Bool}
     %Equal.sym(U32, Lg.St.reg(s2, r1), c1, er1) :
      {SS.CgH(x, meta, nregs, s2, L, Con{a0, Con{Hp.Rt{_, 0n, v1}, RR}}, sp, fs, []) == True{} : Bool}
     hc2a)
  +hsa2 = K.bool.and_i(SS.SameFixed(st, s2), I.ImgOK.agree(x, m, Lg.St.cells(s2)),
    SE.se.tr.same_fixed_set_r(st, s1, tb, vb, SE.se.tr.same_fixed_set_r(st, st, ta, va, SE.se.same_fixed.refl(st))),
    SE.se.tr.img_agree_set_r(x, m, s1, tb, vb, SE.se.tr.img_agree_set_r(x, m, st, ta, va, SE.se.op.img_agree_refl(x, m))))
  +hm2 = SE.se.tr.memok_set_r(x, st, s1, tb, vb, L, bd, SE.se.tr.memok_set_r(x, st, st, ta, va, L, bd, hmem))
  +hasA = IPr.ip.or_r(Nat.is_eq(dst, ta), K.Has(SS.Scratch(ar), ta),
    IPr.ip.or_l(Nat.is_eq(ta, ta), K.Has([tb, tc], ta), IPr.ip.nat_eq_refl(ta)))
  +hasB = IPr.ip.or_r(Nat.is_eq(dst, tb), K.Has(SS.Scratch(ar), tb),
    IPr.ip.or_r(Nat.is_eq(ta, tb), K.Has([tb, tc], tb), IPr.ip.or_l(Nat.is_eq(tb, tb), K.Has([tc], tb), IPr.ip.nat_eq_refl(tb))))
  +hfb2 = SE.se.op.frame_below_trans(st, s1, s2, nr, nr, ws, ws, ws, IPr.ip.nat_le_refl(nr),
    K.bool.and_i(SE.se.subset_below(ws, nr, ws), SE.se.subset_below(ws, nr, ws), ep2.sub_refl(ws, nr), ep2.sub_refl(ws, nr)),
    SE.se.frame_below.set(st, ta, va, nr, ws, hasA), SE.se.frame_below.set(s1, tb, vb, nr, ws, hasB))
  +hz2 : {U32.is_zero(Lg.St.reg(s2, Cg.Cg.r.st(ar))) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s2, ar), Lg.St.reg(st, ar), erz) : {U32.is_zero(_) == True{} : Bool}; hz)
  +hk2 = SE.se.kept.same(st, s2, RR,
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), m, ep2.cells_set(s1, tb, vb), ep2.cells_set(st, ta, va)),
    Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st), ep2.next_set(s1, tb, vb), ep2.next_set(st, ta, va)))
  +hdst2 = ep2.lt_set(s1, tb, vb, dst, ep2.lt_set(st, ta, va, dst, hltd))
  +hgta = ep2.reg_set_miss(s1, tb, ta, vb, va, ep2.neq54(ar), ep2.reg_set_hit(st, ta, va, hlta))
  +hgtb = ep2.reg_set_hit(s1, tb, vb, ep2.lt_set(st, ta, va, tb, hltb))
  +hnd = ep2.neq_lt(ar, dst, SE.se.nat_lt_via(ar, fa, dst, ep2.lt07(ar), hdf))
  +hd0 = SE.se.bool_not_t(Nat.is_eq(dst, r0), hd0n)
  +hd1 = SE.se.bool_not_t(Nat.is_eq(dst, r1), hd1n)
  +hat0 = Pair.fst({SS.V.at(x, meta, st, c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>}, {Lg.St.is_cell(st, c0) == True{} : Bool},
    ep2.root(x, meta, nregs, st, L, c0, v0, Con{a1, RR}, sp, fs, hh))
  +hcell0 = Pair.snd({SS.V.at(x, meta, st, c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>}, {Lg.St.is_cell(st, c0) == True{} : Bool},
    ep2.root(x, meta, nregs, st, L, c0, v0, Con{a1, RR}, sp, fs, hh))
  +hat1 = Pair.fst({SS.V.at(x, meta, st, c1, 0n) == Some{v1} : Maybe<&2, Bk.Term>}, {Lg.St.is_cell(st, c1) == True{} : Bool},
    ep2.root(x, meta, nregs, st, L, c1, v1, Con{a0, RR}, sp, fs, SE.se.cgh_rts_swap(x, meta, nregs, st, L, [], a0, a1, RR, sp, fs, [], hh)))
  +hcell1 = Pair.snd({SS.V.at(x, meta, st, c1, 0n) == Some{v1} : Maybe<&2, Bk.Term>}, {Lg.St.is_cell(st, c1) == True{} : Bool},
    ep2.root(x, meta, nregs, st, L, c1, v1, Con{a0, RR}, sp, fs, SE.se.cgh_rts_swap(x, meta, nregs, st, L, [], a0, a1, RR, sp, fs, [], hh)))
  +rs2 : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(s2, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s2, r1), 0n, v1}, RR}}
  ep2.wrap(x, bd, F, r0, r1, ta, tb, TA, TB, bail, body, st, c0, c1, Qn,
    SE.se.da.reg(st, st, r0, {==}, hlt0), SE.se.da.reg(st, st, r1, {==}, hlt1), hcell0, hcell1, hlta, hltb, nta1, hb,
    et0 => et1 =>
      ep2.sset(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, s2, L, os, p_args, rs_caller, sp, fs,
        target, bd, e, ep2.SI.c(i), ep2.SI.v(i), hcg2, hsa2, hm2, hfb2, hz2, hk2, he(hgta, hgtb), hdst2,
        hnd, hd0, hd1, hr0, hr1, ep2.SI.vals(Hp.Cx.ds(x), i), hres(hat0, hat1, et0, et1),
        img(i, s2, L, rs2, hcg2),
        kit, mp, rm, hic, SE.se.rts.tail(Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller), x, meta, st,
          SE.se.rts.tail(Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}, x, meta, st,
            SE.se.cgh.rts(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}}, sp, fs, [], hh)))))

# the Bool of a compare op
def ep2.opb(o: Cr.Cir.Op, +a: U32, +b: U32) -> Bool:
  match o:
    case Cr.Cir.Op.eq{}:
      U32.is_eq(a, b)
    case Cr.Cir.Op.ne{}:
      U32.is_ne(a, b)
    case Cr.Cir.Op.lt_u{}:
      U32.is_lt(a, b)
    case Cr.Cir.Op.le_u{}:
      U32.is_le(a, b)
    case Cr.Cir.Op.gt_u{}:
      U32.is_gt(a, b)
    case Cr.Cir.Op.ge_u{}:
      U32.is_ge(a, b)
    case _:
      False{}

# a u32 x u32 compare with a bool result (dst := a static root)
def ep2.cmp.u32(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +o: Cr.Cir.Op,
  hop: @+a:U32 -> @+b:U32 -> {Cr.Cir.op.eval(o, a, b) == Bool.to_u32(ep2.opb(o, a, b)) : U32},
  hlaw: @+a:U32 -> @+b:U32 -> Pr.Steps(Hp.Cx.ds(x),
    Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(ep2.opb(o, a, b))),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.u32()))),
      Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(Cg.Cg.r.tb(ar), Mc.M.f(2n, Mc.M.g(r1))),
        Mc.M.set(dst, Mc.M.pick(Cr.Cir.Expr.op{o, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.g(Cg.Cg.r.tb(ar))}, Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        Mc.M.dec(r0), Mc.M.dec(r1)]),
      bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(st)
  +c0 = Lg.St.reg(st, r0)
  +c1 = Lg.St.reg(st, r1)
  +va = Hp.Fd(2n, m, c0)
  +vb = Hp.Fd(2n, m, c1)
  +ta = Cg.Cg.r.ta(ar)
  +tbr = Cg.Cg.r.tb(ar)
  +s2 = Lg.St.set(Lg.St.set(st, ta, va), tbr, vb)
  +b = ep2.opb(o, va, vb)
  +i = ep2.SI.ofb(b)
  +cnd : Cr.Cir.Expr = Cr.Cir.Expr.op{o, Mc.M.g(ta), Mc.M.g(tbr)}
  +e = Mc.M.pick(cnd, Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))
  ep2.sw(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd,
    Mc.T.u32(), Mc.T.u32(), e, bail, i, hz, hh, hmem, hfn, hregs, kit, mp, rm, hic, img, hb,
    hga => hgb =>
      (%Equal.sym(U32, ep2.SI.c(i), Bool.pick(U32, b, Mc.I.true(), Mc.I.false()), ep2.SI.ofb_c(b)) :
          {Cr.Cir.eval.in(True{}, e, s2) == Some{_} : Maybe<&2, U32>};
        IPr.ip.eval_pick(cnd, Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), s2, b, Mc.I.true(), Mc.I.false(),
          (%hop(va, vb) : {Cr.Cir.eval.in(True{}, cnd, s2) == Some{_} : Maybe<&2, U32>};
            IPr.ip.eval_op(o, Mc.M.g(ta), Mc.M.g(tbr), s2, va, vb, hga, hgb)),
          {==}, {==})),
    hat0 => hat1 => et0 => et1 =>
      +ev0 = ep2.view_u32(U32.to_nat(Lg.St.next(st)), x, meta, m, c0, v0, hat0, et0)
      +ev1 = ep2.view_u32(U32.to_nat(Lg.St.next(st)), x, meta, m, c1, v1, hat1, et1)
      +ct = SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, Pr.T.u32(va)}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}])
      hst2 : Or(SS.Steps0B(ds, target, ct, bd), SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, ct)) =
        (%ev0 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}])));
         %ev1 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}])));
         hst)
      +evr = ep2.SI.ofb_v(b)
      (%Equal.sym(Bk.Term, ep2.SI.v(i), Pr.T.bool(b), evr) : SS.Steps0B(ds, target, _, bd);
        ep2.steps(ds, target, ct, Pr.T.bool(b), bd, hst2, hlaw(va, vb),
          (%evr : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; ep2.SI.vals(ds, i)), tb)))

# a nat x nat compare with a bool result (dst := a static root)
def ep2.cmp.nat(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +o: Cr.Cir.Op,
  hop: @+a:U32 -> @+b:U32 -> {Cr.Cir.op.eval(o, a, b) == Bool.to_u32(ep2.opb(o, a, b)) : U32},
  hlaw: @+a:U32 -> @+b:U32 -> Pr.Steps(Hp.Cx.ds(x),
    Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.nat(U32.to_nat(a))}, Pr.T.nat(U32.to_nat(b))}, Pr.T.bool(ep2.opb(o, a, b))),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.nat()))),
      Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(Cg.Cg.r.tb(ar), Mc.M.f(2n, Mc.M.g(r1))),
        Mc.M.set(dst, Mc.M.pick(Cr.Cir.Expr.op{o, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.g(Cg.Cg.r.tb(ar))}, Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        Mc.M.dec(r0), Mc.M.dec(r1)]),
      bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(st)
  +c0 = Lg.St.reg(st, r0)
  +c1 = Lg.St.reg(st, r1)
  +va = Hp.Fd(2n, m, c0)
  +vb = Hp.Fd(2n, m, c1)
  +ta = Cg.Cg.r.ta(ar)
  +tbr = Cg.Cg.r.tb(ar)
  +s2 = Lg.St.set(Lg.St.set(st, ta, va), tbr, vb)
  +b = ep2.opb(o, va, vb)
  +i = ep2.SI.ofb(b)
  +cnd : Cr.Cir.Expr = Cr.Cir.Expr.op{o, Mc.M.g(ta), Mc.M.g(tbr)}
  +e = Mc.M.pick(cnd, Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))
  ep2.sw(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd,
    Mc.T.nat(), Mc.T.nat(), e, bail, i, hz, hh, hmem, hfn, hregs, kit, mp, rm, hic, img, hb,
    hga => hgb =>
      (%Equal.sym(U32, ep2.SI.c(i), Bool.pick(U32, b, Mc.I.true(), Mc.I.false()), ep2.SI.ofb_c(b)) :
          {Cr.Cir.eval.in(True{}, e, s2) == Some{_} : Maybe<&2, U32>};
        IPr.ip.eval_pick(cnd, Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), s2, b, Mc.I.true(), Mc.I.false(),
          (%hop(va, vb) : {Cr.Cir.eval.in(True{}, cnd, s2) == Some{_} : Maybe<&2, U32>};
            IPr.ip.eval_op(o, Mc.M.g(ta), Mc.M.g(tbr), s2, va, vb, hga, hgb)),
          {==}, {==})),
    hat0 => hat1 => et0 => et1 =>
      +ev0 = ep2.view_nat(U32.to_nat(Lg.St.next(st)), x, meta, m, c0, v0, hat0, et0)
      +ev1 = ep2.view_nat(U32.to_nat(Lg.St.next(st)), x, meta, m, c1, v1, hat1, et1)
      +ct = SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, Pr.T.nat(U32.to_nat(va))}, El.Arg{Bk.Quan.Q1{}, Pr.T.nat(U32.to_nat(vb))}])
      hst2 : Or(SS.Steps0B(ds, target, ct, bd), SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, ct)) =
        (%ev0 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.nat(U32.to_nat(vb))}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.nat(U32.to_nat(vb))}])));
         %ev1 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}])));
         hst)
      +evr = ep2.SI.ofb_v(b)
      (%Equal.sym(Bk.Term, ep2.SI.v(i), Pr.T.bool(b), evr) : SS.Steps0B(ds, target, _, bd);
        ep2.steps(ds, target, ct, Pr.T.bool(b), bd, hst2, hlaw(va, vb),
          (%evr : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; ep2.SI.vals(ds, i)), tb)))

# u32_cmp: dst := the static root of U32.cmp(a, b)
def ep2.cmp3(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  hlaw: @+a:U32 -> @+b:U32 -> Pr.Steps(Hp.Cx.ds(x),
    Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.cmp(U32.cmp(a, b))),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.u32()))),
      Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(Cg.Cg.r.tb(ar), Mc.M.f(2n, Mc.M.g(r1))),
        Mc.M.set(dst, Mc.M.pick(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.g(Cg.Cg.r.tb(ar))), Mc.M.c(Mc.I.lt()), Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.g(Cg.Cg.r.tb(ar))), Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt())))),
        Mc.M.dec(r0), Mc.M.dec(r1)]),
      bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(st)
  +c0 = Lg.St.reg(st, r0)
  +c1 = Lg.St.reg(st, r1)
  +va = Hp.Fd(2n, m, c0)
  +vb = Hp.Fd(2n, m, c1)
  +ta = Cg.Cg.r.ta(ar)
  +tbr = Cg.Cg.r.tb(ar)
  +s2 = Lg.St.set(Lg.St.set(st, ta, va), tbr, vb)
  +cv = U32.cmp(va, vb)
  +i = ep2.SI.ofc(cv)
  +cl = Mc.M.lt(Mc.M.g(ta), Mc.M.g(tbr))
  +ce = Mc.M.eq(Mc.M.g(ta), Mc.M.g(tbr))
  +e2 = Mc.M.pick(ce, Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt()))
  +e = Mc.M.pick(cl, Mc.M.c(Mc.I.lt()), e2)
  ep2.sw(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd,
    Mc.T.u32(), Mc.T.u32(), e, bail, i, hz, hh, hmem, hfn, hregs, kit, mp, rm, hic, img, hb,
    +hga => +hgb =>
      (%Equal.sym(U32, ep2.SI.c(i), Bool.pick(U32, Cmp.is_lt(cv), Mc.I.lt(), Bool.pick(U32, Cmp.is_eq(cv), Mc.I.eq(), Mc.I.gt())), ep2.SI.ofc_c(cv)) :
          {Cr.Cir.eval.in(True{}, e, s2) == Some{_} : Maybe<&2, U32>};
        IPr.ip.eval_pick(cl, Mc.M.c(Mc.I.lt()), e2, s2, U32.is_lt(va, vb), Mc.I.lt(), Bool.pick(U32, U32.is_eq(va, vb), Mc.I.eq(), Mc.I.gt()),
          IPr.ip.eval_op(Cr.Cir.Op.lt_u{}, Mc.M.g(ta), Mc.M.g(tbr), s2, va, vb, hga, hgb),
          {==},
          IPr.ip.eval_pick(ce, Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt()), s2, U32.is_eq(va, vb), Mc.I.eq(), Mc.I.gt(),
            IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(ta), Mc.M.g(tbr), s2, va, vb, hga, hgb),
            {==}, {==}))),
    hat0 => hat1 => et0 => et1 =>
      +ev0 = ep2.view_u32(U32.to_nat(Lg.St.next(st)), x, meta, m, c0, v0, hat0, et0)
      +ev1 = ep2.view_u32(U32.to_nat(Lg.St.next(st)), x, meta, m, c1, v1, hat1, et1)
      +ct = SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, Pr.T.u32(va)}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}])
      hst2 : Or(SS.Steps0B(ds, target, ct, bd), SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, ct)) =
        (%ev0 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}])));
         %ev1 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}])));
         hst)
      +evr = ep2.SI.ofc_v(cv)
      (%Equal.sym(Bk.Term, ep2.SI.v(i), Pr.T.cmp(cv), evr) : SS.Steps0B(ds, target, _, bd);
        ep2.steps(ds, target, ct, Pr.T.cmp(cv), bd, hst2, hlaw(va, vb),
          (%evr : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; ep2.SI.vals(ds, i)), tb)))

# max: a u32 result made from a fixed expression (copy of ep2.c_op)
def ep2.cx.max(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hb: SS.Exec(x, bd, R.Funcs(extra), bail, st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  hlaw: @a:U32 -> @b:U32 -> Pr.Steps(Hp.Cx.ds(x),
    Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b)))) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.u32()))),
      Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(Cg.Cg.r.tb(ar), Mc.M.f(2n, Mc.M.g(r1))),
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.max(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.g(Cg.Cg.r.tb(ar))), Mc.M.c(0)),
        Mc.M.dec(r0), Mc.M.dec(r1)]),
      bail), st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(st)
  +c0 = Lg.St.reg(st, r0)
  +c1 = Lg.St.reg(st, r1)
  +va = Hp.Fd(2n, m, c0)
  +vb = Hp.Fd(2n, m, c1)
  +w = U32.max(va, vb)
  +ta = Cg.Cg.r.ta(ar)
  +tb2 = Cg.Cg.r.tb(ar)
  +s2 = Lg.St.set(Lg.St.set(st, ta, va), tb2, vb)
  +e : Cr.Cir.Expr = Mc.M.max(Mc.M.g(ta), Mc.M.g(tb2))
  ep2.mkw(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd,
    Mc.T.u32(), Mc.T.u32(), Mc.M.h.u32(), e, bail, w, Hp.V.u32(w),
    hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, {==}, {==}, {==}, hb,
    +hga => +hgb =>
      (%IPr.ip.u32_max_pick(va, vb) : {Cr.Cir.eval.in(True{}, e, s2) == Some{_} : Maybe<&2, U32>};
        IPr.ip.eval_pick(Mc.M.gt(Mc.M.g(ta), Mc.M.g(tb2)), Mc.M.g(ta), Mc.M.g(tb2), s2, U32.is_gt(va, vb), va, vb,
          IPr.ip.eval_op(Cr.Cir.Op.gt_u{}, Mc.M.g(ta), Mc.M.g(tb2), s2, va, vb, hga, hgb), hga, hgb)),
    IP.st.vu32.vals(ds, w),
    hn0 => hnpos => hc => ops3c.node_u32(x, R.Make.st(s2, 0n, Cr.Cir.Cell{852, 1, w, 0}), R.Alloc.cell(s2), w, hn0, hnpos, hc),
    hat0 => hat1 => et0 => et1 =>
      +ev0 = ep2.view_u32(U32.to_nat(Lg.St.next(st)), x, meta, m, c0, v0, hat0, et0)
      +ev1 = ep2.view_u32(U32.to_nat(Lg.St.next(st)), x, meta, m, c1, v1, hat1, et1)
      +ct = SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, Pr.T.u32(va)}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}])
      hst2 : Or(SS.Steps0B(ds, target, ct, bd), SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, ct)) =
        (%ev0 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.u32(vb)}])));
         %ev1 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}])));
         hst)
      +evr = IPr.ip.v_u32_eq(w)
      (%Equal.sym(Bk.Term, Hp.V.u32(w), Pr.T.u32(w), evr) : SS.Steps0B(ds, target, _, bd);
        ep2.steps(ds, target, ct, Pr.T.u32(w), bd, hst2, hlaw(va, vb),
          (%evr : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; IP.st.vu32.vals(ds, w)), tb)))

# shln: a u32 result made from a fixed expression (copy of ep2.c_op)
def ep2.cx.shln(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hb: SS.Exec(x, bd, R.Funcs(extra), bail, st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  hlaw: @a:U32 -> @b:U32 -> Pr.Steps(Hp.Cx.ds(x),
    Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(a)}, Pr.T.nat(U32.to_nat(b))}, Pr.T.u32(U32.shln(a, U32.to_nat(b))))) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.nat()))),
      Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(Cg.Cg.r.tb(ar), Mc.M.f(2n, Mc.M.g(r1))),
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.pick(Mc.M.ge(Mc.M.g(Cg.Cg.r.tb(ar)), Mc.M.c(32)), Mc.M.c(0), Mc.M.shl(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.g(Cg.Cg.r.tb(ar)))), Mc.M.c(0)),
        Mc.M.dec(r0), Mc.M.dec(r1)]),
      bail), st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(st)
  +c0 = Lg.St.reg(st, r0)
  +c1 = Lg.St.reg(st, r1)
  +va = Hp.Fd(2n, m, c0)
  +vb = Hp.Fd(2n, m, c1)
  +w = U32.shln(va, U32.to_nat(vb))
  +ta = Cg.Cg.r.ta(ar)
  +tb2 = Cg.Cg.r.tb(ar)
  +s2 = Lg.St.set(Lg.St.set(st, ta, va), tb2, vb)
  +e : Cr.Cir.Expr = Mc.M.pick(Mc.M.ge(Mc.M.g(tb2), Mc.M.c(32)), Mc.M.c(0), Mc.M.shl(Mc.M.g(ta), Mc.M.g(tb2)))
  ep2.mkw(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd,
    Mc.T.u32(), Mc.T.nat(), Mc.M.h.u32(), e, bail, w, Hp.V.u32(w),
    hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, {==}, {==}, {==}, hb,
    +hga => +hgb =>
      (%IPr.ip.u32_shln_op(va, vb) : {Cr.Cir.eval.in(True{}, e, s2) == Some{_} : Maybe<&2, U32>};
        IPr.ip.eval_pick(Mc.M.ge(Mc.M.g(tb2), Mc.M.c(32)), Mc.M.c(0), Mc.M.shl(Mc.M.g(ta), Mc.M.g(tb2)), s2, U32.is_ge(vb, 32), 0, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, va, vb),
          IPr.ip.eval_op(Cr.Cir.Op.ge_u{}, Mc.M.g(tb2), Mc.M.c(32), s2, vb, 32, hgb, {==}), {==},
          IPr.ip.eval_op(Cr.Cir.Op.shl{}, Mc.M.g(ta), Mc.M.g(tb2), s2, va, vb, hga, hgb))),
    IP.st.vu32.vals(ds, w),
    hn0 => hnpos => hc => ops3c.node_u32(x, R.Make.st(s2, 0n, Cr.Cir.Cell{852, 1, w, 0}), R.Alloc.cell(s2), w, hn0, hnpos, hc),
    hat0 => hat1 => et0 => et1 =>
      +ev0 = ep2.view_u32(U32.to_nat(Lg.St.next(st)), x, meta, m, c0, v0, hat0, et0)
      +ev1 = ep2.view_nat(U32.to_nat(Lg.St.next(st)), x, meta, m, c1, v1, hat1, et1)
      +ct = SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, Pr.T.u32(va)}, El.Arg{Bk.Quan.Q1{}, Pr.T.nat(U32.to_nat(vb))}])
      hst2 : Or(SS.Steps0B(ds, target, ct, bd), SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, ct)) =
        (%ev0 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.nat(U32.to_nat(vb))}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.nat(U32.to_nat(vb))}])));
         %ev1 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}])));
         hst)
      +evr = IPr.ip.v_u32_eq(w)
      (%Equal.sym(Bk.Term, Hp.V.u32(w), Pr.T.u32(w), evr) : SS.Steps0B(ds, target, _, bd);
        ep2.steps(ds, target, ct, Pr.T.u32(w), bd, hst2, hlaw(va, vb),
          (%evr : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; IP.st.vu32.vals(ds, w)), tb)))

# shrn: a u32 result made from a fixed expression (copy of ep2.c_op)
def ep2.cx.shrn(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hb: SS.Exec(x, bd, R.Funcs(extra), bail, st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  hlaw: @a:U32 -> @b:U32 -> Pr.Steps(Hp.Cx.ds(x),
    Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(a)}, Pr.T.nat(U32.to_nat(b))}, Pr.T.u32(U32.shrn(a, U32.to_nat(b))))) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.nat()))),
      Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(Cg.Cg.r.tb(ar), Mc.M.f(2n, Mc.M.g(r1))),
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.pick(Mc.M.ge(Mc.M.g(Cg.Cg.r.tb(ar)), Mc.M.c(32)), Mc.M.c(0), Mc.M.shr(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.g(Cg.Cg.r.tb(ar)))), Mc.M.c(0)),
        Mc.M.dec(r0), Mc.M.dec(r1)]),
      bail), st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(st)
  +c0 = Lg.St.reg(st, r0)
  +c1 = Lg.St.reg(st, r1)
  +va = Hp.Fd(2n, m, c0)
  +vb = Hp.Fd(2n, m, c1)
  +w = U32.shrn(va, U32.to_nat(vb))
  +ta = Cg.Cg.r.ta(ar)
  +tb2 = Cg.Cg.r.tb(ar)
  +s2 = Lg.St.set(Lg.St.set(st, ta, va), tb2, vb)
  +e : Cr.Cir.Expr = Mc.M.pick(Mc.M.ge(Mc.M.g(tb2), Mc.M.c(32)), Mc.M.c(0), Mc.M.shr(Mc.M.g(ta), Mc.M.g(tb2)))
  ep2.mkw(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd,
    Mc.T.u32(), Mc.T.nat(), Mc.M.h.u32(), e, bail, w, Hp.V.u32(w),
    hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, {==}, {==}, {==}, hb,
    +hga => +hgb =>
      (%IPr.ip.u32_shrn_op(va, vb) : {Cr.Cir.eval.in(True{}, e, s2) == Some{_} : Maybe<&2, U32>};
        IPr.ip.eval_pick(Mc.M.ge(Mc.M.g(tb2), Mc.M.c(32)), Mc.M.c(0), Mc.M.shr(Mc.M.g(ta), Mc.M.g(tb2)), s2, U32.is_ge(vb, 32), 0, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, va, vb),
          IPr.ip.eval_op(Cr.Cir.Op.ge_u{}, Mc.M.g(tb2), Mc.M.c(32), s2, vb, 32, hgb, {==}), {==},
          IPr.ip.eval_op(Cr.Cir.Op.shr_u{}, Mc.M.g(ta), Mc.M.g(tb2), s2, va, vb, hga, hgb))),
    IP.st.vu32.vals(ds, w),
    hn0 => hnpos => hc => ops3c.node_u32(x, R.Make.st(s2, 0n, Cr.Cir.Cell{852, 1, w, 0}), R.Alloc.cell(s2), w, hn0, hnpos, hc),
    hat0 => hat1 => et0 => et1 =>
      +ev0 = ep2.view_u32(U32.to_nat(Lg.St.next(st)), x, meta, m, c0, v0, hat0, et0)
      +ev1 = ep2.view_nat(U32.to_nat(Lg.St.next(st)), x, meta, m, c1, v1, hat1, et1)
      +ct = SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, Pr.T.u32(va)}, El.Arg{Bk.Quan.Q1{}, Pr.T.nat(U32.to_nat(vb))}])
      hst2 : Or(SS.Steps0B(ds, target, ct, bd), SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, ct)) =
        (%ev0 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.nat(U32.to_nat(vb))}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, _}, El.Arg{Bk.Quan.Q1{}, Pr.T.nat(U32.to_nat(vb))}])));
         %ev1 : Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}]), bd),
            SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, _}])));
         hst)
      +evr = IPr.ip.v_u32_eq(w)
      (%Equal.sym(Bk.Term, Hp.V.u32(w), Pr.T.u32(w), evr) : SS.Steps0B(ds, target, _, bd);
        ep2.steps(ds, target, ct, Pr.T.u32(w), bd, hst2, hlaw(va, vb),
          (%evr : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; IP.st.vu32.vals(ds, w)), tb)))

def ep2.p.u32_max(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.u32_max(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(4n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cx.max(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail,
    hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, hb(ep2.BW.at{}), hst, tb,
    a => b => Pr.eval.u32_max(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok))

def ep2.p.u32_shln(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.u32_shln(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(5n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cx.shln(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail,
    hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, hb(ep2.BW.at{}), hst, tb,
    a => b => Pr.eval.u32_shln(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, U32.to_nat(b), {==}, {==}, ok))

def ep2.p.u32_shrn(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.u32_shrn(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(6n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cx.shrn(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail,
    hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, hb(ep2.BW.at{}), hst, tb,
    a => b => Pr.eval.u32_shrn(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, U32.to_nat(b), {==}, {==}, ok))

def ep2.p.u32_cmp(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.u32_cmp(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(7n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cmp3(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail,
    a => b => Pr.eval.u32_cmp(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok),
    hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb(ep2.BW.at{}), hst, tb)

def ep2.p.u32_is_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.u32_is_eq(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(8n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cmp.u32(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, Cr.Cir.Op.eq{}, a => b => {==},
    a => b => Pr.eval.u32_is_eq(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok),
    hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb(ep2.BW.at{}), hst, tb)

def ep2.p.u32_is_ne(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.u32_is_ne(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(9n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cmp.u32(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, Cr.Cir.Op.ne{}, a => b => {==},
    a => b => Pr.eval.u32_is_ne(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok),
    hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb(ep2.BW.at{}), hst, tb)

def ep2.p.u32_is_lt(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.u32_is_lt(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(10n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cmp.u32(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, Cr.Cir.Op.lt_u{}, a => b => {==},
    a => b => Pr.eval.u32_is_lt(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok),
    hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb(ep2.BW.at{}), hst, tb)

def ep2.p.u32_is_le(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.u32_is_le(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(11n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cmp.u32(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, Cr.Cir.Op.le_u{}, a => b => {==},
    a => b => Pr.eval.u32_is_le(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok),
    hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb(ep2.BW.at{}), hst, tb)

def ep2.p.u32_is_gt(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.u32_is_gt(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(12n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cmp.u32(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, Cr.Cir.Op.gt_u{}, a => b => {==},
    a => b => Pr.eval.u32_is_gt(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok),
    hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb(ep2.BW.at{}), hst, tb)

def ep2.p.u32_is_ge(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.u32_is_ge(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(13n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cmp.u32(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, Cr.Cir.Op.ge_u{}, a => b => {==},
    a => b => Pr.eval.u32_is_ge(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok),
    hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb(ep2.BW.at{}), hst, tb)

def ep2.p.byte_is_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.byte_is_eq(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(14n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ?TODO

def ep2.p.nat_add(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.nat_add(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(15n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ?TODO

def ep2.p.nat_sub(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.nat_sub(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(16n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ?TODO

def ep2.p.nat_is_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.nat_is_eq(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(17n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cmp.nat(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, Cr.Cir.Op.eq{}, a => b => {==},
    a => b => (%Equal.sym(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), IPr.ip.u32_eq_nat(a, b)) : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.nat(U32.to_nat(a))}, Pr.T.nat(U32.to_nat(b))}, Pr.T.bool(_));
      Pr.eval.nat_is_eq(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, U32.to_nat(a), U32.to_nat(b), {==}, {==}, ok)),
    hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb(ep2.BW.at{}), hst, tb)

def ep2.p.nat_is_lt(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.nat_is_lt(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(18n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cmp.nat(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, Cr.Cir.Op.lt_u{}, a => b => {==},
    a => b => (%Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), IPr.ip.u32_lt_nat(a, b)) : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.nat(U32.to_nat(a))}, Pr.T.nat(U32.to_nat(b))}, Pr.T.bool(_));
      Pr.eval.nat_is_lt(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, U32.to_nat(a), U32.to_nat(b), {==}, {==}, ok)),
    hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb(ep2.BW.at{}), hst, tb)

def ep2.p.nat_is_ge(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.nat_is_ge(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(19n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep2.cmp.nat(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, Cr.Cir.Op.ge_u{}, a => b => {==},
    a => b => (%Equal.sym(Bool, U32.is_ge(a, b), Nat.is_ge(U32.to_nat(a), U32.to_nat(b)), IPr.ip.u32_ge_nat(a, b)) : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.nat(U32.to_nat(a))}, Pr.T.nat(U32.to_nat(b))}, Pr.T.bool(_));
      Pr.eval.nat_is_ge(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, U32.to_nat(a), U32.to_nat(b), {==}, {==}, ok)),
    hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb(ep2.BW.at{}), hst, tb)

def ep2.p.nat_max(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.nat_max(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(20n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ?TODO

def ep2.p.word_to_nat(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.word_to_nat(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(21n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ?TODO

def ep2.p.name_is_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.name_is_eq(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(22n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ?TODO

def ep2.p.bool_and(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.bool_and(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(23n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ?TODO

def ep2.p.bool_or(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  ok: Pr.Ok.bool_or(Hp.Cx.ds(x), hk),
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), ep2.unwrap(Cg.Cg.emit_prim2.go(24n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail)), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ?TODO

# the prim ids 16..36 (m = 4 + q)
def ep2.go4(q: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +pid: U32, +s_prim: Cr.Cir.Stmt,
  +em: {U32.to_nat(U32.sub(pid, 12)) == 4n+q : Nat},
  hp: Pr.PrimOk(Hp.Cx.ds(x), hk, pid),
  +hep: {Cg.Cg.emit_prim2.go(4n+q, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail) == Some{s_prim} : Maybe<&2, Cr.Cir.Stmt>},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match q:
    case 0n:
      ep2.get(Cg.Cg.emit_prim2.go(4n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.u32_max(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 4n, 4, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 1n:
      ep2.get(Cg.Cg.emit_prim2.go(5n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.u32_shln(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 5n, 5, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 2n:
      ep2.get(Cg.Cg.emit_prim2.go(6n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.u32_shrn(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 6n, 6, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 3n:
      ep2.get(Cg.Cg.emit_prim2.go(7n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.u32_cmp(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 7n, 7, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 4n:
      ep2.get(Cg.Cg.emit_prim2.go(8n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.u32_is_eq(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 8n, 8, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 5n:
      ep2.get(Cg.Cg.emit_prim2.go(9n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.u32_is_ne(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 9n, 9, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 6n:
      ep2.get(Cg.Cg.emit_prim2.go(10n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.u32_is_lt(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 10n, 10, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 7n:
      ep2.get(Cg.Cg.emit_prim2.go(11n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.u32_is_le(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 11n, 11, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 8n:
      ep2.get(Cg.Cg.emit_prim2.go(12n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.u32_is_gt(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 12n, 12, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 9n:
      ep2.get(Cg.Cg.emit_prim2.go(13n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.u32_is_ge(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 13n, 13, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 10n:
      ep2.get(Cg.Cg.emit_prim2.go(14n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.byte_is_eq(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 14n, 14, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 11n:
      ep2.get(Cg.Cg.emit_prim2.go(15n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.nat_add(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 15n, 15, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 12n:
      ep2.get(Cg.Cg.emit_prim2.go(16n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.nat_sub(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 16n, 16, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 13n:
      ep2.get(Cg.Cg.emit_prim2.go(17n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.nat_is_eq(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 17n, 17, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 14n:
      ep2.get(Cg.Cg.emit_prim2.go(18n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.nat_is_lt(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 18n, 18, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 15n:
      ep2.get(Cg.Cg.emit_prim2.go(19n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.nat_is_ge(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 19n, 19, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 16n:
      ep2.get(Cg.Cg.emit_prim2.go(20n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.nat_max(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 20n, 20, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 17n:
      ep2.get(Cg.Cg.emit_prim2.go(21n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.word_to_nat(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 21n, 21, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 18n:
      ep2.get(Cg.Cg.emit_prim2.go(22n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.name_is_eq(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 22n, 22, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 19n:
      ep2.get(Cg.Cg.emit_prim2.go(23n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.bool_and(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 23n, 23, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 20n:
      ep2.get(Cg.Cg.emit_prim2.go(24n, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail), x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep2.p.bool_or(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail, (%ep2.pid(pid, 24n, 24, {==}, em) : Pr.PrimOk(Hp.Cx.ds(x), hk, _); hp), hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb))
    case 21n+qq:
      K.bool.tf(SS.Exec(x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), Equal.cong(Maybe<&2, Cr.Cir.Stmt>, Bool, z => ep2.is_none(z), None{}, Some{s_prim}, hep))

def ep2.go(m: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +hk: List<&2, Word(8n)>, +pid: U32, +s_prim: Cr.Cir.Stmt, +bail: Cr.Cir.Stmt,
  +em: {U32.to_nat(U32.sub(pid, 12)) == m : Nat},
  hp: Pr.PrimOk(Hp.Cx.ds(x), hk, pid),
  +hep: {Cg.Cg.emit_prim2.go(m, r0, r1, dst, Cg.Cg.r.ta(ar), Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar), bail) == Some{s_prim} : Maybe<&2, Cr.Cir.Stmt>},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, ep2.RR(st, os, p_args, rs_caller)}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(ar), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(ar), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +kit: STB.stb.Kit<extra>,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  img: ep2.Img(x, meta, nregs, sp, fs),
  hb: ep2.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail),
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), s_prim, st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match m:
    case 0n:
      +ds = Hp.Cx.ds(x)
      +ta = Cg.Cg.r.ta(ar)
      +tbr = Cg.Cg.r.tb(ar)
      Qn : Cr.Cir.State -> Type =
        st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
      +ep = ep2.pid(pid, 0n, 0, {==}, em)
      ok : Pr.Ok.u32_add(ds, hk) = (%ep : Pr.PrimOk(ds, hk, _); hp)
      +body = Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Cr.Cir.Expr.op{Cr.Cir.Op.add{}, Mc.M.g(ta), Mc.M.g(tbr)}, Mc.M.c(0))
      +es = IPr.ip.some_inj(Cr.Cir.Stmt, ep2.st2(r0, r1, ta, tbr, Mc.T.u32(), Mc.T.u32(), bail, body), s_prim, hep)
      (%es : SS.Exec(x, bd, R.Funcs(extra), _, st, Qn);
        ep2.c_op(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, Cr.Cir.Op.add{}, bail, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, hb(ep2.BW.at{}), hst, tb,
          a => b => Pr.eval.u32_add(ds, hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok)))
    case 1n:
      +ds = Hp.Cx.ds(x)
      +ta = Cg.Cg.r.ta(ar)
      +tbr = Cg.Cg.r.tb(ar)
      Qn : Cr.Cir.State -> Type =
        st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
      +ep = ep2.pid(pid, 1n, 1, {==}, em)
      ok : Pr.Ok.u32_sub(ds, hk) = (%ep : Pr.PrimOk(ds, hk, _); hp)
      +body = Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Cr.Cir.Expr.op{Cr.Cir.Op.sub{}, Mc.M.g(ta), Mc.M.g(tbr)}, Mc.M.c(0))
      +es = IPr.ip.some_inj(Cr.Cir.Stmt, ep2.st2(r0, r1, ta, tbr, Mc.T.u32(), Mc.T.u32(), bail, body), s_prim, hep)
      (%es : SS.Exec(x, bd, R.Funcs(extra), _, st, Qn);
        ep2.c_op(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, Cr.Cir.Op.sub{}, bail, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, hb(ep2.BW.at{}), hst, tb,
          a => b => Pr.eval.u32_sub(ds, hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok)))
    case 2n:
      +ds = Hp.Cx.ds(x)
      +ta = Cg.Cg.r.ta(ar)
      +tbr = Cg.Cg.r.tb(ar)
      Qn : Cr.Cir.State -> Type =
        st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
      +ep = ep2.pid(pid, 2n, 2, {==}, em)
      ok : Pr.Ok.u32_and(ds, hk) = (%ep : Pr.PrimOk(ds, hk, _); hp)
      +body = Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Mc.M.g(ta), Mc.M.g(tbr)}, Mc.M.c(0))
      +es = IPr.ip.some_inj(Cr.Cir.Stmt, ep2.st2(r0, r1, ta, tbr, Mc.T.u32(), Mc.T.u32(), bail, body), s_prim, hep)
      (%es : SS.Exec(x, bd, R.Funcs(extra), _, st, Qn);
        ep2.c_op(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, Cr.Cir.Op.and{}, bail, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, hb(ep2.BW.at{}), hst, tb,
          a => b => Pr.eval.u32_and(ds, hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok)))
    case 3n:
      +ds = Hp.Cx.ds(x)
      +ta = Cg.Cg.r.ta(ar)
      +tbr = Cg.Cg.r.tb(ar)
      Qn : Cr.Cir.State -> Type =
        st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
      +ep = ep2.pid(pid, 3n, 3, {==}, em)
      ok : Pr.Ok.u32_or(ds, hk) = (%ep : Pr.PrimOk(ds, hk, _); hp)
      +body = Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Cr.Cir.Expr.op{Cr.Cir.Op.or{}, Mc.M.g(ta), Mc.M.g(tbr)}, Mc.M.c(0))
      +es = IPr.ip.some_inj(Cr.Cir.Stmt, ep2.st2(r0, r1, ta, tbr, Mc.T.u32(), Mc.T.u32(), bail, body), s_prim, hep)
      (%es : SS.Exec(x, bd, R.Funcs(extra), _, st, Qn);
        ep2.c_op(x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, Cr.Cir.Op.or{}, bail, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, hb(ep2.BW.at{}), hst, tb,
          a => b => Pr.eval.u32_or(ds, hk, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, ok)))
    case 4n+q:
      ep2.go4(q, x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hk, bail,
        pid, s_prim, em, hp, hep, hv, hz, hh, hmem, hfn, hregs, hmk, hroom, kit, mp, rm, hic, img, hb, hst, tb)

# r0 and r1 bounds from the law's register premise
def ep2.hr(+fa: Nat, +dst: Nat, +nr: Nat, +nregs: Nat, +r0: Nat, +r1: Nat,
  +hregs: {Nat.is_le(fa, dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(fa, r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(fa, r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool}) ->
  {Nat.is_lt(r0, nregs) == True{} : Bool} & {Nat.is_lt(r1, nregs) == True{} : Bool}:
  +c4 = Nat.is_le(fa, dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(fa, r0)
  +c7 = c4 && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(fa, r1)
  +h8 = K.bool.and_l(c7 && Nat.is_lt(r1, nregs), Bool.not(Nat.is_eq(dst, r1)), hregs)
  +h7 = K.bool.and_l(c7, Nat.is_lt(r1, nregs), h8)
  +h6 = K.bool.and_l(c4 && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)), Nat.is_le(fa, r1), h7)
  +h5 = K.bool.and_l(c4 && Nat.is_lt(r0, nregs), Bool.not(Nat.is_eq(dst, r0)), h6)
  (K.bool.and_r(c4, Nat.is_lt(r0, nregs), h5), K.bool.and_r(c7, Nat.is_lt(r1, nregs), h8))
