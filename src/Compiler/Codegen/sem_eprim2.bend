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
  ?TODO

def ep2.kept.make(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +dst: Nat, +t: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hmb: {VMK.vmk.MakeB(x, meta, nregs, st, L, rs, sp, fs, dst, t, R.Alloc.cell(st), s1) == True{} : Bool}) ->
  {SS.Kept(st, s1, rs) == True{} : Bool}:
  ?TODO

# Kept is transitive (V.cells reads only the fields that KCells keeps; fuel next does not go down).
# Like SE.se.kept.trans, but without its CgH premise.
def ep2.kept.trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +h12: {SS.Kept(st1, st2, rs) == True{} : Bool},
  +h23: {SS.Kept(st2, st3, rs) == True{} : Bool}) -> {SS.Kept(st1, st3, rs) == True{} : Bool}:
  ?TODO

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
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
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
                ep2.kept.trans(st, s1, s3, RR, hk1,
                  ep2.kept.trans(s1, s2, s3, RR, SE.se.kept.app_r(s1, s2, [a1, ad], RR, hk2),
                    SE.se.kept.tail(s2, s3, ad, RR, hk3))))))))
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
