# compiler: helpers for sem_expr's se.op.emit_prim1 (filled in sem_expr_ops3)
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
import ../Machine/prims/impl.bend as PrP
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CS
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_vm.bend as VM
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VMK
import ./sem_prims.bend as SP
import ./sem_inline_prims.bend as IPr
import ../Machine/moves/ret.bend as Ret
import ../Machine/routines/prims.bend as RP
import ../Machine/routines/out.bend as RO

def ep1.file() -> Unit:
  Unit{}

# Section 1: small facts
# ----------------------

# a stuck term cannot also step to a value
def ep1.stuck_contra(+ds: List<&2, Bk.Def>, +t: Bk.Term, +r: Bk.Term,
  hsk: SS.Eval.stuck(ds, t), hs: Pr.Steps(ds, t, r),
  +hvr: {El.Eval.vals(ds, r, False{}) == True{} : Bool}) -> Empty:
  (+k1, p1) = hsk
  (+u1, p2) = p1
  (+hk1, p3) = p2
  (hnv1, hns1) = p3
  (+j, hj) = hs
  +hns2 = AP.am.ev.stops(ds, r, hvr)
  +eu = SE.se.eval_nf.unique(k1, 1n+j, ds, t, u1, r, hk1, hj, hns1, hns2)
  +hv1 : {El.Eval.vals(ds, u1, False{}) == True{} : Bool} =
    (%Equal.sym(Bk.Term, u1, r, eu) : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; hvr)
  +hff : {True{} == False{} : Bool} = Equal.trans(Bool, True{}, El.Eval.vals(ds, u1, False{}), False{},
    Equal.sym(Bool, El.Eval.vals(ds, u1, False{}), True{}, hv1), hnv1)
  K.bool.tf(Empty, hff)

# the law's hst, with the call's value r: the target reaches r
def ep1.sem(+ds: List<&2, Bk.Def>, +target: Bk.Term, +tm: Bk.Term, +r: Bk.Term, +bd: SS.Bound,
  hst: Or(SS.Steps0B(ds, target, tm, bd), SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, tm)),
  tb: SS.TermBound(ds, target, bd),
  hs: Pr.Steps(ds, tm, r),
  +hvr: {El.Eval.vals(ds, r, False{}) == True{} : Bool}) -> SS.Steps0B(ds, target, r, bd):
  match hst:
    case Inl{h1}:
      (+j, hj) = hs
      SE.se.steps0.trans.go(ds, target, tm, r, bd, SE.se.steps0.to_steps(ds, target, tm, bd, h1), (1n+j, hj), tb)
    case Inr{h2}:
      (_, hsk) = h2
      Empty.absurd(SS.Steps0B(ds, target, r, bd), ep1.stuck_contra(ds, tm, r, hsk, hs, hvr))

def ep1.agree_refl(cs: List<&2, U32>, +m: Cr.Cir.Cells) -> {Hp.Agree(cs, m, m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m, c), Hp.Agree(rest, m, m), HpV.agree.same.refl(m, c), ep1.agree_refl(rest, m))

def ep1.kept_refl(+st: Cr.Cir.State, +rs: List<&2, Hp.Rt>) -> {SS.Kept(st, st, rs) == True{} : Bool}:
  K.bool.and_i(Hp.Agree(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st))),
    U32.is_le(Lg.St.next(st), Lg.St.next(st)),
    ep1.agree_refl(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st))), LgP.lg.u32.le_refl(Lg.St.next(st)))

# a register set keeps Kept
def ep1.kept_set(+st: Cr.Cir.State, s1: Cr.Cir.State, +r: Nat, +v: U32, +rs: List<&2, Hp.Rt>,
  +h: {SS.Kept(st, s1, rs) == True{} : Bool}) -> {SS.Kept(st, Lg.St.set(s1, r, v), rs) == True{} : Bool}:
  match s1:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def ep1.reg_get(st: Cr.Cir.State, +r: Nat) -> {Lg.Reg(st, r) == List.get(&2, U32, Lg.St.regs(st), r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ep1.reg_set(st: Cr.Cir.State, +i: Nat, +v: U32, +j: Nat, +hne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, i, v), j) == Lg.Reg(st, j) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, _, _, _, _, _, _, _, _, _, _}:
      SE.se.tr.regs_set_miss(regs, i, j, v, hne)

def ep1.reg_kept(+s0: Cr.Cir.State, +s1: Cr.Cir.State, +dst: Nat, +r: Nat,
  +hk: {Lg.St.kept(s0, s1, [dst]) == True{} : Bool},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool}) -> {Lg.Reg(s1, r) == Lg.Reg(s0, r) : Maybe<&2, U32>}:
  +hr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s0), Lg.St.regs(s1), [dst], 0n), U32.is_le(Lg.St.next(s0), Lg.St.next(s1)), hk)
  +hw : {K.Has([dst], Nat.add(0n, r)) == False{} : Bool} =
    (%Equal.sym(Bool, Nat.is_eq(dst, r), False{}, hne) : {Bool.or(_, False{}) == False{} : Bool}; {==})
  +eg = LgP.lg.regs.kept_get(Lg.St.regs(s0), Lg.St.regs(s1), [dst], 0n, r, hr, hw)
  Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, r), List.get(&2, U32, Lg.St.regs(s1), r), Lg.Reg(s0, r),
    ep1.reg_get(s1, r),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(s1), r), List.get(&2, U32, Lg.St.regs(s0), r), Lg.Reg(s0, r),
      eg, Equal.sym(Maybe<&2, U32>, Lg.Reg(s0, r), List.get(&2, U32, Lg.St.regs(s0), r), ep1.reg_get(s0, r))))

def ep1.fb_regs(+st: Cr.Cir.State, +s1: Cr.Cir.State, +s3: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>,
  +hfb: {SS.FrameBelow(st, s1, nr, ws) == True{} : Bool},
  +he: {Lg.St.regs(s3) == Lg.St.regs(s1) : List<&2, U32>},
  +hsf: {SS.SameFixed(st, s3) == True{} : Bool}) -> {SS.FrameBelow(st, s3, nr, ws) == True{} : Bool}:
  +hk1 = K.bool.and_l(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s1), nr, ws, 0n), SS.SameFixed(st, s1), hfb)
  +hk3 : {SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s3), nr, ws, 0n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, Lg.St.regs(s3), Lg.St.regs(s1), he) :
      {SS.RegsKeptBelow(Lg.St.regs(st), _, nr, ws, 0n) == True{} : Bool}; hk1)
  K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s3), nr, ws, 0n), SS.SameFixed(st, s3), hk3, hsf)

# MemOk after one make
def ep1.memok_mk(+x: Hp.Cx, +s0: Cr.Cir.State, +s1: Cr.Cir.State, +L: List<&2, U32>, +A: U32, bd: SS.Bound,
  hroom: SE.BdRoom(x, 1n, L, bd),
  +hst: {Nat.is_le(R.Stat(s1), R.Stat(s0)) == True{} : Bool},
  +hw: {R.Hw(s0, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}) ->
  {SS.MemOk(x, s0, s1, Con{A, L}, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      hst
    case SS.Bound.fin{_, _, +cap}:
      +n : Nat = 1n+List.length(&2, U32, L)
      +hr : {Nat.is_le(n, cap) == True{} : Bool} = hroom
      K.bool.and_i(Nat.is_le(n, cap) && R.Hw(s0, s1, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(s1), R.Stat(s0)),
        K.bool.and_i(Nat.is_le(n, cap), R.Hw(s0, s1, Hp.Cx.fi(x), cap), hr, SE.se.mk.hw_wk(s0, s1, Hp.Cx.fi(x), n, cap, hw, hr)),
        hst)

def ep1.view.hst(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +g: {Hp.V.tm(U32.to_nat(Lg.St.next(SP.HSt(crg, st))), x, Lg.St.cells(SP.HSt(crg, st)), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      g

# the term of the head root, in the Hp view
def ep1.view(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +mp: VM.MetaPrimOk(x, meta),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, []) == True{} : Bool}) ->
  {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  +crg = VM.CallerRegs(sp)
  +s1 = SP.HSt(crg, st)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, [], mp, hic,
    VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hh)
  -G : Type = {Hp.V.tm(U32.to_nat(Lg.St.next(s1)), x, Lg.St.cells(s1), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}
  g : G = Ret.rt.sp.p_elim({Hp.V.held.at(x, s1, c, 0n, t) == True{} : Bool},
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), c), x, s1, L) == True{} : Bool}, G,
    Ret.rt.sp.h_rts_head_in(x, s1, L, c, t, rs, fs, [], hH), +hheld => _ =>
      Ret.rt.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(s1)), x, Lg.St.cells(s1), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), c, 0n) == True{} : Bool}, G,
        Ret.rt.sp.v_held_at_parts(x, s1, c, t, hheld), +htm => _ => htm))
  ep1.view.hst(x, crg, st, c, t, g)

# the head root is a cell
def ep1.kid(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, []) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +r0 : List<&2, Hp.Rt> = Con{Hp.Rt{c, 0n, t}, rs}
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
  K.bool.and_r(o1, o2, K.bool.and_l(o1 && o2, o3, h1))
