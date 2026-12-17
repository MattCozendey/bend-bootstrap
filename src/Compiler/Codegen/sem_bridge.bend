# compiler: adapters from sem_vm's Cg*Ok premise forms to sem_expr's CgH forms
# =============================================================================
#
# sem_vm proves the lifted routines with a VM register file crg, on the
# stripped state (VM.StripStateRegs(crg, st)), and carries MetaPrimOk/RefMetaOk
# as premises. sem_expr's CgH forms run on the real function state st with no
# crg and no chains. This file joins the two.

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
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/memory/spec.bend as Me
import ../Machine/moves/spec.bend as Mv
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM

# =============================================================================
# 1. The CgH form of R.inc.spec (sem_expr.IncSS, plus the MetaPrimOk and
#    RefMetaOk premises that CgH does not give)
# =============================================================================

# the VM register file for a routine that reads c in register 0 and sp in
# R.sp(): CallerRegs(sp) with register 0 set to c
def sb.inc_regs(+sp: U32, +c: U32) -> List<&2, U32>:
  List.set(&2, U32, VM.CallerRegs(sp), 0n, c)

def sb.inc_regs_len(+sp: U32, +c: U32) ->
  {List.length(&2, U32, sb.inc_regs(sp, c)) == Mc.Mach.regs() : Nat}:
  Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, VM.CallerRegs(sp), 0n, c)),
    List.length(&2, U32, VM.CallerRegs(sp)), Mc.Mach.regs(),
    K.list.length_set(U32, VM.CallerRegs(sp), 0n, c), VM.vm.caller_regs_len(sp))

def sb.inc_regs_c0(+sp: U32, +c: U32) ->
  {List.get(&2, U32, sb.inc_regs(sp, c), 0n) == Some{c} : Maybe<&2, U32>}:
  +hlt : {Nat.is_lt(0n, List.length(&2, U32, VM.CallerRegs(sp))) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, U32, VM.CallerRegs(sp)), Mc.Mach.regs(), VM.vm.caller_regs_len(sp)) :
      {Nat.is_lt(0n, _) == True{} : Bool}
    {==}
  K.list.get_set(U32, VM.CallerRegs(sp), 0n, c, 0n, hlt)

def sb.inc_regs_sp(+sp: U32, +c: U32) ->
  {List.get(&2, U32, sb.inc_regs(sp, c), Mc.R.sp()) == Some{sp} : Maybe<&2, U32>}:
  +hlt : {Nat.is_lt(0n, List.length(&2, U32, VM.CallerRegs(sp))) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, U32, VM.CallerRegs(sp)), Mc.Mach.regs(), VM.vm.caller_regs_len(sp)) :
      {Nat.is_lt(0n, _) == True{} : Bool}
    {==}
  Equal.trans(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, VM.CallerRegs(sp), 0n, c), Mc.R.sp()),
    List.get(&2, U32, VM.CallerRegs(sp), Mc.R.sp()), Some{sp},
    K.list.get_set(U32, VM.CallerRegs(sp), 0n, c, Mc.R.sp(), hlt),
    VM.vm.caller_regs_sp(sp))

# the post of IncSSB on state s1
def IncPostSS(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +d: Nat, +t: Bk.Term, s1: Cr.Cir.State) -> Type:
  {SS.CgH(x, meta, nregs, s1, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) &&
    Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool} &
    {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>}

# sem_expr's IncSS with MetaPrimOk and RefMetaOk threaded in
def IncSSB(+extra: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+nregs:Nat -> @+st:Cr.Cir.State -> @+L:List<&2, U32> ->
  @+rs:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+r:Nat -> @+c:U32 -> @+d:Nat -> @+t:Bk.Term ->
  @+mp:VM.MetaPrimOk(x, meta) ->
  @+rm:VM.RefMetaOk(x, meta, Lg.St.cells(st)) ->
  @+hic:{Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool} ->
  @+hcg0:{SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool} ->
  @+hr0:{Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>} ->
  @+hv0:{SS.V.held.at(x, meta, st, c, d, t) && Hp.V.in(x, st, L, c) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool} ->
  @+hb0:{Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool} ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.inc(r), st, 0n,
    s1 => IncPostSS(x, meta, nregs, st, L, rs, sp, fs, c, d, t, s1), Lg.No)

# the stripped-state next and Stat facts, moved back to the real states
def sb.next_eq_strip(+crg: List<&2, U32>, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +h: {U32.is_eq(Lg.St.next(VM.StripStateRegs(crg, s1)), Lg.St.next(VM.StripStateRegs(crg, st))) == True{} : Bool}) ->
  {U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) == True{} : Bool}:
  +e0 = VM.vm.u32_eq_ok(Lg.St.next(VM.StripStateRegs(crg, s1)), Lg.St.next(VM.StripStateRegs(crg, st)), h)
  +es1 = VM.vm.strip_st_next(crg, s1)
  +est = VM.vm.strip_st_next(crg, st)
  +e : {Lg.St.next(s1) == Lg.St.next(st) : U32} =
    Equal.trans(U32, Lg.St.next(s1), Lg.St.next(VM.StripStateRegs(crg, s1)), Lg.St.next(st),
      Equal.sym(U32, Lg.St.next(VM.StripStateRegs(crg, s1)), Lg.St.next(s1), es1),
      Equal.trans(U32, Lg.St.next(VM.StripStateRegs(crg, s1)), Lg.St.next(VM.StripStateRegs(crg, st)), Lg.St.next(st), e0, est))
  VM.vm.u32_eq_of(Lg.St.next(s1), Lg.St.next(st), e)

def sb.stat_le_strip(+crg: List<&2, U32>, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +h: {Nat.is_le(R.Stat(VM.StripStateRegs(crg, s1)), R.Stat(VM.StripStateRegs(crg, st))) == True{} : Bool}) ->
  {Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool}:
  +es1 = VM.vm.strip_stat(crg, s1)
  +est = VM.vm.strip_stat(crg, st)
  +e : {Nat.is_le(R.Stat(VM.StripStateRegs(crg, s1)), R.Stat(VM.StripStateRegs(crg, st))) ==
    Nat.is_le(R.Stat(s1), R.Stat(st)) : Bool} =
    Equal.trans(Bool,
      Nat.is_le(R.Stat(VM.StripStateRegs(crg, s1)), R.Stat(VM.StripStateRegs(crg, st))),
      Nat.is_le(R.Stat(s1), R.Stat(VM.StripStateRegs(crg, st))),
      Nat.is_le(R.Stat(s1), R.Stat(st)),
      Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(VM.StripStateRegs(crg, st))),
        R.Stat(VM.StripStateRegs(crg, s1)), R.Stat(s1), es1),
      Equal.cong(Nat, Bool, z => Nat.is_le(R.Stat(s1), z),
        R.Stat(VM.StripStateRegs(crg, st)), R.Stat(st), est))
  %e : {_ == True{} : Bool}
  h

def sb.test_one(+a: U32) -> {a == a : U32}:
  {==}

# the real-state Held/rc/all.in premise of IncSSB gives the stripped premise
# of CgIncOk
def sb.inc_hn(+x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +d: Nat, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta),
  +hv: {SS.V.held.at(x, meta, st, c, d, t) && Hp.V.in(x, st, L, c) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.Held(x, VM.StripStateRegs(crg, st), L, c, d, t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))), Lg.St.cells(VM.StripStateRegs(crg, st)), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))),
      Lg.St.cells(VM.StripStateRegs(crg, st)), c), x, VM.StripStateRegs(crg, st), L) == True{} : Bool}:
  +h12 = VM.vm.and_l(SS.V.held.at(x, meta, st, c, d, t) && Hp.V.in(x, st, L, c),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), hv)
  +hall = VM.vm.and_r(SS.V.held.at(x, meta, st, c, d, t) && Hp.V.in(x, st, L, c),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), hv)
  +hheld = VM.vm.and_l(SS.V.held.at(x, meta, st, c, d, t), Hp.V.in(x, st, L, c), h12)
  +hin = VM.vm.and_r(SS.V.held.at(x, meta, st, c, d, t), Hp.V.in(x, st, L, c), h12)
  +hst = VM.vm.v_held_at.to_strip(x, meta, crg, st, c, d, t, mp, hheld)
  +his = VM.vm.and_l(Hp.V.is(Hp.V.at(x, VM.StripStateRegs(crg, st), c, d), t),
    Hp.V.rc(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))), Lg.St.cells(VM.StripStateRegs(crg, st)), c, d), hst)
  +hrc = VM.vm.and_r(Hp.V.is(Hp.V.at(x, VM.StripStateRegs(crg, st), c, d), t),
    Hp.V.rc(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))), Lg.St.cells(VM.StripStateRegs(crg, st)), c, d), hst)
  +ein = VM.vm.strip_v_in(x, crg, st, L, c)
  +einr = Equal.sym(Bool, Hp.V.in(x, VM.StripStateRegs(crg, st), L, c), Hp.V.in(x, st, L, c), ein)
  +hinS : {Hp.V.in(x, VM.StripStateRegs(crg, st), L, c) == True{} : Bool} =
    %einr : {_ == True{} : Bool}
    hin
  +enx = VM.vm.strip_st_next(crg, st)
  +em = VM.vm.strip_st_cells(crg, st)
  +enxnat = Equal.cong(U32, Nat, U32.to_nat, Lg.St.next(VM.StripStateRegs(crg, st)), Lg.St.next(st), enx)
  +eps1 = Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, Lg.St.cells(VM.StripStateRegs(crg, st)), c),
    U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))), U32.to_nat(Lg.St.next(st)), enxnat)
  +eps2 = Equal.cong(Cr.Cir.Cells, List<&2, U32>,
    z => Hp.V.cells(U32.to_nat(Lg.St.next(st)), z, c),
    Lg.St.cells(VM.StripStateRegs(crg, st)), VM.StripCells(Lg.St.cells(st)), em)
  +eps3 = VM.vm.strip_v_cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c)
  +eps23 = Equal.trans(List<&2, U32>,
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(VM.StripStateRegs(crg, st)), c),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), VM.StripCells(Lg.St.cells(st)), c),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), eps2, eps3)
  +eps = Equal.trans(List<&2, U32>,
    Hp.V.cells(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))), Lg.St.cells(VM.StripStateRegs(crg, st)), c),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(VM.StripStateRegs(crg, st)), c),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), eps1, eps23)
  +eall0 = VM.vm.strip_v_all_in(Hp.V.cells(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))),
    Lg.St.cells(VM.StripStateRegs(crg, st)), c), x, crg, st, L)
  +eall1 = Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L),
    Hp.V.cells(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))), Lg.St.cells(VM.StripStateRegs(crg, st)), c),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), eps)
  +eall = Equal.trans(Bool,
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))),
      Lg.St.cells(VM.StripStateRegs(crg, st)), c), x, VM.StripStateRegs(crg, st), L),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))),
      Lg.St.cells(VM.StripStateRegs(crg, st)), c), x, st, L),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), eall0, eall1)
  +eallr = Equal.sym(Bool,
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))),
      Lg.St.cells(VM.StripStateRegs(crg, st)), c), x, VM.StripStateRegs(crg, st), L),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), eall)
  +hallS : {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))),
    Lg.St.cells(VM.StripStateRegs(crg, st)), c), x, VM.StripStateRegs(crg, st), L) == True{} : Bool} =
    %eallr : {_ == True{} : Bool}
    hall
  +hHeld = VM.vm.and_i(Hp.V.in(x, VM.StripStateRegs(crg, st), L, c),
    Hp.V.is(Hp.V.at(x, VM.StripStateRegs(crg, st), c, d), t), hinS, his)
  +hHR = VM.vm.and_i(Hp.V.Held(x, VM.StripStateRegs(crg, st), L, c, d, t),
    Hp.V.rc(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))), Lg.St.cells(VM.StripStateRegs(crg, st)), c, d),
    hHeld, hrc)
  VM.vm.and_i(Hp.V.Held(x, VM.StripStateRegs(crg, st), L, c, d, t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))), Lg.St.cells(VM.StripStateRegs(crg, st)), c, d),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(VM.StripStateRegs(crg, st))),
      Lg.St.cells(VM.StripStateRegs(crg, st)), c), x, VM.StripStateRegs(crg, st), L), hHR, hallS)

# IncPost plus the real-cell ImgOK.agree at s1 gives IncPostSS
def sb.inc_post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +crg: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +c: U32, +d: Nat, +t: Bk.Term, +s1: Cr.Cir.State,
  pz: VM.IncPost(x, meta, nregs, st, crg, L, rs, sp, fs, [], c, d, t, s1) &
    {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool}) ->
  IncPostSS(x, meta, nregs, st, L, rs, sp, fs, c, d, t, s1):
  match pz:
    case ((((hcg1, (+hincb, hrm1)), hregs), himg)):
      +h1234 = VM.vm.and_l(Hp.H(x, VM.StripStateRegs(crg, s1), L, Con{Hp.Rt{c, d, t}, rs}, fs, []) &&
          R.Kept(VM.StripStateRegs(crg, st), VM.StripStateRegs(crg, s1), L, []) &&
          U32.is_eq(Lg.St.next(VM.StripStateRegs(crg, s1)), Lg.St.next(VM.StripStateRegs(crg, st))) &&
          Nat.is_le(R.Stat(VM.StripStateRegs(crg, s1)), R.Stat(VM.StripStateRegs(crg, st))),
        I.ImgOK.agree(x, Lg.St.cells(VM.StripStateRegs(crg, st)), Lg.St.cells(VM.StripStateRegs(crg, s1))), hincb)
      +h123 = VM.vm.and_l(Hp.H(x, VM.StripStateRegs(crg, s1), L, Con{Hp.Rt{c, d, t}, rs}, fs, []) &&
          R.Kept(VM.StripStateRegs(crg, st), VM.StripStateRegs(crg, s1), L, []) &&
          U32.is_eq(Lg.St.next(VM.StripStateRegs(crg, s1)), Lg.St.next(VM.StripStateRegs(crg, st))),
        Nat.is_le(R.Stat(VM.StripStateRegs(crg, s1)), R.Stat(VM.StripStateRegs(crg, st))), h1234)
      +hstat_strip = VM.vm.and_r(Hp.H(x, VM.StripStateRegs(crg, s1), L, Con{Hp.Rt{c, d, t}, rs}, fs, []) &&
          R.Kept(VM.StripStateRegs(crg, st), VM.StripStateRegs(crg, s1), L, []) &&
          U32.is_eq(Lg.St.next(VM.StripStateRegs(crg, s1)), Lg.St.next(VM.StripStateRegs(crg, st))),
        Nat.is_le(R.Stat(VM.StripStateRegs(crg, s1)), R.Stat(VM.StripStateRegs(crg, st))), h1234)
      +h12 = VM.vm.and_l(Hp.H(x, VM.StripStateRegs(crg, s1), L, Con{Hp.Rt{c, d, t}, rs}, fs, []) &&
          R.Kept(VM.StripStateRegs(crg, st), VM.StripStateRegs(crg, s1), L, []),
        U32.is_eq(Lg.St.next(VM.StripStateRegs(crg, s1)), Lg.St.next(VM.StripStateRegs(crg, st))), h123)
      +hnext_strip = VM.vm.and_r(Hp.H(x, VM.StripStateRegs(crg, s1), L, Con{Hp.Rt{c, d, t}, rs}, fs, []) &&
          R.Kept(VM.StripStateRegs(crg, st), VM.StripStateRegs(crg, s1), L, []),
        U32.is_eq(Lg.St.next(VM.StripStateRegs(crg, s1)), Lg.St.next(VM.StripStateRegs(crg, st))), h123)
      +hkept = VM.vm.and_r(Hp.H(x, VM.StripStateRegs(crg, s1), L, Con{Hp.Rt{c, d, t}, rs}, fs, []),
        R.Kept(VM.StripStateRegs(crg, st), VM.StripStateRegs(crg, s1), L, []), h12)
      +hsame = VM.vm.and_r(Hp.Agree(L, Lg.St.cells(VM.StripStateRegs(crg, st)),
          Lg.St.cells(VM.StripStateRegs(crg, s1))),
        R.Same(VM.StripStateRegs(crg, st), VM.StripStateRegs(crg, s1), []), hkept)
      +hsf = VM.vm.same_fixed_of(crg, crg, st, s1, [], hsame)
      +hnx = sb.next_eq_strip(crg, st, s1, hnext_strip)
      +hstat = sb.stat_le_strip(crg, st, s1, hstat_strip)
      +p1s = SS.CgH(x, meta, nregs, s1, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, [])
      +p2s = SS.SameFixed(st, s1)
      +p3s = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1))
      +p4s = U32.is_eq(Lg.St.next(s1), Lg.St.next(st))
      +p5s = Nat.is_le(R.Stat(s1), R.Stat(st))
      +h12s = VM.vm.and_i(p1s, p2s, hcg1, hsf)
      +h123s = VM.vm.and_i(p1s && p2s, p3s, h12s, himg)
      +h1234s = VM.vm.and_i(p1s && p2s && p3s, p4s, h123s, hnx)
      +hAll = VM.vm.and_i(p1s && p2s && p3s && p4s, p5s, h1234s, hstat)
      (hAll, hregs)

# The room facts of CgH needed by the lift
def sb.inc_part(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Hp.Part(x, st, L) == True{} : Bool}:
  VM.vm.cgh_room(x, meta, nregs, st, L, rs, sp, fs, [], h,
    {Hp.Part(x, st, L) == True{} : Bool}, hp => _ => _ => hp)

def sb.inc_hnr(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool}:
  VM.vm.cgh_room(x, meta, nregs, st, L, rs, sp, fs, [], h,
    {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool}, _ => hnr => _ => hnr)

def sb.inc_imfi(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  VM.vm.cgh_room(x, meta, nregs, st, L, rs, sp, fs, [], h,
    {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}, _ => _ => himfi => himfi)

def sb.img_post(+x: Hp.Cx, +st: Cr.Cir.State, z: Cr.Cir.State) -> Type:
  {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(z)) == True{} : Bool}

# the lift of R.inc.spec with the facts CgIncOk needs, as the callback body
def sb.inc_ss_go(+extra: List<&2, Cr.Cir.Func>, hcg: VM.CgIncOk(R.Funcs(extra)), hput: VM.ImgPutLaw(),
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hcgh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hv: {SS.V.held.at(x, meta, st, c, d, t) && Hp.V.in(x, st, L, c) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hp: {Hp.Part(x, st, L) == True{} : Bool},
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.inc(r), st, 0n,
    s1 => IncPostSS(x, meta, nregs, st, L, rs, sp, fs, c, d, t, s1), Lg.No):
  +hown = VM.vm.part_own(x, st, L, hp)
  +crg = sb.inc_regs(sp, c)
  +hn = sb.inc_hn(x, meta, crg, st, L, c, d, t, mp, hv)
  +hlen = sb.inc_regs_len(sp, c)
  +hsp = sb.inc_regs_sp(sp, c)
  +hc0 = sb.inc_regs_c0(sp, c)
  t0 = hcg(x, meta, nregs, st, crg, L, rs, sp, fs, [], r, c, d, t, mp, rm, hnr, hcgh, hlen, hsp, hc0, hr, hn, hb)
  +h12 = VM.vm.and_l(SS.V.held.at(x, meta, st, c, d, t) && Hp.V.in(x, st, L, c),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), hv)
  +hin = VM.vm.and_r(SS.V.held.at(x, meta, st, c, d, t), Hp.V.in(x, st, L, c), h12)
  t1 = VM.vm.tot_and_inv(R.Funcs(extra), True{}, Mc.M.inc(r), st, 0n,
    z => VM.IncPost(x, meta, nregs, st, crg, L, rs, sp, fs, [], c, d, t, z),
    sb.img_post(x, st), Lg.No, t0,
    f => VM.vm.inc_agree(f, R.Funcs(extra), x, st, r, c, L, hr, hin, hown, himfi, hput))
  VM.vm.tot_mono(R.Funcs(extra), True{}, Mc.M.inc(r), st, 0n,
    z => VM.IncPost(x, meta, nregs, st, crg, L, rs, sp, fs, [], c, d, t, z) & sb.img_post(x, st, z),
    s1 => IncPostSS(x, meta, nregs, st, L, rs, sp, fs, c, d, t, s1), Lg.No, t1,
    s1 => hz => sb.inc_post(x, meta, nregs, st, crg, L, rs, sp, fs, c, d, t, s1, hz))

def sb.inc_ss_of_cg(+extra: List<&2, Cr.Cir.Func>, hcg: VM.CgIncOk(R.Funcs(extra)), hput: VM.ImgPutLaw()) -> IncSSB(extra):
  x => meta => nregs => st => L => rs => sp => fs => r => c => d => t =>
  +mp => +rm => +hic => +hcgh => +hr => +hv => +hb =>
    sb.inc_ss_go(extra, hcg, hput, x, meta, nregs, st, L, rs, sp, fs, r, c, d, t,
      mp, rm, hcgh, hr, hv, hb,
      sb.inc_part(x, meta, nregs, st, L, rs, sp, fs, hcgh),
      sb.inc_hnr(x, meta, nregs, st, L, rs, sp, fs, hcgh),
      sb.inc_imfi(x, meta, nregs, st, L, rs, sp, fs, hcgh))

# the real proof of CgIncOk from the VM law R.inc.spec
def sb.inc_cg_ok(+extra: List<&2, Cr.Cir.Func>, hlaw: VM.VmIncLaw(R.Funcs(extra))) -> VM.CgIncOk(R.Funcs(extra)):
  VM.vm.inc.cg_ok(R.Funcs(extra), hlaw)

# =============================================================================
# 2. The CgH form of R.dec.spec (sem_expr.DecSS, plus MetaPrimOk and
#    RefMetaOk premises)
# =============================================================================

# the VM register file for a routine that reads c in register 0 and sp in
# R.sp(): CallerRegs(sp) with register 0 set to c
def sb.dec_regs(+sp: U32, +c: U32) -> List<&2, U32>:
  List.set(&2, U32, VM.CallerRegs(sp), 0n, c)

def sb.dec_regs_len(+sp: U32, +c: U32) ->
  {List.length(&2, U32, sb.dec_regs(sp, c)) == Mc.Mach.regs() : Nat}:
  Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, VM.CallerRegs(sp), 0n, c)),
    List.length(&2, U32, VM.CallerRegs(sp)), Mc.Mach.regs(),
    K.list.length_set(U32, VM.CallerRegs(sp), 0n, c), VM.vm.caller_regs_len(sp))

def sb.dec_regs_c0(+sp: U32, +c: U32) ->
  {List.get(&2, U32, sb.dec_regs(sp, c), 0n) == Some{c} : Maybe<&2, U32>}:
  +hlt : {Nat.is_lt(0n, List.length(&2, U32, VM.CallerRegs(sp))) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, U32, VM.CallerRegs(sp)), Mc.Mach.regs(), VM.vm.caller_regs_len(sp)) :
      {Nat.is_lt(0n, _) == True{} : Bool}
    {==}
  K.list.get_set(U32, VM.CallerRegs(sp), 0n, c, 0n, hlt)

def sb.dec_regs_sp(+sp: U32, +c: U32) ->
  {List.get(&2, U32, sb.dec_regs(sp, c), Mc.R.sp()) == Some{sp} : Maybe<&2, U32>}:
  +hlt : {Nat.is_lt(0n, List.length(&2, U32, VM.CallerRegs(sp))) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, U32, VM.CallerRegs(sp)), Mc.Mach.regs(), VM.vm.caller_regs_len(sp)) :
      {Nat.is_lt(0n, _) == True{} : Bool}
    {==}
  Equal.trans(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, VM.CallerRegs(sp), 0n, c), Mc.R.sp()),
    List.get(&2, U32, VM.CallerRegs(sp), Mc.R.sp()), Some{sp},
    K.list.get_set(U32, VM.CallerRegs(sp), 0n, c, Mc.R.sp(), hlt),
    VM.vm.caller_regs_sp(sp))

# the post of DecSSB on state s1 (same fields as sem_expr.DecB)
def DecPostSS(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, s1: Cr.Cir.State) -> Type:
  &L2:List<&2, U32> -> {VM.DecCgB(x, meta, nregs, st, L, L2, rs, sp, fs, [], s1) == True{} : Bool} &
    {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>}

# sem_expr's DecSS with MetaPrimOk and RefMetaOk threaded in
def DecSSB(+extra: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+nregs:Nat -> @+st:Cr.Cir.State -> @+L:List<&2, U32> ->
  @+rs:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+r:Nat -> @+c:U32 -> @+d:Nat -> @+t:Bk.Term ->
  @+mp:VM.MetaPrimOk(x, meta) ->
  @+rm:VM.RefMetaOk(x, meta, Lg.St.cells(st)) ->
  @+hic:{Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool} ->
  @+hcg0:{SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, []) == True{} : Bool} ->
  @+hr0:{Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>} ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
    s1 => DecPostSS(x, meta, nregs, st, L, rs, sp, fs, s1), Lg.No)

def sb.dec_hnr(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool}:
  VM.vm.cgh_room(x, meta, nregs, st, L, rs, sp, fs, [], h,
    {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool}, _ => hnr => _ => hnr)

def sb.dec_post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +s1: Cr.Cir.State,
  p: VM.CgDecPost(x, meta, nregs, st, L, rs, sp, fs, [], s1)) ->
  DecPostSS(x, meta, nregs, st, L, rs, sp, fs, s1):
  match p:
    case (+L2, ((+hbc, hrm), hregs)):
      (L2, (hbc, hregs))

def sb.dec_ss_of_cg(+extra: List<&2, Cr.Cir.Func>, hcg: VM.CgDecOk(extra)) -> DecSSB(extra):
  x => meta => nregs => st => L => rs => sp => fs => r => c => d => t =>
  +mp => +rm => +hic => +hcg0 => +hr0 =>
    +crg = sb.dec_regs(sp, c)
    t1 = hcg(x, meta, nregs, st, crg, L, rs, sp, fs, [], r, c, d, t,
      mp, rm, hic, sb.dec_hnr(x, meta, nregs, st, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, hcg0),
      hcg0, sb.dec_regs_len(sp, c), sb.dec_regs_sp(sp, c), sb.dec_regs_c0(sp, c), hr0)
    VM.vm.tot_mono(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
      s1 => VM.CgDecPost(x, meta, nregs, st, L, rs, sp, fs, [], s1),
      s1 => DecPostSS(x, meta, nregs, st, L, rs, sp, fs, s1), Lg.No, t1,
      s1 => p => sb.dec_post(x, meta, nregs, st, L, rs, sp, fs, s1, p))
