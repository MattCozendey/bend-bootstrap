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
    Nat.is_le(R.Stat(s1), R.Stat(st)) && SS.Kept(st, s1, rs) == True{} : Bool} &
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


def sb.inc_hnr(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool}:
  VM.vm.cgh_room(x, meta, nregs, st, L, rs, sp, fs, [], h,
    {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool}, _ => hnr => _ => hnr)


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
