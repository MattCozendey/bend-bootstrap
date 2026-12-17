# compiler: the routine premises of the codegen body proofs, from the VM laws
# =========================================================================
#
# sem_vm's Vm*Law/ImgPutLaw premise types get their real proofs here, from the
# laws of Machine/routines/spec.bend and Machine/image/spec.bend; then the
# lifted routines (sem_vm's Cg*Ok) and sem_bridge's CgH forms (IncSSB, DecSSB).
# It imports no body proof, so sem_body (and sem_expr's users) may import it.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/heap/view.bend as HpV
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/routines/spec.bend as R
import ../Machine/routines/prims.bend as RP
import ../Machine/routines/dec.bend as RD
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM
import ./sem_prims.bend as SP
import ./sem_bridge.bend as SBr
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VK

# =============================================================================
# 1. The routine laws, in sem_vm's premise forms
# =============================================================================

def wr.vm.inc(+funcs: List<&2, Cr.Cir.Func>) -> VM.VmIncLaw(funcs):
  x => st => L => rs => fs => chs => r => c => d => t => +hs => +hr => +hn => +hb =>
    R.inc.spec(funcs, x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hn, hb)

# dec.dec_spec_im's post, with its image part read as VM.DecIm
def wr.dec_im(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  q: &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) &&
      R.ImSame(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}) ->
  VM.DecB(x, L, rs, fs, chs, st, st2):
  SP.sp.elim(List<&2, U32>,
    L2 => {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) &&
      R.ImSame(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
    VM.DecB(x, L, rs, fs, chs, st, st2), q, +L2 => +hq =>
      +P = Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st))
      +a = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2))
      +b = R.ImSame(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(st2))
      +hpa = VM.vm.and_l(P && a, b, hq)
      (L2, VM.vm.and_i(P, VM.DecIm(x, Lg.St.cells(st), Lg.St.cells(st2)), VM.vm.and_l(P, a, hpa),
        VM.vm.and_i(a, b, VM.vm.and_r(P, a, hpa), VM.vm.and_r(P && a, b, hq)))))

def wr.vm.dec(+extra: List<&2, Cr.Cir.Func>) -> VM.VmDecLaw(extra):
  x => st => L => rs => fs => chs => r => c => d => t => +hs => +hr =>
    VM.vm.tot_mono(R.Funcs(extra), False{}, Mc.M.dec(r), st, 0n,
      st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
        I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) &&
        R.ImSame(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
      st2 => VM.DecB(x, L, rs, fs, chs, st, st2), Lg.No,
      RD.dec.dec_spec_im(extra, x, st, L, rs, fs, chs, r, c, d, t, hs, hr),
      +st2 => q => wr.dec_im(x, st, st2, L, rs, fs, chs, q))

# =============================================================================
# 1b. M.dec keeps the cells of the other roots (VD.vmd.DecKeptOk)
# =============================================================================

def wr.dk.ims_go(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {R.ImSame.go(n, c, m1, m2) == True{} : Bool}) -> {RD.dec.im_agree_go(n, c, m1, m2) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      VM.vm.and_i(Hp.V.same(m1, m2, c), RD.dec.im_agree_go(k, U32.sub(c, 1), m1, m2),
        VM.vm.and_l(Hp.V.same(m1, m2, c), R.ImSame.go(k, U32.sub(c, 1), m1, m2), h),
        wr.dk.ims_go(k, U32.sub(c, 1), m1, m2, VM.vm.and_r(Hp.V.same(m1, m2, c), R.ImSame.go(k, U32.sub(c, 1), m1, m2), h)))

def wr.dk.same_sym(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.V.same(m2, m, c) == True{} : Bool}:
  +e0 = HpV.agree.same.f0(m, m2, c, h)
  +e2 = HpV.agree.same.f2(m, m2, c, h)
  +e3 = HpV.agree.same.f3(m, m2, c, h)
  VM.vm.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m2, c)),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m2, c)),
    VM.vm.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m2, c)),
      HpV.agree.u32.eq.of(Hp.Fd(0n, m, c), Hp.Fd(0n, m2, c), Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)),
      HpV.agree.u32.eq.of(Hp.Fd(2n, m, c), Hp.Fd(2n, m2, c), Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2))),
    HpV.agree.u32.eq.of(Hp.Fd(3n, m, c), Hp.Fd(3n, m2, c), Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3)))

def wr.dk.agree_sym(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(cs, m, m2) == True{} : Bool}) -> {Hp.Agree(cs, m2, m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      VM.vm.and_i(Hp.V.same(m2, m, c), Hp.Agree(rest, m2, m),
        wr.dk.same_sym(m, m2, c, VM.vm.and_l(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), h)),
        wr.dk.agree_sym(rest, m, m2, VM.vm.and_r(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), h)))

# a cell of L2 or of the image keeps its fields 0, 2 and 3
def wr.dk.same_in(+x: Hp.Cx, +st: Cr.Cir.State, +s1: Cr.Cir.State, +L2: List<&2, U32>, +p: U32,
  +hag: {Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool},
  +him: {R.ImSame(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool},
  +hin: {Hp.V.in(x, s1, L2, p) == True{} : Bool}) ->
  {Hp.V.same(Lg.St.cells(st), Lg.St.cells(s1), p) == True{} : Bool}:
  RD.dec.or_elim(K.Mem(L2, p), Hp.V.img(x, Lg.St.cells(s1), p),
    {Hp.V.same(Lg.St.cells(st), Lg.St.cells(s1), p) == True{} : Bool}, hin,
    +hm => RD.dec.agree_mem(L2, Lg.St.cells(st), Lg.St.cells(s1), p, hag, hm),
    +hi => (
      +nz = Bool.not(U32.is_zero(p))
      +le = U32.is_le(p, Hp.Cx.im(x))
      +h1 = VM.vm.and_l(nz && le, Hp.Fl(Lg.St.cells(s1), p, Mc.F.static()), hi)
      RD.dec.im_agree_mem(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(s1), p,
        wr.dk.ims_go(U32.to_nat(Hp.Cx.im(x)), Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(s1), him),
        K.bool.not_t(U32.is_zero(p), VM.vm.and_l(nz, le, h1)), VM.vm.and_r(nz, le, h1))))

def wr.dk.agree_in(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +s1: Cr.Cir.State, +L2: List<&2, U32>,
  +hag: {Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool},
  +him: {R.ImSame(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool},
  +hin: {Hp.V.all.in(ps, x, s1, L2) == True{} : Bool}) ->
  {Hp.Agree(ps, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      VM.vm.and_i(Hp.V.same(Lg.St.cells(st), Lg.St.cells(s1), p), Hp.Agree(rest, Lg.St.cells(st), Lg.St.cells(s1)),
        wr.dk.same_in(x, st, s1, L2, p, hag, him, VM.vm.and_l(Hp.V.in(x, s1, L2, p), Hp.V.all.in(rest, x, s1, L2), hin)),
        wr.dk.agree_in(rest, x, st, s1, L2, hag, him, VM.vm.and_r(Hp.V.in(x, s1, L2, p), Hp.V.all.in(rest, x, s1, L2), hin)))

def wr.dec_kept() -> VD.vmd.DecKeptOk():
  +x => +crg => +st => +s1 => +L2 => +rs => +fs => +chs => +hh => +hag => +him => +enx =>
    +sv = SP.HSt(crg, s1)
    +held = Hp.V.held(sv, rs, fs, chs)
    +hcov = VM.vm.and_r(Hp.Room(x, sv, L2) && Hp.Cnt(Lg.St.cells(sv), L2, rs) && Hp.Clo(x, sv, L2) && Hp.Rts(rs, x, sv) &&
        Hp.Frs(fs, x, sv) && Hp.Chs(chs, x, sv),
      Hp.Cov(x, sv, L2, rs, fs, chs), hh)
    +hc2 = VM.vm.and_l(Hp.Cov.go(L2, Lg.St.cells(sv), held) && Hp.V.all.in(held, x, sv, L2),
      Nat.is_le(Hp.V.stat(L2, Lg.St.cells(sv)), 6144n), hcov)
    +hin0 = VM.vm.and_r(Hp.Cov.go(L2, Lg.St.cells(sv), held), Hp.V.all.in(held, x, sv, L2), hc2)
    +hin1 = RP.pr.all_in_app_l(Hp.Rts.cells(rs, sv),
      List.append(&2, U32, Hp.Frs.cells(fs, sv, Lg.St.reg(sv, Mc.R.sp())), Hp.Chs.cells(chs, sv)), x, sv, L2, hin0)
    +hin : {Hp.V.all.in(Hp.Rts.cells(rs, s1), x, s1, L2) == True{} : Bool} =
      %VD.vmd.strip_v_all_in(Hp.Rts.cells(rs, s1), x, crg, s1, L2) : {_ == True{} : Bool}
      %VD.vmd.strip_rts_cells(rs, crg, s1) : {Hp.V.all.in(_, x, sv, L2) == True{} : Bool}
      hin1
    +ha1 = wr.dk.agree_in(Hp.Rts.cells(rs, s1), x, st, s1, L2, hag, him, hin)
    +ers = RD.dec.rts_cells_agree(rs, s1, st, Equal.sym(U32, Lg.St.next(s1), Lg.St.next(st), enx),
      wr.dk.agree_sym(Hp.Rts.cells(rs, s1), Lg.St.cells(st), Lg.St.cells(s1), ha1))
    +ha : {Hp.Agree(Hp.Rts.cells(rs, st), Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool} =
      %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st), Hp.Rts.cells(rs, s1), ers) :
        {Hp.Agree(_, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool}
      ha1
    +hle : {U32.is_le(Lg.St.next(st), Lg.St.next(s1)) == True{} : Bool} =
      (%Equal.sym(U32, Lg.St.next(s1), Lg.St.next(st), enx) : {U32.is_le(Lg.St.next(st), _) == True{} : Bool};
        LgP.lg.u32.le_refl(Lg.St.next(st)))
    VM.vm.and_i(Hp.Agree(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(s1))),
      U32.is_le(Lg.St.next(st), Lg.St.next(s1)),
      VD.vmd.k.agree(Hp.Rts.cells(rs, st), Lg.St.cells(st), Lg.St.cells(s1), ha), hle)

def wr.vm.release(+funcs: List<&2, Cr.Cir.Func>) -> VM.VmReleaseLaw(funcs):
  st => r => c => +hr => +hc =>
    R.release.spec(funcs, st, r, c, hr, hc)

def wr.vm.make4(+funcs: List<&2, Cr.Cir.Func>) -> VM.VmMake4Law(funcs):
  x => st => L => r => f0 => f1 => f2 => f3 => v0 => v1 => v2 => v3 => +hs => +hr => +he =>
    R.make4.spec(funcs, x, st, L, r, f0, f1, f2, f3, v0, v1, v2, v3, hs, hr, he)

def wr.vm.node() -> VM.VmNodeLaw():
  x => st => L => rs => fs => chs => r => v => ps => t => +hs => +hr => +hn => +hc =>
    R.h.node(x, st, L, rs, fs, chs, r, v, ps, t, hs, hr, hn, hc)

def wr.img_put() -> VM.ImgPutLaw():
  x => m => o => v => +n =>
    I.img.put(x, m, o, v, n)

# =============================================================================
# 2. The lifted routines (sem_vm's Cg*Ok) and sem_bridge's CgH forms
# =============================================================================

def wr.cg.inc(+funcs: List<&2, Cr.Cir.Func>) -> VM.CgIncOk(funcs):
  VM.vm.inc.cg_ok(funcs, wr.vm.inc(funcs))

def wr.cg.release(+funcs: List<&2, Cr.Cir.Func>) -> VM.CgReleaseOk(funcs):
  VM.vm.release.cg_ok(funcs, wr.vm.release(funcs), wr.img_put())

def wr.cg.make4(+funcs: List<&2, Cr.Cir.Func>) -> VM.CgMake4Ok(funcs):
  VM.vm.make4.cg_ok(funcs, wr.vm.make4(funcs), wr.img_put())

def wr.cg.make(+funcs: List<&2, Cr.Cir.Func>) -> VM.CgMakeOk(funcs):
  VM.vm.make.cg_ok(funcs, wr.vm.make4(funcs), wr.vm.node(), wr.img_put())

def wr.inc_ssb(+extra: List<&2, Cr.Cir.Func>) -> SBr.IncSSB(extra):
  VD.vmd.inc.ssh(extra)

def wr.cg.dec(+extra: List<&2, Cr.Cir.Func>) -> VM.CgDecOk(extra):
  VD.vmd.dec.cg_ok(extra, wr.vm.dec(extra), wr.dec_kept())

def wr.dec_ssb(+extra: List<&2, Cr.Cir.Func>) -> SBr.DecSSB(extra):
  SBr.sb.dec_ss_of_cg(extra, wr.cg.dec(extra))

def wr.make_ssb(+extra: List<&2, Cr.Cir.Func>) -> VK.MakeSSB(extra):
  VK.vmk.make_ss_b(extra)
