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
import ../Machine/logic/spec.bend as Lg
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/routines/spec.bend as R
import ../Machine/routines/prims.bend as RP
import ../Machine/routines/dec.bend as RD
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM
import ./sem_bridge.bend as SBr
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VK

# =============================================================================
# 1. The routine laws, in sem_vm's premise forms
# =============================================================================

def wr.vm.inc(+funcs: List<&2, Cr.Cir.Func>) -> VM.VmIncLaw(funcs):
  x => st => L => rs => fs => chs => r => c => d => t => +hs => +hr => +hn => +hb =>
    R.inc.spec(funcs, x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hn, hb)

def wr.vm.dec(+extra: List<&2, Cr.Cir.Func>) -> VM.VmDecLaw(extra):
  x => st => L => rs => fs => chs => r => c => d => t => +hs => +hr =>
    R.dec.spec(extra, x, st, L, rs, fs, chs, r, c, d, t, hs, hr)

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
  SBr.sb.inc_ss_of_cg(extra, wr.cg.inc(R.Funcs(extra)), wr.img_put())

# sem_vm has no proof of CgDecOk yet (agent semvm); its premise form is VmDecLaw
def wr.cg.dec(+extra: List<&2, Cr.Cir.Func>) -> VM.CgDecOk(extra):
  VD.vmd.dec.cg_ok(extra, wr.vm.dec(extra))

def wr.dec_ssb(+extra: List<&2, Cr.Cir.Func>) -> SBr.DecSSB(extra):
  SBr.sb.dec_ss_of_cg(extra, wr.cg.dec(extra))

def wr.make_ssb(+extra: List<&2, Cr.Cir.Func>) -> VK.MakeSSB(extra):
  VK.vmk.make_ss_b(extra)
