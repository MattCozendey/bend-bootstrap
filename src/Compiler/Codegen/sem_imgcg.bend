# compiler: the image facts on the real codegen state (Hp.ImgOK.cg)
# =============================================================================
#
# The VM invariant R.MInv on the real state, from the codegen one (VM.CgMInv)
# and the image facts SI.CgIn carries (SI.CgIn.img).

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/routines/spec.bend as R
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM
import ./sem_prims.bend as SP
import ./sem_vm_dec.bend as VD
import ./sem_image.bend as Img

# Functions
# ---------

def SIC.hst_eta(st: Cr.Cir.State) -> {SP.HSt(Lg.St.regs(st), st) == st : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the VM invariant on the real state, from the codegen one, the image facts and Mach.regs registers
def SIC.minv.of_cg(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, s: A.AS,
  +mp: VM.MetaPrimOk(x, meta),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hnr: {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool},
  +h: {VM.CgMInv(x, meta, st, s) == True{} : Bool}) ->
  {R.MInv(x, st, s) == True{} : Bool}:
  match s:
    case A.AS{+ret, +t, +fs}:
      +L = Hp.V.Live(st)
      +rs : List<&2, Hp.Rt> = [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}]
      +sp = Lg.St.reg(st, Mc.R.sp())
      +crg = Lg.St.regs(st)
      +hm = K.bool.and_l(R.MInv.mode(st, ret), SS.CgH(x, meta, Mc.Mach.regs(), st, L, rs, sp, fs, []), h)
      +hc = K.bool.and_r(R.MInv.mode(st, ret), SS.CgH(x, meta, Mc.Mach.regs(), st, L, rs, sp, fs, []), h)
      +hlen = VM.vm.nat_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), hnr)
      +eh = SIC.hst_eta(st)
      +hsp : {Lg.St.reg(SP.HSt(crg, st), Mc.R.sp()) == sp : U32} =
        (%Equal.sym(Cr.Cir.State, SP.HSt(crg, st), st, eh) : {Lg.St.reg(_, Mc.R.sp()) == sp : U32}; {==})
      +hh = VD.vmd.cgh.fwd(x, meta, Mc.Mach.regs(), crg, st, L, rs, sp, fs, [], mp, hic, hlen, hsp, hc)
      +hh2 = {(%eh : {Hp.H(x, _, L, rs, fs, []) == True{} : Bool}; hh) : {Hp.H(x, st, L, rs, fs, []) == True{} : Bool}}
      K.bool.and_i(R.MInv.mode(st, ret), Hp.H(x, st, L, rs, fs, []), hm, hh2)

# the VM invariant at the start, on the real state
def SIC.cgin.minv(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State,
  +h: {Img.SI.CgIn(ds, i, k, first, st) == True{} : Bool}) ->
  {R.MInv(I.Cx.of(ds, k, first), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +st1 = R.Mode0(st)
  +s0 = {A.AS{False{}, Pg.Program.start(i), []} : A.AS}
  +a1 = VM.CgMInv(x, Img.SI.meta(ds), st1, s0)
  +a2 = Nat.is_eq(R.Stat(st1), 0n)
  +a3 = U32.is_zero(Lg.St.free(st))
  +a4 = Img.SI.CgIn.img(x, st1)
  +h123 = K.bool.and_l(a1 && a2 && a3, a4, h)
  +h4 = K.bool.and_r(a1 && a2 && a3, a4, h)
  +h1 = K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, h123))
  +hic = K.bool.and_l(Hp.ImgOK.cg(x, Lg.St.cells(st1)), Nat.is_eq(Lg.St.nregs(st1), Mc.Mach.regs()), h4)
  +hnr = K.bool.and_r(Hp.ImgOK.cg(x, Lg.St.cells(st1)), Nat.is_eq(Lg.St.nregs(st1), Mc.Mach.regs()), h4)
  SIC.minv.of_cg(x, Img.SI.meta(ds), st1, s0, Img.si.metaprim.ok(ds, k, first), hic, hnr, h1)
