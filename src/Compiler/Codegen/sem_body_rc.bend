# compiler: the Ref cells of the rc trie on an intact codegen state
# =================================================================
#
# sbr.ref_cells gives SS.RefCellsOk for SL.sl.rc(ds) on any cells m whose image
# keeps the book's image (Hp.ImgOK.cg) with Ref metas under meta (VM.RefMetaOk):
# the rc cells read as Ref in the codegen image (SI.ref_cells.ok), so in its
# strip, so in m's strip (agree), so in m under meta.

import Base
import ../need_big.bend as N
import ../../Book/impl.bend as Bk
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM
import ./sem_image.bend as Img
import ./sem_imgcg.bend as IC
import ./sem_loop.bend as SL

def sbr.ref_cells(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  +rm: VM.RefMetaOk(I.Cx.of(ds, k, first), meta, m),
  +hic: {Hp.ImgOK.cg(I.Cx.of(ds, k, first), m) == True{} : Bool}
) -> SS.RefCellsOk(I.Cx.of(ds, k, first), meta, m, SL.sl.rc(ds)):
  +x = I.Cx.of(ds, k, first)
  +g = U32.to_nat(k)
  +sm = Img.SI.meta(ds)
  +m1 = Cr.Cir.load(Img.SI.cells_of(ds, sm), 1, Cr.Cir.Cells.none{})
  +m0 = Hp.ImgOK.img0(x)
  +MC = Hp.CgMeta(Hp.Cx.ds(x))
  +ecells = IC.SIC.ecells(ds)
  +h307n : N.Le(307n, U32.to_nat(k)) = Img.si.ref_cells.h307(p, ds, meta, k, rd, small, ek)
  +hg : N.Le(1n, g) = N.le_trans(1n, 307n, g, Unit{}, h307n)
  +A = Hp.ImgOK.snap.go(282n, 1, True{}, x, MC, m0, m)
  +B = Hp.ImgOK.snap.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), True{}, x, MC, m0, m)
  +hcg : {A && B == True{} : Bool} =
    (%Hp.ImgOK.cgw.eq(x, MC, m) : {_ == True{} : Bool}; (%Hp.ImgOK.cg.eq(x, m) : {_ == True{} : Bool}; hic))
  +ha1 = IC.SIC.ag.go(282n, 1, x, MC, m1, m, ecells, K.bool.and_l(A, B, hcg))
  +ha2 = IC.SIC.ag.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), x, MC, m1, m, ecells, K.bool.and_r(A, B, hcg))
  r0 = Img.SI.ref_cells.ok(p, ds, sm, k, first, rd, small, ek)
  +nm => +hnz =>
    +c = Mc.Img.trie.find(SL.sl.rc(ds), nm)
    +t : Bk.Term = Bk.Term.Ref{nm}
    +hat = r0(nm, hnz)
    +h1 = VM.vm.img_at.to_strip(g, x, sm, m1, c, t, Img.si.metaprim.ok(ds, k, first), hat)
    +h1b : {Hp.ImgOK.at(g, x, m0, c, t) == True{} : Bool} = (%ecells : {Hp.ImgOK.at(g, x, _, c, t) == True{} : Bool}; h1)
    +h2 = IP.img.frame.at(g, x, m0, VM.StripCells(m), c, t, h307n, hg, ha1, ha2, h1b)
    VM.vm.img_at.from_strip(g, x, meta, m, c, t, rm, h2)
