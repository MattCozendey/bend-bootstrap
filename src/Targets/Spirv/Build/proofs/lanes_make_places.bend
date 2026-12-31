# The registers of the first lane as words of the memory
# ======================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_run.bend as R
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/ins_step.bend as Is
import ./lanes_state.bend as S
import ./lanes_areas.bend as Ae
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_words.bend as Mw

def low8(+a: Nat) -> {Cd.Low8(a) == S.Bytes(a) : U32}:
  Equal.trans(U32, Cd.Low8(a), Gr.U(Mn.T(3n, a)), S.Bytes(a), Ce.low8.u(a), Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)))

# the word i of 64 bits is the address a
def low(+n: Lr.Nums, +a: Nat, +bs: Mm.Buffers, +i: Nat, h: Ls.Has(n, Nt.Wd.adr{a}, bs, 0, i)) -> {Me.Read(bs, 0, Ls.At(i)) == Some{S.Bytes(a)} : Maybe<&2, U32>}:
  match h:
    case (+lo, (+hi, (+r0, (+x, _)))):
      %low8(a) : {Me.Read(bs, 0, Ls.At(i)) == Some{_} : Maybe<&2, U32>}
      %Is.wd.adr.lo(n, a, lo, hi, r0) : {Me.Read(bs, 0, Ls.At(i)) == Some{_} : Maybe<&2, U32>}
      x

def fits8(+a: Nat, +h: Mn.Near(a)) -> Mn.Fits(Mn.T(3n, a)):
  Nu.fits.add(Nm.n32(), Mn.T(3n, a), U32.to_nat(65535), Mn.near.fits(a, h))

def high(+n: Lr.Nums, +a: Nat, +bs: Mm.Buffers, +i: Nat, +f: Mn.Near(a), h: Ls.Has(n, Nt.Wd.adr{a}, bs, 0, i)) -> {Me.Read(bs, 0, U32.add(Ls.At(i), 1)) == Some{0} : Maybe<&2, U32>}:
  match h:
    case (+lo, (+hi, (+r0, (_, +y)))):
      %Ce.adr.hi.zero(n, a, lo, hi, fits8(a, f), r0) : {Me.Read(bs, 0, U32.add(Ls.At(i), 1)) == Some{_} : Maybe<&2, U32>}
      y

def has(+n: Lr.Nums, +a: Nat, +cs: Mm.Buffers, +i: Nat, +f: Mn.Near(a), x: {Me.Read(cs, 0, Ls.At(i)) == Some{S.Bytes(a)} : Maybe<&2, U32>}, y: {Me.Read(cs, 0, U32.add(Ls.At(i), 1)) == Some{0} : Maybe<&2, U32>}) -> Ls.Has(n, Nt.Wd.adr{a}, cs, 0, i):
  (Cd.Low8(a), (0, (Ce.adr.is.zero.hi(n, a, fits8(a, f)), ((%Equal.sym(U32, Cd.Low8(a), S.Bytes(a), low8(a)) : {Me.Read(cs, 0, Ls.At(i)) == Some{_} : Maybe<&2, U32>}; x), y))))

# any word of 64 bits stays when its halves do
def stays(+n: Lr.Nums, +w: Nt.Wd, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, x: {Me.Read(cs, 0, Ls.At(i)) == Me.Read(bs, 0, Ls.At(i)) : Maybe<&2, U32>}, y: {Me.Read(cs, 0, U32.add(Ls.At(i), 1)) == Me.Read(bs, 0, U32.add(Ls.At(i), 1)) : Maybe<&2, U32>}, h: Ls.Has(n, w, bs, 0, i)) -> Ls.Has(n, w, cs, 0, i):
  match h:
    case (+lo, (+hi, (r0, (a, b)))):
      (lo, (hi, (r0, (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ls.At(i)), Me.Read(bs, 0, Ls.At(i)), Some{lo}, x, a), Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, U32.add(Ls.At(i), 1)), Me.Read(bs, 0, U32.add(Ls.At(i), 1)), Some{hi}, y, b)))))

# The local with the frame of the call is none of the words that are written
# --------------------------------------------------------------------------

def Three(+two: Nat, +fr: Nat) -> Ar.Areas():
  [Ar.Area{True{}, 0n, 128}, Ar.Area{True{}, Ln.Halves(two), 128}, Ar.Area{True{}, fr, 2}]

def three.fine(+two: Nat, +fr: Nat, +sm: Sw.Small(two), +f: Ae.Framed(two, fr, 1n)) -> Ar.Areas.fine(Three(two, fr)):
  (({==}, {==}), ((Ae.slice.apart(two, sm), (Ae.frame.machine(two, fr, 1n, 2, f), Unit{})), ((Ae.slice.fits(two, sm), {==}), ((Ae.frame.links(two, fr, 1n, 2, {==}, f), Unit{}), (Ae.frame.fits(two, fr, 1n, 2, sm, {==}, f), (Unit{}, Unit{}))))))

def slot(+two: Nat, +fr: Nat, +fp: U32, +pd: U32, +e: {U32.add(fp, U32.add(pd, 6)) == Gr.U(fr) : U32}) -> {Ar.Addr(Three(two, fr), 0, 2n, 0) == U32.add(0, O.Left(U32.add(fp, U32.add(pd, 6)), 1n)) : U32}:
  %Equal.sym(U32, U32.add(fp, U32.add(pd, 6)), Gr.U(fr), e) : {Ar.Addr(Three(two, fr), 0, 2n, 0) == U32.add(0, O.Left(_, 1n)) : U32}
  %Equal.sym(U32, O.Left(Gr.U(fr), 1n), Gr.U(Nat.double(fr)), Mn.left(1n, fr)) : {Ar.Addr(Three(two, fr), 0, 2n, 0) == U32.add(0, _) : U32}
  Equal.cong(U32, U32, x => U32.add(0, x), U32.add(Gr.U(Nat.double(fr)), 0), Gr.U(Nat.double(fr)), Gr.zero(Gr.U(Nat.double(fr))))
