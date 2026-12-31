# The records that a lane gives back are in the memory
# ====================================================
#
# What the save of a lane that fails asks of the memory (./lanes_failed.bend, ./lanes_say.bend): the words 2 and 3 of its own record, and the words 9 and 10 of those that it offers, are there. The state notes each of these records, and
# all notes end before the last word of the memory, which has fewer than 65536 pages.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/drops.bend as D
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_main.bend as M
import ./lanes_jumps.bend as J
import ./lanes_say.bend as Sy
import ./lanes_failed.bend as Fd
import ./lanes_make_numbers.bend as Mn
import ./lanes_noted_left.bend as Nl

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Es() -> Data:
  List<&2, S.Entry>

# eight times the end of a record, in words of the memory
def eight(+id: Nat, +w: Nat, +h: Li.Le(Nat.add(6n, id), w)) -> Li.Le(Fd.End(id), Mn.T(3n, w)):
  +x = {Li.E.a{Li.E.k{6n}, Li.E.v{0n}} : Li.E}
  +t = {Li.Two{x, Li.E.v{1n}} : Li.Two}
  Li.le([id, w], [t, t, t, t, t, t, t, t], Li.E.a{x, Li.E.a{x, Li.E.a{x, Li.E.a{x, Li.E.a{x, Li.E.a{x, Li.E.a{x, Li.E.a{x, Li.E.k{0n}}}}}}}}}, Li.E.d{Li.E.d{Li.E.d{Li.E.v{1n}}}}, (h, (h, (h, (h, (h, (h, (h, (h, Unit{})))))))), {==})

def fits(+id: Nat, +q: Nat, +lt: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +le: Gc.Le(Nat.add(6n, id), Mn.W(q))) -> {Nu.fits(Nm.n32(), Fd.End(id)) == True{} : Bool}:
  +l2 = {(%Fm.mul.times2(13n, q) : Li.Le(Nat.add(6n, id), _); le) : Li.Le(Nat.add(6n, id), Mn.T(13n, q))}
  Nu.fits.le(Nm.n32(), Fd.End(id), Mn.T(16n, q), (%Mn.twice.up(3n, 13n, q) : Li.Le(Fd.End(id), _); eight(id, Mn.T(13n, q), l2)), Dou.fits.times2(16n, Nm.n16(), q, Nl.f16(q, lt)))

# The two words of a record that a bank has
# -----------------------------------------

def Bank(+b: U32) -> Data:
  Gc.Alt({b == 0 : U32}, {b == 1 : U32})

def own(+v: Mm.Buffers, +id: Nat, +b: U32, +q: Nat, +z: Nl.Sized(v, q), +le: Gc.Le(Nat.add(6n, id), Mn.W(q)), h: Bank(b)) -> W.In(v, 1, Sy.Note.at(id, b)):
  match h:
    case Inl{e}:
      %Equal.sym(U32, b, 0, e) : W.In(v, 1, Sy.Note.at(id, _))
      Nl.there(v, id, 6n, 3n, q, le, {==}, z)
    case Inr{e}:
      %Equal.sym(U32, b, 1, e) : W.In(v, 1, Sy.Note.at(id, _))
      Nl.there(v, id, 6n, 2n, q, le, {==}, z)

def half(+v: Mm.Buffers, +id: Nat, +b: U32, +q: Nat, +z: Nl.Sized(v, q), +le: Gc.Le(Nat.add(6n, id), Mn.W(q)), h: Bank(b)) -> W.In(v, 1, U32.add(Ls.At(id), U32.add(9, J.Other(b)))):
  match h:
    case Inl{e}:
      %Equal.sym(U32, b, 0, e) : W.In(v, 1, U32.add(Ls.At(id), U32.add(9, J.Other(_))))
      Nl.there(v, id, 6n, 10n, q, le, {==}, z)
    case Inr{e}:
      %Equal.sym(U32, b, 1, e) : W.In(v, 1, U32.add(Ls.At(id), U32.add(9, J.Other(_))))
      Nl.there(v, id, 6n, 9n, q, le, {==}, z)

def entry(+v: Mm.Buffers, +id: Nat, +b: U32, +q: Nat, +z: Nl.Sized(v, q), +le: Gc.Le(Nat.add(6n, id), Mn.W(q)), +h: Bank(b)) -> Gc.And({Nu.fits(Nm.n32(), Fd.End(id)) == True{} : Bool}, W.In(v, 1, D.Place(S.Bytes(id), b))):
  match z:
    case Tuple{+e, +lt}:
      +f = fits(id, q, lt, le)
      (f, (%Equal.sym(U32, D.Place(S.Bytes(id), b), U32.add(Ls.At(id), U32.add(9, J.Other(b))), Fd.place(id, b, f)) : W.In(v, 1, _); half(v, id, b, q, (e, lt), le, h)))

def records(es: Es(), +v: Mm.Buffers, +b: U32, +q: Nat, +z: Nl.Sized(v, q), +notes: H.Spots(), +w: Ap.Within(notes, 0n, Mn.W(q)), +h: Bank(b), n: N.Noted(S.Entries.ids(es), notes)) -> Fd.Records.in(es, b, v):
  match es n:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} n:
      records(rest, v, b, q, z, notes, w, h, n)
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{a, n}:
      (entry(v, id, b, q, z, Nl.one(notes, id, 6n, 0n, Mn.W(q), a, w), h), records(rest, v, b, q, z, notes, w, h, n))

# LEMMA. v: the buffers that the lane sees, u: those of the state, whose memory has the same size
def Has(+v: Mm.Buffers, +id: Nat, +es: Es(), +b: U32) -> Data:
  Gc.And(Fd.Records.in(es, b, v), Gc.And({Nu.fits(Nm.n32(), Fd.End(id)) == True{} : Bool}, W.In(v, 1, Sy.Note.at(id, b))))

def there.of(+v: Mm.Buffers, +u: Mm.Buffers, +y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +id: Nat, +es: Es(), +b: U32, +sz: {W.Size(v, 1) == W.Size(u, 1) : Maybe<&2, U32>}, +re: N.Cells.real(y, u, S.Cells{m, shown, notes, ss}), +h: Bank(b), +a: Gc.Spots.has(notes, id, 6n), +n: N.Noted(S.Entries.ids(es), notes), p: Hp.Ex(Nat, q => Nl.Sized(u, q))) -> Has(v, id, es, b):
  match p:
    case Tuple{+q, Tuple{+e, +lt}}:
      +z = {(Equal.trans(Maybe<&2, U32>, W.Size(v, 1), W.Size(u, 1), Some{U32.mul(U32.from_nat(q), 16384)}, sz, e), lt) : Nl.Sized(v, q)}
      +w = Nl.ends(y, m, shown, notes, ss, u, q, (e, lt), re)
      +le = Nl.one(notes, id, 6n, 0n, Mn.W(q), a, w)
      (records(es, v, b, q, z, notes, w, h, n), (fits(id, q, lt, le), own(v, id, b, q, z, le, h)))

# LEMMA
def there(+v: Mm.Buffers, +u: Mm.Buffers, +y: Rt.Layout, cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +sz: {W.Size(v, 1) == W.Size(u, 1) : Maybe<&2, U32>}, re: N.Cells.real(y, u, cs), +w: M.Whole(u, 1), +h: Bank(b), a: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), n: N.Noted(S.Entries.ids(es), N.Cells.notes(cs))) -> Has(v, id, es, b):
  match cs re a n:
    case S.Cells{+m, +shown, +notes, +ss} re a n:
      there.of(v, u, y, m, shown, notes, ss, id, es, b, sz, re, h, a, n, Nl.pages(u, w))
