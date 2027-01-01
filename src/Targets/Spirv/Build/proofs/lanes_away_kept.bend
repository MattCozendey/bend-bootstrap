# What the first lane away reads stays in Owner.start
# ===================================================
#
# Owner.start (Lo.End of ./lanes_owner_start.bend) writes the links of its own list, and no note. So the words of ./lanes_away_look.bend, the word 17 and the start of the room are as they were.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/state.bend as Ls
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_look.bend as Al
import ./lanes_away_middle.bend as Am
import ./lanes_first_back.bend as Fb
import ./lanes_first_writes.bend as Fa
import ./lanes_links.bend as Ln
import ./lanes_make_words.bend as Mw
import ./lanes_owner_last.bend as La
import ./lanes_owner_start.bend as Lo
import ./lanes_state.bend as S

def Rs(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

def Free(+e: Lo.End, +two: Nat, +i: U32) -> Data:
  {Mw.Free(Lo.End.words(e), 1n, i, Rs(two)) == True{} : Bool}

# none of them is written: the work, its own record, and what the look reads
def Frees(+e: Lo.End, +two: Nat) -> Data:
  Gc.And(Gc.And(Free(e, two, 17), Free(e, two, 102)), Gc.And(Gc.And(Free(e, two, 119), Free(e, two, 120)), Gc.And(Free(e, two, 121), Free(e, two, 122))))

def frees(e: Lo.End, +two: Nat, h: {Am.Many(e) == True{} : Bool}) -> Frees(e, two):
  match e:
    case Lo.End.many{_, _, _, _, _, _}:
      (({==}, {==}), (({==}, {==}), ({==}, {==})))
    case Lo.End.plain{}:
      K.ff(Frees(Lo.End.plain{}, two), h)
    case Lo.End.asked{+how, +cl}:
      K.ff(Frees(Lo.End.asked{how, cl}, two), h)

def Near(+e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Nr.Near(kk, Rs(two), 0, Lo.End.words(e), bs, cs)

def slot(+e: Lo.End, +kk: Nat, +two: Nat, +i: Nat, +q: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +eq: {Gr.U(i) == q : U32}, +g: {Ar.Has(Rs(two), 1n, q) == True{} : Bool}, +fr: Free(e, two, q), +n: Near(e, kk, two, bs, cs)) -> {Bt.Slot(cs, two, 0n, i) == Bt.Slot(bs, two, 0n, i) : Maybe<&2, U32>}:
  +a = Ar.Addr(Rs(two), 0, 1n, Gr.U(i))
  %Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), i)), a, Fa.link.at(two, i)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 0, a) == Me.Read(bs, 0, a) : Maybe<&2, U32>}, {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Nr.kept(kk, Rs(two), 0, Lo.End.words(e), bs, cs, Ln.fine(two, sm), 0, a, Mw.misses(Lo.End.words(e), 1n, Gr.U(i), Rs(two), Ln.fine(two, sm), (%Equal.sym(U32, Gr.U(i), q, eq) : {Ar.Has(Rs(two), 1n, _) == True{} : Bool}; g), {==}, (%Equal.sym(U32, Gr.U(i), q, eq) : Free(e, two, _); fr)), n))

# LEMMA. A link
def link(+e: Lo.End, +kk: Nat, +two: Nat, +i: Nat, +q: U32, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +eq: {Gr.U(i) == q : U32}, +g: {Ar.Has(Rs(two), 1n, q) == True{} : Bool}, +fr: Free(e, two, q), +n: Near(e, kk, two, bs, cs), h: S.Link.is(bs, two, q, x)) -> S.Link.is(cs, two, q, x):
  Fb.from.slot(cs, two, i, q, x, eq, Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, i), Bt.Slot(bs, two, 0n, i), Some{x}, slot(e, kk, two, i, q, bs, cs, sm, eq, g, fr, n), Fb.to.slot(bs, two, i, q, x, eq, h)))

def path(+e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Near(e, kk, two, bs, cs)) -> La.Path(two, bs, cs, cs, e, kk, 0n, 0n):
  (sm, (n, ({==}, {==})))

# LEMMA. A word of a note
def note(+e: Lo.End, +kk: Nat, +two: Nat, +id: Nat, +q: U32, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Near(e, kk, two, bs, cs), h: S.Note.is(bs, id, q, x)) -> S.Note.is(cs, id, q, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 1, U32.add(Ls.At(id), q)), Me.Read(bs, 1, U32.add(Ls.At(id), q)), Some{x}, La.memory(two, bs, cs, cs, e, kk, 0n, 0n, 1, U32.add(Ls.At(id), q), {==}, path(e, kk, two, bs, cs, sm, n)), h)

# LEMMA. The start of the room
def reg(+e: Lo.End, +kk: Nat, +two: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Near(e, kk, two, bs, cs), h: {Me.Read(bs, 0, G.Reg.start()) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, 0, G.Reg.start()) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 40), Me.Read(bs, 0, 40), Some{x}, La.control(two, bs, cs, cs, e, kk, 0n, 0n, G.Reg.start(), {==}, {==}, K.p2.snd(La.Control.free(e, two, G.Reg.base()), La.Control.free(e, two, G.Reg.start()), La.frees(e, two)), path(e, kk, two, bs, cs, sm, n)), h)

# LEMMA. All that the look reads
def look(+e: Lo.End, +kk: Nat, +two: Nat, +b: Bool, +id: Nat, +x: U32, +idle: U32, +solo: U32, +pk: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Near(e, kk, two, bs, cs), f: Frees(e, two), h: Al.Look(two, bs, b, id, x, idle, solo, pk)) -> Al.Look(two, cs, b, id, x, idle, solo, pk):
  match f h:
    case Tuple{_, Tuple{Tuple{+f9, +f0}, Tuple{+f1, +f2}}} Tuple{Tuple{+ft, +nx}, Tuple{Tuple{+lw, +li}, Tuple{+ls, +lp}}}:
      ((ft, note(e, kk, two, id, U32.add(2, Me.Bit(b)), x, bs, cs, sm, n, nx)), ((link(e, kk, two, 120n, 120, S.Bytes(id), bs, cs, sm, {==}, {==}, f0, n, lw), link(e, kk, two, 121n, 121, idle, bs, cs, sm, {==}, {==}, f1, n, li)), (link(e, kk, two, 122n, 122, solo, bs, cs, sm, {==}, {==}, f2, n, ls), link(e, kk, two, 119n, 119, pk, bs, cs, sm, {==}, {==}, f9, n, lp))))
