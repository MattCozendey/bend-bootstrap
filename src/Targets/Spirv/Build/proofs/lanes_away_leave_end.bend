# What Leave.end does for the first lane
# ======================================
#
# The lane is away and waits for a record: its link 17 is 4. Leave.end (../../Machine/group.bend) reads the record and its last entry, and writes only the link 17, this entry and words of this record. So the rest of what the pass reads behind it is as before.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/decides.bend as De
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leave_end_text.bend as Y
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/work_away_left.bend as Lf
import ../../Machine/proofs/work_whole.bend as Ww
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_middle.bend as Am
import ./lanes_away_rests.bend as Ar
import ./lanes_away_turns.bend as At
import ./lanes_away_wants.bend as Wn
import ./lanes_call_knows.bend as Kn
import ./lanes_echo.bend as Ec
import ./lanes_home_kept.bend as Hk
import ./lanes_left_facts.bend as Lc
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# The place of its last entry
# ---------------------------

def Spot.is(+j: Nat) -> Data:
  Gc.And({Gr.U(Nat.add(64n, Nat.double(j))) == Ww.At(1n+j) : U32}, {U32.is_eq(Ww.At(1n+j), G.At.ground()) == False{} : Bool})

def spot.is(j: Nat, h: Gc.Le(1n+j, 8n)) -> Spot.is(j):
  match j h:
    case 0n _:
      ({==}, {==})
    case 1n+(0n) _:
      ({==}, {==})
    case 1n+(1n+(0n)) _:
      ({==}, {==})
    case 1n+(1n+(1n+(0n))) _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(0n)))) _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(1n+(0n))))) _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(1n+(1n+(0n)))))) _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(0n))))))) _:
      ({==}, {==})
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(+m)))))))) h:
      K.ff(Spot.is(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(m))))))))), h)

def spot.has(j: Nat, +two: Nat, +id: Nat, h: Gc.Le(1n+j, 8n)) -> {A.Has(Ar.Rs(two, id), 1n, Ww.At(1n+j)) == True{} : Bool}:
  match j h:
    case 0n _:
      {==}
    case 1n+(0n) _:
      {==}
    case 1n+(1n+(0n)) _:
      {==}
    case 1n+(1n+(1n+(0n))) _:
      {==}
    case 1n+(1n+(1n+(1n+(0n)))) _:
      {==}
    case 1n+(1n+(1n+(1n+(1n+(0n))))) _:
      {==}
    case 1n+(1n+(1n+(1n+(1n+(1n+(0n)))))) _:
      {==}
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(0n))))))) _:
      {==}
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(+m)))))))) h:
      K.ff({A.Has(Ar.Rs(two, id), 1n, Ww.At(1n+1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(m)))))))))) == True{} : Bool}, h)

# What Leave.end asks
# -------------------

# what the record says: z in the bank b and y in the other one; lf: whether the bank b says that somebody left it, t: the other one
def Record(+bs: Mm.Buffers, +id: Nat, +b: Bool, +z: U32, +y: U32, +lf: Bool, +t: U32) -> Data:
  Gc.And(Gc.And(S.Note.is(bs, id, U32.add(2, Me.Bit(b)), z), S.Note.is(bs, id, U32.add(2, Me.Bit(Bool.not(b))), y)), Gc.And(S.Note.is(bs, id, U32.add(6, Me.Bit(b)), Me.Bit(lf)), S.Note.is(bs, id, U32.add(6, Me.Bit(Bool.not(b))), t)))

def cell(+two: Nat, +bs: Mm.Buffers, +id: Nat, +q: U32, +x: U32, +h: S.Note.is(bs, id, q, x), +g: {A.Has(Ar.Rs(two, id), 2n, q) == True{} : Bool}) -> V.Holds(2n, q, x, Ar.Rs(two, id), 0, bs):
  Tk.note(bs, two, 0n, id, q, x, h, g)

def Cells(+two: Nat, +bs: Mm.Buffers, +id: Nat, +b: Bool, +z: U32, +y: U32, +lf: Bool, +t: U32) -> Data:
  V.All([V.Cell{2n, 2, A.Num{Y.At0(b, z, y)}}, V.Cell{2n, 3, A.Num{Y.At0(Bool.not(b), z, y)}}, V.Cell{2n, 6, A.Num{Y.At0(b, Me.Bit(lf), t)}}, V.Cell{2n, 7, A.Num{Y.At0(Bool.not(b), Me.Bit(lf), t)}}], Ar.Rs(two, id), 0, bs)

def cells(b: Bool, +two: Nat, +bs: Mm.Buffers, +id: Nat, +z: U32, +y: U32, +lf: Bool, +t: U32, h: Record(bs, id, b, z, y, lf, t)) -> Cells(two, bs, id, b, z, y, lf, t):
  match b h:
    case True{} Tuple{Tuple{+a, +c}, Tuple{+d, +e}}:
      (cell(two, bs, id, 2, y, c, {==}), (cell(two, bs, id, 3, z, a, {==}), (cell(two, bs, id, 6, t, e, {==}), (cell(two, bs, id, 7, Me.Bit(lf), d, {==}), Unit{}))))
    case False{} Tuple{Tuple{+a, +c}, Tuple{+d, +e}}:
      (cell(two, bs, id, 2, z, a, {==}), (cell(two, bs, id, 3, y, c, {==}), (cell(two, bs, id, 6, Me.Bit(lf), d, {==}), (cell(two, bs, id, 7, t, e, {==}), Unit{}))))

def words(+two: Nat, +bs: Mm.Buffers, +id: Nat, +j: Nat, +b: Bool, +z: U32, +y: U32, +lf: Bool, +t: U32, +h8: Gc.Le(1n+j, 8n), +l17: S.Link.is(bs, two, 17, 4), +le: S.Link.is(bs, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +r: Record(bs, id, b, z, y, lf, t), a: Spot.is(j)) -> V.All(Y.Words(1n+j, b, 4, z, y, Me.Bit(lf), t), Y.Areas(Ar.Half(two), id), 0, bs):
  match a:
    case Tuple{+e, _}:
      (Ar.link(bs, two, id, 17, 4, l17, {==}), ((%Equal.sym(U32, A.Real(A.Ptr{2n, 0}, Ar.Rs(two, id)), S.Bytes(id), Tk.ptr(two, id)) : V.Holds(1n, Ww.At(1n+j), _, Ar.Rs(two, id), 0, bs); Ar.link(bs, two, id, Ww.At(1n+j), S.Bytes(id), (%e : S.Link.is(bs, two, _, S.Bytes(id)); le), spot.has(j, two, id, h8))), cells(b, two, bs, id, z, y, lf, t, r)))

def facts(+two: Nat, +id: Nat, +b: Bool, +p: U32, +k: Nat, +ea: U32, +n: Nat, +us: Xs(), +e: {U32.from_nat(k) == U32.from_nat(n) : U32}, h: L.Has.all(Am.Stay(two, b, p, k, 0, ea), us)) -> L.Has.all(V.Un(Y.Facts(0, b, n, 0), Y.Areas(Ar.Half(two), id)), us):
  match h:
    case Tuple{+me, Tuple{+ba, Tuple{+rl, Tuple{_, Tuple{_, Tuple{+bk, Tuple{+en, _}}}}}}}:
      (Kn.rel.sum(us, two, rl), (ba, (bk, ((%e : Bt.Vars.has(us, G.Ent(), _); en), (me, Unit{})))))

# how many lanes the last dispatch had
def wide.of(+two: Nat, +bs: Mm.Buffers, +q: U32, h: Hk.Is(bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), q))) -> Hp.Ex(U32, x => S.Link.is(bs, two, q, x)):
  (Hk.val(bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), q)), h)

def wide(b: Bool, +two: Nat, +bs: Mm.Buffers, +lo: Hk.Long(two, bs)) -> Hp.Ex(U32, x => S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), x)):
  match b:
    case True{}:
      wide.of(two, bs, U32.add(G.At.width(), 1), Hk.link.is(two, bs, 83n, {==}, lo))
    case False{}:
      wide.of(two, bs, U32.add(G.At.width(), 0), Hk.link.is(two, bs, 82n, {==}, lo))

def width(+two: Nat, +b: Bool, +p: U32, +k: Nat, +ea: U32, +us: Xs(), +bs: Mm.Buffers, +x: U32, +l: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), x), h: L.Has.all(Am.Stay(two, b, p, k, 0, ea), us)) -> {V.Num(Y.Lanes(), 0, us, bs) == Some{x} : Maybe<&2, U32>}:
  match h:
    case Tuple{+me, Tuple{+ba, Tuple{+rl, Tuple{_, Tuple{_, Tuple{+bk, _}}}}}}:
      De.said(Ar.Half(two), G.At.width(), b, 0, us, bs, 0, x, ba, Kn.rel.sum(us, two, rl), bk, Lc.said(two, b, bs, G.At.width(), x, l))

def one(j: Nat) -> L.Yes(Nat.is_le(1n, 1n+j)):
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

# LEMMA. j: the entries before the last one
def asks(+two: Nat, +id: Nat, +b: Bool, +p: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +us: Xs(), +bs: Mm.Buffers, +j: Nat, +h: Y.Heard, +x: U32, +y: U32, +lf: Bool, +t: U32, +h8: Gc.Le(1n+j, 8n), +e: {U32.from_nat(k) == U32.from_nat(1n+j) : U32}, +l17: S.Link.is(bs, two, 17, 4), +le: S.Link.is(bs, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +r: Record(bs, id, b, Y.Heard.word(h), y, lf, t), +wi: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), x),
    rd: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, 1n+j, b, h, 0, x, lf, y, t):
  match rd:
    case Tuple{+ro, Tuple{+st, _}}:
      ((one(j), h8), (width(two, b, p, k, ea, us, bs, x, wi, st), (ro, (facts(two, id, b, p, k, ea, 1n+j, us, e, st), words(two, bs, id, j, b, Y.Heard.word(h), y, lf, t, h8, l17, le, r, spot.is(j, h8))))))

# What it keeps
# -------------

# z: one more record, which is not the record that it waited for
def Fine(+two: Nat, +id: Nat, +z: Nat) -> Data:
  A.Areas.fine(Ww.Rs4(Ar.Half(two), id, z))

# the run of Leave.end
def Did(+two: Nat, +id: Nat, +b: Bool, +n: Nat, +h: Y.Heard, +x: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: V.Facts(), +ps: V.Cells()) -> Data:
  Gc.And({Y.After(n, b, h, 0, x, lf, 4, y, t) == R.State{fs, ps} : R.State}, {T.Code(G.Leave.end(), 0, us, bs) == Some{Me.St{L.Puts(V.Un(fs, Y.Areas(Ar.Half(two), id)), us), cs}} : End()})

def kept(+two: Nat, +id: Nat, +b: Bool, +n: Nat, +h: Y.Heard, +x: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: V.Facts(), +ps: V.Cells(), +i: U32, +q: U32, +fi: A.Areas.fine(Y.Areas(Ar.Half(two), id)), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, n, b, h, 0, x, lf, y, t),
    +mi: R.Miss(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(Ar.Half(two), id), 0, i, q), d: Did(two, id, b, n, h, x, y, lf, t, us, bs, cs, fs, ps)) -> C.Kept(bs, cs, i, q):
  match d:
    case Tuple{+e, +run}:
      Lf.stays(us, bs, cs, Ar.Half(two), id, 0, 0, n, b, h, 0, x, lf, y, t, fs, ps, i, q, e, fi, a, run, mi)

def link(+two: Nat, +id: Nat, +z: Nat, +b: Bool, +n: Nat, +h: Y.Heard, +x: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: V.Facts(), +ps: V.Cells(), +q: U32, +v: U32, +f4: Fine(two, id, z), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, n, b, h, 0, x, lf, y, t), +hn: {A.Has(Ww.Rs4(Ar.Half(two), id, z), 1n, Ww.At(n)) == True{} : Bool}, +hq: {A.Has(Ww.Rs4(Ar.Half(two), id, z), 1n, q) == True{} : Bool}, +g3: {A.Has(Ar.Rs(two, id), 1n, q) == True{} : Bool},
    +g2: {A.Has(Ln.Areas(Ln.Halves(two)), 1n, q) == True{} : Bool}, +e17: {V.Same(1n, 17, 1n, q) == False{} : Bool}, +en: {U32.is_eq(Ww.At(n), q) == False{} : Bool}, +d: Did(two, id, b, n, h, x, y, lf, t, us, bs, cs, fs, ps), +l: S.Link.is(bs, two, q, v)) -> S.Link.is(cs, two, q, v):
  Wn.back(cs, two, id, q, v, g2, Ww.on(Ar.Rs(two, id), 0, 1n, q, v, bs, cs, kept(two, id, b, n, h, x, y, lf, t, us, bs, cs, fs, ps, A.Buf(Ww.Rs4(Ar.Half(two), id, z), 1n), A.Addr(Ww.Rs4(Ar.Half(two), id, z), 0, 1n, q), Ww.fine.y(Ar.Half(two), id, z, f4), a, Lf.off.link(Ar.Half(two), id, z, 0, n, b, h, lf, y, t, q, f4, hn, hq, e17, en), d), Ar.link(bs, two, id, q, v, l, g3)))

def note.of(+two: Nat, +z: Nat, +q: U32, +v: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, k: C.Kept(bs, cs, A.Buf(Ar.Rs(two, z), 2n), A.Addr(Ar.Rs(two, z), 0, 2n, q)), +g: {A.Has(Ar.Rs(two, z), 2n, q) == True{} : Bool}, +l: S.Note.is(bs, z, q, v)) -> Gc.And(S.Note.is(cs, z, q, v), {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}):
  match k:
    case Tuple{+e, +s}:
      (Ec.noted(cs, two, 0n, z, q, v, Ww.on(Ar.Rs(two, z), 0, 2n, q, v, bs, cs, (e, s), Tk.note(bs, two, 0n, z, q, v, l, g))), s)

def note(+two: Nat, +id: Nat, +z: Nat, +b: Bool, +n: Nat, +h: Y.Heard, +x: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: V.Facts(), +ps: V.Cells(), +q: U32, +v: U32, +f4: Fine(two, id, z), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, n, b, h, 0, x, lf, y, t), +hn: {A.Has(Ww.Rs4(Ar.Half(two), id, z), 1n, Ww.At(n)) == True{} : Bool}, +hq: {A.Has(Ww.Rs4(Ar.Half(two), id, z), 3n, q) == True{} : Bool}, +g: {A.Has(Ar.Rs(two, z), 2n, q) == True{} : Bool},
    +d: Did(two, id, b, n, h, x, y, lf, t, us, bs, cs, fs, ps), +l: S.Note.is(bs, z, q, v)) -> Gc.And(S.Note.is(cs, z, q, v), {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}):
  note.of(two, z, q, v, bs, cs, kept(two, id, b, n, h, x, y, lf, t, us, bs, cs, fs, ps, A.Buf(Ww.Rs4(Ar.Half(two), id, z), 3n), A.Addr(Ww.Rs4(Ar.Half(two), id, z), 0, 3n, q), Ww.fine.y(Ar.Half(two), id, z, f4), a, Lf.off.record(Ar.Half(two), id, z, 0, n, b, h, lf, y, t, q, f4, hn, hq), d), g, l)

# a word of the start of the room
def reg(+two: Nat, +id: Nat, +z: Nat, +b: Bool, +n: Nat, +h: Y.Heard, +x: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: V.Facts(), +ps: V.Cells(), +q: U32, +f4: Fine(two, id, z), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, n, b, h, 0, x, lf, y, t), +hn: {A.Has(Ww.Rs4(Ar.Half(two), id, z), 1n, Ww.At(n)) == True{} : Bool}, +hq: {A.Has(Ww.Rs4(Ar.Half(two), id, z), 0n, q) == True{} : Bool},
    +eq: {A.Addr(Ww.Rs4(Ar.Half(two), id, z), 0, 0n, q) == q : U32}, +d: Did(two, id, b, n, h, x, y, lf, t, us, bs, cs, fs, ps)) -> C.Kept(bs, cs, 0, q):
  +rs = Ww.Rs4(Ar.Half(two), id, z)
  %eq : C.Kept(bs, cs, 0, _)
  kept(two, id, b, n, h, x, y, lf, t, us, bs, cs, fs, ps, 0, A.Addr(rs, 0, 0n, q), Ww.fine.y(Ar.Half(two), id, z, f4), a, (R.apart(rs, 0, 1n, 17, 0n, q, f4, {==}, hq, {==}), (R.apart(rs, 0, 1n, Ww.At(n), 0n, q, f4, hn, hq, {==}), ({==}, ({==}, ({==}, ({==}, Unit{})))))), d)

# the third buffer
def third(+two: Nat, +id: Nat, +b: Bool, +n: Nat, +h: Y.Heard, +x: U32, +y: U32, +lf: Bool, +t: U32, +us: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: V.Facts(), +ps: V.Cells(), +fi: A.Areas.fine(Y.Areas(Ar.Half(two), id)), +a: Lf.Asks(us, bs, Ar.Half(two), id, 0, 0, n, b, h, 0, x, lf, y, t), +d: Did(two, id, b, n, h, x, y, lf, t, us, bs, cs, fs, ps)) -> C.Kept(bs, cs, 2, 0):
  kept(two, id, b, n, h, x, y, lf, t, us, bs, cs, fs, ps, 2, 0, fi, a, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), d)
