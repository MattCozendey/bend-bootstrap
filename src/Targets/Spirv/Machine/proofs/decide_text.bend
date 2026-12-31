import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./operand.bend as O
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
# Which results are there
# =======================
#
# Two loops of Group.decide of ../group.bend. The first one looks at the records of all entries that others have taken, and keeps a bit for each one with a result (Heard). The second one says whether the frame of such an
# entry is on top already, so that the lane goes on there first (Lates). The areas: 0 the machine; 1 the links.

# r: the record of an entry, or 0. p: its phase. v: what the record says in the bank of this dispatch
type Seen is Data:
  Seen{r: U32, p: U32, v: U32}

def Words(+r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32) -> V.Cells():
  [V.Cell{1n, 64, A.Num{r0}}, V.Cell{1n, 65, A.Num{p0}}, V.Cell{1n, 66, A.Num{r1}}, V.Cell{1n, 67, A.Num{p1}}, V.Cell{1n, 68, A.Num{r2}}, V.Cell{1n, 69, A.Num{p2}}, V.Cell{1n, 70, A.Num{r3}}, V.Cell{1n, 71, A.Num{p3}}, V.Cell{1n, 72, A.Num{r4}}, V.Cell{1n, 73, A.Num{p4}}, V.Cell{1n, 74, A.Num{r5}}, V.Cell{1n, 75, A.Num{p5}}, V.Cell{1n, 76, A.Num{r6}}, V.Cell{1n, 77, A.Num{p6}}, V.Cell{1n, 78, A.Num{r7}}, V.Cell{1n, 79, A.Num{p7}}]

def Areas(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

# fc: the entries before it are taken. rd: a bit for each entry with a result, until now
def Facts(+s: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Ready(), A.Num{rd}}, V.Fact{G.Late.var(), A.Num{lt}}]

# the entry i is taken by another lane: it has a record, and is not the own work (3)
def Taken(+i: U32, +fc: U32, +r: U32, +p: U32) -> Bool:
  U32.is_lt(i, fc) && (U32.is_ne(r, 0) && U32.is_ne(p, 3))

def Bit(i: Nat) -> U32:
  U32.shln(1, i)

# 2: there is a value
def One(+i: Nat, +fc: U32, x: Seen, +rd: U32) -> U32:
  match x:
    case Seen{+r, +p, +v}:
      Bool.pick(U32, Taken(U32.from_nat(i), fc, r, p) && U32.is_eq(v, 2), U32.or(rd, Bit(i)), rd)

# after the first n entries of xs, from the entry i on
def Readies(n: Nat, +i: Nat, xs: List<&2, Seen>, +fc: U32, +rd: U32) -> U32:
  match n xs:
    case 1n+k Con{x, rest}:
      Readies(k, 1n+i, rest, fc, One(i, fc, x, rd))
    case _ _:
      rd

# the entry i has a result, and its frame is on top (2)
def Late(+i: Nat, +fc: U32, x: Seen, +rd: U32, +lt: U32) -> U32:
  match x:
    case Seen{_, +p, _}:
      Bool.pick(U32, U32.is_lt(U32.from_nat(i), fc) && (U32.is_eq(p, 2) && U32.is_ne(U32.and(O.Right(rd, i), 1), 0)), 1, lt)

def Lates(n: Nat, +i: Nat, xs: List<&2, Seen>, +fc: U32, +rd: U32, +lt: U32) -> U32:
  match n xs:
    case 1n+k Con{x, rest}:
      Lates(k, 1n+i, rest, fc, rd, Late(i, fc, x, rd, lt))
    case _ _:
      lt

# the record of a taken entry says v in the bank b. Of an entry that is not taken it is not read
def Told(+bs: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat, +r: U32, +p: U32, +v: U32) -> Data:
  Gc.Alt({Taken(U32.from_nat(i), fc, r, p) == False{} : Bool}, {Me.Read(bs, 1, U32.add(O.Right(r, 2n), U32.add(2, Me.Bit(b)))) == Some{v} : Maybe<&2, U32>})

def Loop.heard() -> Sh.Code:
  G.Each(~(i => G.Heard(i)), G.Entries(), 0)

# STATEMENTS. THE RESULTS. d: what comes after it
def Hears() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+fc: U32 -> @+rd: U32 -> @+lt: U32 -> @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 -> @+v0: U32 -> @+v1: U32 -> @+v2: U32 -> @+v3: U32 -> @+v4: U32 -> @+v5: U32 -> @+v6: U32 -> @+v7: U32 -> @+d: Sh.Code -> Told(bs, b, fc, 0n, r0, p0, v0) -> Told(bs, b, fc, 1n, r1, p1, v1) -> Told(bs, b, fc, 2n, r2, p2, v2) -> Told(bs, b, fc, 3n, r3, p3, v3) -> Told(bs, b, fc, 4n, r4, p4, v4) -> Told(bs, b, fc, 5n, r5, p5, v5) -> Told(bs, b, fc, 6n, r6, p6, v6) -> Told(bs, b, fc, 7n, r7, p7, v7) ->
    A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b, fc, rd, lt), Areas(links)), vs) -> V.All(Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Areas(links), s, bs) ->
      {T.Code(G.Seq(Loop.heard(), d), n, vs, bs) == T.Code(d, n, Me.With(U32, vs, G.Ready(), 0, Readies(8n, 0n, [Seen{r0, p0, v0}, Seen{r1, p1, v1}, Seen{r2, p2, v2}, Seen{r3, p3, v3}, Seen{r4, p4, v4}, Seen{r5, p5, v5}, Seen{r6, p6, v6}, Seen{r7, p7, v7}], fc, rd)), bs) : Maybe<&2, Me.St>}

# THE FRAMES IN TIME
def Finds() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+fc: U32 -> @+rd: U32 -> @+lt: U32 -> @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 -> @+v0: U32 -> @+v1: U32 -> @+v2: U32 -> @+v3: U32 -> @+v4: U32 -> @+v5: U32 -> @+v6: U32 -> @+v7: U32 -> @+d: Sh.Code ->
    A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b, fc, rd, lt), Areas(links)), vs) -> V.All(Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Areas(links), s, bs) ->
      {T.Code(G.Seq(G.Lates(), d), n, vs, bs) == T.Code(d, n, Me.With(U32, vs, G.Late.var(), 0, Lates(8n, 0n, [Seen{r0, p0, v0}, Seen{r1, p1, v1}, Seen{r2, p2, v2}, Seen{r3, p3, v3}, Seen{r4, p4, v4}, Seen{r5, p5, v5}, Seen{r6, p6, v6}, Seen{r7, p7, v7}], fc, rd, lt)), bs) : Maybe<&2, Me.St>}
