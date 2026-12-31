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
import ./decide_text.bend as D
import ./top_text.bend as To
# What a lane does in a dispatch, by what it read
# ================================================
#
# Group.decide of ../group.bend as three parts: what the results say (Met), then the start of the first lane (./owner_start_text.bend) or where the cells of a helper start, then the start of the work (Work.start), and at
# the end, for a lane that runs, what the last entry is (./top_text.bend).

# the word i of the first lane in the bank b: the links of the first lane are those of this one, in its slice
def Said(+links: Nat, +i: U32, +b: Bool) -> U32:
  U32.add(A.First(D.Areas(links), 1n), U32.add(i, Me.Bit(b)))

# en: the entries. f: the free lanes, as the first lane said. rv: a bit for each entry with a result
def Met(+vs: List<&2, U32>, +en: U32, +f: U32, +rv: U32) -> List<&2, U32>:
  Me.With(U32, Me.With(U32, Me.With(U32, Me.With(U32, vs, G.Stage(), 0, 0), G.Allowed(), 0, f), G.Aged(), 0, en), G.Ready(), 0, rv)

# where the piece of a helper starts, in bytes. p: the word of the pieces. pc: the pages of a piece
def Low(+p: U32, +me: U32, +pc: U32) -> U32:
  O.Left(U32.add(U32.and(p, 65535), U32.mul(U32.sub(me, 1), pc)), 16n)

def Last() -> Sh.Code:
  G.When(Ma.And(Ma.Eq(G.V(G.Stage()), G.K(0)), Ma.And(G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0)))), G.Seq(G.When(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.Let(G.Flat(), Ma.Ne(Sh.Exp.at{2, G.K(0)}, G.K(0)), G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.new())), Ma.Let(G.Late.var(), G.K(2), Ma.End())))), G.Seq(G.Lates(), G.Top())))

def Rest() -> Sh.Code:
  G.Seq(G.Work.start(), Last())

# whether the lane has a turn in this dispatch: it does not wait, it runs, and its memory is there
def Busy(+st: U32, +ru: Bool, +sa: U32) -> Bool:
  U32.is_eq(st, 0) && (ru && U32.is_ne(sa, 0))

# whether there are flat arrays, and whether the frame of an entry with a result is on top
def Known(+vs: List<&2, U32>, +fv: U32, +lv: U32) -> List<&2, U32>:
  Me.With(U32, Me.With(U32, vs, G.Flat(), 0, fv), G.Late.var(), 0, lv)

# STATEMENTS. THE START OF A HELPER. me: the lane. p: the word of the pieces
def Helper() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+fc: U32 -> @+rd: U32 -> @+lt: U32 -> @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 -> @+v0: U32 -> @+v1: U32 -> @+v2: U32 -> @+v3: U32 -> @+v4: U32 -> @+v5: U32 -> @+v6: U32 -> @+v7: U32 -> @+en: U32 -> @+me: U32 -> @+pc: U32 -> @+f: U32 -> @+p: U32 -> {U32.is_ne(me, 0) == True{} : Bool} -> {Me.Read(bs, 0, Said(links, G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>} -> D.Told(bs, b, fc, 0n, r0, p0, v0) -> D.Told(bs, b, fc, 1n, r1, p1, v1) -> D.Told(bs, b, fc, 2n, r2, p2, v2) -> D.Told(bs, b, fc, 3n, r3, p3, v3) -> D.Told(bs, b, fc, 4n, r4, p4, v4) -> D.Told(bs, b, fc, 5n, r5, p5, v5) -> D.Told(bs, b, fc, 6n, r6, p6, v6) -> D.Told(bs, b, fc, 7n, r7, p7, v7) -> {Me.Read(bs, 0, Said(links, G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>} -> A.Areas.fine(D.Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), vs) -> V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(links), s, bs) ->
    {Me.Code.run(G.Group.slice(G.Group.decide()), n, 0, 0, vs, bs) == T.Code(Rest(), n, Me.With(U32, Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), G.Lo(), 0, Low(p, me, pc)), bs) : Maybe<&2, Me.St>}

# OF THE FIRST LANE
def Owner() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+fc: U32 -> @+rd: U32 -> @+lt: U32 -> @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 -> @+v0: U32 -> @+v1: U32 -> @+v2: U32 -> @+v3: U32 -> @+v4: U32 -> @+v5: U32 -> @+v6: U32 -> @+v7: U32 -> @+en: U32 -> @+me: U32 -> @+pc: U32 -> @+f: U32 -> {me == 0 : U32} -> D.Told(bs, b, fc, 0n, r0, p0, v0) -> D.Told(bs, b, fc, 1n, r1, p1, v1) -> D.Told(bs, b, fc, 2n, r2, p2, v2) -> D.Told(bs, b, fc, 3n, r3, p3, v3) -> D.Told(bs, b, fc, 4n, r4, p4, v4) -> D.Told(bs, b, fc, 5n, r5, p5, v5) -> D.Told(bs, b, fc, 6n, r6, p6, v6) -> D.Told(bs, b, fc, 7n, r7, p7, v7) -> {Me.Read(bs, 0, Said(links, G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>} -> A.Areas.fine(D.Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), vs) -> V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(links), s, bs) ->
    {Me.Code.run(G.Group.slice(G.Group.decide()), n, 0, 0, vs, bs) == T.Goes(T.Code(G.Owner.start(), n, Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), bs), Rest(), n) : Maybe<&2, Me.St>}

# THE END. A lane with no turn does nothing more
def Idle() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+fc: U32 -> @+rd: U32 -> @+lt: U32 -> @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 -> @+v0: U32 -> @+v1: U32 -> @+v2: U32 -> @+v3: U32 -> @+v4: U32 -> @+v5: U32 -> @+v6: U32 -> @+v7: U32 -> @+st: U32 -> @+ru: Bool -> @+me: U32 -> @+sa: U32 -> @+fl: U32 -> @+x: U32 -> @+md: U32 -> {Busy(st, ru, sa) == False{} : Bool} -> A.Areas.fine(D.Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, D.Areas(links)), vs) -> V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, D.Areas(links), s, bs) -> {T.Code(Last(), n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}

# x: the first word of the flat arrays; only the first lane reads it. md: its mode. While it is Mode.new the lane has to look which forks are there (2), unless a frame with a result is on top already
def Turn() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+fc: U32 -> @+rd: U32 -> @+lt: U32 -> @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 -> @+v0: U32 -> @+v1: U32 -> @+v2: U32 -> @+v3: U32 -> @+v4: U32 -> @+v5: U32 -> @+v6: U32 -> @+v7: U32 -> @+st: U32 -> @+ru: Bool -> @+me: U32 -> @+sa: U32 -> @+fl: U32 -> @+x: U32 -> @+md: U32 -> {Busy(st, ru, sa) == True{} : Bool} -> Gc.Alt({U32.is_eq(me, 0) == False{} : Bool}, {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}) -> A.Areas.fine(D.Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, D.Areas(links)), vs) -> V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, D.Areas(links), s, bs) -> {T.Code(Last(), n, vs, bs) == T.Code(G.Top(), n, Known(vs, Bool.pick(U32, U32.is_eq(me, 0), Me.Bit(U32.is_ne(x, 0)), fl), D.Lates(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt))), bs) : Maybe<&2, Me.St>}

# AND WHAT THE LAST ENTRY IS. k: the entries. a: where the watched frames are. i and j: any other word
def Ends() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+fc: U32 -> @+rd: U32 -> @+lt: U32 -> @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 -> @+v0: U32 -> @+v1: U32 -> @+v2: U32 -> @+v3: U32 -> @+v4: U32 -> @+v5: U32 -> @+v6: U32 -> @+v7: U32 -> @+st: U32 -> @+ru: Bool -> @+me: U32 -> @+sa: U32 -> @+fl: U32 -> @+x: U32 -> @+md: U32 -> @+ag: U32 -> @+rp: U32 -> @+sp: U32 -> @+k: Nat -> @+a: Nat -> @+o0: U32 -> @+o1: U32 -> @+w: A.Val -> @+ph: A.Val -> @+i: U32 -> @+j: U32 -> {Busy(st, ru, sa) == True{} : Bool} -> {Nat.is_lt(k, 9n) == True{} : Bool} -> Gc.Alt({U32.is_eq(me, 0) == False{} : Bool}, {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}) -> A.Areas.fine(D.Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, D.Areas(links)), vs) -> V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, D.Areas(links), s, bs) -> A.Areas.fine(To.Areas(links, a)) -> L.Has.all(V.Un(To.Facts(s, k, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), vs) -> V.All(To.Words(k, o0, o1, w, ph), To.Areas(links, a), s, bs) -> R.Miss(To.Words(k, o0, o1, w, ph), To.Areas(links, a), s, i, j) ->
    R.Ends(T.Code(Last(), n, vs, bs), To.Topped(k, me, md, ag, fc, rp, sp, rd, w, ph), Known(vs, Bool.pick(U32, U32.is_eq(me, 0), Me.Bit(U32.is_ne(x, 0)), fl), D.Lates(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt))), To.Facts(s, k, me, md, ag, fc, rp, sp, rd), bs, To.Areas(links, a), s, i, j)
