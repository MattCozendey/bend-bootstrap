import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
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
import ./board_text.bend as Bt
import ./cells.bend as C
import ./still.bend as St
import ./leave_end.bend as Le
import ./decide.bend as De
import ./top.bend as To2
import ./decides_text.bend as Y

# Group.decide, part by part
# ==========================

# s: where the slice starts, h: where the links do in it
def spot(+s: U32, +h: U32, +i: U32) -> {U32.add(s, U32.add(h, U32.sub(i, s))) == U32.add(h, i) : U32}:
  %Equal.sym(U32, U32.add(s, U32.add(h, U32.sub(i, s))), U32.add(h, U32.add(s, U32.sub(i, s))), Gr.swap(h, s, U32.sub(i, s))) : {_ == U32.add(h, i) : U32}
  %Equal.sym(U32, U32.add(s, U32.sub(i, s)), U32.add(U32.sub(i, s), s), Gr.comm(s, U32.sub(i, s))) : {U32.add(h, _) == U32.add(h, i) : U32}
  %Equal.sym(U32, U32.add(U32.sub(i, s), s), i, Gr.back(i, s)) : {U32.add(h, _) == U32.add(h, i) : U32}
  {==}

# a word of the first lane
def first(+e: Sh.Exp, +n: U32, +ws: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +h: U32, +i: U32, +hb: Bt.Vars.has(ws, G.Base(), s), +hr: Bt.Vars.has(ws, G.Rel(), h), he: {V.Num(e, n, ws, bs) == Some{i} : Maybe<&2, U32>}) -> {V.Num(G.First(e), n, ws, bs) == Me.Read(bs, 0, U32.add(h, i)) : Maybe<&2, U32>}:
  %spot(s, h, i) : {V.Num(G.First(e), n, ws, bs) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  St.word(Ma.Add(G.V(G.Rel()), Ma.Sub(e, G.V(G.Base()))), n, ws, bs, s, U32.add(h, U32.sub(i, s)), hb,
    St.two(Sh.Bin.add{}, G.V(G.Rel()), Ma.Sub(e, G.V(G.Base())), n, ws, bs, h, U32.sub(i, s), hr, St.two(Sh.Bin.sub{}, e, G.V(G.Base()), n, ws, bs, i, s, he, hb)))

# a word that the first lane has for each bank
def said(+links: Nat, +q: U32, +b: Bool, +n: U32, +ws: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +x: U32, +hb: Bt.Vars.has(ws, G.Base(), s), +hr: Bt.Vars.has(ws, G.Rel(), U32.add(A.First(D.Areas(links), 1n), 0)), +hk: Bt.Vars.has(ws, G.Bank(), Me.Bit(b)), h: {Me.Read(bs, 0, Y.Said(links, q, b)) == Some{x} : Maybe<&2, U32>}) ->
    {V.Num(G.First(Ma.Add(G.K(q), G.V(G.Bank()))), n, ws, bs) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, V.Num(G.First(Ma.Add(G.K(q), G.V(G.Bank()))), n, ws, bs), Me.Read(bs, 0, Y.Said(links, q, b)), Some{x},
    first(Ma.Add(G.K(q), G.V(G.Bank())), n, ws, bs, s, A.First(D.Areas(links), 1n), U32.add(q, Me.Bit(b)), hb, (%Gr.zero(A.First(D.Areas(links), 1n)) : Bt.Vars.has(ws, G.Rel(), _); hr),
      St.two(Sh.Bin.add{}, G.K(q), G.V(G.Bank()), n, ws, bs, q, Me.Bit(b), {==}, hk)), h)

# where the cells of this lane start, or the start of the first lane
def Lows() -> Sh.Code:
  Ma.Let(G.Lo(), Ma.Shl(Ma.Add(Ma.And(G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank()))), G.K(65535)), Ma.Mul(Ma.Sub(G.V(G.Me()), G.K(1)), G.V(G.Piece()))), 16), Ma.End())

def Pick() -> Sh.Code:
  G.Seq(Sh.Code.if{G.V(G.Me()), Lows(), G.Owner.start(), Ma.End()}, Y.Rest())

def whole() -> {G.Group.decide() == Ma.Let(G.Stage(), G.K(0), Ma.Let(G.Allowed(), G.First(Ma.Add(G.K(G.At.free.said()), G.V(G.Bank()))), Ma.Let(G.Aged(), G.V(G.Ent()), G.Seq(D.Loop.heard(), Pick())))) : Sh.Code}:
  {==}

def sets(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +ws: List<&2, U32>, +bs: Mm.Buffers, +x: U32, he: {V.Num(e, n, ws, bs) == Some{x} : Maybe<&2, U32>}) -> {T.Code(Ma.Let(i, e, d), n, ws, bs) == T.Code(d, n, Me.With(U32, ws, i, 0, x), bs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, V.Num(e, n, ws, bs), Some{x}, he) : {Maybe.bind(&2, U32, Me.St, _, y => T.Code(d, n, Me.With(U32, ws, i, 0, y), bs)) == T.Code(d, n, Me.With(U32, ws, i, 0, x), bs) : Maybe<&2, Me.St>}
  {==}

# fewer of them
def kd(+vs: List<&2, U32>, +links: Nat, +s: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +en: U32, +me: U32, +pc: U32, h: L.Has.all(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), vs)) -> L.Has.all(V.Un(D.Facts(s, b, fc, rd, lt), D.Areas(links)), vs):
  match h:
    case (_, (_, (_, d))):
      d

def head(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +en: U32, +me: U32, +pc: U32, +f: U32, +h0: D.Told(bs, b, fc, 0n, r0, p0, v0), +h1: D.Told(bs, b, fc, 1n, r1, p1, v1), +h2: D.Told(bs, b, fc, 2n, r2, p2, v2), +h3: D.Told(bs, b, fc, 3n, r3, p3, v3), +h4: D.Told(bs, b, fc, 4n, r4, p4, v4), +h5: D.Told(bs, b, fc, 5n, r5, p5, v5), +h6: D.Told(bs, b, fc, 6n, r6, p6, v6), +h7: D.Told(bs, b, fc, 7n, r7, p7, v7), +hf: {Me.Read(bs, 0, Y.Said(links, G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +fi: A.Areas.fine(D.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), vs), +al: V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(links), s, bs)) -> {T.Code(G.Group.decide(), n, vs, bs) == T.Code(Pick(), n, Y.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), bs) : Maybe<&2, Me.St>}:
  +k0 = {L.keep(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), [L.Known{G.Stage(), 0}], [G.Stage()], vs, r, {==}, {==}, ha, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))) : L.Has.all(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), Me.With(U32, vs, G.Stage(), 0, 0))}
  +k1 = {L.keep(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), [L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}], [G.Stage(), G.Allowed()], vs, r, {==}, {==}, ha, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))) : L.Has.all(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), Me.With(U32, Me.With(U32, vs, G.Stage(), 0, 0), G.Allowed(), 0, f))}
  +k2 = {L.keep(V.Un(D.Facts(s, b, fc, rd, lt), D.Areas(links)), [L.Known{G.Aged(), en}, L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}], [G.Stage(), G.Allowed(), G.Aged()], vs, r, {==}, {==}, kd(vs, links, s, b, fc, rd, lt, en, me, pc, ha), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))) : L.Has.all(V.Un(D.Facts(s, b, fc, rd, lt), D.Areas(links)), L.Puts([L.Known{G.Aged(), en}, L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}], vs))}
  Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.decide(), n, vs, bs), T.Code(Ma.Let(G.Allowed(), G.First(Ma.Add(G.K(G.At.free.said()), G.V(G.Bank()))), Ma.Let(G.Aged(), G.V(G.Ent()), G.Seq(D.Loop.heard(), Pick()))), n, Me.With(U32, vs, G.Stage(), 0, 0), bs), T.Code(Pick(), n, Y.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), bs), {==},
    Equal.trans(Maybe<&2, Me.St>, T.Code(Ma.Let(G.Allowed(), G.First(Ma.Add(G.K(G.At.free.said()), G.V(G.Bank()))), Ma.Let(G.Aged(), G.V(G.Ent()), G.Seq(D.Loop.heard(), Pick()))), n, Me.With(U32, vs, G.Stage(), 0, 0), bs), T.Code(G.Seq(D.Loop.heard(), Pick()), n, L.Puts([L.Known{G.Aged(), en}, L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}], vs), bs), T.Code(Pick(), n, Y.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), bs),
      Equal.trans(Maybe<&2, Me.St>, T.Code(Ma.Let(G.Allowed(), G.First(Ma.Add(G.K(G.At.free.said()), G.V(G.Bank()))), Ma.Let(G.Aged(), G.V(G.Ent()), G.Seq(D.Loop.heard(), Pick()))), n, Me.With(U32, vs, G.Stage(), 0, 0), bs), T.Code(Ma.Let(G.Aged(), G.V(G.Ent()), G.Seq(D.Loop.heard(), Pick())), n, Me.With(U32, Me.With(U32, vs, G.Stage(), 0, 0), G.Allowed(), 0, f), bs), T.Code(G.Seq(D.Loop.heard(), Pick()), n, L.Puts([L.Known{G.Aged(), en}, L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}], vs), bs),
        sets(G.Allowed(), G.First(Ma.Add(G.K(G.At.free.said()), G.V(G.Bank()))), Ma.Let(G.Aged(), G.V(G.Ent()), G.Seq(D.Loop.heard(), Pick())), n, Me.With(U32, vs, G.Stage(), 0, 0), bs, f, said(links, G.At.free.said(), b, n, Me.With(U32, vs, G.Stage(), 0, 0), bs, s, f, V.known(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, Me.With(U32, vs, G.Stage(), 0, 0), G.Base(), A.Num{s}, D.Areas(links), k0, {==}), V.known(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, Me.With(U32, vs, G.Stage(), 0, 0), G.Rel(), A.Wrd{1n, 0}, D.Areas(links), k0, {==}), V.known(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, Me.With(U32, vs, G.Stage(), 0, 0), G.Bank(), A.Num{Me.Bit(b)}, D.Areas(links), k0, {==}), hf)),
        sets(G.Aged(), G.V(G.Ent()), G.Seq(D.Loop.heard(), Pick()), n, Me.With(U32, Me.With(U32, vs, G.Stage(), 0, 0), G.Allowed(), 0, f), bs, en, V.known(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, Me.With(U32, Me.With(U32, vs, G.Stage(), 0, 0), G.Allowed(), 0, f), G.Ent(), A.Num{en}, D.Areas(links), k1, {==}))),
      De.hears()(L.Puts([L.Known{G.Aged(), en}, L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}], vs))(bs)(links)(s)(n)(b)(fc)(rd)(lt)(r0)(p0)(r1)(p1)(r2)(p2)(r3)(p3)(r4)(p4)(r5)(p5)(r6)(p6)(r7)(p7)(v0)(v1)(v2)(v3)(v4)(v5)(v6)(v7)(Pick())(h0)(h1)(h2)(h3)(h4)(h5)(h6)(h7)(fi)(L.room.puts([L.Known{G.Aged(), en}, L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}], vs, r))(k2)(al)))

def mine(+vs: List<&2, U32>, +links: Nat, +s: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +en: U32, +me: U32, +pc: U32, h: L.Has.all(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), vs)) -> L.Has.all(V.Un([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], D.Areas(links)), vs):
  match h:
    case (_, (+a, (+c, (+d, (+e, (+f, _)))))):
      (a, (c, (d, (e, (f, Unit{})))))

def kept(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +en: U32, +me: U32, +pc: U32, +f: U32, +r: L.Room(vs), +ha: L.Has.all(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), vs)) -> L.Has.all(V.Un([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], D.Areas(links)), Y.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd))):
  L.keep(V.Un([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], D.Areas(links)), [L.Known{G.Ready(), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)}, L.Known{G.Aged(), en}, L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}], [G.Ready(), G.Aged(), G.Allowed(), G.Stage()], vs, r, {==}, {==}, mine(vs, links, s, b, fc, rd, lt, en, me, pc, ha), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

def low(+links: Nat, +s: U32, +n: U32, +b: Bool, +me: U32, +pc: U32, +p: U32, +ws: List<&2, U32>, +bs: Mm.Buffers, +k: L.Has.all(V.Un([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], D.Areas(links)), ws), +hp: {Me.Read(bs, 0, Y.Said(links, G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}) -> {T.Code(Lows(), n, ws, bs) == Some{Me.St{Me.With(U32, ws, G.Lo(), 0, Y.Low(p, me, pc)), bs}} : Maybe<&2, Me.St>}:
  +e1 = Ma.And(G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank()))), G.K(65535))
  +e2 = Ma.Mul(Ma.Sub(G.V(G.Me()), G.K(1)), G.V(G.Piece()))
  sets(G.Lo(), Ma.Shl(Ma.Add(e1, e2), 16), Ma.End(), n, ws, bs, Y.Low(p, me, pc),
    St.two(Sh.Bin.shl{}, Ma.Add(e1, e2), G.K(16), n, ws, bs, U32.add(U32.and(p, 65535), U32.mul(U32.sub(me, 1), pc)), 16,
      St.two(Sh.Bin.add{}, e1, e2, n, ws, bs, U32.and(p, 65535), U32.mul(U32.sub(me, 1), pc),
        St.two(Sh.Bin.and{}, G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank()))), G.K(65535), n, ws, bs, p, 65535,
          said(links, G.At.pieces(), b, n, ws, bs, s, p, V.known([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], ws, G.Base(), A.Num{s}, D.Areas(links), k, {==}), V.known([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], ws, G.Rel(), A.Wrd{1n, 0}, D.Areas(links), k, {==}), V.known([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], ws, G.Bank(), A.Num{Me.Bit(b)}, D.Areas(links), k, {==}), hp), {==}),
        St.two(Sh.Bin.mul{}, Ma.Sub(G.V(G.Me()), G.K(1)), G.V(G.Piece()), n, ws, bs, U32.sub(me, 1), pc, St.two(Sh.Bin.sub{}, G.V(G.Me()), G.K(1), n, ws, bs, me, 1, V.known([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], ws, G.Me(), A.Num{me}, D.Areas(links), k, {==}), {==}), V.known([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], ws, G.Piece(), A.Num{pc}, D.Areas(links), k, {==}))), {==}))

# which of the two it is
def side(+z: Bool, +me: U32, +n: U32, +ws: List<&2, U32>, +bs: Mm.Buffers, hm: Bt.Vars.has(ws, G.Me(), me), hz: {U32.is_ne(me, 0) == z : Bool}) -> {T.Code(Pick(), n, ws, bs) == T.Goes(Bool.pick(Maybe<&2, Me.St>, z, T.Code(Lows(), n, ws, bs), T.Code(G.Owner.start(), n, ws, bs)), Y.Rest(), n) : Maybe<&2, Me.St>}:
  %T.whole(Bool.pick(Maybe<&2, Me.St>, z, T.Code(Lows(), n, ws, bs), T.Code(G.Owner.start(), n, ws, bs))) : {T.Code(Pick(), n, ws, bs) == T.Goes(_, Y.Rest(), n) : Maybe<&2, Me.St>}
  %hz : {T.Code(Pick(), n, ws, bs) == T.Goes(T.Goes(Bool.pick(Maybe<&2, Me.St>, _, T.Code(Lows(), n, ws, bs), T.Code(G.Owner.start(), n, ws, bs)), Ma.End(), n), Y.Rest(), n) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Me(), 0), Some{me}, hm) : {T.Goes(Maybe.bind(&2, U32, Me.St, _, y => T.Goes(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), T.Code(Lows(), n, ws, bs), T.Code(G.Owner.start(), n, ws, bs)), Ma.End(), n)), Y.Rest(), n) == T.Goes(T.Goes(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(me, 0), T.Code(Lows(), n, ws, bs), T.Code(G.Owner.start(), n, ws, bs)), Ma.End(), n), Y.Rest(), n) : Maybe<&2, Me.St>}
  {==}

def helper.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +en: U32, +me: U32, +pc: U32, +f: U32, +p: U32, +hm: {U32.is_ne(me, 0) == True{} : Bool}, +hp: {Me.Read(bs, 0, Y.Said(links, G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +h0: D.Told(bs, b, fc, 0n, r0, p0, v0), +h1: D.Told(bs, b, fc, 1n, r1, p1, v1), +h2: D.Told(bs, b, fc, 2n, r2, p2, v2), +h3: D.Told(bs, b, fc, 3n, r3, p3, v3), +h4: D.Told(bs, b, fc, 4n, r4, p4, v4), +h5: D.Told(bs, b, fc, 5n, r5, p5, v5), +h6: D.Told(bs, b, fc, 6n, r6, p6, v6), +h7: D.Told(bs, b, fc, 7n, r7, p7, v7), +hf: {Me.Read(bs, 0, Y.Said(links, G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +fi: A.Areas.fine(D.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), vs), +al: V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(links), s, bs)) ->
    {T.Code(G.Group.decide(), n, vs, bs) == T.Code(Y.Rest(), n, Me.With(U32, Y.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), G.Lo(), 0, Y.Low(p, me, pc)), bs) : Maybe<&2, Me.St>}:
  +ws = Y.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd))
  +k = kept(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, me, pc, f, r, ha)
  Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.decide(), n, vs, bs), T.Code(Pick(), n, ws, bs), T.Code(Y.Rest(), n, Me.With(U32, ws, G.Lo(), 0, Y.Low(p, me, pc)), bs), head(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, me, pc, f, h0, h1, h2, h3, h4, h5, h6, h7, hf, fi, r, ha, al),
    Equal.trans(Maybe<&2, Me.St>, T.Code(Pick(), n, ws, bs), T.Goes(T.Code(Lows(), n, ws, bs), Y.Rest(), n), T.Code(Y.Rest(), n, Me.With(U32, ws, G.Lo(), 0, Y.Low(p, me, pc)), bs), side(True{}, me, n, ws, bs, V.known([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], ws, G.Me(), A.Num{me}, D.Areas(links), k, {==}), hm),
      Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, Y.Rest(), n), T.Code(Lows(), n, ws, bs), Some{Me.St{Me.With(U32, ws, G.Lo(), 0, Y.Low(p, me, pc)), bs}}, low(links, s, n, b, me, pc, p, ws, bs, k, hp))))

def owner.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +en: U32, +me: U32, +pc: U32, +f: U32, +hm: {me == 0 : U32}, +h0: D.Told(bs, b, fc, 0n, r0, p0, v0), +h1: D.Told(bs, b, fc, 1n, r1, p1, v1), +h2: D.Told(bs, b, fc, 2n, r2, p2, v2), +h3: D.Told(bs, b, fc, 3n, r3, p3, v3), +h4: D.Told(bs, b, fc, 4n, r4, p4, v4), +h5: D.Told(bs, b, fc, 5n, r5, p5, v5), +h6: D.Told(bs, b, fc, 6n, r6, p6, v6), +h7: D.Told(bs, b, fc, 7n, r7, p7, v7), +hf: {Me.Read(bs, 0, Y.Said(links, G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +fi: A.Areas.fine(D.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, fc, rd, lt)}}}, D.Areas(links)), vs), +al: V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(links), s, bs)) -> {T.Code(G.Group.decide(), n, vs, bs) == T.Goes(T.Code(G.Owner.start(), n, Y.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)), bs), Y.Rest(), n) : Maybe<&2, Me.St>}:
  +ws = Y.Met(vs, en, f, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd))
  +k = kept(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, me, pc, f, r, ha)
  Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.decide(), n, vs, bs), T.Code(Pick(), n, ws, bs), T.Goes(T.Code(G.Owner.start(), n, ws, bs), Y.Rest(), n), head(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, me, pc, f, h0, h1, h2, h3, h4, h5, h6, h7, hf, fi, r, ha, al),
    side(False{}, me, n, ws, bs, V.known([V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}], ws, G.Me(), A.Num{me}, D.Areas(links), k, {==}), (%Equal.sym(U32, me, 0, hm) : {U32.is_ne(_, 0) == False{} : Bool}; {==})))

def helper() -> Y.Helper():
  +vs => +bs => +links => +s => +n => +b => +fc => +rd => +lt => +r0 => +p0 => +r1 => +p1 => +r2 => +p2 => +r3 => +p3 => +r4 => +p4 => +r5 => +p5 => +r6 => +p6 => +r7 => +p7 => +v0 => +v1 => +v2 => +v3 => +v4 => +v5 => +v6 => +v7 => +en => +me => +pc => +f => +p => +hm => +hp => +h0 => +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => +hf => +fi => +r => +ha => +al => helper.of(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, me, pc, f, p, hm, hp, h0, h1, h2, h3, h4, h5, h6, h7, hf, fi, r, ha, al)

def owner() -> Y.Owner():
  +vs => +bs => +links => +s => +n => +b => +fc => +rd => +lt => +r0 => +p0 => +r1 => +p1 => +r2 => +p2 => +r3 => +p3 => +r4 => +p4 => +r5 => +p5 => +r6 => +p6 => +r7 => +p7 => +v0 => +v1 => +v2 => +v3 => +v4 => +v5 => +v6 => +v7 => +en => +me => +pc => +f => +hm => +h0 => +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => +hf => +fi => +r => +ha => +al => owner.of(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, en, me, pc, f, hm, h0, h1, h2, h3, h4, h5, h6, h7, hf, fi, r, ha, al)

# The end
# -------

def Looks() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.new())), Ma.Let(G.Late.var(), G.K(2), Ma.End()))

def Fl() -> Sh.Code:
  Ma.Let(G.Flat(), Ma.Ne(Sh.Exp.at{2, G.K(0)}, G.K(0)), Looks())

def Flats() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Me()), G.K(0)), Fl())

def In() -> Sh.Code:
  G.Seq(Flats(), G.Seq(G.Lates(), G.Top()))

def busy(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +st: U32, +ru: Bool, +me: U32, +sa: U32, +fl: U32, +x: U32, +md: U32, +z: Bool, +hz: {Y.Busy(st, ru, sa) == z : Bool}, +fi: A.Areas.fine(D.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, D.Areas(links)), vs), +al: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, D.Areas(links), s, bs)) -> {T.Code(Y.Last(), n, vs, bs) == T.Code(Bool.pick(Sh.Code, z, In(), Ma.End()), n, vs, bs) : Maybe<&2, Me.St>}:
  %hz : {T.Code(Y.Last(), n, vs, bs) == T.Code(Bool.pick(Sh.Code, _, In(), Ma.End()), n, vs, bs) : Maybe<&2, Me.St>}
  Le.ask.by(Ma.And(Ma.Eq(G.V(G.Stage()), G.K(0)), Ma.And(G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0)))), In(), n, Nil{}, vs, bs, D.Areas(links), U32.and(Me.Bit(U32.is_eq(st, 0)), U32.and(Me.Bit(ru), Me.Bit(U32.is_ne(sa, 0)))), Y.Busy(st, ru, sa), R.value(Ma.And(Ma.Eq(G.V(G.Stage()), G.K(0)), Ma.And(G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0)))), n, Nil{}, vs, Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, bs, D.Areas(links), s, A.Num{U32.and(Me.Bit(U32.is_eq(st, 0)), U32.and(Me.Bit(ru), Me.Bit(U32.is_ne(sa, 0))))}, r, fi, (ha, ({==}, (V.known(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, vs, G.Base(), A.Num{s}, D.Areas(links), ha, {==}), al))), {==}),
    Equal.trans(Bool, U32.is_ne(U32.and(Me.Bit(U32.is_eq(st, 0)), U32.and(Me.Bit(ru), Me.Bit(U32.is_ne(sa, 0)))), 0), U32.is_eq(st, 0) && (ru && U32.is_ne(Me.Bit(U32.is_ne(sa, 0)), 0)), Y.Busy(st, ru, sa), De.three.bit(U32.is_eq(st, 0), ru, U32.is_ne(sa, 0)), Equal.cong(Bool, Bool, y => U32.is_eq(st, 0) && (ru && y), U32.is_ne(Me.Bit(U32.is_ne(sa, 0)), 0), U32.is_ne(sa, 0), T.bit(U32.is_ne(sa, 0)))))

def look.set(y: Bool, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +lt: U32, +hl: Bt.Vars.has(vs, G.Late.var(), lt)) -> {T.Code(Bool.pick(Sh.Code, y, Ma.Let(G.Late.var(), G.K(2), Ma.End()), Ma.End()), n, vs, bs) == Some{Me.St{Me.With(U32, vs, G.Late.var(), 0, Bool.pick(U32, y, 2, lt)), bs}} : Maybe<&2, Me.St>}:
  match y:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(List<&2, U32>, Me.With(U32, vs, G.Late.var(), 0, lt), vs, L.with.self(vs, G.Late.var(), 0, lt, hl)) : {Some{Me.St{vs, bs}} == Some{Me.St{_, bs}} : Maybe<&2, Me.St>}
      {==}

def look.if(+y: Bool, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +lt: U32, +md: U32, +hl: Bt.Vars.has(vs, G.Late.var(), lt), +hm: Bt.Vars.has(vs, G.Mode(), md), +hy: {U32.is_eq(md, G.Mode.new()) == y : Bool}) ->
    {T.Code(Looks(), n, vs, bs) == Some{Me.St{Me.With(U32, vs, G.Late.var(), 0, Bool.pick(U32, y, 2, lt)), bs}} : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(Looks(), n, vs, bs), T.Code(Bool.pick(Sh.Code, y, Ma.Let(G.Late.var(), G.K(2), Ma.End()), Ma.End()), n, vs, bs), Some{Me.St{Me.With(U32, vs, G.Late.var(), 0, Bool.pick(U32, y, 2, lt)), bs}},
    Le.ask.by(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.new())), Ma.Let(G.Late.var(), G.K(2), Ma.End()), n, Nil{}, vs, bs, Nil{}, Me.Bit(U32.is_eq(md, G.Mode.new())), y, St.two(Sh.Bin.eq{}, G.V(G.Mode()), G.K(0), n, vs, bs, md, 0, hm, {==}), Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_eq(md, G.Mode.new())), 0), U32.is_eq(md, G.Mode.new()), y, T.bit(U32.is_eq(md, G.Mode.new())), hy)), look.set(y, n, vs, bs, lt, hl))

def First.vars(+z: Bool, +y: Bool, +vs: List<&2, U32>, +fl: U32, +x: U32, +lt: U32) -> List<&2, U32>:
  Me.With(U32, Me.With(U32, vs, G.Flat(), 0, Bool.pick(U32, z, Me.Bit(U32.is_ne(x, 0)), fl)), G.Late.var(), 0, Bool.pick(U32, z && y, 2, lt))

def flat.if(z: Bool, +y: Bool, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +fl: U32, +x: U32, +lt: U32, +md: U32, +hf: Bt.Vars.has(vs, G.Flat(), fl), +hl: Bt.Vars.has(vs, G.Late.var(), lt), +hm: Bt.Vars.has(vs, G.Mode(), md), +hy: {U32.is_eq(md, G.Mode.new()) == y : Bool}, h: Gc.Alt({z == False{} : Bool}, {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>})) ->
    {T.Code(Bool.pick(Sh.Code, z, Fl(), Ma.End()), n, vs, bs) == Some{Me.St{First.vars(z, y, vs, fl, x, lt), bs}} : Maybe<&2, Me.St>}:
  match z h:
    case False{} _:
      %Equal.sym(List<&2, U32>, Me.With(U32, vs, G.Flat(), 0, fl), vs, L.with.self(vs, G.Flat(), 0, fl, hf)) : {Some{Me.St{vs, bs}} == Some{Me.St{Me.With(U32, _, G.Late.var(), 0, lt), bs}} : Maybe<&2, Me.St>}
      %Equal.sym(List<&2, U32>, Me.With(U32, vs, G.Late.var(), 0, lt), vs, L.with.self(vs, G.Late.var(), 0, lt, hl)) : {Some{Me.St{vs, bs}} == Some{Me.St{_, bs}} : Maybe<&2, Me.St>}
      {==}
    case True{} Inl{e}:
      K.ft({T.Code(Fl(), n, vs, bs) == Some{Me.St{First.vars(True{}, y, vs, fl, x, lt), bs}} : Maybe<&2, Me.St>}, e)
    case True{} Inr{e}:
      +v1 = Me.With(U32, vs, G.Flat(), 0, Me.Bit(U32.is_ne(x, 0)))
      Equal.trans(Maybe<&2, Me.St>, T.Code(Fl(), n, vs, bs), T.Code(Looks(), n, v1, bs), Some{Me.St{First.vars(True{}, y, vs, fl, x, lt), bs}}, sets(G.Flat(), Ma.Ne(Sh.Exp.at{2, G.K(0)}, G.K(0)), Looks(), n, vs, bs, Me.Bit(U32.is_ne(x, 0)), St.two(Sh.Bin.ne{}, Sh.Exp.at{2, G.K(0)}, G.K(0), n, vs, bs, x, 0, e, {==})),
        look.if(y, n, v1, bs, lt, md, Equal.trans(Maybe<&2, U32>, Me.At(U32, v1, G.Late.var(), 0), Me.At(U32, vs, G.Late.var(), 0), Some{lt}, L.with.other(vs, G.Flat(), G.Late.var(), 0, Me.Bit(U32.is_ne(x, 0)), {==}), hl), Equal.trans(Maybe<&2, U32>, Me.At(U32, v1, G.Mode(), 0), Me.At(U32, vs, G.Mode(), 0), Some{md}, L.with.other(vs, G.Flat(), G.Mode(), 0, Me.Bit(U32.is_ne(x, 0)), {==}), hm), hy))

# the facts after both
def gather(+vs: List<&2, U32>, +links: Nat, +s: U32, +b: Bool, +fc: U32, +rd: U32, +fv: U32, +l2: U32, g: L.Has.all([L.Known{G.Late.var(), l2}], Me.With(U32, Me.With(U32, vs, G.Flat(), 0, fv), G.Late.var(), 0, l2)), h: L.Has.all(V.Un([V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Ready(), A.Num{rd}}], D.Areas(links)), Me.With(U32, Me.With(U32, vs, G.Flat(), 0, fv), G.Late.var(), 0, l2))) -> L.Has.all(V.Un(D.Facts(s, b, fc, rd, l2), D.Areas(links)), Me.With(U32, Me.With(U32, vs, G.Flat(), 0, fv), G.Late.var(), 0, l2)):
  match g h:
    case Tuple{x, _} Tuple{a1, (a2, (a3, (a4, (a5, _))))}:
      (a1, (a2, (a3, (a4, (a5, (x, Unit{}))))))

def more(+vs: List<&2, U32>, +links: Nat, +s: U32, +b: Bool, +fc: U32, +rd: U32, +fv: U32, +l2: U32, +r: L.Room(vs), h: L.Has.all(V.Un([V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Ready(), A.Num{rd}}], D.Areas(links)), vs)) -> L.Has.all(V.Un(D.Facts(s, b, fc, rd, l2), D.Areas(links)), Me.With(U32, Me.With(U32, vs, G.Flat(), 0, fv), G.Late.var(), 0, l2)):
  +us = {[L.Known{G.Late.var(), l2}, L.Known{G.Flat(), fv}] : L.Sets()}
  gather(vs, links, s, b, fc, rd, fv, l2, L.looks([L.Known{G.Late.var(), l2}], us, vs, r, {==}, ({==}, Unit{})), L.keep(V.Un([V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Ready(), A.Num{rd}}], D.Areas(links)), us, [G.Late.var(), G.Flat()], vs, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def facts2(+vs: List<&2, U32>, +links: Nat, +s: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +fv: U32, +l2: U32, +r: L.Room(vs), h: L.Has.all(V.Un(D.Facts(s, b, fc, rd, lt), D.Areas(links)), vs)) -> L.Has.all(V.Un(D.Facts(s, b, fc, rd, l2), D.Areas(links)), Me.With(U32, Me.With(U32, vs, G.Flat(), 0, fv), G.Late.var(), 0, l2)):
  match h:
    case (+a1, (+a2, (+a3, (+a4, (+a5, _))))):
      more(vs, links, s, b, fc, rd, fv, l2, r, (a1, (a2, (a3, (a4, (a5, Unit{}))))))

def eased(+vs: List<&2, U32>, +links: Nat, +s: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +st: U32, +ru: Bool, +me: U32, +sa: U32, +fl: U32, +x: U32, +md: U32, h: L.Has.all(V.Un(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, D.Areas(links)), vs)) -> L.Has.all(V.Un(D.Facts(s, b, fc, rd, lt), D.Areas(links)), vs):
  match h:
    case (_, (_, (_, (_, (_, d))))):
      d

def fewer(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +sa: U32, h: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, D.Areas(links), s, bs)) -> V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(links), s, bs):
  match h:
    case (_, d):
      d

def idle.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +st: U32, +ru: Bool, +me: U32, +sa: U32, +fl: U32, +x: U32, +md: U32, +hz: {Y.Busy(st, ru, sa) == False{} : Bool}, +fi: A.Areas.fine(D.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, D.Areas(links)), vs), +al: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, D.Areas(links), s, bs)) -> {T.Code(Y.Last(), n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  busy(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, st, ru, me, sa, fl, x, md, False{}, hz, fi, r, ha, al)

def turn.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +st: U32, +ru: Bool, +me: U32, +sa: U32, +fl: U32, +x: U32, +md: U32, +hz: {Y.Busy(st, ru, sa) == True{} : Bool}, +hx: Gc.Alt({U32.is_eq(me, 0) == False{} : Bool}, {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}), +fi: A.Areas.fine(D.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, D.Areas(links)), vs), +al: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, D.Areas(links), s, bs)) -> {T.Code(Y.Last(), n, vs, bs) == T.Code(G.Top(), n, Y.Known(vs, Bool.pick(U32, U32.is_eq(me, 0), Me.Bit(U32.is_ne(x, 0)), fl), D.Lates(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt))), bs) : Maybe<&2, Me.St>}:
  +w0 = Me.With(U32, vs, G.Flat(), 0, Bool.pick(U32, U32.is_eq(me, 0), Me.Bit(U32.is_ne(x, 0)), fl))
  +w1 = First.vars(U32.is_eq(me, 0), U32.is_eq(md, G.Mode.new()), vs, fl, x, lt)
  %De.twice(w0, G.Late.var(), 0, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt), D.Lates(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt))) : {T.Code(Y.Last(), n, vs, bs) == T.Code(G.Top(), n, _, bs) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, T.Code(Y.Last(), n, vs, bs), T.Code(In(), n, vs, bs), T.Code(G.Top(), n, Me.With(U32, w1, G.Late.var(), 0, D.Lates(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt))), bs), busy(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, st, ru, me, sa, fl, x, md, True{}, hz, fi, r, ha, al),
    Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(Flats(), n, vs, bs), G.Seq(G.Lates(), G.Top()), n), T.Code(G.Seq(G.Lates(), G.Top()), n, w1, bs), T.Code(G.Top(), n, Me.With(U32, w1, G.Late.var(), 0, D.Lates(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt))), bs),
      Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, G.Seq(G.Lates(), G.Top()), n), T.Code(Flats(), n, vs, bs), Some{Me.St{w1, bs}},
        Equal.trans(Maybe<&2, Me.St>, T.Code(Flats(), n, vs, bs), T.Code(Bool.pick(Sh.Code, U32.is_eq(me, 0), Fl(), Ma.End()), n, vs, bs), Some{Me.St{w1, bs}},
          Le.ask.by(Ma.Eq(G.V(G.Me()), G.K(0)), Fl(), n, Nil{}, vs, bs, D.Areas(links), Me.Bit(U32.is_eq(me, 0)), U32.is_eq(me, 0), St.two(Sh.Bin.eq{}, G.V(G.Me()), G.K(0), n, vs, bs, me, 0, V.known(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, vs, G.Me(), A.Num{me}, D.Areas(links), ha, {==}), {==}), T.bit(U32.is_eq(me, 0))),
          flat.if(U32.is_eq(me, 0), U32.is_eq(md, G.Mode.new()), n, vs, bs, fl, x, lt, md, V.known(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, vs, G.Flat(), A.Num{fl}, D.Areas(links), ha, {==}), V.known(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, vs, G.Late.var(), A.Num{lt}, D.Areas(links), ha, {==}), V.known(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, vs, G.Mode(), A.Num{md}, D.Areas(links), ha, {==}), {==}, hx))),
      De.finds()(w1)(bs)(links)(s)(n)(b)(fc)(rd)(Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt))(r0)(p0)(r1)(p1)(r2)(p2)(r3)(p3)(r4)(p4)(r5)(p5)(r6)(p6)(r7)(p7)(v0)(v1)(v2)(v3)(v4)(v5)(v6)(v7)(G.Top())(fi)(L.room.puts([L.Known{G.Late.var(), Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt)}, L.Known{G.Flat(), Bool.pick(U32, U32.is_eq(me, 0), Me.Bit(U32.is_ne(x, 0)), fl)}], vs, r))(facts2(vs, links, s, b, fc, rd, lt, Bool.pick(U32, U32.is_eq(me, 0), Me.Bit(U32.is_ne(x, 0)), fl), Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt), r, eased(vs, links, s, b, fc, rd, lt, st, ru, me, sa, fl, x, md, ha)))(fewer(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, sa, al))))

def idle() -> Y.Idle():
  +vs => +bs => +links => +s => +n => +b => +fc => +rd => +lt => +r0 => +p0 => +r1 => +p1 => +r2 => +p2 => +r3 => +p3 => +r4 => +p4 => +r5 => +p5 => +r6 => +p6 => +r7 => +p7 => +v0 => +v1 => +v2 => +v3 => +v4 => +v5 => +v6 => +v7 => +st => +ru => +me => +sa => +fl => +x => +md => +hz => +fi => +r => +ha => +al => idle.of(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, st, ru, me, sa, fl, x, md, hz, fi, r, ha, al)

def turn() -> Y.Turn():
  +vs => +bs => +links => +s => +n => +b => +fc => +rd => +lt => +r0 => +p0 => +r1 => +p1 => +r2 => +p2 => +r3 => +p3 => +r4 => +p4 => +r5 => +p5 => +r6 => +p6 => +r7 => +p7 => +v0 => +v1 => +v2 => +v3 => +v4 => +v5 => +v6 => +v7 => +st => +ru => +me => +sa => +fl => +x => +md => +hz => +hx => +fi => +r => +ha => +al => turn.of(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, st, ru, me, sa, fl, x, md, hz, hx, fi, r, ha, al)

def ends.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +b: Bool, +fc: U32, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +st: U32, +ru: Bool, +me: U32, +sa: U32, +fl: U32, +x: U32, +md: U32, +ag: U32, +rp: U32, +sp: U32, +k: Nat, +a: Nat, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +i: U32, +j: U32, +hz: {Y.Busy(st, ru, sa) == True{} : Bool}, +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +hx: Gc.Alt({U32.is_eq(me, 0) == False{} : Bool}, {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}), +fi: A.Areas.fine(D.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Con{V.Fact{G.Stage(), A.Num{st}}, Con{V.Fact{Ma.Run(), A.Num{Me.Bit(ru)}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Flat(), A.Num{fl}}, Con{V.Fact{G.Mode(), A.Num{md}}, D.Facts(s, b, fc, rd, lt)}}}}}, D.Areas(links)), vs), +al: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, D.Areas(links), s, bs), +gi: A.Areas.fine(To.Areas(links, a)), +ga: L.Has.all(V.Un(To.Facts(s, k, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), vs), +gl: V.All(To.Words(k, o0, o1, w, ph), To.Areas(links, a), s, bs), +mi: R.Miss(To.Words(k, o0, o1, w, ph), To.Areas(links, a), s, i, j)) ->
    R.Ends(T.Code(Y.Last(), n, vs, bs), To.Topped(k, me, md, ag, fc, rp, sp, rd, w, ph), Y.Known(vs, Bool.pick(U32, U32.is_eq(me, 0), Me.Bit(U32.is_ne(x, 0)), fl), D.Lates(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt))), To.Facts(s, k, me, md, ag, fc, rp, sp, rd), bs, To.Areas(links, a), s, i, j):
  +w2 = Y.Known(vs, Bool.pick(U32, U32.is_eq(me, 0), Me.Bit(U32.is_ne(x, 0)), fl), D.Lates(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt)))
  R.ends.from(T.Code(Y.Last(), n, vs, bs), T.Code(G.Top(), n, w2, bs), To.Topped(k, me, md, ag, fc, rp, sp, rd, w, ph), w2, To.Facts(s, k, me, md, ag, fc, rp, sp, rd), bs, bs, To.Areas(links, a), s, i, j, turn.of(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, st, ru, me, sa, fl, x, md, hz, hx, fi, r, ha, al), ({==}, {==}),
    To2.tops()(w2)(bs)(links)(a)(n)(s)(k)(me)(md)(ag)(fc)(rp)(sp)(rd)(o0)(o1)(w)(ph)(i)(j)(hk)(gi)(L.room.puts([L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt))}, L.Known{G.Flat(), Bool.pick(U32, U32.is_eq(me, 0), Me.Bit(U32.is_ne(x, 0)), fl)}], vs, r))(L.keep(V.Un(To.Facts(s, k, me, md, ag, fc, rp, sp, rd), To.Areas(links, a)), [L.Known{G.Late.var(), D.Lates(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd, Bool.pick(U32, U32.is_eq(me, 0) && U32.is_eq(md, G.Mode.new()), 2, lt))}, L.Known{G.Flat(), Bool.pick(U32, U32.is_eq(me, 0), Me.Bit(U32.is_ne(x, 0)), fl)}], [G.Late.var(), G.Flat()], vs, r, {==}, {==}, ga, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))(gl)(mi))

def ends() -> Y.Ends():
  +vs => +bs => +links => +s => +n => +b => +fc => +rd => +lt => +r0 => +p0 => +r1 => +p1 => +r2 => +p2 => +r3 => +p3 => +r4 => +p4 => +r5 => +p5 => +r6 => +p6 => +r7 => +p7 => +v0 => +v1 => +v2 => +v3 => +v4 => +v5 => +v6 => +v7 => +st => +ru => +me => +sa => +fl => +x => +md => +ag => +rp => +sp => +k => +a => +o0 => +o1 => +w => +ph => +i => +j => +hz => +hk => +hx => +fi => +r => +ha => +al => +gi => +ga => +gl => +mi => ends.of(vs, bs, links, s, n, b, fc, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, st, ru, me, sa, fl, x, md, ag, rp, sp, k, a, o0, o1, w, ph, i, j, hz, hk, hx, fi, r, ha, al, gi, ga, gl, mi)
