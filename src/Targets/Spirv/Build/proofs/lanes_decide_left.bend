import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/areas.bend as A
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/decides.bend as Ds
import ../../Machine/proofs/passes.bend as Pa

# The pass in which a lane that left decides: it goes on to wait, or it is free
# ============================================================================
#
# The lane l said in a dispatch before that it leaves, and this pass (stage 9) is Group.decide of ../../Machine/group.bend. Here are the ends in which it does no turn: there is no value and it waits on, or it is free now,
# or there is one, but nobody needs its own work any more. Then Run is 0. The parts are proven in ../../Machine/proofs: decides.bend and work_whole.bend.

def Xs() -> Data:
  List<&2, U32>

def At(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(two)))

# what the lane has in its variables. b: the bank that it reads. p: the word of the pieces. m: its entries
def Facts(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32) -> V.Facts():
  [V.Fact{G.Stage(), A.Num{9}}, V.Fact{G.Fail(), A.Num{0}}, V.Fact{G.Wish(), A.Num{0}}, V.Fact{G.Flat(), A.Num{0}}, V.Fact{G.Late.var(), A.Num{0}}, V.Fact{Ma.Run(), A.Num{1}}, V.Fact{G.Ent(), A.Num{U32.from_nat(m)}}, V.Fact{G.Join(), A.Num{jo}}, V.Fact{G.Spec(), A.Num{se}},
    V.Fact{G.Ready(), A.Num{rd}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Ripe(), A.Num{rp}}, V.Fact{G.Me(), A.Num{Gr.U(l)}}, V.Fact{G.Base(), A.Num{At(l, two)}}, V.Fact{G.Turns(), A.Num{tn}}, V.Fact{Ma.Two(), A.Num{Gr.U(two)}}, V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.On(), A.Num{1}},
      V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Mode(), A.Num{G.Mode.none()}}, V.Fact{G.Aside(), A.Num{0}}, V.Fact{G.Piece(), A.Num{Y.Pages(p)}}]

def Sets(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32) -> L.Sets():
  V.Un(Facts(two, l, tn, b, p, m, jo, se, rd, fc, rp), Y.Areas(two))

# the stage 9 is Group.decide
def nine(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +h: Bt.Vars.has(vs, G.Stage(), 9)) -> {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Group.decide()), n, 0, 0, vs, bs) : Maybe<&2, Me.St>}:
  +us : L.Sets() = [L.Known{G.Stage(), 9}]
  +a = G.Group.slice(G.Board.pass())
  +d = G.Group.slice(Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), Ma.End()})
  +c = G.Group.slice(G.Group.turn())
  +e = G.Group.slice(G.Group.decide())
  +i2 : Sh.Code = Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(9)), e, d, Ma.End()}
  +i1 : Sh.Code = Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), a, i2, Ma.End()}
  +i0 : Sh.Code = Sh.Code.if{G.V(G.Stage()), i1, c, Ma.End()}
  +ws = L.Puts(us, vs)
  +end = Me.Code.run(e, n, 0, 0, ws, bs)
  %L.selfs(us, vs, (h, Unit{})) : {Me.Code.run(i0, n, 0, 0, _, bs) == Me.Code.run(e, n, 0, 0, _, bs) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(i0, n, 0, 0, ws, bs), Me.Code.run(i1, n, 0, 0, ws, bs), end, L.if(G.V(G.Stage()), i1, c, n, us, vs, bs, 9, True{}, r, {==}, {==}, {==}),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(i1, n, 0, 0, ws, bs), Me.Code.run(i2, n, 0, 0, ws, bs), end, L.if(Ma.Lt(G.V(G.Stage()), G.K(9)), a, i2, n, us, vs, bs, 0, False{}, r, {==}, {==}, {==}),
      L.if(Ma.Eq(G.V(G.Stage()), G.K(9)), e, d, n, us, vs, bs, 1, True{}, r, {==}, {==}, {==})))

# after the start of Group.decide. rv: which results are there
def Met(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +f: U32, +rv: U32) -> L.Sets():
  Con{L.Known{G.Lo(), Dt.Low(p, Gr.U(l), Y.Pages(p))}, Con{L.Known{G.Ready(), rv}, Con{L.Known{G.Aged(), U32.from_nat(m)}, Con{L.Known{G.Allowed(), f}, Con{L.Known{G.Stage(), 0}, Sets(two, l, tn, b, p, m, jo, se, rd, fc, rp)}}}}}

def Results(+fc: U32, +rd: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> U32:
  D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], fc, rd)

# the words of the first lane, and those of the entries. ne: the lane is not the first one
def Told(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +f: U32, +bw: U32, +w: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +bs: Mm.Buffers) -> Data:
  +h = Y.Halves(two)
  Gc.And({Me.Read(bs, 0, Dt.Said(h, G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, Gc.And({Me.Read(bs, 0, Dt.Said(h, G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, Gc.And(V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(h), At(l, two), bs),
    Gc.And(D.Told(bs, b, fc, 0n, r0, p0, v0), Gc.And(D.Told(bs, b, fc, 1n, r1, p1, v1), Gc.And(D.Told(bs, b, fc, 2n, r2, p2, v2), Gc.And(D.Told(bs, b, fc, 3n, r3, p3, v3), Gc.And(D.Told(bs, b, fc, 4n, r4, p4, v4), Gc.And(D.Told(bs, b, fc, 5n, r5, p5, v5), Gc.And(D.Told(bs, b, fc, 6n, r6, p6, v6), D.Told(bs, b, fc, 7n, r7, p7, v7)))))))))))

def met(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +f: U32, +bw: U32, +w: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +vs: Xs(), +bs: Mm.Buffers, +ne: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +r: L.Room(vs), h: Told(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, bs)) ->
    {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, L.Puts(Sets(two, l, tn, b, p, m, jo, se, rd, fc, rp), vs), bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Met(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, Results(fc, rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)), vs), bs) : Maybe<&2, Me.St>}:
  match h:
    case (+hp, (+hf, (+al, (t0, (t1, (t2, (t3, (t4, (t5, (t6, t7)))))))))):
      +kk = Sets(two, l, tn, b, p, m, jo, se, rd, fc, rp)
      +vz = L.Puts(kk, vs)
      Ds.helper()(vz)(bs)(Y.Halves(two))(At(l, two))(Gr.U(l))(b)(fc)(rd)(0)(r0)(p0)(r1)(p1)(r2)(p2)(r3)(p3)(r4)(p4)(r5)(p5)(r6)(p6)(r7)(p7)(v0)(v1)(v2)(v3)(v4)(v5)(v6)(v7)(U32.from_nat(m))(Gr.U(l))(Y.Pages(p))(f)(p)(ne)(hp)(t0)(t1)(t2)(t3)(t4)(t5)(t6)(t7)(hf)(fi)(L.room.puts(kk, vs, r))(L.looks(V.Un(Con{V.Fact{G.Ent(), A.Num{U32.from_nat(m)}}, Con{V.Fact{G.Me(), A.Num{Gr.U(l)}}, Con{V.Fact{G.Piece(), A.Num{Y.Pages(p)}}, D.Facts(At(l, two), b, fc, rd, 0)}}}, D.Areas(Y.Halves(two))), kk, vs, r, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))(al)
