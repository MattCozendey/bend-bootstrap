import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./lets.bend as L
import ./operand.bend as O
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
# What a lane reads first
# =======================
#
# Group.start of ../group.bend: the machine, and the words that the lane kept for itself. It writes nothing. Then a lane other than the first one sees whether there is a new epoch, all say again what is to say (Echo), and
# those that need the board read it. The areas: 0 the machine; 1 the links.

# pc to ac: the machine. en, jo, se, rd, fc, rp: the entries. bk: the bank. gd: where the checkpoint ends. md, pk, cl: the mode, the parked place and the class of the pieces, of the first lane
def Words(+pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +en: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +bk: U32, +gd: U32, +md: U32, +pk: U32, +cl: U32) -> V.Cells():
  [V.Cell{0n, 6, A.Num{pc}}, V.Cell{0n, 7, A.Num{kp}}, V.Cell{0n, 8, A.Num{ax}}, V.Cell{0n, 9, A.Num{sp}}, V.Cell{0n, 10, A.Num{ac}}, V.Cell{1n, 20, A.Num{en}}, V.Cell{1n, 21, A.Num{jo}}, V.Cell{1n, 22, A.Num{se}}, V.Cell{1n, G.At.ready(), A.Num{rd}}, V.Cell{1n, 44, A.Num{fc}}, V.Cell{1n, 45, A.Num{rp}}, V.Cell{1n, G.At.parity(), A.Num{bk}}, V.Cell{1n, G.At.ground(), A.Num{gd}}, V.Cell{1n, G.At.mode(), A.Num{md}}, V.Cell{1n, G.At.park(), A.Num{pk}}, V.Cell{1n, G.At.class(), A.Num{cl}}]

# a half of the words before the links; two: the words of the two frames of a depth
def Halves(+two: Nat) -> Nat:
  Nat.add(64n, Nat.mul(16n, two))

def Areas(+two: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, Halves(two), 128}]

# s: where the slice starts. me: the lane. tn: the turns of a dispatch. pb: the bit of the class of the lane
def Facts(+s: U32, +me: U32, +tn: U32, +pb: U32) -> V.Facts():
  [V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Turns(), A.Num{tn}}, V.Fact{G.On(), A.Num{1}}, V.Fact{Pr.Peer.parent_bit(), A.Num{pb}}]

# the variables then: the last one first
def Resumed(+two: Nat, +me: U32, +tn: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +en: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +bk: U32, +gd: U32, +md: U32, +pk: U32, +cl: U32) -> V.Facts():
  Con{V.Fact{G.Early.var(), A.Num{U32.or(me, gd)}}, Con{V.Fact{G.Bank(), A.Num{bk}}, Con{V.Fact{G.Ripe(), A.Num{rp}}, Con{V.Fact{G.Fc(), A.Num{fc}}, Con{V.Fact{G.Ready(), A.Num{rd}}, Con{V.Fact{G.Spec(), A.Num{se}}, Con{V.Fact{G.Join(), A.Num{jo}}, Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Stage(), A.Num{9}}, Con{V.Fact{Ma.Run(), A.Num{1}}, Con{V.Fact{G.Rel(), A.Wrd{1n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{Me.Pick(kp, ac, 4294967295)}}, Con{V.Fact{Ma.Sp(), A.Num{sp}}, Con{V.Fact{Ma.Alt(), A.Num{Me.Pick(kp, ax, U32.add(64, O.Right(Gr.U(two), 1n)))}}, Con{V.Fact{Ma.Fp(), A.Num{Me.Pick(kp, kp, 64)}}, Con{V.Fact{Ma.Pc(), A.Num{pc}}, Con{V.Fact{Ma.U(), A.Num{kp}}, Con{V.Fact{Ma.Two(), A.Num{Gr.U(two)}}, Con{V.Fact{Ma.Left(), A.Num{tn}}, Con{V.Fact{Ma.Run(), A.Num{1}}, Nil{}}}}}}}}}}}}}}}}}}}}}

# what comes last
def Rest() -> Sh.Code:
  G.Seq(G.Echo(), G.When(G.V(G.T()), G.Board.begin()))

# what a lane other than the first one reads after the epoch
def Reads() -> Sh.Code:
  Ma.Let(G.Mode(), G.K(G.Mode.none()), Ma.Let(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Ma.Shr(G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank()))), 24)), Ma.Let(G.T(), Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)), Rest())))

def Premises(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +s: U32, +me: U32, +tn: U32, +pb: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +en: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +bk: U32, +gd: U32, +md: U32, +pk: U32, +cl: U32) -> Data:
  Gc.And({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Gc.And(A.Areas.fine(Areas(two)), Gc.And(L.Room(vs), Gc.And(L.Has.all(V.Un(Facts(s, me, tn, pb), Areas(two)), vs), V.All(Words(pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl), Areas(two), s, bs)))))

# the pages of a piece, by the word of the pieces
def Pages(+p: U32) -> U32:
  O.Right(G.Helper.pages(), U32.to_nat(U32.and(O.Right(p, 24n), 31)))

# STATEMENTS. THE FIRST LANE
def Root() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+n: U32 -> @+s: U32 -> @+me: U32 -> @+tn: U32 -> @+pb: U32 -> @+pc: U32 -> @+kp: U32 -> @+ax: U32 -> @+sp: U32 -> @+ac: U32 -> @+en: U32 -> @+jo: U32 -> @+se: U32 -> @+rd: U32 -> @+fc: U32 -> @+rp: U32 -> @+bk: U32 -> @+gd: U32 -> @+md: U32 -> @+pk: U32 -> @+cl: U32 -> {me == 0 : U32} -> Premises(vs, bs, two, s, me, tn, pb, pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl) ->
    {Me.Code.run(G.Group.slice(G.Group.start()), n, 0, 0, vs, bs) == T.Code(Rest(), n, L.Puts(V.Un(Con{V.Fact{G.T(), A.Num{Me.Bit(U32.is_eq(md, G.Mode.many()))}}, Con{V.Fact{G.Piece(), A.Num{O.Right(G.Helper.pages(), U32.to_nat(U32.and(cl, 31)))}}, Con{V.Fact{G.Aside(), A.Num{pk}}, Con{V.Fact{G.Mode(), A.Num{md}}, Resumed(two, me, tn, pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl)}}}}, Areas(two)), vs), bs) : Maybe<&2, Me.St>}

# ANOTHER ONE, up to the epoch. ck: the word of its class: the bank that it reads is the other one when that is 1
def Lane() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+n: U32 -> @+s: U32 -> @+me: U32 -> @+tn: U32 -> @+pb: U32 -> @+pc: U32 -> @+kp: U32 -> @+ax: U32 -> @+sp: U32 -> @+ac: U32 -> @+en: U32 -> @+jo: U32 -> @+se: U32 -> @+rd: U32 -> @+fc: U32 -> @+rp: U32 -> @+bk: U32 -> @+gd: U32 -> @+md: U32 -> @+pk: U32 -> @+cl: U32 -> @+ck: U32 -> {U32.is_ne(me, 0) == True{} : Bool} -> {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Halves(two))), U32.add(G.At.away(), Me.Ones(U32.sub(pb, 1))))) == Some{ck} : Maybe<&2, U32>} -> Premises(vs, bs, two, s, me, tn, pb, pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl) ->
    {Me.Code.run(G.Group.slice(G.Group.start()), n, 0, 0, vs, bs) == T.Code(G.Seq(G.Epoch.see(), Reads()), n, L.Puts(V.Un(Con{V.Fact{G.Bank(), A.Num{U32.xor(bk, ck)}}, Resumed(two, me, tn, pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl)}, Areas(two)), vs), bs) : Maybe<&2, Me.St>}

# AND AFTER IT. p: the word of the pieces. w: its own board in the bank that it reads: it needs the board when it was free or had offers
def Then() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+n: U32 -> @+p: U32 -> @+w: U32 -> {V.Num(G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank()))), n, Me.With(U32, vs, G.Mode(), 0, G.Mode.none()), bs) == Some{p} : Maybe<&2, U32>} -> {V.Num(G.Board(G.V(G.Me()), G.K(0)), n, Me.With(U32, Me.With(U32, vs, G.Mode(), 0, G.Mode.none()), G.Piece(), 0, Pages(p)), bs) == Some{w} : Maybe<&2, U32>} ->
    {T.Code(Reads(), n, vs, bs) == T.Code(Rest(), n, Me.With(U32, Me.With(U32, Me.With(U32, vs, G.Mode(), 0, G.Mode.none()), G.Piece(), 0, Pages(p)), G.T(), 0, U32.and(w, 29)), bs) : Maybe<&2, Me.St>}
