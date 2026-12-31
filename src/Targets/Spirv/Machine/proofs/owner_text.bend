import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./operand.bend as O
import ./assign.bend as A
import ./lets.bend as L
import ./slot_view.bend as Sw
import ./banks_text.bend as T
import ./cells.bend as C

# The end of the first lane
# =========================
#
# Owner.end: what the first lane says to all others, in the bank that the next dispatch reads, and to the host. A cell with True is a word behind its machine,
# one with False a word of its machine, whose first 16 words the host reads (Model/host/src/machine.rs).

# st: what the lane asks the host for, 0: nothing; a3, a4: the two words of that; of: for how many lanes there is work; tu: the turns so far; a14, a15: where the counts of the
# others are, and how many. e: the epoch; e0, e1: that in the two banks; f0, f1: the free lanes in the two banks; w0, w1: how many lanes; p0, p1: the pieces; fr: the free lanes;
# pg, k, cl: the first page of the pieces, how many, and how much smaller each is; ls: how much fewer lanes the host allows; q: whether the lane needs memory; y0 to y5: the
# parities of the lanes that are away
def Words(+st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32) -> C.Cells():
  [C.Cell{False{}, 0, st}, C.Cell{False{}, 3, a3}, C.Cell{False{}, 4, a4}, C.Cell{False{}, 5, of}, C.Cell{False{}, 13, tu}, C.Cell{False{}, 14, a14}, C.Cell{False{}, 15, a15}, C.Cell{True{}, 47, e}, 
    C.Cell{True{}, 50, e0}, C.Cell{True{}, 51, e1}, C.Cell{True{}, 107, f0}, C.Cell{True{}, 108, f1}, C.Cell{True{}, 82, w0}, C.Cell{True{}, 83, w1}, C.Cell{True{}, 52, p0}, C.Cell{True{}, 53, p1}, 
    C.Cell{True{}, 106, fr}, C.Cell{True{}, 54, pg}, C.Cell{True{}, 55, k}, C.Cell{True{}, 57, ls}, C.Cell{True{}, 100, cl}, C.Cell{True{}, 89, q}, C.Cell{True{}, 90, y0}, C.Cell{True{}, 91, y1}, 
    C.Cell{True{}, 92, y2}, C.Cell{True{}, 93, y3}, C.Cell{True{}, 94, y4}, C.Cell{True{}, 95, y5}]

# what the lane knows. b: the bank of this dispatch; m: the mode; 2^c: how many lanes; tn, lf: the turns of a dispatch, and how many are left; ag, en: the entries at its start, and now
def Facts(+two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32) -> L.Sets():
  [L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{G.Base(), 0}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Mode(), m}, L.Known{G.Vars(), Gr.U(T.Pow(c))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Turns(), tn}, L.Known{Ma.Left(), lf}, L.Known{G.Aged(), ag},
    L.Known{G.Ent(), en}]

# the pieces, as the other lanes read them
def Pieces(+m: U32, +pg: U32, +k: U32, +cl: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_eq(m, G.Mode.many())), U32.or(pg, U32.or(O.Left(k, 16n), O.Left(cl, 24n))), 0)

# for how many lanes the host starts the next dispatch: 0, as when it is asked for something: this is the high half of its answer. st: what it is asked for now
def Offer(+st: U32, +m: U32, +ag: U32, +en: U32, +ls: U32, +of: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_eq(st, 0)), Me.Pick(Me.Bit(U32.is_eq(m, G.Mode.off())), 1, Me.Pick(U32.and(Me.Bit(U32.is_ne(ag, 0)), Me.Bit(U32.is_ne(en, 0))), O.Right(64, U32.to_nat(U32.and(ls, 31))), Me.Pick(en, of, Me.Bit(U32.is_ne(of, 0))))), 0)

# the two banks of a word: the other one than b gets x
def Bank0(b: Bool, +x: U32, +y: U32) -> U32:
  match b:
    case True{}:
      x
    case False{}:
      y

def Bank1(b: Bool, +x: U32, +y: U32) -> U32:
  Bank0(Bool.not(b), x, y)

# the parity of the class i, when all its lanes are away
def Away(+c: Nat, +i: Nat, +y: U32) -> U32:
  Bool.pick(U32, Nat.is_le(T.Pow(c), T.Pow(i)), U32.xor(y, 1), y)

# ask: whether it asks for memory to show cells
def Ended(+ask: Bool, +two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32) -> C.Cells():
  Words(Bool.pick(U32, ask, 4, st), Bool.pick(U32, ask, 1, a3), Bool.pick(U32, ask, O.Right(G.Spare.pages(), U32.to_nat(U32.and(cl, 31))), a4), Offer(Bool.pick(U32, ask, 4, st), m, ag, en, ls, of), U32.add(tu, U32.sub(tn, lf)), U32.add(U32.mul(G.Lanes(), U32.add(256, O.Left(Gr.U(two), 5n))), 1), U32.sub(G.Lanes(), 1),
    e, Bank0(b, e, e0), Bank1(b, e, e1), Bank0(b, fr, f0), Bank1(b, fr, f1), Bank0(b, Gr.U(T.Pow(c)), w0), Bank1(b, Gr.U(T.Pow(c)), w1), Bank0(b, Pieces(m, pg, k, cl), p0), Bank1(b, Pieces(m, pg, k, cl), p1), fr, pg, k, ls, cl, Bool.pick(U32, ask, 2, q),
    Away(c, 0n, y0), Away(c, 1n, y1), Away(c, 2n, y2), Away(c, 3n, y3), Away(c, 4n, y4), Away(c, 5n, y5))

def Told(+b: Bool) -> L.Sets():
  [L.Known{G.T(), U32.xor(Me.Bit(b), 1)}]

# THE FIRST LANE'S END changes these words so, and no other one: i is any other word of the buffer u
def Ends() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+b: Bool -> @+m: U32 -> @+c: Nat -> @+tn: U32 -> @+lf: U32 -> @+ag: U32 -> @+en: U32 -> @+st: U32 -> @+a3: U32 -> @+a4: U32 -> @+of: U32 -> @+tu: U32 -> @+a14: U32 -> @+a15: U32 -> @+e: U32 -> @+e0: U32 -> @+e1: U32 -> @+f0: U32 -> @+f1: U32 -> @+w0: U32 -> @+w1: U32 -> @+p0: U32 -> @+p1: U32 -> @+fr: U32 -> @+pg: U32 -> @+k: U32 -> @+ls: U32 -> @+cl: U32 -> @+q: U32 -> @+y0: U32 -> @+y1: U32 -> @+y2: U32 -> @+y3: U32 -> @+y4: U32 -> @+y5: U32 -> @+u: U32 -> @+i: U32 ->
    A.Yes(Nat.is_le(c, 6n)) -> Sw.Small(two) -> L.Room(vs) -> L.Has.all(Facts(two, b, m, c, tn, lf, ag, en), vs) -> C.All(Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), 0, Gr.U(Sl.Slice.links(two)), bs) -> C.Miss(Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), 0, Gr.U(Sl.Slice.links(two)), u, i) ->
      C.Ends(Me.Code.run(G.Group.slice(G.Owner.end()), 0, 0, 0, vs, bs), C.State{Told(b), Ended(U32.is_eq(q, 1) && U32.is_eq(st, 0), two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)}, vs, Facts(two, b, m, c, tn, lf, ag, en), bs, 0, Sl.Slice.links(two), u, i)
