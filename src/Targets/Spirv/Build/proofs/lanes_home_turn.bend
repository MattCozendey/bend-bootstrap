# lanes: the turn in which the first lane goes back to its checkpoint
# ===================================================================
#
# Back.go of ../../Machine/group.bend is the operation of this turn (../../Machine/proofs/back_text.bend, back_flat_text.bend). Here is what comes behind it: the turn ends with Top, which writes two words for the
# collector, and goes on to the next instruction; and when the lane ends there, it saves its words (Save.code of lanes_lane.bend). Turn.law says all words that are there then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/back_text.bend as Y
import ../../Machine/proofs/back_flat_text.bend as F
import ./lanes_lane.bend as La

# The words
# ---------

# those of Back.go: Words of back_text.bend
type Olds is Data:
  Olds{qs: U32, la: U32, pk: U32, so: U32, wk: U32, ep: U32, md: U32, gd: U32, ho: U32, ec: U32, us: U32, fu: U32, aw: U32, b0: U32, b1: U32, b2: U32, b3: U32, b4: U32, b5: U32, st: U32, sa: U32, li: U32, r16: U32, r18: U32, sl: U32, ol: U32, ga: U32, r20: U32, r22: U32, r23: U32, r24: U32, r26: U32, r27: U32, f0: U32, f1: U32, f2: U32, f3: U32}

def Words(o: Olds) -> V.Cells():
  match o:
    case Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3)

# and after it
def Words.back(o: Olds) -> V.Cells():
  match o:
    case Olds{+qs, +la, +pk, +so, +wk, +ep, +md, +gd, +ho, +ec, +us, +fu, +aw, +b0, +b1, +b2, +b3, +b4, +b5, +st, +sa, +li, +r16, +r18, +sl, +ol, +ga, +r20, +r22, +r23, +r24, +r26, +r27, +f0, +f1, +f2, +f3}:
      Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, b0, 0, b1, 1920)

# the function of the call
def Olds.fn(o: Olds) -> U32:
  match o:
    case Olds{_, _, _, _, _, _, _, _, _, _, _, _, _, _, b1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      b1

# as Areas of back_text.bend, and 3: the first words of the memory, where the collector finds how many entries there are (128) and how many words it may keep (2046)
def Areas(+links: Nat, +two: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{True{}, Nat.add(64n, two), 4}, A.Area{False{}, 64n, 1920}]

# the machine as it is saved, the entries as they are saved, and the two words for the collector
type Saves is Data:
  Saves{p6: A.Val, p7: A.Val, p8: A.Val, p9: A.Val, pa: A.Val, l20: A.Val, l21: A.Val, l22: A.Val, l44: A.Val, l45: A.Val, lr: A.Val, w0: A.Val, w1: A.Val}

# all words. The status is 0, and the memory starts at the byte 8192
def All(v: Saves, +ps: V.Cells()) -> V.Cells():
  match v:
    case Saves{p6, p7, p8, p9, pa, l20, l21, l22, l44, l45, lr, w0, w1}:
      Con{V.Cell{0n, 0, A.Num{0}}, Con{V.Cell{0n, G.Reg.base(), A.Ptr{3n, 1920}}, Con{V.Cell{0n, 6, p6}, Con{V.Cell{0n, 7, p7}, Con{V.Cell{0n, 8, p8}, Con{V.Cell{0n, 9, p9}, Con{V.Cell{0n, 10, pa}, Con{V.Cell{1n, 20, l20}, Con{V.Cell{1n, 21, l21}, Con{V.Cell{1n, 22, l22}, Con{V.Cell{1n, 44, l44}, Con{V.Cell{1n, 45, l45},
        Con{V.Cell{1n, G.At.ready(), lr}, Con{V.Cell{3n, 0, w0}, Con{V.Cell{3n, 1918, w1}, ps}}}}}}}}}}}}}}}

# the collector finds no entry, and may keep 24 words
def Saves.top(v: Saves) -> Saves:
  match v:
    case Saves{p6, p7, p8, p9, pa, l20, l21, l22, l44, l45, lr, _, _}:
      Saves{p6, p7, p8, p9, pa, l20, l21, l22, l44, l45, lr, A.Num{0}, A.Num{24}}

# the machine is at the word z + 1 of the code, at the depth 1, and there is no entry
def Saves.end(+two: Nat, +z: U32) -> Saves:
  Saves{A.Num{U32.add(z, 1)}, A.Hlf{2n}, A.Num{Y.Alt(two)}, A.Num{1}, A.Num{4294967295}, A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}, A.Num{24}}

# The variables
# -------------

def Bit(b: Bool) -> U32:
  Bool.pick(U32, b, 1, 0)

# before. flat: whether there are arrays. le: how many turns are left
def Facts(flat: Bool, +s: U32, +two: Nat, +le: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{Ma.Two(), A.Num{Gr.U(two)}}, V.Fact{G.Flat(), A.Num{Bit(flat)}}, V.Fact{G.Goes(), A.Num{0}}, V.Fact{G.Me(), A.Num{0}}, V.Fact{G.Fail(), A.Num{0}}, V.Fact{Ma.Many.var(), A.Num{0}}, V.Fact{Ma.Code(), A.Num{Ma.Op.number(Ma.Op.host{})}}, V.Fact{Ma.Left(), A.Num{le}}]

def Sets.back(flat: Bool) -> V.Facts():
  match flat:
    case True{}:
      F.Sets()
    case False{}:
      Y.Sets()

# what Back.go sets
def Sets.go(+flat: Bool, +two: Nat, +z: U32, +b1: U32) -> V.Facts():
  Con{V.Fact{Ma.Next(), A.Num{U32.add(z, 1)}}, Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, Sets.back(flat)}}}}}}

# and what the end of the turn sets
def Sets.top(+z: U32, +us: V.Facts()) -> V.Facts():
  Con{V.Fact{Ma.Pc(), A.Num{U32.add(z, 1)}}, Con{V.Fact{G.Phase(), A.Num{0}}, Con{V.Fact{G.Watch(), A.Num{4294967295}}, Con{V.Fact{G.Ready(), A.Num{0}}, Con{V.Fact{G.Spec(), A.Num{0}}, Con{V.Fact{G.Ripe(), A.Num{0}}, Con{V.Fact{G.Fc(), A.Num{0}}, Con{V.Fact{G.Aged(), A.Num{0}}, Con{V.Fact{G.Again(), A.Num{0}}, us}}}}}}}}}

# a turn less is left, or the loop ends
def Sets.left(go: Bool, +le: U32, +us: V.Facts()) -> V.Facts():
  match go:
    case True{}:
      Con{V.Fact{Ma.Left(), A.Num{U32.sub(le, 1)}}, us}
    case False{}:
      Con{V.Fact{Ma.Run(), A.Num{0}}, us}

def Sets(+flat: Bool, +two: Nat, +z: U32, +b1: U32, +le: U32) -> V.Facts():
  Sets.left(U32.is_ne(le, 0), le, Sets.top(z, Sets.go(flat, two, z, b1)))

def Vars(+flat: Bool, +links: Nat, +two: Nat, +z: U32, +b1: U32, +le: U32, +vs: List<&2, U32>) -> List<&2, U32>:
  L.Puts(V.Un(Sets(flat, two, z, b1, le), Areas(links, two)), vs)

# The code
# --------

# Group.turn behind the operation
def Rest.code() -> Sh.Code:
  G.Seq(G.When(Ma.Join(G.V(G.Goes()), G.V(G.Again())), G.Seq(G.When(G.V(G.Goes()), G.Jumps()), G.Top.late())), Ma.Tested(Ks.Turn.tail()))

def Turn.code() -> Sh.Code:
  T.Then(G.Back.go(), Rest.code())

# What is asked
# -------------

# with arrays: the buffer of the arrays has more than 13 words, and the word i, j is none of theirs
def Arrays(flat: Bool, +bs: Mm.Buffers, +i: U32, +j: U32) -> Data:
  match flat:
    case True{}:
      Hp.Ex(U32, az => Gc.And({Wr.Size(bs, 2) == Some{az} : Maybe<&2, U32>}, Gc.And({U32.is_lt(13, az) == True{} : Bool}, {Sx.Not(F.Zeros(), i, j) == True{} : Bool})))
    case False{}:
      Unit

# tb, k: the words of the code that lead to the function b1 of the call, and z is its place
def Place(+bs: Mm.Buffers, +b1: U32, +tb: U32, +k: U32, +z: U32) -> Data:
  Gc.And({Me.Read(bs, 3, 1) == Some{tb} : Maybe<&2, U32>}, Gc.And({Me.Read(bs, 3, b1) == Some{k} : Maybe<&2, U32>}, {Me.Read(bs, 3, U32.add(tb, U32.add(k, 42))) == Some{z} : Maybe<&2, U32>}))

# What is there after it
# ----------------------

# with arrays, they are empty. Without them no word of theirs is listed here, so each stays
def Clean(flat: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match flat:
    case True{}:
      F.Clean(bs, cs)
    case False{}:
      Unit

# cs: after the turn. ds: when the lane has saved its words then. No other word i, j changes, and no code
def After(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +z: U32, +o: Olds, +v: Saves, +le: U32, +i: U32, +j: U32, +cs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Gc.And({T.Code(Turn.code(), n, vs, bs) == Some{Me.St{Vars(flat, links, two, z, Olds.fn(o), le, vs), cs}} : Maybe<&2, Me.St>}, Gc.And({T.Code(La.Save.code(), n, Vars(flat, links, two, z, Olds.fn(o), le, vs), cs) == Some{Me.St{Vars(flat, links, two, z, Olds.fn(o), le, vs), ds}} : Maybe<&2, Me.St>},
    Gc.And(V.All(All(Saves.top(v), Words.back(o)), Areas(links, two), s, cs), Gc.And(V.All(All(Saves.end(two, z), Words.back(o)), Areas(links, two), s, ds), Gc.And(Gc.And(C.Kept(bs, cs, i, j), C.Kept(cs, ds, i, j)),
      Gc.And(Gc.And(Clean(flat, bs, cs), {Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}), Gc.And({Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>})))))))

# STATEMENT
def Turn.law() -> Type:
  @+flat: Bool -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+two: Nat -> @+s: U32 -> @+n: U32 -> @+tb: U32 -> @+k: U32 -> @+z: U32 -> @+o: Olds -> @+v: Saves -> @+le: U32 -> @+i: U32 -> @+j: U32 -> Place(bs, Olds.fn(o), tb, k, z) -> Arrays(flat, bs, i, j) -> A.Areas.fine(Areas(links, two)) -> L.Room(vs) ->
    L.Has.all(V.Un(Facts(flat, s, two, le), Areas(links, two)), vs) -> V.All(All(v, Words(o)), Areas(links, two), s, bs) -> R.Miss(All(v, Words(o)), Areas(links, two), s, i, j) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => After(flat, vs, bs, links, two, s, n, z, o, v, le, i, j, cs, ds)))
