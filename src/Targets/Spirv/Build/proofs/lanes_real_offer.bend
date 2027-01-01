# lanes: a state between two dispatches that there is
# ===================================================
#
# N.State of lanes_now.bend, and Fits and Answered of lanes_main.bend, hold for buffers that are written down here. The last dispatch had 4 lanes. The program is that of lanes_shown.bend: the first lane is at the
# call of A, and has offered the frame F below it, whose block calls H beside. The lane 1 has taken this offer, and enters F with a hole. F has the flag of a fork. The lanes 2 and 3 are free, and have not
# used their pieces. The checkpoint is the same call: its frame F and the word that points to F are in the old space of one lane, and the memory from the page 1 on is that of the lanes. The epoch is 1, and the lanes from 4 on have never been there. A frame has 4 words of 64 bits, a piece has one page.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/assign.bend as As
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/group.bend as Sl2
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_words.bend as Lw
import ./lanes_sees.bend as Se
import ./lanes_told_words.bend as Tb
import ./lanes_now.bend as N
import ./lanes_sole.bend as Ow
import ./lanes_sole_start.bend as Oz
import ./lanes_main.bend as M
import ./lanes_real.bend as R
import ./lanes_real_code.bend as Rc
import ./lanes_jumps_real.bend as Jr
import ./lanes_show.bend as Sh
import ./lanes_shown.bend as Sn
import ./lanes_tasks_steps.bend as Ts
import ./lanes_all_proof.bend as P
import ./lanes_all_more.bend as Mo

# The program
# -----------

# the function of the bottom frame, which ends the turn
def End.fn() -> Nt.Fn:
  Nt.Fn.rt{Sl.Rt.done()}

# the code of A, of F and of the bottom frame, from the word 5 on: 100 words each
def Nums() -> Lr.Nums:
  Lr.Nums{Pl.Places.add(Pl.Places.add(Pl.Places.add(Pl.Places.add(Pl.Places.none(), Lk.Fn.key(Sn.A()), 100), Lk.Fn.key(Sn.F()), 100), Lk.Fn.key(End.fn()), 100), Lk.Fn.key(Lk.Fn.turn()), 200), Lb.Labels.none(), Nil{}}

# F is a fork
def Marks() -> Lw.Marks():
  [Lr.Mark{Sn.A(), Sn.F(), True{}, False{}}]

# as that of tuning.bend, but the first nursery is small: so there are fewer words to write down. 1024 words for the runtime, 512 for the nursery, and 64 past it
def Layout() -> Rt.Layout:
  Rt.Layout{1024, 512, 64, 64, 1, 1, 1000, 0n}

def Prog() -> N.Prog:
  N.Prog{Sn.Bs(), Nums(), Layout(), 4n, 8n, Marks()}

# The memory
# ----------
#
# The words 2 and 3 are the bottom frame, the frame F is in the words 2000 and 2001, and is shown. The record of the offer is from the word 12100 on, behind the nursery of the lane 1. The word 65 is what the first lane watches, and the
# word 8257 what the lane 1 does: both watch F.

def Bottom() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, 2n, False{}}

def Frame() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, 2000n, False{}}

def Done() -> Nt.Wd:
  Nt.Wd.hdr{2n, End.fn()}

def Head() -> Nt.Wd:
  Nt.Wd.hdr{2n, Sn.F()}

# how many frames a lane watches, and how many of them a collection keeps: none, as the lanes work together
def Count() -> Nt.Wd:
  Nt.Wd.num{1n}

def Kept() -> Nt.Wd:
  Nt.Wd.num{0n}

# n words of which nothing is said, and then the words ws
def Raws(n: Nat, ws: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match n:
    case 0n:
      ws
    case 1n+p:
      Con{Nt.Wd.raw{Nil{}}, Raws(p, ws)}

# the last words of the memory, 512 at a time
def Far.s0() -> List<&2, Nt.Wd>:
  [Frame()]

def Far.s1() -> List<&2, Nt.Wd>:
  Raws(324n, Far.s0())

def Far.s2() -> List<&2, Nt.Wd>:
  Raws(512n, Far.s1())

def Far.s3() -> List<&2, Nt.Wd>:
  Raws(512n, Far.s2())

def Far.s4() -> List<&2, Nt.Wd>:
  Raws(512n, Far.s3())

def Far.s5() -> List<&2, Nt.Wd>:
  Raws(512n, Far.s4())

def Far.s6() -> List<&2, Nt.Wd>:
  Raws(512n, Far.s5())

def End.s0() -> List<&2, Nt.Wd>:
  Con{Kept(), Far.s6()}

def End.s1() -> List<&2, Nt.Wd>:
  Raws(512n, End.s0())

def Tail.s0() -> List<&2, Nt.Wd>:
  Con{Count(), Con{Frame(), Raws(445n, End.s1())}}

def Tail.s1() -> List<&2, Nt.Wd>:
  Raws(511n, Tail.s0())

def Tail.s2() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s1())

def Tail.s3() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s2())

def Tail.s4() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s3())

def Tail.s5() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s4())

def Tail.s6() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s5())

def Tail.s7() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s6())

def Tail.s8() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s7())

def Tail.s9() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s8())

def Tail.s10() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s9())

def Tail.s11() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s10())

def Tail.s12() -> List<&2, Nt.Wd>:
  Raws(512n, Tail.s11())

def Mid.s0() -> List<&2, Nt.Wd>:
  Con{Head(), Con{Bottom(), Con{Frame(), Raws(110n, Tail.s12())}}}

def Mid.s1() -> List<&2, Nt.Wd>:
  Raws(511n, Con{Frame(), Mid.s0()})

def Mid.s2() -> List<&2, Nt.Wd>:
  Raws(47n, Con{Kept(), Raws(464n, Mid.s1())})

def Mid.s3() -> List<&2, Nt.Wd>:
  Raws(512n, Mid.s2())

def Low() -> List<&2, Nt.Wd>:
  Con{Count(), Con{Frame(), Raws(398n, Mid.s3())}}

def Mem() -> List<&2, Nt.Wd>:
  Raws(2n, Con{Done(), Con{Nt.Wd.none{}, Raws(60n, Low())}})

def Lo(w: Nt.Wd) -> U32:
  Lr.Lo(Nums(), Cd.Wd.ref(w))

def Hi(w: Nt.Wd) -> U32:
  Lr.Hi(Nums(), Cd.Wd.ref(w))

# the high half of the header of F, with its flag
def Head.high() -> U32:
  Lw.High(2n, True{}, False{})

def Id() -> Nat:
  12100n

# The buffers
# -----------

def Size() -> U32:
  32832

# the registers of a lane whose memory has no cell, from the word start of control on: a: its nursery, b: the end of it, o: its old space, e: the end of all, c: behind what it watches, in bytes
def Regs(+start: U32, +c: U32, +a: U32, +b: U32, +o: U32, +e: U32) -> List<&2, Jr.Spot>:
  [Jr.Spot{U32.add(start, 16), a}, Jr.Spot{U32.add(start, 18), b}, Jr.Spot{U32.add(start, 20), o}, Jr.Spot{U32.add(start, 22), U32.add(o, 512)}, Jr.Spot{U32.add(start, 24), o}, Jr.Spot{U32.add(start, 26), U32.add(o, 512)}, Jr.Spot{U32.add(start, 28), e},
    Jr.Spot{U32.add(start, 40), a}, Jr.Spot{U32.add(start, 42), o}, Jr.Spot{U32.add(start, 50), b}, Jr.Spot{U32.add(start, 54), c}, Jr.Spot{U32.add(start, 56), o}]

def Machine(+start: U32, +pc: U32) -> List<&2, Jr.Spot>:
  [Jr.Spot{U32.add(start, 6), pc}, Jr.Spot{U32.add(start, 7), 72}, Jr.Spot{U32.add(start, 8), 76}, Jr.Spot{U32.add(start, 9), 1}, Jr.Spot{U32.add(start, 10), 4294967295}]

def Root.words() -> List<&2, Jr.Spot>:
  [Jr.Spot{2, 1000}, Jr.Spot{32, 18}, Jr.Spot{34, 18}, Jr.Spot{36, 1}, Jr.Spot{38, 1}, Jr.Spot{64, 338}, Jr.Spot{65, 68}, Jr.Spot{144, Lo(Frame())}, Jr.Spot{145, Hi(Frame())}]

def Link(+i: U32, +x: U32) -> Jr.Spot:
  Jr.Spot{U32.add(384, i), x}

def Pieces.word() -> U32:
  N.Pieces.word(G.Mode.many(), 1, 2, 3)

def Free.board() -> S.Board:
  S.Board{True{}, Nil{}, False{}, 0}

# the lane 1 has used one page of its piece
def Help.board() -> S.Board:
  S.Board{False{}, Nil{}, False{}, 1}

def Busy.board() -> S.Board:
  S.Board{False{}, Nil{}, False{}, 0}

# the first lane has one entry, the offer, and it is given: 64 and 65 are its record and its phase
def Root.links() -> List<&2, Jr.Spot>:
  [Link(47, 1), Link(49, 4), Link(50, 1), Link(52, Pieces.word()), Link(54, 1), Link(55, 2), Link(100, 3), Link(82, 4), Link(109, S.Board.word(Busy.board(), 1)), Link(20, 1), Link(44, 1), Link(45, 1), Link(64, S.Bytes(Id())), Link(65, 1),
    Link(58, 15992), Link(59, 5), Link(60, 12288), Link(61, 12800), Link(62, 16016), Link(124, 65536)]

# a lane without work: the lane 2 is free, and there is no piece for the lane 3
def Lane.words(+start: U32, +x: S.Board) -> List<&2, Jr.Spot>:
  [Jr.Spot{U32.add(start, 431), 1}, Jr.Spot{U32.add(start, 493), S.Board.word(x, 1)}]

# the lane 1, at the call of F with a hole. Its own work is its one entry, and it has made its piece in this epoch
def Help.words() -> List<&2, Jr.Spot>:
  [Jr.Spot{656, Lo(Nt.Wd.opq{})}, Jr.Spot{657, Hi(Nt.Wd.opq{})}, Jr.Spot{658, Lo(Frame())}, Jr.Spot{659, Hi(Frame())}, Jr.Spot{943, 1}, Jr.Spot{1005, S.Board.word(Help.board(), 1)}, Jr.Spot{913, 1}, Jr.Spot{916, 1}, Jr.Spot{940, 1}, Jr.Spot{941, 1}, Jr.Spot{917, 1},
    Jr.Spot{960, S.Bytes(Id())}, Jr.Spot{961, 3}, Jr.Spot{998, S.Bytes(Id())}, Jr.Spot{982, 2}]

def Join(a: List<&2, Jr.Spot>, b: List<&2, Jr.Spot>) -> List<&2, Jr.Spot>:
  List.append(&2, Jr.Spot, a, b)

def Spots() -> List<&2, Jr.Spot>:
  Join(Root.words(), Join(Machine(0, 6), Join(Regs(0, 8192, 1114112, 1118720, 1122304, 1179648), Join(Root.links(), Join(Help.words(), Join(Machine(512, 106), Join(Regs(512, 73728, 73728, 96000, 104000, 589824), Join(Lane.words(1024, Free.board()), Lane.words(1536, Busy.board())))))))))

def Control() -> Mm.Buffer:
  Mm.Buffer{Size(), Jr.Words(Spots()), Tr.Tree.none{}}

def Cells() -> Mm.Buffer:
  Mm.Buffer{294912, Jr.Words([Jr.Spot{4, Lo(Done())}, Jr.Spot{5, Hi(Done())}, Jr.Spot{6, Lo(Nt.Wd.none{})}, Jr.Spot{7, Hi(Nt.Wd.none{})}, Jr.Spot{128, Lo(Count())}, Jr.Spot{129, Hi(Count())}, Jr.Spot{2046, Lo(Kept())}, Jr.Spot{2047, Hi(Kept())}, Jr.Spot{130, Lo(Frame())}, Jr.Spot{131, Hi(Frame())}, Jr.Spot{4000, Lo(Head())}, Jr.Spot{4001, Head.high()},
    Jr.Spot{3998, Lo(Frame())}, Jr.Spot{3999, Hi(Frame())}, Jr.Spot{4002, Lo(Bottom())}, Jr.Spot{4003, Hi(Bottom())}, Jr.Spot{4004, Lo(Frame())}, Jr.Spot{4005, Hi(Frame())}, Jr.Spot{24200, Lo(Frame())}, Jr.Spot{24201, Hi(Frame())}, Jr.Spot{16514, Lo(Frame())}, Jr.Spot{16515, Hi(Frame())}, Jr.Spot{16512, Lo(Count())}, Jr.Spot{16513, Hi(Count())}, Jr.Spot{18430, Lo(Kept())}, Jr.Spot{18431, Hi(Kept())}]), Tr.Tree.none{}}

def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 8}]), Tr.Tree.none{}}), 1, Cells()), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Control())

# Reading, by a test
# ------------------

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def is.one(m: Maybe<&2, U32>, +x: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{y}:
      U32.is_eq(y, x)

# the word i of control is x
def Is(+i: U32, +x: U32) -> Bool:
  is.one(Me.Read(Bs(), 0, i), x)

def one(m: Maybe<&2, U32>, +x: U32, h: Yes(is.one(m, x))) -> {m == Some{x} : Maybe<&2, U32>}:
  match m h:
    case None{} z:
      Empty.absurd({None{} == Some{x} : Maybe<&2, U32>}, (%z : Bool.pick(Data, _, Empty, Unit); Unit{}))
    case Some{+y} e:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, x, Uw.u32.eq(y, x, e))

def reads(+i: U32, +x: U32, h: Yes(Is(i, x))) -> {Me.Read(Bs(), 0, i) == Some{x} : Maybe<&2, U32>}:
  one(Me.Read(Bs(), 0, i), x, h)

# control has the n words from start on
def There(n: Nat, +start: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.and(Me.Has(Control(), U32.add(start, Gr.U(p))), There(p, start))

def Value(+i: U32) -> U32:
  U32{Mm.Buffer.word(Control(), i)}

def some(q: Bool, +i: U32, e: {Me.Has(Control(), i) == q : Bool}, h: Yes(q)) -> {Me.Read(Bs(), 0, i) == Some{Value(i)} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Me.Has(Control(), i), True{}, Equal.trans(Bool, Me.Has(Control(), i), q, True{}, e, h)) : {Bool.pick(Maybe<&2, U32>, _, Some{Value(i)}, None{}) == Some{Value(i)} : Maybe<&2, U32>}
  {==}

def there(n: Nat, +start: U32, +h: Yes(There(n, start))) -> Vw.Words.there(n, Bs(), start):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +i = U32.add(start, Gr.U(p))
      ((Value(i), some(Me.Has(Control(), i), i, {==}, K.and.l(Me.Has(Control(), i), There(p, start), h))), there(p, start, K.and.r(Me.Has(Control(), i), There(p, start), h)))

# The slices
# ----------

def Start(+l: Nat) -> U32:
  Gr.U(Nat.mul(l, 512n))

def V(+l: Nat) -> Mm.Buffers:
  Vw.Of(Bs(), Start(l), 512n)

def Slice(+l: Nat) -> Bool:
  There(512n, Start(l))

def view(+l: Nat, +h: Yes(Slice(l))) -> S.View.of(Bs(), l, 8n, V(l)):
  Vw.view(Bs(), Start(l), 512n, {==}, {==}, there(512n, Start(l), h))

# the word i of the slice, by a test on control
def at(+l: Nat, +i: U32, +x: U32, +h: Yes(Slice(l)), lt: Yes(U32.is_lt(i, 512)), e: Yes(Is(U32.add(Start(l), i), x))) -> {Me.Read(V(l), 0, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(V(l), 0, i), Me.Read(Bs(), 0, U32.add(Start(l), i)), Some{x},
    Sc.word.at(V(l), Bs(), Start(l), 512n, i, {==}, lt, K.p2.fst(Sc.Words.same(512n, V(l), Bs(), Start(l)), K.P2({W.Size(V(l), 0) == Some{Gr.U(512n)} : Maybe<&2, U32>}, Sc.Shared.same(V(l), Bs())), view(l, h))), reads(U32.add(Start(l), i), x, e))

# The lanes from 4 on
# -------------------

# the high halves of the registers of a lane, and those that say nothing, are 0
def Zeros(js: List<&2, U32>, +l: Nat) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{+i, rest}:
      Bool.and(Is(U32.add(Start(l), i), 0), Zeros(rest, l))

def Halves() -> List<&2, U32>:
  [30, 31, 44, 45, 17, 19, 21, 23, 25, 27, 29, 41, 43, 51, 55, 57, 64, 65, 32, 33, 34, 35, 36, 37, 38, 39]

def Reads(js: List<&2, U32>, +l: Nat) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And({Me.Read(V(l), 0, i) == Some{0} : Maybe<&2, U32>}, Reads(rest, l))

def Under(js: List<&2, U32>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{+i, rest}:
      Bool.and(U32.is_lt(i, 512), Under(rest))

def halves(js: List<&2, U32>, +l: Nat, +v: Yes(Slice(l)), +u: Yes(Under(js)), +h: Yes(Zeros(js, l))) -> Reads(js, l):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      (at(l, i, 0, v, K.and.l(U32.is_lt(i, 512), Under(rest), u), K.and.l(Is(U32.add(Start(l), i), 0), Zeros(rest, l), h)), halves(rest, l, v, K.and.r(U32.is_lt(i, 512), Under(rest), u), K.and.r(Is(U32.add(Start(l), i), 0), Zeros(rest, l), h)))

def blank.of(+l: Nat, h: Reads(Halves(), l)) -> Fc.Helper(Nums(), V(l)):
  (n0, (n1, (g0, (g1, (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, (h9, (ha, (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, (k10, _)))))))))))))))))))))))))) = h
  (((0, (0, (Unit{}, (n0, n1)))), ((0, (0, ((({==}, Unit{}), ({==}, {==})), (g0, g1)))), ((h0, (h1, (h2, (h3, (h4, h5))))), (h6, (h7, (h8, (h9, ha))))))), (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10)))))))))))

def blank(+l: Nat, +v: Yes(Slice(l)), +h: Yes(Zeros(Halves(), l))) -> Fc.Helper(Nums(), V(l)):
  blank.of(l, halves(Halves(), l, v, {==}, h))

# such a lane, 4 + n, has the epoch 0, the parity 0, and nobody counted that it is away
def Old(+l: Nat) -> Bool:
  Bool.and(Slice(l), Bool.and(Is(U32.add(Start(l), 431), 0), Bool.and(Is(U32.add(Start(l), 432), 0), Bool.and(Is(U32.add(384, U32.add(90, S.Class(l))), 0), Bool.and(Bool.and(Is(U32.add(Start(l), 470), 0), Is(U32.add(Start(l), 0), 0)), Zeros(Halves(), l))))))

def Olds(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.and(Old(4n+p), Olds(p))

def Old.a(+l: Nat) -> Bool:
  Is(U32.add(Start(l), 431), 0)

def Old.b(+l: Nat) -> Bool:
  Is(U32.add(Start(l), 432), 0)

def Old.c(+l: Nat) -> Bool:
  Is(U32.add(384, U32.add(90, S.Class(l))), 0)

def Old.e(+l: Nat) -> Bool:
  Bool.and(Is(U32.add(Start(l), 470), 0), Is(U32.add(Start(l), 0), 0))

def Old.d(+l: Nat) -> Bool:
  Bool.and(Old.e(l), Zeros(Halves(), l))

def old.slice(+l: Nat, h: Yes(Old(l))) -> Yes(Slice(l)):
  K.and.l(Slice(l), Bool.and(Old.a(l), Bool.and(Old.b(l), Bool.and(Old.c(l), Old.d(l)))), h)

def old.words(+l: Nat, h: Yes(Old(l))) -> K.P2(Yes(Old.a(l)), K.P2(Yes(Old.b(l)), Yes(Old.c(l)))):
  +g = K.and.r(Slice(l), Bool.and(Old.a(l), Bool.and(Old.b(l), Bool.and(Old.c(l), Old.d(l)))), h)
  +k = K.and.r(Old.a(l), Bool.and(Old.b(l), Bool.and(Old.c(l), Old.d(l))), g)
  +m = K.and.r(Old.b(l), Bool.and(Old.c(l), Old.d(l)), k)
  (K.and.l(Old.a(l), Bool.and(Old.b(l), Bool.and(Old.c(l), Old.d(l))), g), (K.and.l(Old.b(l), Bool.and(Old.c(l), Old.d(l)), k), K.and.l(Old.c(l), Old.d(l), m)))

def old.made(+l: Nat, h: Yes(Old(l))) -> Yes(Old.d(l)):
  +g = K.and.r(Slice(l), Bool.and(Old.a(l), Bool.and(Old.b(l), Bool.and(Old.c(l), Old.d(l)))), h)
  +k = K.and.r(Old.a(l), Bool.and(Old.b(l), Bool.and(Old.c(l), Old.d(l))), g)
  +m = K.and.r(Old.b(l), Bool.and(Old.c(l), Old.d(l)), k)
  K.and.r(Old.c(l), Old.d(l), m)

def bank(+l: Nat, +v: Yes(Slice(l)), +p: Yes(Is(U32.add(Start(l), 432), 0)), +a: Yes(Is(U32.add(384, U32.add(90, S.Class(l))), 0))) -> S.Bank.of(Bs(), 8n, 0, l):
  (V(l), (view(l, v), (0, (0, (at(l, 432, 0, v, {==}, p), (reads(U32.add(384, U32.add(90, S.Class(l))), 0, a), {==}))))))

# The lanes 1 to 3
# ----------------

def Notes() -> List<&2, Gc.Spot>:
  [Gc.Spot{Id(), 6n}, N.Piece.spot(1n, 1, 3)]

def Shown() -> List<&2, Gc.Spot>:
  [Gc.Spot{2000n, 2n}]

# the memory of the first lane, and that of the lane 1, in words
def Root() -> S.Space:
  Sh.Space.empty(64n, U32.to_nat(139264), U32.to_nat(139840), 1024n, U32.to_nat(140288), U32.to_nat(147456), Nt.Wd.num{0n})

def Help() -> S.Space:
  Sh.Space.empty(64n, 9216n, 12000n, 9216n, 13000n, U32.to_nat(73728), Nt.Wd.num{0n})

def Cs() -> S.Cells:
  S.Cells{Mem(), Shown(), Notes(), [S.Lane{0n, Root()}, S.Lane{1n, Help()}]}

def Entries() -> List<&2, S.Entry>:
  [S.Entry{Id(), Sn.Off(), S.Phase.given{}, Nil{}}]

def Task() -> S.Task:
  S.Task{None{}, S.Hand.runs{0n}, S.Point.call{Sn.Call.a()}, Entries()}

def Work() -> S.Task:
  S.Task.new(Id(), Sn.Off(), Nil{}, 1n)

def Tasks() -> List<&2, S.Task>:
  [Task(), Work()]

def All() -> S.All:
  S.All{Tasks(), Nil{}, Some{Sn.Call.a()}}

def Fix() -> Ss.Fix:
  Ss.Fix{Layout(), Gc.Lim.none{}, 18n, Nil{}, Nil{}}

def Turn() -> N.Turn:
  N.Turn{Prog(), Fix(), Sn.Start(), 0, 1, 4n}

def Old.lane(+l: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, 8n, G.At.epoch(), x), Yes(U32.is_lt(x, 1)))), Gc.And(N.Made.before(v, 8n, 1), N.Piece.free(l, Cs(), 1, 2, 3)))

def Lane.kind(+l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(Gc.And(S.View.of(Bs(), 1n+l, 8n, v), Gc.And(N.Status.right(v), Fc.Helper(Nums(), v))), Gc.Alt(Old.lane(l, v), Gc.And(S.Link.is(v, 8n, G.At.epoch(), 1), N.Lane.has(Turn(), Prog(), 1, 4n, Tasks(), Nil{}, Cs(), Bs(), v, 1, 2, 3, l)))))

# a free lane whose piece is a note. a: that it is one of the notes
def free(+l: Nat, +v: Yes(Slice(1n+l)), z: Yes(Is(U32.add(Start(1n+l), 0), 0)), e: Yes(Is(U32.add(Start(1n+l), 431), 1)), a: Yes(Is(U32.add(Start(1n+l), 488), 0)), b: Yes(Is(U32.add(Start(1n+l), 401), 0)), b1: Yes(Is(U32.add(Start(1n+l), 428), 0)), b2: Yes(Is(U32.add(Start(1n+l), 429), 0)), c: Yes(Is(U32.add(Start(1n+l), 470), 0)), f: Yes(Is(U32.add(Start(1n+l), 471), 0)), bl: Yes(Zeros(Halves(), 1n+l)),
  none: {S.Spaces.of(N.Cells.lanes(Cs()), 1n+l) == None{} : Maybe<&2, S.Space>}, note: Gc.Alt(Gc.Le(1n+U32.to_nat(2), 1n+l), N.Notes.have(Notes(), N.Piece.spot(l, 1, 3)))) -> Lane.kind(l):
  (V(1n+l), ((view(1n+l, v), (at(1n+l, 0, 0, v, {==}, z), blank(1n+l, v, bl))), Inr{(at(1n+l, 431, 1, v, {==}, e), (Inl{at(1n+l, 471, 0, v, {==}, f)}, (Inl{at(1n+l, 488, 0, v, {==}, a)}, (Inr{Inl{(at(1n+l, 401, 0, v, {==}, b), (at(1n+l, 428, 0, v, {==}, b1), at(1n+l, 429, 0, v, {==}, b2)))}}, Inr{((0, (at(1n+l, 470, 0, v, {==}, c), {==})), (none, note))}))))}))

# its piece has 8 pages
def in.piece() -> N.Piece.has(N.Piece.spot(0n, 1, 3), S.Space.spans(Layout(), Help()), N.Space.last(Help())):
  ((({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))), K.eq.nat(U32.to_nat(73728), Nat.add(Nat.mul(8n, 8192n), Nat.mul(1n, 8192n)), {==}))

def lane.one() -> Lane.kind(0n):
  (V(1n), ((view(1n, {==}), (at(1n, 0, 0, {==}, {==}, {==}), blank(1n, {==}, {==}))), Inr{(at(1n, 431, 1, {==}, {==}, {==}), (Inl{at(1n, 471, 0, {==}, {==}, {==})}, (Inl{at(1n, 488, 0, {==}, {==}, {==})}, (Inl{{==}}, Inl{((at(1n, 470, 2, {==}, {==}, {==}), {==}), (Help(), ({==}, (in.piece(), ((at(1n, 42, S.Bytes(13000n), {==}, {==}, {==}), {==}), Inl{{==}})))))}))))}))

def lane.two() -> Lane.kind(1n):
  free(1n, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Inr{Inr{Inl{{==}}}})

def lane.three() -> Lane.kind(2n):
  free(2n, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Inl{{==}})

def lanes(n: Nat, +h: Yes(Olds(n))) -> N.Lanes.now(Nat.add(n, 3n), Turn(), Prog(), 1, 4n, Tasks(), Nil{}, Cs(), Bs(), 1, 2, 3):
  match n:
    case 0n:
      (lane.three(), (lane.two(), (lane.one(), Unit{})))
    case 1n++p:
      +o = K.and.l(Old(4n+p), Olds(p), h)
      +v = old.slice(4n+p, o)
      %Equal.sym(Nat, Nat.add(p, 3n), 3n+p, K.add.comm(p, 3n)) : Gc.And(Lane.kind(_), N.Lanes.now(Nat.add(p, 3n), Turn(), Prog(), 1, 4n, Tasks(), Nil{}, Cs(), Bs(), 1, 2, 3))
      ((V(4n+p), ((view(4n+p, v), (at(4n+p, 0, 0, v, {==}, K.and.r(Is(U32.add(Start(4n+p), 470), 0), Is(U32.add(Start(4n+p), 0), 0), K.and.l(Old.e(4n+p), Zeros(Halves(), 4n+p), old.made(4n+p, o)))), blank(4n+p, v, K.and.r(Old.e(4n+p), Zeros(Halves(), 4n+p), old.made(4n+p, o))))), Inl{((0, (at(4n+p, 431, 0, v, {==}, K.p2.fst(Yes(Old.a(4n+p)), K.P2(Yes(Old.b(4n+p)), Yes(Old.c(4n+p))), old.words(4n+p, o))), {==})), ((0, (at(4n+p, 470, 0, v, {==}, K.and.l(Is(U32.add(Start(4n+p), 470), 0), Is(U32.add(Start(4n+p), 0), 0), K.and.l(Old.e(4n+p), Zeros(Halves(), 4n+p), old.made(4n+p, o)))), {==})), ({==}, Inl{{==}})))})),
        lanes(p, K.and.r(Old(4n+p), Olds(p), h)))

# The boards and the banks
# ------------------------

def board(+l: Nat, +x: S.Board, +v: Yes(Slice(l)), e: Yes(Is(U32.add(Start(l), 493), S.Board.word(x, 1))), k: N.Board.epoch(S.Board.word(x, 1), 1), fine: S.Board.ids.fine(x, Tasks(), l), sm: N.Board.small(x), rs: S.Board.records(S.Board.offers(x), V(l), 8n, 110)) -> N.Board.now(Bs(), 8n, 0, 1, Tasks(), l):
  (V(l), (view(l, v), (S.Board.word(x, 1), (at(l, 493, S.Board.word(x, 1), v, {==}, e), Inr{(k, (x, ({==}, ((fine, sm), rs))))}))))

def boards() -> N.Boards.now(4n, Bs(), 8n, 0, 1, Tasks()):
  (board(3n, Busy.board(), {==}, {==}, {==}, (({==}, (Nil{}, {==})), Inl{{==}}), {==}, Unit{}), (board(2n, Free.board(), {==}, {==}, {==}, (({==}, (Nil{}, {==})), Inr{{==}}), {==}, Unit{}),
    (board(1n, Help.board(), {==}, {==}, {==}, (({==}, (Nil{}, {==})), Inl{{==}}), {==}, Unit{}), (board(0n, Busy.board(), {==}, {==}, {==}, (({==}, (Nil{}, {==})), Inl{{==}}), {==}, Unit{}), Unit{}))))

def bank.parity(+l: Nat, w: K.P2(Yes(Is(U32.add(Start(l), 431), 0)), K.P2(Yes(Is(U32.add(Start(l), 432), 0)), Yes(Is(U32.add(384, U32.add(90, S.Class(l))), 0))))) -> Yes(Is(U32.add(Start(l), 432), 0)):
  (_, (a, _)) = w
  a

def bank.away(+l: Nat, w: K.P2(Yes(Is(U32.add(Start(l), 431), 0)), K.P2(Yes(Is(U32.add(Start(l), 432), 0)), Yes(Is(U32.add(384, U32.add(90, S.Class(l))), 0))))) -> Yes(Is(U32.add(384, U32.add(90, S.Class(l))), 0)):
  (_, (_, a)) = w
  a

def bank.next(+l: Nat, h: S.Bank.of(Bs(), 8n, 0, l), +e: {N.Bank.next(0, 4n, 4n, l) == 0 : U32}) -> S.Bank.of(Bs(), 8n, N.Bank.next(0, 4n, 4n, l), l):
  %Equal.sym(U32, N.Bank.next(0, 4n, 4n, l), 0, e) : S.Bank.of(Bs(), 8n, _, l)
  h

def next.zero(p: Nat) -> {N.Bank.next(0, 4n, 4n, 4n+p) == 0 : U32}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def banks.old(n: Nat, +h: Yes(Olds(n))) -> N.Banks.next(Nat.add(n, 3n), Bs(), 8n, 0, 4n, 4n):
  match n:
    case 0n:
      (bank(3n, {==}, {==}, {==}), (bank(2n, {==}, {==}, {==}), (bank(1n, {==}, {==}, {==}), Unit{})))
    case 1n++p:
      +o = K.and.l(Old(4n+p), Olds(p), h)
      +w = old.words(4n+p, o)
      %Equal.sym(Nat, Nat.add(p, 3n), 3n+p, K.add.comm(p, 3n)) : Gc.And(S.Bank.of(Bs(), 8n, N.Bank.next(0, 4n, 4n, 1n+_), 1n+_), N.Banks.next(Nat.add(p, 3n), Bs(), 8n, 0, 4n, 4n))
      (bank.next(4n+p, bank(4n+p, old.slice(4n+p, o), bank.parity(4n+p, w), bank.away(4n+p, w)), next.zero(p)), banks.old(p, K.and.r(Old(4n+p), Olds(p), h)))

# The first lane
# --------------

def both.self(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat) -> S.Words.both(n, v, b, i, v, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ({==}, both.self(p, v, b, i))

# the word i of the slice of the lane 0 or 1
def root(+l: Nat, +i: U32, +x: U32, +v: Yes(Slice(l)), lt: Yes(U32.is_lt(i, 512)), e: Yes(Is(U32.add(Start(l), i), x))) -> {Me.Read(V(l), 0, i) == Some{x} : Maybe<&2, U32>}:
  at(l, i, x, v, lt, e)

# the address a, at the place i of 64 bits
def adr(+l: Nat, +v: Yes(Slice(l)), +i: Nat, +a: Nat, +x: U32, low: Cc.Low(a), e: {Cd.Low8(a) == x : U32}, lt: Yes(U32.is_lt(Ls.At(i), 512)), lt2: Yes(U32.is_lt(U32.add(Ls.At(i), 1), 512)), h: Yes(Is(U32.add(Start(l), Ls.At(i)), x)), g: Yes(Is(U32.add(Start(l), U32.add(Ls.At(i), 1)), 0))) ->
  Ls.Has(Nums(), Nt.Wd.adr{a}, V(l), 0, i):
  Cc.adr.has(Nums(), a, V(l), i, low, ((%Equal.sym(U32, Cd.Low8(a), x, e) : {Me.Read(V(l), 0, Ls.At(i)) == Some{_} : Maybe<&2, U32>}; at(l, Ls.At(i), x, v, lt, h)), at(l, U32.add(Ls.At(i), 1), 0, v, lt2, g)))

def zero(+l: Nat, +v: Yes(Slice(l)), +i: Nat, lt: Yes(U32.is_lt(Ls.At(i), 512)), lt2: Yes(U32.is_lt(U32.add(Ls.At(i), 1), 512)), h: Yes(Is(U32.add(Start(l), Ls.At(i)), 0)), g: Yes(Is(U32.add(Start(l), U32.add(Ls.At(i), 1)), 0))) -> Ls.Has(Nums(), Nt.Wd.num{0n}, V(l), 0, i):
  (0, (0, ((({==}, Unit{}), ({==}, {==})), (at(l, Ls.At(i), 0, v, lt, h), at(l, U32.add(Ls.At(i), 1), 0, v, lt2, g)))))

def root.a8() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(139264)}, V(0n), 0, 8n):
  adr(0n, {==}, 8n, U32.to_nat(139264), 1114112, Rc.low(139264, U32.to_nat(139264), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.a9() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(139840)}, V(0n), 0, 9n):
  adr(0n, {==}, 9n, U32.to_nat(139840), 1118720, Rc.low(139840, U32.to_nat(139840), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.a10() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(140288)}, V(0n), 0, 10n):
  adr(0n, {==}, 10n, U32.to_nat(140288), 1122304, Rc.low(140288, U32.to_nat(140288), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.a11() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(140352)}, V(0n), 0, 11n):
  adr(0n, {==}, 11n, U32.to_nat(140352), 1122816, Rc.low(140352, U32.to_nat(140352), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.a12() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(140288)}, V(0n), 0, 12n):
  adr(0n, {==}, 12n, U32.to_nat(140288), 1122304, Rc.low(140288, U32.to_nat(140288), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.a13() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(140352)}, V(0n), 0, 13n):
  adr(0n, {==}, 13n, U32.to_nat(140352), 1122816, Rc.low(140352, U32.to_nat(140352), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.a14() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(147456)}, V(0n), 0, 14n):
  adr(0n, {==}, 14n, U32.to_nat(147456), 1179648, Rc.low(147456, U32.to_nat(147456), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.a20() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(139264)}, V(0n), 0, 20n):
  adr(0n, {==}, 20n, U32.to_nat(139264), 1114112, Rc.low(139264, U32.to_nat(139264), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.a21() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(140288)}, V(0n), 0, 21n):
  adr(0n, {==}, 21n, U32.to_nat(140288), 1122304, Rc.low(140288, U32.to_nat(140288), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.a25() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(139840)}, V(0n), 0, 25n):
  adr(0n, {==}, 25n, U32.to_nat(139840), 1118720, Rc.low(139840, U32.to_nat(139840), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.a27() -> Ls.Has(Nums(), Nt.Wd.adr{U32.to_nat(1024)}, V(0n), 0, 27n):
  adr(0n, {==}, 27n, U32.to_nat(1024), 8192, Rc.low(1024, U32.to_nat(1024), {==}, {==}), {==}, {==}, {==}, {==}, {==})

def root.space() -> S.Space.at(Nums(), V(0n), Root()):
  ((root.a8(),
    (root.a9(),
    (root.a10(),
    (root.a11(),
    (root.a12(),
    (root.a13(),
    (root.a14(),
    (zero(0n, {==}, 15n, {==}, {==}, {==}, {==}),
    Unit{})))))))),
    (root.a20(), (root.a21(), (zero(0n, {==}, 22n, {==}, {==}, {==}, {==}), (root.a25(), root.a27())))))

def help.space() -> S.Space.at(Nums(), V(1n), Help()):
  ((adr(1n, {==}, 8n, U32.to_nat(9216), 73728, Rc.low(9216, U32.to_nat(9216), {==}, {==}), {==}, {==}, {==}, {==}, {==}),
    (adr(1n, {==}, 9n, U32.to_nat(12000), 96000, Rc.low(12000, U32.to_nat(12000), {==}, {==}), {==}, {==}, {==}, {==}, {==}),
    (adr(1n, {==}, 10n, U32.to_nat(13000), 104000, Rc.low(13000, U32.to_nat(13000), {==}, {==}), {==}, {==}, {==}, {==}, {==}),
    (adr(1n, {==}, 11n, U32.to_nat(13064), 104512, Rc.low(13064, U32.to_nat(13064), {==}, {==}), {==}, {==}, {==}, {==}, {==}),
    (adr(1n, {==}, 12n, U32.to_nat(13000), 104000, Rc.low(13000, U32.to_nat(13000), {==}, {==}), {==}, {==}, {==}, {==}, {==}),
    (adr(1n, {==}, 13n, U32.to_nat(13064), 104512, Rc.low(13064, U32.to_nat(13064), {==}, {==}), {==}, {==}, {==}, {==}, {==}),
    (adr(1n, {==}, 14n, U32.to_nat(73728), 589824, Rc.low(73728, U32.to_nat(73728), {==}, {==}), {==}, {==}, {==}, {==}, {==}),
    (zero(1n, {==}, 15n, {==}, {==}, {==}, {==}),
    Unit{})))))))),
    (adr(1n, {==}, 20n, U32.to_nat(9216), 73728, Rc.low(9216, U32.to_nat(9216), {==}, {==}), {==}, {==}, {==}, {==}, {==}), (adr(1n, {==}, 21n, U32.to_nat(13000), 104000, Rc.low(13000, U32.to_nat(13000), {==}, {==}), {==}, {==}, {==}, {==}, {==}), (zero(1n, {==}, 22n, {==}, {==}, {==}, {==}), (adr(1n, {==}, 25n, U32.to_nat(12000), 96000, Rc.low(12000, U32.to_nat(12000), {==}, {==}), {==}, {==}, {==}, {==}, {==}), adr(1n, {==}, 27n, U32.to_nat(9216), 73728, Rc.low(9216, U32.to_nat(9216), {==}, {==}), {==}, {==}, {==}, {==}, {==}))))))

# a word w at the place i of 64 bits
def word(+l: Nat, +v: Yes(Slice(l)), +i: Nat, +w: Nt.Wd, k: Lr.Is(Nums(), w, Lo(w), Hi(w)), lt: Yes(U32.is_lt(Ls.At(i), 512)), lt2: Yes(U32.is_lt(U32.add(Ls.At(i), 1), 512)), h: Yes(Is(U32.add(Start(l), Ls.At(i)), Lo(w))), g: Yes(Is(U32.add(Start(l), U32.add(Ls.At(i), 1)), Hi(w)))) -> Ls.Has(Nums(), w, V(l), 0, i):
  (Lo(w), (Hi(w), (k, (at(l, Ls.At(i), Lo(w), v, lt, h), at(l, U32.add(Ls.At(i), 1), Hi(w), v, lt2, g)))))

# Each word of the memory, for both lanes
# ---------------------------------------

def Up(n: Nat, +i: Nat) -> Nat:
  match n:
    case 0n:
      i
    case 1n+p:
      Up(p, 1n+i)

# the memory has the n words from the word i on
def Mems(n: Nat, +i: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.and(Bool.and(Me.Has(Cells(), Ls.At(i)), Me.Has(Cells(), U32.add(Ls.At(i), 1))), Mems(p, 1n+i))

def Cell.value(+i: U32) -> U32:
  U32{Mm.Buffer.word(Cells(), i)}

def cell.some(+l: Nat, q: Bool, +i: U32, e: {Me.Has(Cells(), i) == q : Bool}, h: Yes(q)) -> {Me.Read(V(l), 1, i) == Some{Cell.value(i)} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Me.Has(Cells(), i), True{}, Equal.trans(Bool, Me.Has(Cells(), i), q, True{}, e, h)) : {Bool.pick(Maybe<&2, U32>, _, Some{Cell.value(i)}, None{}) == Some{Cell.value(i)} : Maybe<&2, U32>}
  {==}

def Words(+l: Nat, +ws: List<&2, Nt.Wd>, +i: Nat) -> Data:
  Lw.Words(ws, Nums(), Marks(), V(l), 1, i)

def raws(n: Nat, +l: Nat, +i: Nat, +ws: List<&2, Nt.Wd>, +h: Yes(Mems(n, i)), k: Words(l, ws, Up(n, i))) -> Words(l, Raws(n, ws), i):
  match n:
    case 0n:
      k
    case 1n++p:
      +a = Me.Has(Cells(), Ls.At(i))
      +b = Me.Has(Cells(), U32.add(Ls.At(i), 1))
      +c = K.and.l(Bool.and(a, b), Mems(p, 1n+i), h)
      ((Cell.value(Ls.At(i)), (Cell.value(U32.add(Ls.At(i), 1)), (Unit{}, (cell.some(l, a, Ls.At(i), {==}, K.and.l(a, b, c)), cell.some(l, b, U32.add(Ls.At(i), 1), {==}, K.and.r(a, b, c)))))),
        raws(p, l, 1n+i, ws, K.and.r(Bool.and(a, b), Mems(p, 1n+i), h), k))

def mem.done(+l: Nat) -> Lw.Has(Nums(), Marks(), Done(), V(l), 1, 2n):
  (Lo(Done()), (Hi(Done()), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==}))))

def mem.none(+l: Nat) -> Lw.Has(Nums(), Marks(), Nt.Wd.none{}, V(l), 1, 3n):
  (Lo(Nt.Wd.none{}), (Hi(Nt.Wd.none{}), ((({==}, Unit{}), ({==}, {==})), ({==}, {==}))))

def mem.ptr(+l: Nat, +i: Nat, h: W.Holds(V(l), 1, Ls.At(i), Lo(Frame()), Hi(Frame()))) -> Lw.Has(Nums(), Marks(), Frame(), V(l), 1, i):
  (Lo(Frame()), (Hi(Frame()), ((({==}, Unit{}), ({==}, {==})), h)))

def mem.bottom(+l: Nat) -> Lw.Has(Nums(), Marks(), Bottom(), V(l), 1, 2001n):
  (Lo(Bottom()), (Hi(Bottom()), ((({==}, Unit{}), ({==}, {==})), ({==}, {==}))))

# the header of F, with its flag
def mem.head(+l: Nat) -> Lw.Has(Nums(), Marks(), Head(), V(l), 1, 2000n):
  (Lo(Head()), (Head.high(), ((Nt.Fn.rt{0n}, (({==}, {==}), ({==}, {==}))), ({==}, {==}))))

def mem.count(+l: Nat, +i: Nat, h: W.Holds(V(l), 1, Ls.At(i), Lo(Count()), Hi(Count()))) -> Lw.Has(Nums(), Marks(), Count(), V(l), 1, i):
  (Lo(Count()), (Hi(Count()), ((({==}, Unit{}), ({==}, {==})), h)))

def mem.kept(+l: Nat, +i: Nat, h: W.Holds(V(l), 1, Ls.At(i), Lo(Kept()), Hi(Kept()))) -> Lw.Has(Nums(), Marks(), Kept(), V(l), 1, i):
  (Lo(Kept()), (Hi(Kept()), ((({==}, Unit{}), ({==}, {==})), h)))

def words.f0(+l: Nat) -> Words(l, Far.s0(), 12100n):
  (mem.ptr(l, 12100n, ({==}, {==})), Unit{})

def words.f1(+l: Nat) -> Words(l, Far.s1(), 11776n):
  raws(324n, l, 11776n, Far.s0(), {==}, words.f0(l))

def words.f2(+l: Nat) -> Words(l, Far.s2(), 11264n):
  raws(512n, l, 11264n, Far.s1(), {==}, words.f1(l))

def words.f3(+l: Nat) -> Words(l, Far.s3(), 10752n):
  raws(512n, l, 10752n, Far.s2(), {==}, words.f2(l))

def words.f4(+l: Nat) -> Words(l, Far.s4(), 10240n):
  raws(512n, l, 10240n, Far.s3(), {==}, words.f3(l))

def words.f5(+l: Nat) -> Words(l, Far.s5(), 9728n):
  raws(512n, l, 9728n, Far.s4(), {==}, words.f4(l))

def words.f6(+l: Nat) -> Words(l, Far.s6(), 9216n):
  raws(512n, l, 9216n, Far.s5(), {==}, words.f5(l))

def words.e0(+l: Nat) -> Words(l, End.s0(), 9215n):
  (mem.kept(l, 9215n, ({==}, {==})), words.f6(l))

def words.e1(+l: Nat) -> Words(l, End.s1(), 8703n):
  raws(512n, l, 8703n, End.s0(), {==}, words.e0(l))

def words.t0(+l: Nat) -> Words(l, Tail.s0(), 8256n):
  (mem.count(l, 8256n, ({==}, {==})), (mem.ptr(l, 8257n, ({==}, {==})), raws(445n, l, 8258n, End.s1(), {==}, words.e1(l))))

def words.t1(+l: Nat) -> Words(l, Tail.s1(), 7745n):
  raws(511n, l, 7745n, Tail.s0(), {==}, words.t0(l))

def words.t2(+l: Nat) -> Words(l, Tail.s2(), 7233n):
  raws(512n, l, 7233n, Tail.s1(), {==}, words.t1(l))

def words.t3(+l: Nat) -> Words(l, Tail.s3(), 6721n):
  raws(512n, l, 6721n, Tail.s2(), {==}, words.t2(l))

def words.t4(+l: Nat) -> Words(l, Tail.s4(), 6209n):
  raws(512n, l, 6209n, Tail.s3(), {==}, words.t3(l))

def words.t5(+l: Nat) -> Words(l, Tail.s5(), 5697n):
  raws(512n, l, 5697n, Tail.s4(), {==}, words.t4(l))

def words.t6(+l: Nat) -> Words(l, Tail.s6(), 5185n):
  raws(512n, l, 5185n, Tail.s5(), {==}, words.t5(l))

def words.t7(+l: Nat) -> Words(l, Tail.s7(), 4673n):
  raws(512n, l, 4673n, Tail.s6(), {==}, words.t6(l))

def words.t8(+l: Nat) -> Words(l, Tail.s8(), 4161n):
  raws(512n, l, 4161n, Tail.s7(), {==}, words.t7(l))

def words.t9(+l: Nat) -> Words(l, Tail.s9(), 3649n):
  raws(512n, l, 3649n, Tail.s8(), {==}, words.t8(l))

def words.t10(+l: Nat) -> Words(l, Tail.s10(), 3137n):
  raws(512n, l, 3137n, Tail.s9(), {==}, words.t9(l))

def words.t11(+l: Nat) -> Words(l, Tail.s11(), 2625n):
  raws(512n, l, 2625n, Tail.s10(), {==}, words.t10(l))

def words.t12(+l: Nat) -> Words(l, Tail.s12(), 2113n):
  raws(512n, l, 2113n, Tail.s11(), {==}, words.t11(l))

def words.m0(+l: Nat) -> Words(l, Mid.s0(), 2000n):
  (mem.head(l), (mem.bottom(l), (mem.ptr(l, 2002n, ({==}, {==})), raws(110n, l, 2003n, Tail.s12(), {==}, words.t12(l)))))

def words.m1(+l: Nat) -> Words(l, Mid.s1(), 1488n):
  raws(511n, l, 1488n, Con{Frame(), Mid.s0()}, {==}, (mem.ptr(l, 1999n, ({==}, {==})), words.m0(l)))

def words.m2(+l: Nat) -> Words(l, Mid.s2(), 976n):
  raws(47n, l, 976n, Con{Kept(), Raws(464n, Mid.s1())}, {==}, (mem.kept(l, 1023n, ({==}, {==})), raws(464n, l, 1024n, Mid.s1(), {==}, words.m1(l))))

def words.m3(+l: Nat) -> Words(l, Mid.s3(), 464n):
  raws(512n, l, 464n, Mid.s2(), {==}, words.m2(l))

def words.low(+l: Nat) -> Words(l, Low(), 64n):
  (mem.count(l, 64n, ({==}, {==})), (mem.ptr(l, 65n, ({==}, {==})), raws(398n, l, 66n, Mid.s3(), {==}, words.m3(l))))

def memory(+l: Nat) -> Words(l, Mem(), 0n):
  raws(2n, l, 0n, Con{Done(), Con{Nt.Wd.none{}, Raws(60n, Low())}}, {==}, (mem.done(l), (mem.none(l), raws(60n, l, 4n, Low(), {==}, words.low(l)))))

# What the words hold
# -------------------

def Lay() -> S.Lay:
  S.Lay{Nil{}, Nil{}}

# a pointer to F is F, on the bottom frame
def frame.of(+y: S.Lay, e: {y == Lay() : S.Lay}) -> S.Holds(Mem(), y, Shown(), Re.Frames.tree([Sn.Fr()]), Frame()):
  %Equal.sym(S.Lay, y, Lay(), e) : S.Holds(Mem(), _, Shown(), Re.Frames.tree([Sn.Fr()]), Frame())
  Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{Inl{(Inl{({==}, {==})}, ({==}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{}))))}}}))))}

def frame.at(+a: Nat, e: {Nt.Mem.get(Mem(), a) == Frame() : Nt.Wd}) -> S.Holds(Mem(), Lay(), Shown(), Re.Frames.tree([Sn.Fr()]), Nt.Mem.get(Mem(), a)):
  %Equal.sym(Nt.Wd, Nt.Mem.get(Mem(), a), Frame(), e) : S.Holds(Mem(), Lay(), Shown(), Re.Frames.tree([Sn.Fr()]), _)
  frame.of(Lay(), {==})

def record() -> S.Record.at(Cs(), Id(), Sn.Fr(), Nil{}):
  (Inl{({==}, {==})}, ({==}, frame.at(Id(), {==})))

def records() -> S.Records.at(Entries(), Cs()):
  (record(), Unit{})

# The first lane, at the call of A
# --------------------------------

# there are no arrays
def flats() -> Ah.Flats(Mem(), N.Pages.most()):
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==}))))))

def arrays() -> S.Arrays.at(0n, Nums(), V(0n), Mem(), Root()):
  (((Unit{}, (1n, ({==}, ({==}, ({==}, ((root(0n, 36, 1, {==}, {==}, {==}), root(0n, 37, 0, {==}, {==}, {==})), (root(0n, 38, 1, {==}, {==}, {==}), root(0n, 39, 0, {==}, {==}, {==})))))))), Unit{}),
    (18n, ({==}, (18n, ({==}, ({==}, ({==}, ((root(0n, 32, 18, {==}, {==}, {==}), root(0n, 33, 0, {==}, {==}, {==})), (root(0n, 34, 18, {==}, {==}, {==}), root(0n, 35, 0, {==}, {==}, {==}))))))))))

def Cpu(+pc: U32) -> S.Cpu:
  S.Cpu{pc, 72, 76, 1, 4294967295}

def Root.args() -> List<&2, Nt.Wd>:
  [Frame()]

def root.args() -> Ls.Words(Root.args(), Nums(), V(0n), 0, 72n):
  (word(0n, {==}, 72n, Frame(), (({==}, Unit{}), ({==}, {==})), {==}, {==}, {==}, {==}), Unit{})

def root.holds() -> S.Holds.all(Mem(), Lay(), Shown(), Ss.Call.trees(Sn.Call.a()), Root.args()):
  (frame.of(Lay(), {==}), Unit{})

def root.call() -> N.Call.at(Nums(), Marks(), 4n, 0n, Sn.Call.a(), Frame(), Cpu(6), V(0n), Cs(), Root()):
  (False{}, (5, (Root.args(), (({==}, ({==}, {==})), ({==}, ({==}, (root.args(), (({==}, root.holds()), (memory(0n), (root.space(), ((({==}, {==}), ((root(0n, 57, 0, {==}, {==}, {==}), Unit{}), adr(0n, {==}, 28n, U32.to_nat(140288), 1122304, Rc.low(140288, U32.to_nat(140288), {==}, {==}), {==}, {==}, {==}, {==}, {==}))), (arrays(), (flats(), ({==}, ((root(0n, 0, 0, {==}, {==}, {==}), root(0n, 5, 0, {==}, {==}, {==})), ((305, (True{}, ({==}, (root(0n, 64, 338, {==}, {==}, {==}), root(0n, 65, 68, {==}, {==}, {==}))))), Unit{}))))))))))))))))

# what N.Lane.goes says, for a lane that is at its call now, in any memory m
def status(l: Nat, +v: Mm.Buffers, +d0: S.Control.is(v, 0, 0)) -> N.Status.now(l, 8n, v, v):
  match l:
    case 0n:
      Inl{(d0, Inl{d0})}
    case 1n++p:
      Inl{d0}

def now(+l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +s: S.Space, +v: Mm.Buffers, +x: S.Cpu, +k: Nt.Wd,
  a: N.Call.at(Nums(), Marks(), 4n, l, c, k, x, v, S.Cells{m, shown, notes, ss}, s), b: S.Vars.cpu(S.Cpu.vars(x, Gr.U(8n)), x), d: S.Cpu.stands(x, v), d0: S.Control.is(v, 0, 0), d1: N.Arrays.none(l, v), fa: N.Helper.far(l, Layout(), v, shown, s), e: {W.Size(v, 1) == Some{294912} : Maybe<&2, U32>}, q: N.Calls.in(v, 8n), cp: Se.Cap.now(l, s, v, 8n), w: N.Task.words(own, c, k, es, Nil{}, Nil{}, v, 8n, S.Cells{m, shown, notes, ss}, s), few: Gc.Le(Nat.add(N.Task.count(own, es, Nil{}), 0n), 24n)) ->
  N.Lane.goes(Prog(), l, own, c, es, S.Cells{m, shown, notes, ss}, s, v):
  (x, (x, (v, (v, (m, (shown, (0n, (Nil{}, (k, (False{}, (((q, fa), a), (({==}, ({==}, (b, {==}))), ((d, ((status(l, v, d0), Inl{{==}}), d1)), (Nil{}, (Nil{}, (v, (Unit{}, ((Nil{}, {==}), (({==}, few), ((Se.held.refl(l, Layout(), S.Cells{m, shown, notes, ss}, s, v, 8n, 294912, e, cp), both.self(4n, v, 0, Nat.add(Sl2.Slice.links(8n), 96n))), w))))))))))))))))))))

def saved(+l: Nat, +v: Yes(Slice(l)), +pc: U32, a: Yes(Is(U32.add(Start(l), 6), pc)), b: Yes(Is(U32.add(Start(l), 7), 72)), c: Yes(Is(U32.add(Start(l), 8), 76)), d: Yes(Is(U32.add(Start(l), 9), 1)), e: Yes(Is(U32.add(Start(l), 10), 4294967295))) -> S.Cpu.saved(Cpu(pc), V(l)):
  (at(l, 6, pc, v, {==}, a), (at(l, 7, 72, v, {==}, b), (at(l, 8, 76, v, {==}, c), (at(l, 9, 1, v, {==}, d), at(l, 10, 4294967295, v, {==}, e)))))

def root.words() -> N.Task.words(None{}, Sn.Call.a(), Frame(), Entries(), Nil{}, Nil{}, V(0n), 8n, Cs(), Root()):
  ((Entries(), (Nil{}, ({==}, ({==}, (Unit{}, ({==}, (root(0n, 428, 1, {==}, {==}, {==}), (1, (root(0n, 429, 1, {==}, {==}, {==}), Inl{{==}}))))))))), (root(0n, 404, 1, {==}, {==}, {==}), (Unit{}, (((root(0n, 448, S.Bytes(Id()), {==}, {==}, {==}), root(0n, 449, 1, {==}, {==}, {==})), Unit{}), ((Inr{(root(0n, 405, 0, {==}, {==}, {==}), ({==}, Unit{}))}, Inl{root(0n, 405, 0, {==}, {==}, {==})}), (({==}, (0n, ({==}, ({==}, {==})))), ((frame.at(65n, {==}), ({==}, {==})), Unit{})))))))

def root.goes() -> N.Lane.goes(Prog(), 0n, None{}, Sn.Call.a(), Entries(), Cs(), Root(), V(0n)):
  now(0n, None{}, Sn.Call.a(), Entries(), Mem(), Shown(), Notes(), N.Cells.lanes(Cs()), Root(), V(0n), Cpu(6), Frame(), root.call(), ({==}, ({==}, ({==}, ({==}, {==})))), (saved(0n, {==}, 6, {==}, {==}, {==}, {==}, {==}), {==}), root(0n, 0, 0, {==}, {==}, {==}), Unit{}, Unit{},
    {==}, ((root(0n, 480, 0, {==}, {==}, {==}), root(0n, 481, 0, {==}, {==}, {==})), {==}), (4, (root(0n, 433, 4, {==}, {==}, {==}), {==})), root.words(), {==})

def root.task() -> N.Task.goes(Prog(), 1, Nil{}, Cs(), Bs(), Task()):
  (records(), (V(0n), (view(0n, {==}), (root(0n, 431, 1, {==}, {==}, {==}), ((root(0n, 401, 0, {==}, {==}, {==}), (root(0n, 503, 0, {==}, {==}, {==}), (0, (root(0n, 487, 0, {==}, {==}, {==}), (Unit{}, (Inl{{==}}, {==})))))), (Root(), ({==}, Inl{root.goes()})))))))

# The lane 1, at the call of F with a hole
# ----------------------------------------

def Help.call() -> Ss.Call:
  S.Offer.enter(Sn.Off(), Nil{})

def Help.args() -> List<&2, Nt.Wd>:
  [Nt.Wd.opq{}, Frame()]

def help.args() -> Ls.Words(Help.args(), Nums(), V(1n), 0, 72n):
  (word(1n, {==}, 72n, Nt.Wd.opq{}, (({==}, Unit{}), ({==}, {==})), {==}, {==}, {==}, {==}), (word(1n, {==}, 73n, Frame(), (({==}, Unit{}), ({==}, {==})), {==}, {==}, {==}, {==}), Unit{}))

def help.holds() -> S.Holds.all(Mem(), Lay(), Shown(), Ss.Call.trees(Help.call()), Help.args()):
  (Inl{({==}, {==})}, (frame.of(Lay(), {==}), Unit{}))

# the arrays are empty
def zeros() -> S.Words.zero(17n, V(1n), 2):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))

def r1(+i: U32, lt: Yes(U32.is_lt(i, 512)), h: Yes(Is(U32.add(Start(1n), i), 0))) -> S.Control.is(V(1n), i, 0):
  root(1n, i, 0, {==}, lt, h)

def bare() -> S.Arrays.at(1n, Nums(), V(1n), Mem(), Help()):
  (zeros(), (((Unit{}, (1n, ({==}, ({==}, ({==}, ((r1(36, {==}, {==}), r1(37, {==}, {==})), (r1(38, {==}, {==}), r1(39, {==}, {==})))))))), (Unit{}, Unit{})),
    (18n, ({==}, ({==}, ({==}, ((r1(32, {==}, {==}), r1(33, {==}, {==})), (r1(34, {==}, {==}), r1(35, {==}, {==})))))))))

def help.call() -> N.Call.at(Nums(), Marks(), 4n, 1n, Help.call(), Frame(), Cpu(106), V(1n), Cs(), Help()):
  (False{}, (105, (Help.args(), (({==}, ({==}, {==})), ({==}, ({==}, (help.args(), (({==}, help.holds()), (memory(1n), (help.space(), ((({==}, {==}), ((root(1n, 57, 0, {==}, {==}, {==}), (({==}, {==}), {==})), adr(1n, {==}, 28n, U32.to_nat(13000), 104000, Rc.low(13000, U32.to_nat(13000), {==}, {==}), {==}, {==}, {==}, {==}, {==}))),
    (bare(), (flats(), ({==}, ((root(1n, 0, 0, {==}, {==}, {==}), root(1n, 5, 0, {==}, {==}, {==})),
      (((root(1n, 64, 0, {==}, {==}, {==}), root(1n, 65, 0, {==}, {==}, {==})), ((root(1n, 32, 0, {==}, {==}, {==}), root(1n, 34, 0, {==}, {==}, {==})), (root(1n, 36, 0, {==}, {==}, {==}), root(1n, 38, 0, {==}, {==}, {==})))), {==}))))))))))))))))

def Help.own() -> S.Own:
  S.Own{Id(), Sn.Off(), Nil{}}

def help.words() -> N.Task.words(Some{Help.own()}, Help.call(), Frame(), Nil{}, Nil{}, Nil{}, V(1n), 8n, Cs(), Help()):
  ((Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, ({==}, (root(1n, 428, 1, {==}, {==}, {==}), (1, (root(1n, 429, 1, {==}, {==}, {==}), Inl{{==}}))))))))), (root(1n, 404, 1, {==}, {==}, {==}), ((root(1n, 448, S.Bytes(Id()), {==}, {==}, {==}), (root(1n, 449, 3, {==}, {==}, {==}), root(1n, 486, S.Bytes(Id()), {==}, {==}, {==}))), (Unit{}, (Inl{(root(1n, 405, 1, {==}, {==}, {==}), ((1, (root(1n, 404, 1, {==}, {==}, {==}), (root(1n, 428, 1, {==}, {==}, {==}), {==}))), {==}))}, (({==}, (0n, ({==}, ({==}, {==})))), ((frame.at(8257n, {==}), ({==}, {==})), Unit{})))))))

def help.goes() -> N.Lane.goes(Prog(), 1n, Some{Help.own()}, Help.call(), Nil{}, Cs(), Help(), V(1n)):
  now(1n, Some{Help.own()}, Help.call(), Nil{}, Mem(), Shown(), Notes(), N.Cells.lanes(Cs()), Help(), V(1n), Cpu(106), Frame(), help.call(), ({==}, ({==}, ({==}, ({==}, {==})))), (saved(1n, {==}, 106, {==}, {==}, {==}, {==}, {==}), {==}), root(1n, 0, 0, {==}, {==}, {==}), zeros(), ((18, ({==}, {==})), (294912, ({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))),
    {==}, ((root(1n, 480, 0, {==}, {==}, {==}), root(1n, 481, 0, {==}, {==}, {==})), {==}), {==}, help.words(), {==})

def help.task() -> N.Task.goes(Prog(), 1, Nil{}, Cs(), Bs(), Work()):
  (Unit{}, (V(1n), (view(1n, {==}), (root(1n, 431, 1, {==}, {==}, {==}), ((root(1n, 401, 1, {==}, {==}, {==}), (root(1n, 488, 0, {==}, {==}, {==}), (0, (root(1n, 487, 0, {==}, {==}, {==}), ({==}, {==}))))), (Help(), ({==}, Inl{help.goes()})))))))

# THE STATE
# ---------

def cells() -> S.Cells.fine(Layout(), Cs()):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), (({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{})),
    (({==}, (({==}, Unit{}), (({==}, ({==}, Unit{})), ({==}, ({==}, ({==}, Unit{})))))), {==}))

def places() -> N.Cells.real(Layout(), Bs(), Cs()):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))), (294912, ({==}, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))

# 60 lanes with 512 words each: a few at a time
def more(+n: Nat, a: Yes(Old(4n+n)), h: Yes(Olds(n))) -> Yes(Olds(1n+n)):
  K.and.i(Old(4n+n), Olds(n), a, h)

def olds.s3() -> Yes(Olds(3n)):
  {==}

def olds.s6() -> Yes(Olds(6n)):
  more(5n, {==}, more(4n, {==}, more(3n, {==}, olds.s3())))

def olds.s9() -> Yes(Olds(9n)):
  more(8n, {==}, more(7n, {==}, more(6n, {==}, olds.s6())))

def olds.s12() -> Yes(Olds(12n)):
  more(11n, {==}, more(10n, {==}, more(9n, {==}, olds.s9())))

def olds.s15() -> Yes(Olds(15n)):
  more(14n, {==}, more(13n, {==}, more(12n, {==}, olds.s12())))

def olds.s18() -> Yes(Olds(18n)):
  more(17n, {==}, more(16n, {==}, more(15n, {==}, olds.s15())))

def olds.s21() -> Yes(Olds(21n)):
  more(20n, {==}, more(19n, {==}, more(18n, {==}, olds.s18())))

def olds.s24() -> Yes(Olds(24n)):
  more(23n, {==}, more(22n, {==}, more(21n, {==}, olds.s21())))

def olds.s27() -> Yes(Olds(27n)):
  more(26n, {==}, more(25n, {==}, more(24n, {==}, olds.s24())))

def olds.s30() -> Yes(Olds(30n)):
  more(29n, {==}, more(28n, {==}, more(27n, {==}, olds.s27())))

def olds.s33() -> Yes(Olds(33n)):
  more(32n, {==}, more(31n, {==}, more(30n, {==}, olds.s30())))

def olds.s36() -> Yes(Olds(36n)):
  more(35n, {==}, more(34n, {==}, more(33n, {==}, olds.s33())))

def olds.s39() -> Yes(Olds(39n)):
  more(38n, {==}, more(37n, {==}, more(36n, {==}, olds.s36())))

def olds.s42() -> Yes(Olds(42n)):
  more(41n, {==}, more(40n, {==}, more(39n, {==}, olds.s39())))

def olds.s45() -> Yes(Olds(45n)):
  more(44n, {==}, more(43n, {==}, more(42n, {==}, olds.s42())))

def olds.s48() -> Yes(Olds(48n)):
  more(47n, {==}, more(46n, {==}, more(45n, {==}, olds.s45())))

def olds.s51() -> Yes(Olds(51n)):
  more(50n, {==}, more(49n, {==}, more(48n, {==}, olds.s48())))

def olds.s54() -> Yes(Olds(54n)):
  more(53n, {==}, more(52n, {==}, more(51n, {==}, olds.s51())))

def olds.s57() -> Yes(Olds(57n)):
  more(56n, {==}, more(55n, {==}, more(54n, {==}, olds.s54())))

def olds.s60() -> Yes(Olds(60n)):
  more(59n, {==}, more(58n, {==}, more(57n, {==}, olds.s57())))

def olds() -> Yes(Olds(60n)):
  olds.s60()

# nobody owes a word: the lanes 0 to 3 have the echo 0, the others an older epoch
def calm(n: Nat, +h: Yes(Olds(n))) -> Oz.Calm(4n+n, Bs(), 8n, 1):
  match n:
    case 0n:
      (Oz.free(Bs(), 3n, 8n, V(3n), 1, view(3n, {==}), at(3n, 488, 0, {==}, {==}, {==})), (Oz.free(Bs(), 2n, 8n, V(2n), 1, view(2n, {==}), at(2n, 488, 0, {==}, {==}, {==})), (Oz.free(Bs(), 1n, 8n, V(1n), 1, view(1n, {==}), at(1n, 488, 0, {==}, {==}, {==})), (Oz.free(Bs(), 0n, 8n, V(0n), 1, view(0n, {==}), at(0n, 488, 0, {==}, {==}, {==})), Unit{}))))
    case 1n++p:
      +o = K.and.l(Old(4n+p), Olds(p), h)
      +v = old.slice(4n+p, o)
      (Oz.older(Bs(), 4n+p, 8n, V(4n+p), 1, 0, view(4n+p, v), at(4n+p, 431, 0, v, {==}, K.p2.fst(Yes(Old.a(4n+p)), K.P2(Yes(Old.b(4n+p)), Yes(Old.c(4n+p))), old.words(4n+p, o))), {==}), calm(p, K.and.r(Old(4n+p), Olds(p), h)))

def sole() -> Ow.Sole(Bs(), 8n, 1):
  Oz.sole(Bs(), 8n, 1, calm(60n, olds()))

# the first lane, and what the lanes from 1 on have
def others() -> N.Others.now(Turn(), 4n, All(), Tasks(), Cs(), Bs(), 1, 2, 3):
  (((cells(), (places(), Se.spots.told(Con{Se.Bottom(), List.append(&2, Gc.Spot, Shown(), Notes())}, Nums(), Marks(), Mem(), V(0n), Bs(), {==}, memory(0n)))), (((({==}, {==}), (({==}, {==}), Unit{})), ({==}, ({==}, Unit{}))), ({==}, (Unit{}, ({==}, ({==}, {==})))))), ((Inl{root.task()}, (Inl{help.task()}, Unit{})), ((sole(), Unit{}), ((((Inr{((0, ({==}, Inl{{==}})), (0, ({==}, Inl{{==}})))}, Unit{}), (Inl{({==}, {==})}, (Inl{({==}, {==})}, Unit{}))), (Unit{}, ((Inr{({==}, {==})}, Unit{}), (Inl{({==}, {==})}, Unit{})))), (Inl{reads(488, 0, {==})}, lanes(60n, olds()))))))

def board.word(+l: Nat, +x: S.Board, +v: Yes(Slice(l)), e: Yes(Is(U32.add(Start(l), 493), S.Board.word(x, 1)))) -> N.Lane.link(Bs(), 8n, l, 109, S.Board.word(x, 1)):
  (V(l), (view(l, v), at(l, 493, S.Board.word(x, 1), v, {==}, e)))

# the boards show no offers, so no entry has to be there
def rows.none(+n: Nat, +f: Nat, +v: Mm.Buffers, e: {n == 0n : Nat}) -> N.Rows(n, 0n, f, v, 8n, False{}):
  %(Equal.sym(Nat, n, 0n, e)) : N.Rows(_, 0n, f, v, 8n, False{})
  Unit{}

def lined(+l: Nat, +w: U32, +f: Nat, vw: S.View.of(Bs(), l, 8n, V(l)), a: S.Link.is(V(l), 8n, 109, w), b: S.Link.is(V(l), 8n, 44, Gr.U(f)), free: Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(l, V(l), 8n)), c: {As.Open(w) == 0n : Nat}, d: N.First.pages(l, w)) -> N.Lined(Bs(), 8n, 0, 1, l):
  rows : N.Rows(As.Open(w), 0n, f, V(l), 8n, False{}) = rows.none(As.Open(w), f, V(l), c)
  (V(l), (vw, (w, (a, Inr{(free, ((f, (b, rows)), d))}))))

def lines() -> N.Lines(4n, 0n, Bs(), 8n, 0, 1):
  (lined(0n, S.Board.word(Busy.board(), 1), 1n, view(0n, {==}), {==}, {==}, Inl{{==}}, {==}, {==}), (lined(1n, S.Board.word(Help.board(), 1), 1n, view(1n, {==}), {==}, {==}, Inl{{==}}, {==}, Unit{}),
    (lined(2n, S.Board.word(Free.board(), 1), 0n, view(2n, {==}), {==}, {==}, Inr{({==}, ({==}, {==}))}, {==}, Unit{}), (lined(3n, S.Board.word(Busy.board(), 1), 0n, view(3n, {==}), {==}, {==}, Inl{{==}}, {==}, Unit{}), Unit{}))))

def pages() -> N.Boards.pages(3n, Bs(), 8n, 0, 1, Cs(), 1, 2, 3):
  ((S.Board.word(Busy.board(), 1), (board.word(3n, Busy.board(), {==}, {==}), Inr{(({==}, Inr{({==}, {==})}), ({==}, Inl{{==}}))})), ((S.Board.word(Free.board(), 1), (board.word(2n, Free.board(), {==}, {==}), Inr{(({==}, Inl{{==}}), ({==}, Inl{{==}}))})),
    ((S.Board.word(Help.board(), 1), (board.word(1n, Help.board(), {==}, {==}), Inr{(({==}, Inl{{==}}), ({==}, Inr{(Help(), ({==}, {==}))}))})), Unit{})))

# The checkpoint
# --------------

def Check.regs() -> Gc.Regs:
  Gc.Regs{1024n, 1472n, Nt.Wd.adr{1536n}, Nt.Wd.adr{1600n}, 2002n, 0n, U32.to_nat(147456), Nt.Wd.num{0n}}

def Check.eng() -> Hp.Eng:
  Hp.Eng{18n, 18n, Nil{}}

def Check.old() -> List<&2, Gc.Spot>:
  [Gc.Spot{2000n, 2n}]

# the memory of one lane there: the frame F is its one cell
def Check.here() -> Ss.Here:
  Ss.Here{Mem(), Check.regs(), Check.eng(), Nil{}, Check.old()}

def check.fit() -> Gc.Regs.fit(Layout(), Check.regs(), Nil{}, Check.old()):
  Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))))}

def check.heap() -> Gc.Heap(Layout(), Hp.State.of(Nil{}, Check.regs(), Check.eng()), Check.regs(), Nil{}, Check.old()):
  ({==}, (check.fit(), ({==}, ({==}, ({==}, {==})))))

def check.flats() -> Ah.Flats(Mem(), 18n):
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, {==}))))))

def check.tight() -> Ss.Here.tight(Fix(), Check.here()):
  (((check.heap(), ((Unit{}, Unit{}), {==})), check.flats()), {==})

def check.holds() -> Ss.Here.all(Check.here(), Ss.Call.trees(Sn.Call.a()), Root.args()):
  (Inl{({==}, ({==}, ({==}, ({==}, Inr{Inl{(Inl{({==}, {==})}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}})))), Unit{})))}}))))}, Unit{})

# F, which stands before the ground, points to the bottom frame only
def Frame.list(x: Gc.Tree) -> Gc.Tree:
  match x:
    case Gc.Tree.cell{_, _, xs}:
      xs
    case _:
      Gc.Tree.nil{}

def check.shown() -> Gc.And(N.Shown.sides(Shown(), U32.to_nat(8192)), Gc.And(Lh.Closed(N.Shown.low(Shown(), U32.to_nat(8192)), N.Shown.low(Shown(), U32.to_nat(8192)), Mem()), Gc.And(N.Shown.real(Shown(), Layout()), N.Others.past(Layout(), U32.to_nat(8192), Cs())))):
  ((Inl{{==}}, Unit{}), (((Frame.list(Re.Frames.tree([Sn.Fr()])), ({==}, ({==}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{}))))), Unit{}), ((({==}, {==}), Unit{}), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def check.apart() -> Hp.Spots.apart(List.append(&2, Gc.Spot, Notes(), S.Spaces.spans(N.Cells.lanes(Cs()), Layout())), 1536n, 6656n):
  (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))))))))

# the old space at the checkpoint: F and the frame that it points to are its last words
def Check.words() -> List<&2, Nt.Wd>:
  Raws(463n, [Frame(), Head(), Bottom()])

def check.told() -> N.Check.told(Some{Sn.Call.a()}, Prog(), Cs(), Bs(), G.Mode.many(), U32.to_nat(8192)):
  (2002n, (reads(446, 16016, {==}), ({==}, Tb.kept(Check.words(), Lw.Marked(Nums(), Marks()), V(0n), Bs(), 1536n, {==}, raws(463n, 0n, 1536n, [Frame(), Head(), Bottom()], {==}, (mem.ptr(0n, 1999n, ({==}, {==})), (mem.head(0n), (mem.bottom(0n), Unit{}))))))))

def check.ends() -> N.Check.ends(Bs(), U32.to_nat(147456)):
  (U32.to_nat(147456), ((reads(28, 1179648, {==}), reads(29, 0, {==})), (Rc.low(147456, U32.to_nat(147456), {==}, {==}), {==})))

def check() -> N.Check.now(Prog(), Fix(), Cs(), Bs(), G.Mode.many(), Some{Sn.Call.a()}):
  (U32.to_nat(8192), ((Check.here(), (1999n, (5, (Root.args(), ((reads(508, 65536, {==}), {==}), (reads(442, 15992, {==}), (reads(443, 5, {==}), ({==}, ({==}, (check.tight(), (check.holds(), (Unit{}, (({==}, ({==}, ({==}, ({==}, (reads(444, 12288, {==}), (reads(445, 12800, {==}), (reads(446, 16016, {==}), (reads(447, 0, {==}), ({==}, check.ends()))))))))), (({==}, ({==}, {==})), ({==}, {==}))))))))))))))), ((((({==}, {==}), (({==}, {==}), Unit{})), check.apart()), check.shown()), ((0n, (reads(509, 0, {==}), Inl{{==}})), (reads(511, 0, {==}), (Inl{{==}}, ((3, (reads(484, 3, {==}), {==})), check.told())))))))

def pages.all() -> N.Spaces.pages(N.Cells.lanes(Cs()), Layout()):
  ((18n, ({==}, ({==}, {==}))), ({==}, ((9n, ({==}, ({==}, {==}))), ({==}, Unit{}))))

def body() -> N.Body(Turn(), 4n, All(), Cs(), Bs(), G.Mode.many(), 1, 2, 3):
  (others(), (((boards(), lines()), pages()), ((Inl{{==}}, (Unit{}, (Inl{{==}}, Inl{{==}}))), ((check(), (pages.all(), ({==}, Unit{}))), (((reads(431, 1, {==}), ((0, (reads(507, 0, {==}), {==})), ((3, (reads(484, 3, {==}), {==})), (G.Mode.many(), (0, (0, ((reads(433, 4, {==}), (reads(464, 0, {==}), reads(468, 0, {==}))), Inl{{==}}))))))), (Inl{{==}}, Inl{reads(488, 0, {==})})), (reads(433, 4, {==}), (Inl{({==}, (reads(438, 1, {==}), (reads(439, 2, {==}), (reads(484, 3, {==}), ({==}, {==})))))}, {==})))))))

def firsts() -> N.Firsts(Bs(), 8n, 0, 1, 4n, G.Mode.many(), 1, 2, 3):
  (reads(434, 1, {==}), (Inr{reads(466, 4, {==})}, reads(436, Pieces.word(), {==})))

def banks() -> N.Banks.now(Bs(), 8n, 0, 4n, 4n):
  ({==}, (reads(432, 0, {==}), banks.old(60n, olds())))

def works() -> N.Works.now(Turn(), All(), Bs()):
  (Cs(), (G.Mode.many(), (1, (2, (3, (body(), (firsts(), (banks(), Inr{({==}, ({==}, Unit{}))}))))))))

# What the lanes do is what the program does
# -----------------------------------------

def one.call() -> S.Task.fine(Sn.Bs(), Sn.Start(), Task()):
  ((0n, {==}), (({==}, {==}), ({==}, ((Sn.fine.off(), (Nil{}, {==})), Unit{}))))

def offered() -> S.All.fine(Sn.Bs(), Sn.Start(), S.All{[Task()], Nil{}, None{}}):
  Mo.offer()(Sn.Bs(), Sn.Start(), Nil{}, None{}, S.Hand.runs{0n}, S.Point.call{Sn.Call.a()}, Nil{}, Nil{}, Nil{}, None{}, Id(), Sn.Off(), S.Phase.given{}, Nil{}, P.back.of(Sn.Bs(), Sn.Start(), Sn.Call.a(), ((0n, {==}), ({==}, {==}))), {==}, one.call())

def taken() -> S.All.fine(Sn.Bs(), Sn.Start(), S.All{Tasks(), Nil{}, None{}}):
  Mo.add()(Sn.Bs(), Sn.Start(), Task(), Nil{}, Nil{}, None{}, Id(), Sn.Off(), Nil{}, 1n, offered(), Inl{{==}}, Ts.new()(Sn.Bs(), Sn.Start(), None{}, S.Hand.runs{0n}, S.Point.call{Sn.Call.a()}, Nil{}, Nil{}, Id(), Sn.Off(), S.Phase.given{}, Nil{}, 1n, {==}, one.call()), {==}, {==})

# the frame F waits below the call of A, in the run of the program
def means() -> N.Means(Turn(), All()):
  (P.check()(Sn.Bs())(Sn.Start())(0n)(Sn.Call.a())(Entries())([Work()])(Nil{})(None{})(taken()), (((Unit{}, Sn.held.a()), (Sn.shown.real(Id()), Unit{})), Sn.held.a()))

# THE STATE, of buffers without marks. The buffer 3 of this small control has no program: that the clause of the program holds of a real module is in ./lanes_linked.bend
def state() -> Sigma<S.All, a => N.Means(Turn(), a) & N.Between.lanes(Turn(), a, Bs())>:
  (All(), (means(), Inl{works()}))

# What the host promises
# ----------------------

# the host starts 4 lanes, with 1000 turns for each
def Disp() -> M.Disp:
  M.Disp{4n, Size(), U32.to_nat(1032)}

def fits() -> M.Fits(Disp(), 8n, 4n, Bs()):
  ({==}, (({==}, ({==}, {==})), (({==}, {==}), ({==}, ({==}, ((1000, (reads(2, 1000, {==}), {==})), ((294912, ({==}, ({==}, {==}))), (16384, ({==}, ({==}, {==}))))))))))

def answered() -> M.Answered(8n, Bs()):
  ((reads(0, 0, {==}), (1, (reads(431, 1, {==}), {==}))), ((4, (0, (reads(433, 4, {==}), (reads(473, 0, {==}), Inl{({==}, {==})})))), (0, (reads(507, 0, {==}), Inl{{==}}))))
