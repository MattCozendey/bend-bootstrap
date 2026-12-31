# lanes: a state between two dispatches that there is
# ===================================================
#
# N.Between of lanes_now.bend holds for buffers that are written down here. The last dispatch had 4 lanes. The first one runs the program, at the call that evaluates a number; the others are free, and
# have not used their pieces. The memory is that of lanes_real.bend, Start. The epoch is 1, and the lanes from 4 on have never been there. A frame has 4 words of 64 bits.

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
import ../../../../Compiler/Select/impl.bend as Sl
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
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_real.bend as R
import ./lanes_real_code.bend as Rc
import ./lanes_jumps_real.bend as Jr

# The program
# -----------

def Fn() -> Nt.Fn:
  Nt.Fn.rt{Sl.Rt.eval()}

def Nums() -> Lr.Nums:
  Lr.Nums{Pl.Places.set(Pl.Places.none(), Lk.Fn.key(Fn()), 100), Lb.Labels.none()}

def Prog() -> N.Prog:
  N.Prog{Nil{}, Nums(), Tune.layout(), 4n, 8n, Nil{}}

# the number 5, and no frame but the bottom one
def Call() -> Ss.Call:
  Ss.Call.eval{Fl.Val.u32{5}, Nil{}}

def Number(x: U32) -> Nt.Wd:
  match x:
    case U32{w}:
      Nt.Wd.u32{w}

def Five() -> Nt.Wd:
  Number(5)

def Bottom() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, 2n, False{}}

def Args() -> List<&2, Nt.Wd>:
  [Five(), Bottom()]

def Done() -> Nt.Wd:
  Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}

def Mem() -> List<&2, Nt.Wd>:
  [Nt.Wd.raw{Nil{}}, Nt.Wd.raw{Nil{}}, Done(), Nt.Wd.none{}]

def Lo(w: Nt.Wd) -> U32:
  Lr.Lo(Nums(), Cd.Wd.ref(w))

def Hi(w: Nt.Wd) -> U32:
  Lr.Hi(Nums(), Cd.Wd.ref(w))

# The buffers
# -----------

def Size() -> U32:
  32832

def Root.words() -> List<&2, Jr.Spot>:
  [Jr.Spot{6, 101}, Jr.Spot{7, 72}, Jr.Spot{8, 76}, Jr.Spot{9, 1}, Jr.Spot{16, 8192}, Jr.Spot{18, 2104832}, Jr.Spot{20, 3801088}, Jr.Spot{22, 4325376}, Jr.Spot{24, 3801088}, Jr.Spot{26, 4325376}, Jr.Spot{28, 6291456},
    Jr.Spot{32, 96}, Jr.Spot{34, 96}, Jr.Spot{36, 1}, Jr.Spot{38, 1}, Jr.Spot{40, 8192}, Jr.Spot{42, 3801088}, Jr.Spot{50, 2104832}, Jr.Spot{54, 8192},
    Jr.Spot{144, Lo(Five())}, Jr.Spot{145, Hi(Five())}, Jr.Spot{146, Lo(Bottom())}, Jr.Spot{147, Hi(Bottom())}]

def Link(+i: U32, +x: U32) -> Jr.Spot:
  Jr.Spot{U32.add(384, i), x}

def Pieces.word() -> U32:
  N.Pieces.word(G.Mode.many(), 34, 3, 3)

def Free.board() -> S.Board:
  S.Board{True{}, Nil{}, False{}, 0}

def Busy.board() -> S.Board:
  S.Board{False{}, Nil{}, False{}, 0}

def Root.links() -> List<&2, Jr.Spot>:
  [Link(47, 1), Link(49, 2), Link(50, 1), Link(52, Pieces.word()), Link(54, 34), Link(55, 3), Link(100, 3), Link(82, 4), Link(109, S.Board.word(Busy.board(), 1))]

def Lane.words(+start: U32) -> List<&2, Jr.Spot>:
  [Jr.Spot{U32.add(start, 431), 1}, Jr.Spot{U32.add(start, 493), S.Board.word(Free.board(), 1)}]

def Spots() -> List<&2, Jr.Spot>:
  List.append(&2, Jr.Spot, Root.words(), List.append(&2, Jr.Spot, Root.links(), List.append(&2, Jr.Spot, Lane.words(512), List.append(&2, Jr.Spot, Lane.words(1024), Lane.words(1536)))))

def Control() -> Mm.Buffer:
  Mm.Buffer{Size(), Jr.Words(Spots()), Tr.Tree.none{}}

def Cells() -> Mm.Buffer:
  Mm.Buffer{1572864, Jr.Words([Jr.Spot{4, Lo(Done())}, Jr.Spot{5, Hi(Done())}, Jr.Spot{6, Lo(Nt.Wd.none{})}, Jr.Spot{7, Hi(Nt.Wd.none{})}]), Tr.Tree.none{}}

def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 1, Cells()), 2, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Control())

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

# such a lane, 4 + n, has the epoch 0, the parity 0, and nobody counted that it is away
def Old(+l: Nat) -> Bool:
  Bool.and(Slice(l), Bool.and(Is(U32.add(Start(l), 431), 0), Bool.and(Is(U32.add(Start(l), 432), 0), Is(U32.add(384, U32.add(90, S.Class(l))), 0))))

def Olds(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.and(Old(4n+p), Olds(p))

def old.slice(+l: Nat, h: Yes(Old(l))) -> Yes(Slice(l)):
  K.and.l(Slice(l), Bool.and(Is(U32.add(Start(l), 431), 0), Bool.and(Is(U32.add(Start(l), 432), 0), Is(U32.add(384, U32.add(90, S.Class(l))), 0))), h)

def old.words(+l: Nat, h: Yes(Old(l))) -> K.P2(Yes(Is(U32.add(Start(l), 431), 0)), K.P2(Yes(Is(U32.add(Start(l), 432), 0)), Yes(Is(U32.add(384, U32.add(90, S.Class(l))), 0)))):
  +b = Is(U32.add(Start(l), 431), 0)
  +c = Is(U32.add(Start(l), 432), 0)
  +d = Is(U32.add(384, U32.add(90, S.Class(l))), 0)
  +g = K.and.r(Slice(l), Bool.and(b, Bool.and(c, d)), h)
  +k = K.and.r(b, Bool.and(c, d), g)
  (K.and.l(b, Bool.and(c, d), g), (K.and.l(c, d, k), K.and.r(c, d, k)))

def bank(+l: Nat, +v: Yes(Slice(l)), +p: Yes(Is(U32.add(Start(l), 432), 0)), +a: Yes(Is(U32.add(384, U32.add(90, S.Class(l))), 0))) -> S.Bank.of(Bs(), 8n, 0, l):
  (V(l), (view(l, v), (0, (0, (at(l, 432, 0, v, {==}, p), (reads(U32.add(384, U32.add(90, S.Class(l))), 0, a), {==}))))))

# The lanes 1 to 3
# ----------------

def Notes() -> List<&2, Gc.Spot>:
  [N.Piece.spot(0n, 34, 3), N.Piece.spot(1n, 34, 3), N.Piece.spot(2n, 34, 3)]

def Cs() -> S.Cells:
  S.Cells{Mem(), R.Shown(), Notes(), [S.Lane{0n, R.Root()}]}

def Task() -> S.Task:
  S.Task{None{}, S.Hand.runs{0n}, S.Point.call{Call()}, Nil{}}

def All() -> S.All:
  S.All{[Task()], Nil{}, None{}}

def Old.lane(+l: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(v, 8n, G.At.epoch(), x), Yes(U32.is_lt(x, 1))))

def Lane.kind(+l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(Bs(), 1n+l, 8n, v), Gc.Alt(Old.lane(l, v), Gc.And(S.Link.is(v, 8n, G.At.epoch(), 1), N.Lane.has(Prog(), 1, 4n, [Task()], Nil{}, Cs(), Bs(), v, 34, 3, 3, l)))))

# a free lane whose piece is a note. a: that it is one of the notes
def free(+l: Nat, +v: Yes(Slice(1n+l)), e: Yes(Is(U32.add(Start(1n+l), 431), 1)), a: Yes(Is(U32.add(Start(1n+l), 488), 0)), b: Yes(Is(U32.add(Start(1n+l), 401), 0)), c: Yes(Is(U32.add(Start(1n+l), 470), 0)),
  none: {S.Spaces.of([S.Lane{0n, R.Root()}], 1n+l) == None{} : Maybe<&2, S.Space>}, note: N.Notes.have(Notes(), N.Piece.spot(l, 34, 3))) -> Lane.kind(l):
  (V(1n+l), (view(1n+l, v), Inr{(at(1n+l, 431, 1, v, {==}, e), (Inl{at(1n+l, 488, 0, v, {==}, a)}, (Inr{Inl{at(1n+l, 401, 0, v, {==}, b)}}, Inr{((0, (at(1n+l, 470, 0, v, {==}, c), {==})), (none, Inr{note}))})))}))

def lane.one() -> Lane.kind(0n):
  free(0n, {==}, {==}, {==}, {==}, {==}, {==}, Inl{{==}})

def lane.two() -> Lane.kind(1n):
  free(1n, {==}, {==}, {==}, {==}, {==}, {==}, Inr{Inl{{==}}})

def lane.three() -> Lane.kind(2n):
  free(2n, {==}, {==}, {==}, {==}, {==}, {==}, Inr{Inr{Inl{{==}}}})

def lanes(n: Nat, +h: Yes(Olds(n))) -> N.Lanes.now(Nat.add(n, 3n), Prog(), 1, 4n, [Task()], Nil{}, Cs(), Bs(), 34, 3, 3):
  match n:
    case 0n:
      (lane.three(), (lane.two(), (lane.one(), Unit{})))
    case 1n++p:
      +o = K.and.l(Old(4n+p), Olds(p), h)
      +v = old.slice(4n+p, o)
      %Equal.sym(Nat, Nat.add(p, 3n), 3n+p, K.add.comm(p, 3n)) : Gc.And(Lane.kind(_), N.Lanes.now(Nat.add(p, 3n), Prog(), 1, 4n, [Task()], Nil{}, Cs(), Bs(), 34, 3, 3))
      ((V(4n+p), (view(4n+p, v), Inl{(0, (at(4n+p, 431, 0, v, {==}, K.p2.fst(Yes(Is(U32.add(Start(4n+p), 431), 0)), K.P2(Yes(Is(U32.add(Start(4n+p), 432), 0)), Yes(Is(U32.add(384, U32.add(90, S.Class(4n+p))), 0))), old.words(4n+p, o))), {==}))})),
        lanes(p, K.and.r(Old(4n+p), Olds(p), h)))
