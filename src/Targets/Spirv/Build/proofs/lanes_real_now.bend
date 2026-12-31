# lanes: a state between two dispatches that there is
# ===================================================
#
# N.State of lanes_now.bend, and Fits and Answered of lanes_main.bend, hold for buffers that are written down here. The last dispatch had 4 lanes. The first one runs the program, at the call that evaluates a number; the others are free, and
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
import ./lanes_main.bend as M
import ./lanes_real.bend as R
import ./lanes_real_code.bend as Rc
import ./lanes_jumps_real.bend as Jr

# The program
# -----------

def Fn() -> Nt.Fn:
  Nt.Fn.rt{Sl.Rt.eval()}

# the function of the bottom frame, which ends the turn
def End.fn() -> Nt.Fn:
  Nt.Fn.rt{Sl.Rt.done()}

# their code has 100 words and 50 words, from the word 5 on
def Nums() -> Lr.Nums:
  Lr.Nums{Pl.Places.add(Pl.Places.add(Pl.Places.none(), Lk.Fn.key(Fn()), 100), Lk.Fn.key(End.fn()), 50), Lb.Labels.none(), Nil{}}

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
  Nt.Wd.hdr{2n, End.fn()}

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
  [Jr.Spot{2, 1000}, Jr.Spot{6, 6}, Jr.Spot{7, 72}, Jr.Spot{8, 76}, Jr.Spot{9, 1}, Jr.Spot{16, 8192}, Jr.Spot{18, 2104832}, Jr.Spot{20, 3801088}, Jr.Spot{22, 4325376}, Jr.Spot{24, 3801088}, Jr.Spot{26, 4325376}, Jr.Spot{28, 6291456},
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

# The boards and the banks
# ------------------------

def board(+l: Nat, +x: S.Board, +v: Yes(Slice(l)), e: Yes(Is(U32.add(Start(l), 493), S.Board.word(x, 1))), k: N.Board.epoch(S.Board.word(x, 1), 1), fine: S.Board.ids.fine(x, [Task()], l), rs: S.Board.records(S.Board.offers(x), V(l), 8n, 110)) -> N.Board.now(Bs(), 8n, 0, 1, [Task()], l):
  (V(l), (view(l, v), (S.Board.word(x, 1), (at(l, 493, S.Board.word(x, 1), v, {==}, e), Inr{(k, (x, ({==}, (fine, rs))))}))))

def boards() -> N.Boards.now(4n, Bs(), 8n, 0, 1, [Task()]):
  (board(3n, Free.board(), {==}, {==}, {==}, (({==}, (Nil{}, {==})), Inr{{==}}), Unit{}), (board(2n, Free.board(), {==}, {==}, {==}, (({==}, (Nil{}, {==})), Inr{{==}}), Unit{}),
    (board(1n, Free.board(), {==}, {==}, {==}, (({==}, (Nil{}, {==})), Inr{{==}}), Unit{}), (board(0n, Busy.board(), {==}, {==}, {==}, (({==}, (Nil{}, {==})), Inl{{==}}), Unit{}), Unit{}))))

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

def stay(ps: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>) -> N.Stay(ps, m, m):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest}:
      ({==}, stay(rest, m))

# The first lane
# --------------

def both.self(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat) -> S.Words.both(n, v, b, i, v, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ({==}, both.self(p, v, b, i))

def root(+i: U32, +x: U32, lt: Yes(U32.is_lt(i, 512)), e: Yes(Is(U32.add(0, i), x))) -> {Me.Read(V(0n), 0, i) == Some{x} : Maybe<&2, U32>}:
  at(0n, i, x, {==}, lt, e)

# the address a, at the place i of 64 bits
def adr(+i: Nat, +a: Nat, +x: U32, l: Cc.Low(a), e: {Cd.Low8(a) == x : U32}, lt: Yes(U32.is_lt(Ls.At(i), 512)), lt2: Yes(U32.is_lt(U32.add(Ls.At(i), 1), 512)), h: Yes(Is(U32.add(0, Ls.At(i)), x)), g: Yes(Is(U32.add(0, U32.add(Ls.At(i), 1)), 0))) -> Ls.Has(Nums(), Nt.Wd.adr{a}, V(0n), 0, i):
  Cc.adr.has(Nums(), a, V(0n), i, l, ((%Equal.sym(U32, Cd.Low8(a), x, e) : {Me.Read(V(0n), 0, Ls.At(i)) == Some{_} : Maybe<&2, U32>}; root(Ls.At(i), x, lt, h)), root(U32.add(Ls.At(i), 1), 0, lt2, g)))

def zero(+i: Nat, lt: Yes(U32.is_lt(Ls.At(i), 512)), lt2: Yes(U32.is_lt(U32.add(Ls.At(i), 1), 512)), h: Yes(Is(U32.add(0, Ls.At(i)), 0)), g: Yes(Is(U32.add(0, U32.add(Ls.At(i), 1)), 0))) -> Ls.Has(Nums(), Nt.Wd.num{0n}, V(0n), 0, i):
  (0, (0, ((({==}, Unit{}), ({==}, {==})), (root(Ls.At(i), 0, lt, h), root(U32.add(Ls.At(i), 1), 0, lt2, g)))))

def low.start() -> Cc.Low(U32.to_nat(1024)):
  Rc.low(1024, U32.to_nat(1024), {==}, {==})

def low.lim() -> Cc.Low(U32.to_nat(263104)):
  Rc.low(263104, U32.to_nat(263104), {==}, {==})

def low.old() -> Cc.Low(U32.to_nat(475136)):
  Rc.low(475136, U32.to_nat(475136), {==}, {==})

def low.slack() -> Cc.Low(Nat.add(R.Slack(), U32.to_nat(475136))):
  Rc.low(540672, Nat.add(R.Slack(), U32.to_nat(475136)), {==}, {==})

def low.end() -> Cc.Low(U32.to_nat(786432)):
  Rc.low(786432, U32.to_nat(786432), {==}, {==})

def space() -> S.Space.at(Nums(), V(0n), R.Root()):
  ((adr(8n, U32.to_nat(1024), 8192, low.start(), {==}, {==}, {==}, {==}, {==}), (adr(9n, U32.to_nat(263104), 2104832, low.lim(), {==}, {==}, {==}, {==}, {==}), (adr(10n, U32.to_nat(475136), 3801088, low.old(), {==}, {==}, {==}, {==}, {==}),
      (adr(11n, Nat.add(R.Slack(), U32.to_nat(475136)), 4325376, low.slack(), {==}, {==}, {==}, {==}, {==}), (adr(12n, U32.to_nat(475136), 3801088, low.old(), {==}, {==}, {==}, {==}, {==}),
        (adr(13n, Nat.add(R.Slack(), U32.to_nat(475136)), 4325376, low.slack(), {==}, {==}, {==}, {==}, {==}), (adr(14n, U32.to_nat(786432), 6291456, low.end(), {==}, {==}, {==}, {==}, {==}), (zero(15n, {==}, {==}, {==}, {==}), Unit{})))))))),
    (adr(20n, U32.to_nat(1024), 8192, low.start(), {==}, {==}, {==}, {==}, {==}), (adr(21n, U32.to_nat(475136), 3801088, low.old(), {==}, {==}, {==}, {==}, {==}), (zero(22n, {==}, {==}, {==}, {==}),
      (adr(25n, U32.to_nat(263104), 2104832, low.lim(), {==}, {==}, {==}, {==}, {==}), adr(27n, U32.to_nat(1024), 8192, low.start(), {==}, {==}, {==}, {==}, {==}))))))

# the two words of the call, in the first frame
def args() -> Ls.Words(Args(), Nums(), V(0n), 0, 72n):
  ((Lo(Five()), (Hi(Five()), ((({==}, Unit{}), ({==}, {==})), (root(144, Lo(Five()), {==}, {==}), root(145, Hi(Five()), {==}, {==}))))),
    ((Lo(Bottom()), (Hi(Bottom()), ((({==}, Unit{}), ({==}, {==})), (root(146, Lo(Bottom()), {==}, {==}), root(147, Hi(Bottom()), {==}, {==}))))), Unit{}))

def raw(+i: Nat, +x: U32, +y: U32, h: W.Holds(V(0n), 1, Ls.At(i), x, y)) -> Lw.Has(Nums(), Nil{}, Nt.Wd.raw{Nil{}}, V(0n), 1, i):
  (x, (y, (Unit{}, h)))

def mem.done() -> Lw.Has(Nums(), Nil{}, Done(), V(0n), 1, 2n):
  (Lo(Done()), (Hi(Done()), ((False{}, (False{}, ({==}, (({==}, {==}), ({==}, {==}))))), ({==}, {==}))))

def mem.none() -> Lw.Has(Nums(), Nil{}, Nt.Wd.none{}, V(0n), 1, 3n):
  (Lo(Nt.Wd.none{}), (Hi(Nt.Wd.none{}), ((({==}, Unit{}), ({==}, {==})), ({==}, {==}))))

def memory() -> Lw.Words(Mem(), Nums(), Nil{}, V(0n), 1, 0n):
  (raw(0n, 0, 0, ({==}, {==})), (raw(1n, 0, 0, ({==}, {==})), (mem.done(), (mem.none(), Unit{}))))

def place() -> Lr.Place.at(Nums(), Ss.Call.fn(Call()), 5):
  {==}

def holds() -> S.Holds.all(Mem(), S.Lay{Nil{}, Nil{}}, R.Shown(), Ss.Call.trees(Call()), Args()):
  (Inl{({==}, {==})}, (Inl{({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}}))))}, Unit{}))

def arrays() -> S.Arrays.at(0n, Nums(), V(0n), Mem(), R.Root()):
  ((Unit{}, (1n, ({==}, ({==}, ({==}, ((root(36, 1, {==}, {==}), root(37, 0, {==}, {==})), (root(38, 1, {==}, {==}), root(39, 0, {==}, {==})))))))),
    (96n, ({==}, (96n, ({==}, ({==}, ({==}, ((root(32, 96, {==}, {==}), root(33, 0, {==}, {==})), (root(34, 96, {==}, {==}), root(35, 0, {==}, {==}))))))))))

def Cpu() -> S.Cpu:
  S.Cpu{6, 72, 76, 1, 0}

def call() -> N.Call.at(Nums(), Nil{}, 4n, 0n, Call(), Cpu(), V(0n), Cs(), R.Root()):
  (False{}, (5, (Args(), (({==}, ({==}, {==})), (place(), ({==}, (args(), (holds(), (memory(), (space(), ({==}, arrays())))))))))))

def goes() -> N.Lane.goes(Prog(), 0n, None{}, Call(), Nil{}, Cs(), R.Root(), V(0n)):
  (Cpu(), (Cpu(), (V(0n), (V(0n), (Mem(), (0n, (call(), (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), ((root(6, 6, {==}, {==}), (root(7, 72, {==}, {==}), (root(8, 76, {==}, {==}), (root(9, 1, {==}, {==}), root(10, 0, {==}, {==}))))),
    ((({==}, ({==}, {==})), both.self(368n, V(0n), 0, 16n)), (stay(N.Lane.others(0n, Tune.layout(), Cs()), Mem()), (Nil{}, (Unit{}, (root(428, 0, {==}, {==}), (root(404, 0, {==}, {==}), (Unit{}, (Unit{}, Unit{})))))))))))))))))

def task() -> N.Task.goes(Prog(), 1, Cs(), Bs(), Task()):
  (Unit{}, (V(0n), (view(0n, {==}), (root(431, 1, {==}, {==}), (root(401, 0, {==}, {==}), (R.Root(), ({==}, goes())))))))

# THE STATE
# ---------

def cells() -> S.Cells.fine(Tune.layout(), Cs()):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{}), (({==}, (({==}, Unit{}), (({==}, ({==}, ({==}, Unit{}))), Unit{}))), {==}))

def Turn() -> N.Turn:
  N.Turn{Prog(), Ss.Fix{Tune.layout(), Gc.Lim.none{}, 0n, Nil{}, Nil{}}, Ss.Call.step(Nil{}, Call()), 0, 1, 4n}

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

# the first lane, and what the lanes from 1 on have
def others() -> N.Others.now(Turn(), 4n, All(), [Task()], Cs(), Bs(), 34, 3, 3):
  ((cells(), ((({==}, {==}), Unit{}), ({==}, (Unit{}, ({==}, ({==}, {==})))))), ((Inl{task()}, Unit{}), (Unit{}, (Unit{}, lanes(60n, olds())))))

def body() -> N.Body(Turn(), 4n, All(), Cs(), Bs(), G.Mode.many(), 34, 3, 3):
  (others(), (boards(), (Inl{{==}}, (Unit{}, ((reads(431, 1, {==}), Inl{{==}}), (reads(433, 2, {==}), (Inl{({==}, (reads(438, 34, {==}), (reads(439, 3, {==}), reads(484, 3, {==}))))}, {==})))))))

def firsts() -> N.Firsts(Bs(), 8n, 0, 1, 4n, G.Mode.many(), 34, 3, 3):
  (reads(434, 1, {==}), (Inr{reads(466, 4, {==})}, reads(436, Pieces.word(), {==})))

def banks() -> N.Banks.now(Bs(), 8n, 0, 4n, 4n):
  ({==}, (reads(432, 0, {==}), banks.old(60n, olds())))

def works() -> N.Works.now(Turn(), All(), Bs()):
  (Cs(), (G.Mode.many(), (34, (3, (3, (body(), (firsts(), banks())))))))

# what the lanes do is what the program does: its turn started with this call
def means() -> N.Means(Turn(), All()):
  (((((0n, {==}), ({==}, Unit{})), Unit{}), (Unit{}, (({==}, (Unit{}, ({==}, ({==}, {==})))), (Unit{}, Unit{})))), (Unit{}, Unit{}))

# THE STATE, of buffers without marks
def state() -> N.State(Turn(), Bs()):
  (All(), (means(), Inl{works()}))

# What the host promises
# ----------------------

# the host starts 4 lanes, with 1000 turns for each
def Disp() -> M.Disp:
  M.Disp{4n, Size(), U32.to_nat(1032)}

def fits() -> M.Fits(Disp(), 8n, 4n, Bs()):
  ({==}, (({==}, ({==}, {==})), (({==}, {==}), ({==}, ({==}, (1000, (reads(2, 1000, {==}), {==})))))))

def answered() -> M.Answered(8n, Bs()):
  ((reads(0, 0, {==}), (1, (reads(431, 1, {==}), {==}))), (2, (0, (reads(433, 2, {==}), (reads(473, 0, {==}), Inl{({==}, {==})})))))
