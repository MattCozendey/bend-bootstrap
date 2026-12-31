# The first lane at its own work, when nobody offers
# ==================================================
#
# Work.start of ../group.bend for the first lane, at its place. Its own board says that it has no offers, or it is from an older epoch: so it gives nothing. It takes nothing, as it does its own work. It may set T2, and nothing else.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./operand.bend as O
import ./assign.bend as As
import ./lets.bend as L
import ./marks.bend as M
import ./still.bend as St
import ./areas_eval.bend as V
import ./areas_then.bend as T
import ./board_text.bend as Bt
import ./takes_text.bend as X
import ./gives.bend as Gi
import ./takes.bend as Tk
import ./work_start_text.bend as W
import ./passes_modes.bend as Pm
import ./decides.bend as Dc
import ./work_start.bend as Ws

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# what its variables say. b: the bank that it reads. f1, f2: anything
def Kn(+two: Nat, +b: Bool, +f1: U32, +f2: U32) -> L.Sets():
  [L.Known{G.Base(), Gr.U(Nat.mul(0n, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Me(), Gr.U(0n)}, L.Known{G.Aside(), 0}, L.Known{G.FL(), f1}, L.Known{G.FH(), f2}]

def Own() -> Sh.Exp:
  G.Board(G.V(G.Me()), G.K(0))

def Num(+e: Sh.Exp, +vs: Vs(), +bs: Mm.Buffers, +x: U32) -> Data:
  {V.Num(e, 0, vs, bs) == Some{x} : Maybe<&2, U32>}

# w, e: the word of its board, and its epoch
def Words(+bs: Mm.Buffers, +two: Nat, +b: Bool, +w: U32, +e: U32) -> Data:
  K.P2(Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w), Bt.Slot.is(bs, two, 0n, 47n, e))

def own.ev(+vs: Vs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +us: L.Sets(), +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), h: {L.Ev(M.X(Own()), 0, us, vs, bs) == Gi.Own.word(bs, 0n, two, b) : Maybe<&2, U32>}, +w: U32, +hw: Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w)) -> Num(Own(), L.Puts(us, vs), bs, w):
  Equal.trans(Maybe<&2, U32>, V.Num(Own(), 0, L.Puts(us, vs), bs), L.Ev(M.X(Own()), 0, us, vs, bs), Some{w}, L.ev(M.X(Own()), 0, us, vs, bs, r, g), Equal.trans(Maybe<&2, U32>, L.Ev(M.X(Own()), 0, us, vs, bs), Gi.Own.word(bs, 0n, two, b), Some{w}, h, Tk.words(vs, bs, 0n, two, b, {==}, w, hw)))

def board(+vs: Vs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +f1: U32, +f2: U32, +r: L.Room(vs), +w: U32, +hw: Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w)) -> Num(Own(), L.Puts(Kn(two, b, f1, f2), vs), bs, w):
  own.ev(vs, bs, two, b, Kn(two, b, f1, f2), r, {==}, {==}, w, hw)

def board.t2(+vs: Vs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +a: U32, +f1: U32, +f2: U32, +r: L.Room(vs), +w: U32, +hw: Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w)) -> Num(Own(), L.Puts(Con{L.Known{G.T2(), a}, Kn(two, b, f1, f2)}, vs), bs, w):
  own.ev(vs, bs, two, b, Con{L.Known{G.T2(), a}, Kn(two, b, f1, f2)}, r, {==}, {==}, w, hw)

# with an offer count in T2 the first question of Given is whether the board is of this epoch
def T0() -> Sh.Exp:
  Ma.And(Ma.Ne(G.V(G.T2()), G.K(0)), Ma.Eq(Ma.Shr(Own(), 16), Ma.And(G.M(G.K(G.At.epoch())), G.K(65535))))

def Same(+w: U32, +e: U32) -> Bool:
  U32.is_eq(O.Right(w, 16n), U32.and(e, 65535))

def t0.words(+m1: Maybe<&2, U32>, +m2: Maybe<&2, U32>, +a: U32, +w: U32, +e: U32, h1: {m1 == Some{w} : Maybe<&2, U32>}, h2: {m2 == Some{e} : Maybe<&2, U32>}) -> {Gi.V1(m1, m2, a) == Some{U32.and(Me.Bit(U32.is_ne(a, 0)), Me.Bit(Same(w, e)))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, m1, Some{w}, h1) : {Gi.V1(_, m2, a) == Some{U32.and(Me.Bit(U32.is_ne(a, 0)), Me.Bit(Same(w, e)))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, m2, Some{e}, h2) : {Gi.V1(Some{w}, _, a) == Some{U32.and(Me.Bit(U32.is_ne(a, 0)), Me.Bit(Same(w, e)))} : Maybe<&2, U32>}
  {==}

def t0(+vs: Vs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +a: U32, +f1: U32, +f2: U32, +r: L.Room(vs), +w: U32, +e: U32, h: Words(bs, two, b, w, e)) -> Num(T0(), L.Puts(Con{L.Known{G.T2(), a}, Kn(two, b, f1, f2)}, vs), bs, U32.and(Me.Bit(U32.is_ne(a, 0)), Me.Bit(Same(w, e)))):
  match h:
    case Tuple{+hw, +he}:
      +us = {Con{L.Known{G.T2(), a}, Kn(two, b, f1, f2)} : L.Sets()}
      Equal.trans(Maybe<&2, U32>, V.Num(T0(), 0, L.Puts(us, vs), bs), L.Ev(M.X(T0()), 0, us, vs, bs), Some{U32.and(Me.Bit(U32.is_ne(a, 0)), Me.Bit(Same(w, e)))}, L.ev(M.X(T0()), 0, us, vs, bs, r, {==}),
        t0.words(Gi.Own.word(bs, 0n, two, b), Gi.Epoch.word(bs, 0n, two), a, w, e, Tk.words(vs, bs, 0n, two, b, {==}, w, hw), Tk.epoch(bs, 0n, two, e, he)))

def Takes() -> Sh.Exp:
  Ma.And(Ma.Ne(G.Lent(), G.K(0)), G.Bits.mine(G.V(G.FL()), G.V(G.FH())))

def Taken(+f1: U32, +f2: U32) -> U32:
  U32.and(O.Right(Me.Pick(1, f1, f2), 0n), 1)

def takes(+vs: Vs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +a: U32, +f1: U32, +f2: U32, +r: L.Room(vs)) -> Num(Takes(), L.Puts(Con{L.Known{G.T2(), a}, Kn(two, b, f1, f2)}, vs), bs, U32.and(0, Taken(f1, f2))):
  L.ev(M.X(Takes()), 0, Con{L.Known{G.T2(), a}, Kn(two, b, f1, f2)}, vs, bs, r, {==})

def none.of(x: Bool) -> {U32.is_ne(U32.and(Me.Bit(x), 0), 0) == False{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def none(+x: Bool, +w: U32, +e: U32, h: {Same(w, e) == False{} : Bool}) -> {U32.is_ne(U32.and(Me.Bit(x), Me.Bit(Same(w, e))), 0) == False{} : Bool}:
  %Equal.sym(Bool, Same(w, e), False{}, h) : {U32.is_ne(U32.and(Me.Bit(x), Me.Bit(_)), 0) == False{} : Bool}
  none.of(x)

def zero(+x: U32) -> {U32.is_ne(U32.and(0, x), 0) == False{} : Bool}:
  %Equal.sym(U32, U32.and(0, x), 0, Pm.zero.and(x)) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

def Offer() -> Sh.Exp:
  Ma.And(Ma.Shr(Own(), 2), G.K(7))

def More() -> Sh.Code:
  G.When(Takes(), Ma.Let(G.T2(), G.Bits.before(G.V(G.FL()), G.V(G.FH())), G.When(Ma.Lt(G.V(G.T2()), G.Offers.all()), G.Seq(G.Bits.find(), Ma.Let(G.T(), G.Board(G.V(G.J()), Ma.Add(G.V(G.T2()), G.K(1))), G.Enter())))))

def inner(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.set{_, _, d}:
      d
    case d:
      d

# what is asked in Given after the count is set
def Asks() -> Sh.Code:
  Ws.Rest(inner(G.Given()))

def given.is() -> {G.Given() == Ma.Let(G.T2(), Offer(), G.When(T0(), Asks())) : Sh.Code}:
  {==}

def first.is() -> {Ws.Rest(X.First()) == G.Seq(G.Given(), More()) : Sh.Code}:
  {==}

def Us(+two: Nat, +b: Bool, +f1: U32, +f2: U32, +a: U32) -> L.Sets():
  Con{L.Known{G.T2(), a}, Kn(two, b, f1, f2)}

def offer.word(+m: Maybe<&2, U32>, +w: U32, h: {m == Some{w} : Maybe<&2, U32>}) -> {Gi.V0(m) == Some{U32.and(O.Right(w, 2n), 7)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, m, Some{w}, h) : {Gi.V0(_) == Some{U32.and(O.Right(w, 2n), 7)} : Maybe<&2, U32>}
  {==}

def offer(+vs: Vs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +f1: U32, +f2: U32, +r: L.Room(vs), +w: U32, +hw: Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w)) -> Num(Offer(), L.Puts(Kn(two, b, f1, f2), vs), bs, U32.and(O.Right(w, 2n), 7)):
  Equal.trans(Maybe<&2, U32>, V.Num(Offer(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs), L.Ev(M.X(Offer()), 0, Kn(two, b, f1, f2), vs, bs), Some{U32.and(O.Right(w, 2n), 7)}, L.ev(M.X(Offer()), 0, Kn(two, b, f1, f2), vs, bs, r, {==}),
    offer.word(Gi.Own.word(bs, 0n, two, b), w, Tk.words(vs, bs, 0n, two, b, {==}, w, hw)))

def given(+vs: Vs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +f1: U32, +f2: U32, +r: L.Room(vs), +w: U32, +e: U32, +h: Words(bs, two, b, w, e), +ne: {Same(w, e) == False{} : Bool}) -> {T.Code(G.Given(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs) == Some{Me.St{L.Puts(Us(two, b, f1, f2, U32.and(O.Right(w, 2n), 7)), vs), bs}} : Mst()}:
  +a = U32.and(O.Right(w, 2n), 7)
  +us = {L.Puts(Kn(two, b, f1, f2), vs) : Vs()}
  +ws = {L.Puts(Us(two, b, f1, f2, a), vs) : Vs()}
  %Equal.sym(Sh.Code, G.Given(), Ma.Let(G.T2(), Offer(), G.When(T0(), Asks())), given.is()) : {T.Code(_, 0, us, bs) == Some{Me.St{ws, bs}} : Mst()}
  Equal.trans(Mst(), T.Code(Ma.Let(G.T2(), Offer(), G.When(T0(), Asks())), 0, us, bs), T.Code(G.When(T0(), Asks()), 0, ws, bs), Some{Me.St{ws, bs}},
    Dc.sets(G.T2(), Offer(), G.When(T0(), Asks()), 0, us, bs, a, offer(vs, bs, two, b, f1, f2, r, w, K.p2.fst(Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w), Bt.Slot.is(bs, two, 0n, 47n, e), h))),
    Ws.when(T0(), Asks(), 0, ws, bs, U32.and(Me.Bit(U32.is_ne(a, 0)), Me.Bit(Same(w, e))), False{}, t0(vs, bs, two, b, a, f1, f2, r, w, e, h), none(U32.is_ne(a, 0), w, e, ne)))

def old(+vs: Vs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +f1: U32, +f2: U32, +r: L.Room(vs), +w: U32, +e: U32, +h: Words(bs, two, b, w, e), +ne: {Same(w, e) == False{} : Bool}) -> {T.Code(Ws.Rest(X.First()), 0, L.Puts(Kn(two, b, f1, f2), vs), bs) == Some{Me.St{L.Puts(Us(two, b, f1, f2, U32.and(O.Right(w, 2n), 7)), vs), bs}} : Mst()}:
  +a = U32.and(O.Right(w, 2n), 7)
  +us = {L.Puts(Kn(two, b, f1, f2), vs) : Vs()}
  +ws = {L.Puts(Us(two, b, f1, f2, a), vs) : Vs()}
  %Equal.sym(Sh.Code, Ws.Rest(X.First()), G.Seq(G.Given(), More()), first.is()) : {T.Code(_, 0, us, bs) == Some{Me.St{ws, bs}} : Mst()}
  Equal.trans(Mst(), T.Goes(T.Code(G.Given(), 0, us, bs), More(), 0), T.Code(More(), 0, ws, bs), Some{Me.St{ws, bs}}, Equal.cong(Mst(), Mst(), m => T.Goes(m, More(), 0), T.Code(G.Given(), 0, us, bs), Some{Me.St{ws, bs}}, given(vs, bs, two, b, f1, f2, r, w, e, h, ne)),
    Ws.when(Takes(), Ws.Rest(More()), 0, ws, bs, U32.and(0, Taken(f1, f2)), False{}, takes(vs, bs, two, b, a, f1, f2, r), zero(Taken(f1, f2))))

# WHAT THE START OF THE WORK LEAVES: the variables, but for T2
def Calm(+two: Nat, +b: Bool, +f1: U32, +f2: U32, +vs: Vs(), +bs: Mm.Buffers, +m: Mst()) -> Data:
  Sigma<&2, &2, U32, a => {m == Some{Me.St{L.Puts(Us(two, b, f1, f2, a), vs), bs}} : Mst()}>

def first.if(z: Bool, +t: U32, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +f1: U32, +f2: U32, +r: L.Room(vs), +ht: Bt.Vars.has(L.Puts(Kn(two, b, f1, f2), vs), G.T2(), t), +w: U32, +e: U32, +h: Words(bs, two, b, w, e), +ez: {U32.is_ne(U32.and(w, 29), 0) == z : Bool}, q: Either<&2, &2, {Same(w, e) == False{} : Bool}, {U32.and(w, 29) == 0 : U32}>,
  +run: {T.Code(X.First(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs) == T.Code(Bool.pick(Sh.Code, z, Ws.Rest(X.First()), Ma.End()), 0, L.Puts(Kn(two, b, f1, f2), vs), bs) : Mst()}) -> Calm(two, b, f1, f2, vs, bs, T.Code(X.First(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs)):
  match z q:
    case True{} Inl{+ne}:
      (U32.and(O.Right(w, 2n), 7), Equal.trans(Mst(), T.Code(X.First(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs), T.Code(Ws.Rest(X.First()), 0, L.Puts(Kn(two, b, f1, f2), vs), bs), Some{Me.St{L.Puts(Us(two, b, f1, f2, U32.and(O.Right(w, 2n), 7)), vs), bs}}, run, old(vs, bs, two, b, f1, f2, r, w, e, h, ne)))
    case True{} Inr{+n}:
      K.ff(Calm(two, b, f1, f2, vs, bs, T.Code(X.First(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs)), (%n : {U32.is_ne(_, 0) == True{} : Bool}; ez))
    case False{} _:
      (t, (%Equal.sym(Vs(), Me.With(U32, L.Puts(Kn(two, b, f1, f2), vs), G.T2(), 0, t), L.Puts(Kn(two, b, f1, f2), vs), L.with.self(L.Puts(Kn(two, b, f1, f2), vs), G.T2(), 0, t, ht)) : {T.Code(X.First(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs) == Some{Me.St{_, bs}} : Mst()}; run))

def second(+two: Nat, +b: Bool, +f1: U32, +f2: U32, +vs: Vs(), +bs: Mm.Buffers, +r: L.Room(vs), x: Calm(two, b, f1, f2, vs, bs, T.Code(X.First(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs))) -> Calm(two, b, f1, f2, vs, bs, T.Code(G.Work.start(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs)):
  match x:
    case Tuple{+a, +h}:
      +ws = {L.Puts(Us(two, b, f1, f2, a), vs) : Vs()}
      (a, Equal.trans(Mst(), T.Code(G.Work.start(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs), T.Code(W.Second(), 0, ws, bs), Some{Me.St{ws, bs}}, Ws.goes.of(L.Puts(Kn(two, b, f1, f2), vs), bs, ws, bs, 0, h),
        Ws.lent(False{}, 0, ws, bs, 0, 0, L.knows(Us(two, b, f1, f2, a), vs, G.Me(), 0, r, {==}, {==}), L.knows(Us(two, b, f1, f2, a), vs, G.Aside(), 0, r, {==}, {==}), {==})))

# LEMMA. w: the word of its board; t: what T2 was
def work(+t: U32, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +f1: U32, +f2: U32, +r: L.Room(vs), +ht: Bt.Vars.has(L.Puts(Kn(two, b, f1, f2), vs), G.T2(), t), +w: U32, +e: U32, +h: Words(bs, two, b, w, e), q: Either<&2, &2, {Same(w, e) == False{} : Bool}, {U32.and(w, 29) == 0 : U32}>) ->
  Calm(two, b, f1, f2, vs, bs, T.Code(G.Work.start(), 0, L.Puts(Kn(two, b, f1, f2), vs), bs)):
  +us = {L.Puts(Kn(two, b, f1, f2), vs) : Vs()}
  second(two, b, f1, f2, vs, bs, r, first.if(U32.is_ne(U32.and(w, 29), 0), t, vs, bs, two, b, f1, f2, r, ht, w, e, h, {==}, q,
    (%Equal.sym(Sh.Code, X.First(), G.When(Ws.Board29(), Ws.Rest(X.First())), Ws.first.is()) : {T.Code(_, 0, us, bs) == T.Code(Bool.pick(Sh.Code, U32.is_ne(U32.and(w, 29), 0), Ws.Rest(X.First()), Ma.End()), 0, us, bs) : Mst()};
      Ws.when(Ws.Board29(), Ws.Rest(X.First()), 0, us, bs, U32.and(w, 29), U32.is_ne(U32.and(w, 29), 0), St.two(Sh.Bin.and{}, Own(), G.K(29), 0, us, bs, w, 29, board(vs, bs, two, b, f1, f2, r, w, K.p2.fst(Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w), Bt.Slot.is(bs, two, 0n, 47n, e), h)), {==}), {==}))))
