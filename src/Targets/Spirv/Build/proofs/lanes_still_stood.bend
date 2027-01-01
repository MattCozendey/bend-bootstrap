# The end of a lane: the first lane is out of the way
# ===================================================
#
# What N.Root.stood says of the program stays when a lane ends: for a lane behind the first one, and for the first one itself, which writes its board then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Machine/proofs/banks.bend as Bk
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_lane.bend as Ln
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_still.bend as Q
import ./lanes_still_first.bend as F
import ./lanes_still_lane.bend as L
import ./lanes_still_state.bend as A
import ./lanes_still_task.bend as T
import ./lanes_stood.bend as St

# In a stop
# ---------

def Stops(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +ks: S.Cells, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +w: Mm.Buffers, +last: Bool, +ps: List<&2, Gc.Spot>, +v: Mm.Buffers) -> Data:
  Gc.And(P.Cover(ps, N.Root.places(N.Prog.layout(g), b, ks)), N.Halts.body(g, q, c, ck, v, x, z, o, w, 0n, last, ps))

def stops(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +ks: S.Cells, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +w: Mm.Buffers, +last: Bool, +ps: List<&2, Gc.Spot>, +i: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(i, r, N.Prog.two(g), v, u), an: Gc.Alt(T.Reads(v, u), {last == False{} : Bool}), ow: T.Own(0n, N.Prog.two(g), v, u), h: Stops(g, q, c, ck, b, ks, x, z, o, w, last, ps, v)) -> Stops(g, q, c, ck, b, ks, x, z, o, w, last, ps, u):
  match h:
    case (p, a):
      (p, F.halts.in(g, q, c, ck, x, z, o, w, 0n, last, ps, i, r, v, u, m, an, ow, a))

def halts(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +ks: S.Cells, +i: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(i, r, N.Prog.two(g), v, u), an: T.Answer(ix, 0n, N.Prog.two(g), v, u), h: N.Halts.first.far(ix, g, q, c, ck, b, ks, v)) -> N.Halts.first.far(ix, g, q, c, ck, b, ks, u):
  match an h:
    case Tuple{an, +ow} Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+last, Tuple{+ps, a}}}}}}:
      (x, (z, (o, (w, (last, (ps, T.asked.done(ix, 0n, N.Far.on{False{}, 0n, last}, T.Reads(v, u), Stops(g, q, c, ck, b, ks, x, z, o, w, last, ps, v), Stops(g, q, c, ck, b, ks, x, z, o, w, last, ps, u), an, d => t => stops(g, q, c, ck, b, ks, x, z, o, w, last, ps, i, r, v, u, m, d, ow, t), a)))))))

def Halted(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +ks: S.Cells, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.first.far(ix, g, q, c, ck, b, ks, v)))

def halted.seen(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +ks: S.Cells, +l: Nat, +r: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +vw: S.View.of(bs, 0n, N.Prog.two(g), v), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +n: A.Ended(l, r, N.Prog.two(g), bs, cs), h: N.Halts.first.far(ix, g, q, c, ck, b, ks, v), z: Q.Seen(Nat.is_eq(0n, l), r, 0n, N.Prog.two(g), v, cs)) -> Halted(ix, g, q, c, ck, b, ks, cs):
  match z:
    case (+u, (+uw, +m)):
      (u, (uw, halts(ix, g, q, c, ck, b, ks, Nat.is_eq(0n, l), r, v, u, m, A.answer(ix, l, 0n, r, N.Prog.two(g), bs, cs, v, u, vw, uw, an, m, n), h)))

def halted(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +ks: S.Cells, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), h: Halted(ix, g, q, c, ck, b, ks, bs)) -> Halted(ix, g, q, c, ck, b, ks, cs):
  match h:
    case (+v, (+vw, a)):
      halted.seen(ix, g, q, c, ck, b, ks, l, r, bs, v, cs, vw, an, n, a, A.seen(l, r, N.Prog.two(g), bs, cs, n, 0n, v, {==}, vw))

# On the way back
# ---------------

def walk.seen(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +c: Ss.Call, +ks: S.Cells, +s: S.Space, +l: Nat, +r: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +vw: S.View.of(bs, 0n, N.Prog.two(g), v), +n: A.Ended(l, r, N.Prog.two(g), bs, cs), a1: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), a2: S.Link.is(v, N.Prog.two(g), 17, S.Doing(0n, None{})), a3: N.Own.place(None{}, v, N.Prog.two(g)), a4: N.Ready.of(v, N.Prog.two(g), None{}, Nil{}, Nil{}), a5: N.Lane.comes.far(ix, g, 0n, None{}, c, Nil{}, ks, s, v), z: Q.Seen(Nat.is_eq(0n, l), r, 0n, N.Prog.two(g), v, cs)) -> N.Root.walk.far(ix, g, e, c, ks, s, cs):
  match z:
    case (+u, (+uw, +m)):
      +i = Nat.is_eq(0n, l)
      (u, (uw, (Q.link(i, r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((Q.link(i, r, N.Prog.two(g), v, u, 17n, S.Doing(0n, None{}), m, {==}, {==}, a2), (L.place(None{}, i, r, N.Prog.two(g), v, u, m, a3), L.ready(i, r, N.Prog.two(g), v, u, None{}, Nil{}, Nil{}, m, a4))), T.comes(g, ix, 0n, None{}, c, Nil{}, ks, s, i, r, v, u, m, Q.wish.view(0n, l, r, N.Prog.two(g), bs, cs, v, u, vw, uw, A.near(l, r, N.Prog.two(g), bs, cs, n)), a5)))))

def walk(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +c: Ss.Call, +ks: S.Cells, +s: S.Space, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), h: N.Root.walk.far(ix, g, e, c, ks, s, bs)) -> N.Root.walk.far(ix, g, e, c, ks, s, cs):
  match h:
    case (+v, (+vw, (a1, ((a2, (a3, a4)), a5)))):
      walk.seen(ix, g, e, c, ks, s, l, r, bs, v, cs, vw, n, a1, a2, a3, a4, a5, A.seen(l, r, N.Prog.two(g), bs, cs, n, 0n, v, {==}, vw))

def aside(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +c: Ss.Call, +b: Nat, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), h: N.Root.aside.far(ix, g, q, e, c, b, bs)) -> N.Root.aside.far(ix, g, q, e, c, b, cs):
  match h:
    case Tuple{+k, Tuple{+x, Tuple{p, Tuple{Tuple{Tuple{Tuple{a1, Tuple{a2, a0}}, +a3}, Tuple{a4, a5}}, Tuple{a6, a7}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +ks = {S.Cells{k, Nil{}, Nil{}, [S.Lane{0n, x}]} : S.Cells}
      +m = A.first(l, r, two, bs, cs, n)
      (k, (x, (p, ((((a1, (A.real(N.Prog.layout(g), ks, bs, cs, A.memory(l, r, two, bs, cs, n), a2), Se.cells.same(N.Prog.nums(g), N.Prog.marks(g), bs, cs, ks, L.back(bs, cs, 1, A.memory(l, r, two, bs, cs, n)), a0))), a3), (Q.link(Nat.is_eq(0n, l), r, two, bs, cs, 104n, 0, m, {==}, {==}, a4), walk(ix, g, e, c, ks, x, l, r, bs, cs, n, a5))),
        (F.memory(g, q, ks, Nat.is_eq(0n, l), r, bs, cs, G.Mode.off(), None{}, m, a6), a7)))))

# Both
# ----

def first.not(l: Nat, h: Gc.Le(1n, l)) -> {Nat.is_eq(0n, l) == False{} : Bool}:
  match l h:
    case 0n h:
      K.ff(({Nat.is_eq(0n, 0n) == False{} : Bool}), h)
    case 1n+_ _:
      {==}

# LEMMA: another lane than the first one ends. line: the queue of the first lane stays
def stood(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +ks: S.Cells, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n, l), line: N.Lined(bs, N.Prog.two(g), Me.Bit(r), U32.inc(e), 0n) -> N.Lined(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), 0n), h: N.Root.stood.far(ix, g, q, Me.Bit(r), e, a, ks, bs)) -> N.Root.stood.far(ix, g, q, Me.Bit(r), e, a, ks, cs):
  match h:
    case Tuple{+b, Tuple{p, Inl{Tuple{+c, Tuple{a1, Tuple{a2, a3}}}}}}:
      (b, (p, Inl{(c, (a1, (halted(ix, g, q, c, N.All.check(a), b, ks, l, r, bs, cs, n, an, a2), Q.link(Nat.is_eq(0n, l), r, N.Prog.two(g), bs, cs, 49n, G.Mode.stop(), A.first(l, r, N.Prog.two(g), bs, cs, n), {==}, {==}, a3))))}))
    case Tuple{+b, Tuple{p, Inr{Tuple{+c, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, Tuple{a4, a6}}, a5}}}}}}}:
      (b, (p, Inr{(c, (a1, (a2, ((aside(ix, g, q, U32.inc(e), c, b, l, r, bs, cs, n, a3), (F.board(l, r, N.Prog.two(g), bs, cs, 0n, r, U32.inc(e), N.All.tasks(N.Alone(c, None{})), n, {==}, Inr{first.not(l, hl)}, a4), line(a6))), Q.link(Nat.is_eq(0n, l), r, N.Prog.two(g), bs, cs, 49n, G.Mode.off(), A.first(l, r, N.Prog.two(g), bs, cs, n), {==}, {==}, a5)))))}))

# what the first lane writes on its board, when the program is on the way back
def Boarded(+g: N.Prog, +r: Bool, +e: U32, +c: Ss.Call, +cs: Mm.Buffers) -> Data:
  Gc.And(N.Board.now(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), N.All.tasks(N.Alone(c, None{})), 0n), N.Lined(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), 0n))

# LEMMA: the first lane ends
def stood.first(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +ks: S.Cells, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), board: @+c: Ss.Call -> N.Root.back.far(ix, g, q, U32.inc(e), c, bs) -> S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.off()) -> Boarded(g, r, e, c, cs),
  h: Ln.Root.stood.far(ix, g, q, e, a, ks, bs)) -> N.Root.stood.far(ix, g, q, Me.Bit(r), e, a, ks, cs):
  match h:
    case Tuple{+b, Tuple{p, Inl{Tuple{+c, Tuple{a1, Tuple{a2, a3}}}}}}:
      (b, (p, Inl{(c, (a1, (halted(ix, g, q, c, N.All.check(a), b, ks, l, r, bs, cs, n, an, a2), Q.link(Nat.is_eq(0n, l), r, N.Prog.two(g), bs, cs, 49n, G.Mode.stop(), A.first(l, r, N.Prog.two(g), bs, cs, n), {==}, {==}, a3))))}))
    case Tuple{+b, Tuple{p, Inr{Tuple{+c, Tuple{a1, Tuple{a2, Tuple{+a3, +a5}}}}}}}:
      (b, (p, Inr{(c, (a1, (a2, ((aside(ix, g, q, U32.inc(e), c, b, l, r, bs, cs, n, a3), board(c)(St.back(ix, g, q, U32.inc(e), c, b, bs, a3))(a5)), Q.link(Nat.is_eq(0n, l), r, N.Prog.two(g), bs, cs, 49n, G.Mode.off(), A.first(l, r, N.Prog.two(g), bs, cs, n), {==}, {==}, a5)))))}))

# The pieces
# ----------

def word(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, +n: A.Ended(l, r, two, bs, cs), h: S.Link.is(bs, two, U32.add(G.At.pieces(), N.Other(Me.Bit(r))), x)) -> S.Link.is(cs, two, U32.add(G.At.pieces(), N.Other(Me.Bit(r))), x):
  %Equal.sym(U32, N.Other(Me.Bit(r)), Me.Bit(Bool.not(r)), Bk.other(r)) : S.Link.is(cs, two, U32.add(G.At.pieces(), _), x)
  F.told(l, r, two, bs, cs, 52n, G.At.pieces(), Bool.not(r), x, A.first(l, r, two, bs, cs, n), Inl{{==}}, F.at.pieces(Bool.not(r)), {==}, {==}, {==}, (%Bk.other(r) : S.Link.is(bs, two, U32.add(G.At.pieces(), _), x); h))

def read(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ks: S.Cells, +n: A.Ended(l, r, two, bs, cs), h: N.Read.pieces(bs, two, N.Other(Me.Bit(r)), p, k, c, ks)) -> N.Read.pieces(cs, two, N.Other(Me.Bit(r)), p, k, c, ks):
  match h:
    case Inl{Tuple{a, d}}:
      Inl{(word(l, r, two, bs, cs, N.Pieces.word(G.Mode.many(), p, k, c), n, a), d)}
    case Inr{Tuple{a, c}}:
      Inr{(word(l, r, two, bs, cs, 0, n, a), c)}

# LEMMA: the clause on the pieces in the state "off" stays when a lane ends
def pieces(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ks: S.Cells, +n: A.Ended(l, r, two, bs, cs), h: N.Old.pieces(bs, two, N.Other(Me.Bit(r)), p, k, c, ks)) -> N.Old.pieces(cs, two, N.Other(Me.Bit(r)), p, k, c, ks):
  match h:
    case Tuple{a, Tuple{+m, b}}:
      (read(l, r, two, bs, cs, p, k, c, ks, n, a), (m, F.pieces(Nat.is_eq(0n, l), r, two, bs, cs, m, p, k, c, ks, A.first(l, r, two, bs, cs, n), b)))
