# From the state when a lane has saved its words to the state after it
# ====================================================================
#
# The half of End.law of lanes_lane.bend that speaks of the state. Open says what is there when the lane l saved its words. Then the lane changes only its words (A.Ended), and tells the others what it has to: its board, its
# bank, and of the first lane the words that all read. What is told is a premise here (Tells), and what Group.end of ../../Machine/group.bend does has to give it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/banks.bend as Bk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as Ln
import ./lanes_still.bend as Q
import ./lanes_still_state.bend as A
import ./lanes_still_first.bend as F
import ./lanes_still_loaded.bend as Lo

def Turn(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat) -> N.Turn:
  N.Turn{g, q, s, Me.Bit(r), e, w}

# What the lane tells
# -------------------

# the lanes from 1 on have pieces, and their boards say how much of them is used
def Tells.pages(l: Nat, +cs: Mm.Buffers, +two: Nat, +r: Bool, +e: U32, +ks: S.Cells, +p: U32, +k: U32, +c: U32) -> Data:
  match l:
    case 0n:
      Unit
    case 1n++i:
      N.Board.pages(cs, two, Me.Bit(r), e, ks, p, k, c, i)

# all lanes go on
def Tells.on(+g: N.Prog, +r: Bool, +e: U32, +w: Nat, +l: Nat, +ts: A.Tasks(), +ks: S.Cells, +cs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(N.Board.now(cs, N.Prog.two(g), Me.Bit(r), e, ts, l), Gc.And(Tells.pages(l, cs, N.Prog.two(g), r, e, ks, p, k, c), Gc.And(Gc.Alt({m == G.Mode.many() : U32}, N.Board.quiet(cs, N.Prog.two(g), Me.Bit(r), e, l)),
    Gc.Alt(Gc.Le(1n, l), N.Firsts(cs, N.Prog.two(g), Me.Bit(r), e, w, m, p, k, c)))))

# The state stays, and the lane counts as done
# --------------------------------------------

def first.not(l: Nat, h: Gc.Le(1n, l)) -> {Nat.is_eq(0n, l) == False{} : Bool}:
  match l h:
    case 0n h:
      K.ff(({Nat.is_eq(0n, 0n) == False{} : Bool}), h)
    case 1n+_ _:
      {==}

def read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +w0: Nat, +ts: A.Tasks(), +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +h0: Gc.Le(w0, 64n), h: N.Read.now(Turn(g, q, s, r, e, w), o, w0, ts, bs)) -> N.Read.now(Turn(g, q, s, r, e, w), o, w0, ts, cs):
  match h:
    case ((+m, (+p, (+k, (+c, a)))), (+t0, (a1, a2))):
      +two = {N.Prog.two(g) : Nat}
      +o1 = {Equal.sym(U32, N.Other(Me.Bit(r)), Me.Bit(Bool.not(r)), Bk.other(r)) : {Me.Bit(Bool.not(r)) == N.Other(Me.Bit(r)) : U32}}
      ((m, (p, (k, (c, (%o1 : N.Firsts(cs, two, _, e, w0, m, p, k, c); F.firsts(l, r, two, bs, cs, Bool.not(r), e, w0, m, p, k, c, A.first(l, r, two, bs, cs, n), Inl{{==}}, (%Bk.other(r) : N.Firsts(bs, two, _, e, w0, m, p, k, c); a))))))),
        (t0, ((%o1 : N.Boards.now(w0, cs, two, _, e, t0); F.boards(w0, l, r, two, bs, cs, Bool.not(r), e, t0, n, h0, Inl{{==}}, (%Bk.other(r) : N.Boards.now(w0, bs, two, _, e, t0); a1))), a2)))

def pages(l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +n: A.Ended(l, r, two, bs, cs), +hl: Gc.Le(1n+l, 64n), t: Tells.pages(l, cs, two, r, e, ks, p, k, c), h: N.Boards.pages(Nat.sub(l, 1n), bs, two, Me.Bit(r), e, ks, p, k, c)) ->
  N.Boards.pages(Nat.sub(1n+l, 1n), cs, two, Me.Bit(r), e, ks, p, k, c):
  match l n hl t h:
    case 0n _ _ _ _:
      Unit{}
    case 1n++i +n +hl t h:
      +z = K.sub.zero(i)
      (t, F.pages(i, 1n+i, r, two, bs, cs, r, e, ks, p, k, c, n, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hl), Inr{K.le.refl(1n+i)}, (%z : N.Boards.pages(_, bs, two, Me.Bit(r), e, ks, p, k, c); h)))

def mode(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +ts: A.Tasks(), +m: U32, +n: A.Ended(l, r, two, bs, cs), +hl: Gc.Le(l, 64n), t: Gc.Alt({m == G.Mode.many() : U32}, N.Board.quiet(cs, two, Me.Bit(r), e, l)), h: N.Mode.now(bs, two, Me.Bit(r), e, ts, l, m)) -> N.Mode.now(cs, two, Me.Bit(r), e, ts, 1n+l, m):
  match t h:
    case Inl{a} _:
      Inl{a}
    case Inr{_} Inl{a}:
      Inl{a}
    case Inr{t} Inr{Tuple{a, c}}:
      Inr{(a, (t, F.quiets(l, l, r, two, bs, cs, r, e, n, hl, Inr{K.le.refl(l)}, c)))}

def firsts(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +w: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +n: A.Ended(l, r, two, bs, cs), t: Gc.Alt(Gc.Le(1n, l), N.Firsts(cs, two, Me.Bit(r), e, w, m, p, k, c)), h: N.Said.first(l, N.Firsts(bs, two, Me.Bit(r), e, w, m, p, k, c))) -> N.Said.first(1n+l, N.Firsts(cs, two, Me.Bit(r), e, w, m, p, k, c)):
  match t h:
    case Inr{a} _:
      Inr{a}
    case Inl{+a} Inl{+e0}:
      K.ff((N.Said.first(1n+l, N.Firsts(cs, two, Me.Bit(r), e, w, m, p, k, c))), (%e0 : Gc.Le(1n, _); a))
    case Inl{+a} Inr{b}:
      Inr{F.firsts(l, r, two, bs, cs, r, e, w, m, p, k, c, A.first(l, r, two, bs, cs, n), Inr{first.not(l, a)}, b)}

def pieces.word(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, +n: A.Ended(l, r, two, bs, cs), h: S.Link.is(bs, two, U32.add(G.At.pieces(), N.Other(Me.Bit(r))), x)) -> S.Link.is(cs, two, U32.add(G.At.pieces(), N.Other(Me.Bit(r))), x):
  %Equal.sym(U32, N.Other(Me.Bit(r)), Me.Bit(Bool.not(r)), Bk.other(r)) : S.Link.is(cs, two, U32.add(G.At.pieces(), _), x)
  F.told(l, r, two, bs, cs, 52n, G.At.pieces(), Bool.not(r), x, A.first(l, r, two, bs, cs, n), Inl{{==}}, F.at.pieces(Bool.not(r)), {==}, {==}, {==}, (%Bk.other(r) : S.Link.is(bs, two, U32.add(G.At.pieces(), _), x); h))

def pieces.read(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ks: S.Cells, +n: A.Ended(l, r, two, bs, cs), h: Ln.Read.pieces(bs, two, N.Other(Me.Bit(r)), p, k, c, ks)) -> N.Read.pieces(cs, two, N.Other(Me.Bit(r)), p, k, c, ks):
  match h:
    case Inl{Tuple{a, d}}:
      Inl{(pieces.word(l, r, two, bs, cs, N.Pieces.word(G.Mode.many(), p, k, c), n, a), d)}
    case Inr{Tuple{a, c}}:
      Inr{(pieces.word(l, r, two, bs, cs, 0, n, a), c)}

def on.body(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w),
  t: Tells.on(g, r, e, w, l, N.All.tasks(a), ks, cs, m, p, k, c), h: Ln.Body(Turn(g, q, s, r, e, w), l, a, ks, bs, m, p, k, c), x1: N.Read.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), cs), xp: N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks), x2: N.Deal.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), ks, cs), x3: N.Said.first(l, N.Firsts(bs, N.Prog.two(g), Me.Bit(r), e, w, m, p, k, c))) ->
  Gc.And(N.Body(Turn(g, q, s, r, e, w), 1n+l, a, ks, cs, m, p, k, c), Gc.And(Gc.And(Gc.And(N.Read.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), cs), N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks)), N.Deal.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), ks, cs)), Gc.And(N.Said.first(1n+l, N.Firsts(cs, N.Prog.two(g), Me.Bit(r), e, w, m, p, k, c)), N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w)))):
  match t h:
    case Tuple{t1, Tuple{t2, Tuple{t3, t4}}} Tuple{y1, Tuple{Tuple{y2, y3}, Tuple{Tuple{y4, Tuple{y5, Tuple{u1, u2}}}, Tuple{y6, Tuple{Tuple{Tuple{y7, y8}, y9}, Tuple{z1, Tuple{z2, z3}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +b = {Nat.is_eq(0n, l) : Bool}
      +i = A.first(l, r, two, bs, cs, n)
      +h64 = {K.le.trans(1n+l, w, 64n, hl, hw) : Gc.Le(1n+l, 64n)}
      +l64 = {K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), h64) : Gc.Le(l, 64n)}
      +ts = {N.All.tasks(a) : A.Tasks()}
      ((A.others(g, q, s, e, w, 1n+l, l, r, a, ts, ks, bs, cs, p, k, c, n, hw, K.le.refl(1n+l), y1), (((t1, F.boards(l, l, r, two, bs, cs, r, e, ts, n, l64, Inr{K.le.refl(l)}, y2)), pages(l, r, two, bs, cs, e, ks, p, k, c, n, h64, t2, y3)),
        ((mode(l, r, two, bs, cs, e, ts, m, n, l64, t3, y4), (y5, (F.new(b, r, two, bs, cs, m, i, u1), F.asked(b, r, two, bs, cs, m, i, u2)))), (F.memory(g, q, ks, b, r, bs, cs, m, N.All.check(a), i, y6), (((Q.link(b, r, two, bs, cs, 47n, e, i, {==}, {==}, y7), F.asks(b, r, two, bs, cs, i, y8)), F.root.idle(g, ts, ks, b, r, bs, cs, i, y9)),
          (Q.link(b, r, two, bs, cs, 49n, m, i, {==}, {==}, z1), (F.pieces(b, r, two, bs, cs, m, p, k, c, i, z2), z3))))))), (((x1, xp), x2), (firsts(l, r, two, bs, cs, e, w, m, p, k, c, n, t4, x3), bank)))

# ALL LANES GO ON
def on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), +h0: Gc.Le(w0, 64n), +bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w),
  tells: @+ks: S.Cells -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Ln.Body(Turn(g, q, s, r, e, w), l, a, ks, bs, m, p, k, c) -> Ln.Read.pieces(bs, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks) -> Tells.on(g, r, e, w, l, N.All.tasks(a), ks, cs, m, p, k, c), h: Ln.Open.on(Turn(g, q, s, r, e, w), l, w0, a, bs)) -> N.Mid.on(Turn(g, q, s, r, e, w), 1n+l, w0, a, cs):
  match h:
    case (+ks, (+m, (+p, (+k, (+c, (+body, (((x1, +xp), x2), (x3, _)))))))):
      (ks, (m, (p, (k, (c, on.body(g, q, s, r, e, w, l, w0, a, ks, bs, cs, m, p, k, c, n, hl, hw, bank, tells(ks)(m)(p)(k)(c)(body)(xp), body, read(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), bs, cs, n, h0, x1), pieces.read(l, r, N.Prog.two(g), bs, cs, p, k, c, ks, n, xp), A.deal(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), ks, bs, cs, n, hw, x2), x3))))))

# THE FIRST LANE STOPPED THE OTHERS
# ---------------------------------

# the board of the lane is one of the epoch before
def Tells.known(l: Nat, +cs: Mm.Buffers, +two: Nat, +r: Bool, +e: U32) -> Data:
  match l:
    case 0n:
      Unit
    case 1n++i:
      Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(cs, 1n+i, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(r))), w), N.Board.epoch(w, e)))))

# e: the epoch before
def Tells.off(+g: N.Prog, +r: Bool, +e: U32, +w: Nat, +l: Nat, +cs: Mm.Buffers) -> Data:
  Gc.And(Tells.known(l, cs, N.Prog.two(g), r, e), Gc.Alt(Gc.Le(1n, l), Gc.And(N.Board.quiet(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), 0n), N.Firsts(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), w, 0, 0, 0, 0))))

def knowns(l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: A.Ended(l, r, two, bs, cs), +hl: Gc.Le(1n+l, 64n), t: Tells.known(l, cs, two, r, e), h: N.Boards.known(Nat.sub(l, 1n), bs, two, Me.Bit(r), e)) -> N.Boards.known(Nat.sub(1n+l, 1n), cs, two, Me.Bit(r), e):
  match l n hl t h:
    case 0n _ _ _ _:
      Unit{}
    case 1n++i +n +hl t h:
      +z = K.sub.zero(i)
      (t, F.knowns(i, 1n+i, r, two, bs, cs, r, e, n, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hl), Inr{K.le.refl(1n+i)}, (%z : N.Boards.known(_, bs, two, Me.Bit(r), e); h)))

# what the first lane began stays: with its board, or it is another lane that ends now
def new(+g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n, l), h: N.Root.new(g, q, Me.Bit(r), e, a, bs)) -> N.Root.new(g, q, Me.Bit(r), e, a, cs):
  match h:
    case Inl{Tuple{+c, Tuple{a1, Tuple{a2, a3}}}}:
      Inl{(c, (a1, (F.halts.all(g, q, c, N.All.check(a), l, r, bs, cs, n, a2), Q.link(Nat.is_eq(0n, l), r, N.Prog.two(g), bs, cs, 49n, G.Mode.stop(), A.first(l, r, N.Prog.two(g), bs, cs, n), {==}, {==}, a3))))}
    case Inr{Tuple{+c, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, a4}, a5}}}}}:
      Inr{(c, (a1, (a2, ((F.back(g, q, U32.inc(e), c, l, r, bs, cs, n, a3), F.board(l, r, N.Prog.two(g), bs, cs, 0n, r, U32.inc(e), N.All.tasks(N.Alone(c, None{})), n, {==}, Inr{first.not(l, hl)}, a4)), Q.link(Nat.is_eq(0n, l), r, N.Prog.two(g), bs, cs, 49n, G.Mode.off(), A.first(l, r, N.Prog.two(g), bs, cs, n), {==}, {==}, a5)))))}

def new.first(+g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), board: @+c: Ss.Call -> N.Root.back(g, q, U32.inc(e), c, bs) -> S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.off()) -> N.Board.now(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), N.All.tasks(N.Alone(c, None{})), 0n),
  h: Ln.Root.new(g, q, e, a, bs)) -> N.Root.new(g, q, Me.Bit(r), e, a, cs):
  match h:
    case Inl{Tuple{+c, Tuple{a1, Tuple{a2, a3}}}}:
      Inl{(c, (a1, (F.halts.all(g, q, c, N.All.check(a), l, r, bs, cs, n, a2), Q.link(Nat.is_eq(0n, l), r, N.Prog.two(g), bs, cs, 49n, G.Mode.stop(), A.first(l, r, N.Prog.two(g), bs, cs, n), {==}, {==}, a3))))}
    case Inr{Tuple{+c, Tuple{a1, Tuple{a2, Tuple{+a3, +a5}}}}}:
      Inr{(c, (a1, (a2, ((F.back(g, q, U32.inc(e), c, l, r, bs, cs, n, a3), board(c)(a3)(a5)), Q.link(Nat.is_eq(0n, l), r, N.Prog.two(g), bs, cs, 49n, G.Mode.off(), A.first(l, r, N.Prog.two(g), bs, cs, n), {==}, {==}, a5)))))}

# which lane it is
def New(+g: N.Prog, +q: Ss.Fix, +r: Bool, +e: U32, +w: Nat, +a: S.All, +cs: Mm.Buffers) -> Data:
  Gc.And(N.Root.new(g, q, Me.Bit(r), e, a, cs), Gc.And(N.Board.quiet(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), 0n), N.Firsts(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), w, 0, 0, 0, 0)))

def new.all(l: Nat, +g: N.Prog, +q: Ss.Fix, +r: Bool, +e: U32, +w: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), t: Gc.Alt(Gc.Le(1n, l), Gc.And(N.Board.quiet(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), 0n), N.Firsts(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), w, 0, 0, 0, 0))),
  board: @+c: Ss.Call -> N.Root.back(g, q, U32.inc(e), c, bs) -> S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.off()) -> {l == 0n : Nat} -> N.Board.now(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), N.All.tasks(N.Alone(c, None{})), 0n),
  h: Ln.Either.lane(l, Ln.Root.new(g, q, e, a, bs), Gc.And(N.Root.new(g, q, Me.Bit(r), e, a, bs), Gc.And(Gc.And(N.Boards.known(Nat.sub(l, 1n), bs, N.Prog.two(g), Me.Bit(r), e), N.Board.quiet(bs, N.Prog.two(g), Me.Bit(r), U32.inc(e), 0n)), N.Firsts(bs, N.Prog.two(g), Me.Bit(r), U32.inc(e), w, 0, 0, 0, 0))))) -> New(g, q, r, e, w, a, cs):
  match l n t board h:
    case 0n +n Inl{x} _ _:
      K.ff((New(g, q, r, e, w, a, cs)), x)
    case 0n +n Inr{t} board h:
      (new.first(g, q, e, a, 0n, r, bs, cs, n, +c => x => y => board(c)(x)(y)({==}), h), t)
    case 1n++i +n _ _ Tuple{a1, Tuple{Tuple{_, a2}, a3}}:
      +two = {N.Prog.two(g) : Nat}
      (new(g, q, e, a, 1n+i, r, bs, cs, n, K.le.of_zero(i), a1), (F.quiet(1n+i, r, two, bs, cs, 0n, r, U32.inc(e), n, {==}, Inr{{==}}, a2), F.firsts(1n+i, r, two, bs, cs, r, U32.inc(e), w, 0, 0, 0, 0, A.first(1n+i, r, two, bs, cs, n), Inr{{==}}, a3)))

# the boards of the other lanes so far
def Behind(l: Nat, +bs: Mm.Buffers, +two: Nat, +r: Bool, +e: U32) -> Data:
  N.Boards.known(Nat.sub(l, 1n), bs, two, Me.Bit(r), e)

def behind(l: Nat, +g: N.Prog, +q: Ss.Fix, +r: Bool, +e: U32, +w: Nat, +a: S.All, +bs: Mm.Buffers, h: Ln.Either.lane(l, Ln.Root.new(g, q, e, a, bs), Gc.And(N.Root.new(g, q, Me.Bit(r), e, a, bs), Gc.And(Gc.And(N.Boards.known(Nat.sub(l, 1n), bs, N.Prog.two(g), Me.Bit(r), e), N.Board.quiet(bs, N.Prog.two(g), Me.Bit(r), U32.inc(e), 0n)), N.Firsts(bs, N.Prog.two(g), Me.Bit(r), U32.inc(e), w, 0, 0, 0, 0))))) ->
  Behind(l, bs, N.Prog.two(g), r, e):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ Tuple{_, Tuple{Tuple{x, _}, _}}:
      x

def off.rest(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w), t: Tells.known(l, cs, N.Prog.two(g), r, e), x: Behind(l, bs, N.Prog.two(g), r, e), y: New(g, q, r, e, w, a, cs),
  z1: Gc.And(Gc.And(N.Read.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), cs), N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks)), N.Deal.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), ks, cs)), z2: Gc.And(S.Link.is(cs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(cs, N.Prog.two(g))), z3: Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), 4294967294)))) ->
  Gc.And(Gc.And(N.Boards.known(Nat.sub(1n+l, 1n), cs, N.Prog.two(g), Me.Bit(r), e), N.Board.quiet(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), 0n)), Gc.And(Gc.And(Gc.And(N.Read.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), cs), N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks)), N.Deal.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), ks, cs)),
    Gc.And(N.Root.new(g, q, Me.Bit(r), e, a, cs), Gc.And(Gc.And(S.Link.is(cs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(cs, N.Prog.two(g))), Gc.And(N.Firsts(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), w, 0, 0, 0, 0), Gc.And(N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), 4294967294))))))))):
  match y:
    case (y1, (y2, y3)):
      ((knowns(l, r, N.Prog.two(g), bs, cs, e, n, K.le.trans(1n+l, w, 64n, hl, hw), t, x), y2), (z1, (y1, (z2, (y3, (bank, z3))))))

def off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), +h0: Gc.Le(w0, 64n), +bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w),
  t: Tells.off(g, r, e, w, l, cs), board: @+c: Ss.Call -> N.Root.back(g, q, U32.inc(e), c, bs) -> S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.off()) -> {l == 0n : Nat} -> N.Board.now(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), N.All.tasks(N.Alone(c, None{})), 0n),
  h: Ln.Open.off(Turn(g, q, s, r, e, w), l, w0, a, bs)) -> N.Mid.off(Turn(g, q, s, r, e, w), 1n+l, w0, a, cs):
  match t h:
    case Tuple{t1, t2} Tuple{+ks, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x1, Tuple{Tuple{Tuple{x2, xp}, x3}, Tuple{+x4, Tuple{Tuple{x5, x6}, Tuple{_, x7}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +m = A.first(l, r, two, bs, cs, n)
      (ks, (p, (k, (c, (K.le.of_zero(l), (A.others(g, q, s, e, w, 1n+l, l, r, a, S.Tasks.rest(N.All.tasks(a)), ks, bs, cs, p, k, c, n, hw, K.le.refl(1n+l), x1),
        off.rest(g, q, s, r, e, w, l, w0, a, ks, p, k, c, bs, cs, n, hl, hw, bank, t1, behind(l, g, q, r, e, w, a, bs, x4), new.all(l, g, q, r, e, w, a, bs, cs, n, t2, board, x4),
          ((read(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), bs, cs, n, h0, x2), pieces.read(l, r, two, bs, cs, p, k, c, ks, n, xp)), A.deal(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), ks, bs, cs, n, hw, x3)), (Q.link(Nat.is_eq(0n, l), r, two, bs, cs, 47n, U32.inc(e), m, {==}, {==}, x5), F.asks(Nat.is_eq(0n, l), r, two, bs, cs, m, x6)), x7)))))))

# IN A STOP
# ---------

def Tells.stop(+g: N.Prog, +r: Bool, +e: U32, +w: Nat, +l: Nat, +cs: Mm.Buffers) -> Data:
  Gc.And(N.Board.quiet(cs, N.Prog.two(g), Me.Bit(r), e, l), Gc.Alt(Gc.Le(1n, l), N.Firsts(cs, N.Prog.two(g), Me.Bit(r), e, w, G.Mode.stop(), 0, 0, 0)))

def stop(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), +h0: Gc.Le(w0, 64n), bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w),
  t: Tells.stop(g, r, e, w, l, cs), h: Ln.Open.stop(Turn(g, q, s, r, e, w), l, w0, a, bs)) -> N.Mid.stop(Turn(g, q, s, r, e, w), 1n+l, w0, a, cs):
  match t h:
    case Tuple{t1, t2} Tuple{Tuple{+c, Tuple{+ck, Tuple{x1, x2}}}, Tuple{x3, Tuple{x4, Tuple{Tuple{x5, x6}, Tuple{Tuple{x7, x8}, Tuple{Tuple{x9, y1}, Tuple{y2, _}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +b = {Nat.is_eq(0n, l) : Bool}
      +m = A.first(l, r, two, bs, cs, n)
      +l64 = {K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), K.le.trans(1n+l, w, 64n, hl, hw)) : Gc.Le(l, 64n)}
      +o = {Equal.sym(U32, N.Other(Me.Bit(r)), Me.Bit(Bool.not(r)), Bk.other(r)) : {Me.Bit(Bool.not(r)) == N.Other(Me.Bit(r)) : U32}}
      (((c, (ck, (x1, F.halts.all(g, q, c, ck, l, r, bs, cs, n, x2)))), (A.lanes(63n, g, q, s, e, w, 1n+l, l, r, bs, cs, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, 0, 0, 0, n, hw, K.le.refl(1n+l), {==}, x3), ((t1, F.quiets(l, l, r, two, bs, cs, r, e, n, l64, Inr{K.le.refl(l)}, x4)),
          ((Q.link(b, r, two, bs, cs, 47n, e, m, {==}, {==}, x5), F.asks(b, r, two, bs, cs, m, x6)), (Q.link(b, r, two, bs, cs, 49n, G.Mode.stop(), m, {==}, {==}, x7), x8))))),
        (((%o : N.Firsts(cs, two, _, e, w0, G.Mode.stop(), 0, 0, 0); F.firsts(l, r, two, bs, cs, Bool.not(r), e, w0, G.Mode.stop(), 0, 0, 0, m, Inl{{==}}, (%Bk.other(r) : N.Firsts(bs, two, _, e, w0, G.Mode.stop(), 0, 0, 0); x9))),
            (%o : N.Boards.quiet(w0, cs, two, _, e); F.quiets(w0, l, r, two, bs, cs, Bool.not(r), e, n, h0, Inl{{==}}, (%Bk.other(r) : N.Boards.quiet(w0, bs, two, _, e); y1)))),
          (firsts(l, r, two, bs, cs, e, w, G.Mode.stop(), 0, 0, 0, n, t2, y2), bank)))

# WHAT THE HOST IS ASKED
# ----------------------

def question.high(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: U32, +m: Q.Sim(False{}, r, two, v, u), h: Gc.Alt({s == 0 : U32}, S.Control.is(v, 5, 0))) -> Gc.Alt({s == 0 : U32}, S.Control.is(u, 5, 0)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{Q.control.at(False{}, r, two, v, u, 5n, 0, m, {==}, {==}, a)}

def Question.end(+two: Nat, +v: Mm.Buffers, +s: U32, +z: U32) -> Data:
  Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt(Gc.Alt({s == 5 : U32}, {s == 6 : U32}), Gc.And(Gc.Alt({z == G.Mode.none() : U32}, {z == G.Mode.new() : U32}), S.Link.is(v, two, 20, 0)))))

def question.end(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: U32, +z: U32, +m: Q.Sim(False{}, r, two, v, u), h: Question.end(two, v, s, z)) -> Question.end(two, u, s, z):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{a}}}
    case Inr{Inr{Inr{Tuple{a, c}}}}:
      Inr{Inr{Inr{(a, Q.link.at(False{}, r, two, v, u, 20n, 0, m, {==}, {==}, c))}}}

# another lane than the first one asks nothing
def question(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: N.Question.now(v, two)) -> N.Question.now(u, two):
  match h:
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+z, Tuple{Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, b5}}}}, Tuple{c1, Tuple{c2, c3}}}}}}}}:
      (s, (x, (a, (p, (z, ((Q.control.at(False{}, r, two, v, u, 0n, s, m, {==}, {==}, b1), (Q.control.at(False{}, r, two, v, u, 3n, x, m, {==}, {==}, b2), (Q.link.at(False{}, r, two, v, u, 123n, a, m, {==}, {==}, b3), (Q.link.at(False{}, r, two, v, u, 89n, p, m, {==}, {==}, b4), Q.link.at(False{}, r, two, v, u, 49n, z, m, {==}, {==}, b5))))),
        (c1, (question.high(r, two, v, u, s, m, c2), question.end(r, two, v, u, s, z, m, c3)))))))))

def asked(l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, two, bs, cs), t: Gc.Alt(Gc.Le(1n, l), N.Question.now(cs, two)), h: Ln.Either.lane(l, Ln.Question.open(bs, two), N.Question.now(bs, two))) -> N.Question.now(cs, two):
  match l n t h:
    case 0n _ Inl{x} _:
      K.ff((N.Question.now(cs, two)), x)
    case 0n _ Inr{x} _:
      x
    case 1n++i +n _ h:
      question(r, two, bs, cs, A.first(1n+i, r, two, bs, cs, n), h)

# THE STATE AFTER THE LANE
# ------------------------

# what the lane tells, whatever the state is. bs: when it has saved its words; cs: when it ended
def Tells(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  (@+ks: S.Cells -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Ln.Body(Turn(g, q, s, r, e, w), l, a, ks, bs, m, p, k, c) -> Ln.Read.pieces(bs, N.Prog.two(g), N.Other(Me.Bit(r)), p, k, c, ks) -> Tells.on(g, r, e, w, l, N.All.tasks(a), ks, cs, m, p, k, c)) &
    (Ln.Open.off(Turn(g, q, s, r, e, w), l, w0, a, bs) -> Tells.off(g, r, e, w, l, cs)) &
      (@+c: Ss.Call -> N.Root.back(g, q, U32.inc(e), c, bs) -> S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.off()) -> {l == 0n : Nat} -> N.Board.now(cs, N.Prog.two(g), Me.Bit(r), U32.inc(e), N.All.tasks(N.Alone(c, None{})), 0n)) &
        (Ln.Open.stop(Turn(g, q, s, r, e, w), l, w0, a, bs) -> Tells.stop(g, r, e, w, l, cs)) & Gc.And(N.Banks.now(cs, N.Prog.two(g), Me.Bit(r), 1n+l, w), Gc.Alt(Gc.Le(1n, l), N.Question.now(cs, N.Prog.two(g))))

# LEMMA
def within(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), t: Tells(g, q, s, r, e, w, l, w0, a, bs, cs), h: Ln.Open(Turn(g, q, s, r, e, w), l, w0, a, bs)) ->
  N.Within(Turn(g, q, s, r, e, w), 1n+l, w0, a, cs):
  match t h:
    case Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{+bank, t5}}}}} Tuple{Tuple{Inl{x}, y}, Tuple{_, Tuple{+h0, z}}}:
      ((Inl{on(g, q, s, r, e, w, l, w0, a, bs, cs, n, hl, hw, h0, bank, t1, x)}, Inr{asked(l, r, N.Prog.two(g), bs, cs, n, t5, y)}), (h0, Lo.loaded(g, q, s, Me.Bit(r), e, w, l, r, bs, cs, n, z)))
    case Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{+bank, t5}}}}} Tuple{Tuple{Inr{Inl{+x}}, y}, Tuple{_, Tuple{+h0, z}}}:
      ((Inr{Inl{off(g, q, s, r, e, w, l, w0, a, bs, cs, n, hl, hw, h0, bank, t2(x), t3, x)}}, Inr{asked(l, r, N.Prog.two(g), bs, cs, n, t5, y)}), (h0, Lo.loaded(g, q, s, Me.Bit(r), e, w, l, r, bs, cs, n, z)))
    case Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{+bank, t5}}}}} Tuple{Tuple{Inr{Inr{+x}}, y}, Tuple{_, Tuple{+h0, z}}}:
      ((Inr{Inr{stop(g, q, s, r, e, w, l, w0, a, bs, cs, n, hl, hw, h0, bank, t4(x), x)}}, Inr{asked(l, r, N.Prog.two(g), bs, cs, n, t5, y)}), (h0, Lo.loaded(g, q, s, Me.Bit(r), e, w, l, r, bs, cs, n, z)))
