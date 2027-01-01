# The boards of lanes without work, for the state of all lanes
# ===========================================================
#
# In a dispatch in which the program begins, the boards of the last dispatch are quiet (Boards.quiet of lanes_now.bend). That gives what a lane of a run reads of them: Lines, Boards.now, and the boards as a list (Deal.now), in which nobody is free and nobody offers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boards.bend as Bo
import ./lanes_call_board.bend as Cb
import ./lanes_close.bend as Cl
import ./lanes_first_saves.bend as Fs
import ./lanes_idle_says.bend as Sa

def Xs() -> Data:
  List<&2, U32>

def Size(+v: Mm.Buffers, +two: Nat) -> Data:
  {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}

def size.of(+v: Mm.Buffers, +bs: Mm.Buffers, +l: Nat, +two: Nat, vw: S.View.of(bs, l, two, v)) -> Size(v, two):
  match vw:
    case Tuple{_, Tuple{+s, _}}:
      s

# a word behind the machine is there
def some(+v: Mm.Buffers, +bs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +h: Li.Le(1n+i, 128n), +sm: Sw.Small(two), vw: S.View.of(bs, l, two, v)) -> Hp.Ex(U32, x => S.Link.is(v, two, Gr.U(i), x)):
  Fs.in.read(v, U32.add(Fs.Rel(two), Gr.U(i)), Fs.up.in(two, v, i, Gr.U(i), {==}, h, sm, size.of(v, bs, l, two, vw)))

# One board
# ---------

def nothing(+w: U32, +z: {U32.and(w, 29) == 0 : U32}) -> Gc.And({As.Free(w) == False{} : Bool}, {As.Open(w) == 0n : Nat}):
  If.nothing([w], 0n, (z, Unit{}))

# LEMMA
def board(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: List<&2, S.Task>, +l: Nat, h: N.Board.quiet(bs, two, r, e, l)) -> N.Board.now(bs, two, r, e, ts, l):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{+k, Inl{+o}}}}}:
      (v, (vw, (w, (k, Inl{o}))))
    case Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{+k, Inr{Tuple{+ep, +z}}}}}}:
      (v, (vw, (w, (k, Inr{(ep, (Cb.board(w), (Cb.word(w, e, ep, z), (((({==}, (S.Tasks.offers(ts, l), {==})), Inl{{==}}), Cb.small(w)), Unit{}))))}))))

def boards(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: List<&2, S.Task>, h: N.Boards.quiet(k, bs, two, r, e)) -> N.Boards.now(k, bs, two, r, e, ts):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, rest}:
      (board(bs, two, r, e, ts, p, a), boards(p, bs, two, r, e, ts, rest))

def inc.sub(+e: U32) -> {U32.inc(U32.sub(e, 1)) == e : U32}:
  Equal.trans(U32, U32.inc(U32.sub(e, 1)), U32.add(U32.sub(e, 1), 1), e, Equal.sym(U32, U32.add(U32.sub(e, 1), 1), U32.inc(U32.sub(e, 1)), Oi.u32.inc_eq(U32.sub(e, 1))), Gr.back(e, 1))

def old(+e: U32, +w: U32, +ep: N.Board.epoch(w, U32.sub(e, 1))) -> {U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == False{} : Bool}:
  %Equal.sym(U32, U32.shrn(w, 16n), U32.and(U32.sub(e, 1), 65535), ep) : {U32.is_eq(_, U32.and(e, 65535)) == False{} : Bool}
  %inc.sub(e) : {U32.is_eq(U32.and(U32.sub(e, 1), 65535), U32.and(_, 65535)) == False{} : Bool}
  Cl.other.epoch(U32.sub(e, 1))

def rows(+w: U32, +i: Nat, +f: Nat, +v: Mm.Buffers, +two: Nat, +b: Bool, +o: {As.Open(w) == 0n : Nat}) -> N.Rows(As.Open(w), i, f, v, two, b):
  %Equal.sym(Nat, As.Open(w), 0n, o) : N.Rows(_, i, f, v, two, b)
  Unit{}

def still(+w: U32, +l: Nat, +v: Mm.Buffers, +two: Nat, +b: Bool, +z: {U32.and(w, 29) == 0 : U32}, x: Hp.Ex(U32, x => S.Link.is(v, two, 44, x))) ->
  Gc.And(Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(1n+l, v, two)), Gc.And(Hp.Ex(Nat, f => Gc.And(S.Link.is(v, two, 44, Gr.U(f)), N.Rows(As.Open(w), 0n, f, v, two, b))), N.First.pages(1n+l, w))):
  match x:
    case Tuple{+x, +q}:
      +n = nothing(w, z)
      (Inl{K.p2.fst({As.Free(w) == False{} : Bool}, {As.Open(w) == 0n : Nat}, n)},
        ((U32.to_nat(x), ((%Equal.sym(U32, Gr.U(U32.to_nat(x)), x, Sa.back(x)) : S.Link.is(v, two, 44, _); q), rows(w, 0n, U32.to_nat(x), v, two, b, K.p2.snd({As.Free(w) == False{} : Bool}, {As.Open(w) == 0n : Nat}, n)))), Unit{}))

def place(b: Bool, +v: Mm.Buffers, +two: Nat, +w: U32, h: S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(b))), w)) -> S.Link.is(v, two, Gr.U(Bt.Place(U32.is_eq(Me.Bit(b), 1), 0n)), w):
  match b h:
    case True{} x:
      x
    case False{} x:
      x

# LEMMA
def lined(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +sm: Sw.Small(two), h: N.Board.quiet(bs, two, Me.Bit(b), e, 1n+l)) -> N.Lined(bs, two, Me.Bit(b), e, 1n+l):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{+k, Inl{Tuple{+ep, _}}}}}}:
      (v, (vw, (w, (place(b, v, two, w, k), Inl{old(e, w, ep)}))))
    case Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{+k, Inr{Tuple{_, +z}}}}}}:
      (v, (vw, (w, (place(b, v, two, w, k), Inr{still(w, l, v, two, U32.is_eq(Me.Bit(b), 1), z, some(v, bs, 1n+l, two, 44n, {==}, sm, vw))}))))

# What a lane reads
# -----------------

def lines(n: Nat, +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +sm: Sw.Small(two), +a: N.Boards.quiet(w0, bs, two, Me.Bit(b), e), +h: Gc.Le(Nat.add(n, 1n+l), w0)) -> N.Lines(n, 1n+l, bs, two, Me.Bit(b), e):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +g = {(%Equal.sym(Nat, Nat.add(p, 2n+l), 1n+Nat.add(p, 1n+l), K.add.succ(p, 1n+l)) : Gc.Le(_, w0); h) : Gc.Le(Nat.add(p, 2n+l), w0)}
      (lined(bs, two, b, e, l, sm, Sa.quiet.at(w0, 1n+l, bs, two, Me.Bit(b), e, a, K.le.trans(2n+l, Nat.add(p, 2n+l), w0, K.le.right(p, 2n+l), g))), lines(p, 1n+l, w0, bs, two, b, e, sm, a, g))

def line(w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +sm: Sw.Small(two), +a: N.Boards.quiet(w0, bs, two, Me.Bit(b), e)) -> N.Lines(Nat.sub(w0, 1n), 1n, bs, two, Me.Bit(b), e):
  match w0:
    case 0n:
      Unit{}
    case 1n++p:
      (%Equal.sym(Nat, Nat.sub(p, 0n), p, Cl.sub.zero(p)) : N.Lines(_, 1n, bs, two, Me.Bit(b), e);
        lines(p, 0n, 1n+p, bs, two, b, e, sm, a, (%Equal.sym(Nat, Nat.add(p, 1n), 1n+p, K.add.comm(p, 1n)) : Gc.Le(_, 1n+p); K.le.refl(1n+p))))

def offers(n: Nat, +o: Nat, +ts: List<&2, S.Task>) -> N.Offers.same(n, o, ts, ts):
  match n:
    case 0n:
      Unit{}
    case 1n++k:
      ({==}, offers(k, 1n+o, ts))

def takers(n: Nat, +l: Nat, +t: N.Turn, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers, +xs: Xs(), +ts: List<&2, S.Task>, +h: If.Calm(xs)) -> N.Takers.now(n, l, t, o, cs, bs, xs, ts):
  match n:
    case 0n:
      Unit{}
    case 1n++k:
      (Inl{K.p2.fst({As.Free(Gr.Nth(l, xs)) == False{} : Bool}, {As.Open(Gr.Nth(l, xs)) == 0n : Nat}, If.nothing(xs, l, h))}, takers(k, 1n+l, t, o, cs, bs, xs, ts, h))

def other.bit(b: Bool) -> {N.Other(Me.Bit(Bool.not(b))) == Me.Bit(b) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bit.eq(b: Bool) -> {U32.is_eq(Me.Bit(b), 1) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LEMMA. What the lanes after the first one read, at the turn with the bank that is not b
def read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +a: N.Boards.quiet(w0, bs, N.Prog.two(g), Me.Bit(b), e), +f: N.Firsts(bs, N.Prog.two(g), Me.Bit(b), e, w0, 0, 0, 0, 0)) ->
  N.Read.now(N.Turn{g, q, s, Me.Bit(Bool.not(b)), e, w}, 1n, w0, ts, bs):
  %Equal.sym(U32, N.Other(Me.Bit(Bool.not(b))), Me.Bit(b), other.bit(b)) : Gc.And(N.Lines(Nat.sub(w0, 1n), 1n, bs, N.Prog.two(g), _, e), Gc.And(Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => N.Firsts(bs, N.Prog.two(g), _, e, w0, m, p, k, c))))),
        Hp.Ex(List<&2, S.Task>, ts0 => Gc.And(N.Boards.now(w0, bs, N.Prog.two(g), _, e, ts0), N.Offers.same(Nat.sub(w, 1n), 1n, ts0, ts)))))
  (line(w0, bs, N.Prog.two(g), b, e, sm, a), ((0, (0, (0, (0, f)))), (ts, (boards(w0, bs, N.Prog.two(g), Me.Bit(b), e, ts, a), offers(Nat.sub(w, 1n), 1n, ts)))))

def min.r(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.r(p, q)

def deal.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +ts: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, h: Sa.Listed(Nat.min(w, w0), 0n, bs, N.Prog.two(g), b, e)) ->
  N.Deal.now(N.Turn{g, q, s, Me.Bit(Bool.not(b)), e, w}, 1n, w0, ts, cs, bs):
  match h:
    case Tuple{+xs, Tuple{+len, Tuple{+calm, +sh}}}:
      (xs, ((%Equal.sym(U32, N.Other(Me.Bit(Bool.not(b))), Me.Bit(b), other.bit(b)) : Bt.Shown(xs, 0n, bs, N.Prog.two(g), U32.is_eq(_, 1), e); %Equal.sym(Bool, U32.is_eq(Me.Bit(b), 1), b, bit.eq(b)) : Bt.Shown(xs, 0n, bs, N.Prog.two(g), _, e); sh), (len,
        takers(Nat.sub(w, 1n), 1n, N.Turn{g, q, s, Me.Bit(Bool.not(b)), e, w}, 1n, cs, bs, xs, ts, calm))))

# LEMMA
def deal(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +ts: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +a: N.Boards.quiet(w0, bs, N.Prog.two(g), Me.Bit(b), e)) ->
  N.Deal.now(N.Turn{g, q, s, Me.Bit(Bool.not(b)), e, w}, 1n, w0, ts, cs, bs):
  deal.of(g, q, s, b, e, w, w0, ts, cs, bs, Sa.listed(Nat.min(w, w0), 0n, w0, bs, N.Prog.two(g), b, e, K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(N.Prog.two(g)))), sm), a,
    (%Equal.sym(Nat, Nat.add(Nat.min(w, w0), 0n), Nat.min(w, w0), K.add.zero(Nat.min(w, w0))) : Gc.Le(_, w0); min.r(w, w0))))
