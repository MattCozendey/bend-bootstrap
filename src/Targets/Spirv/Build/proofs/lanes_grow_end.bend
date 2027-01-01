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
import ./lanes_grow.bend as Q
import ./lanes_grow_state.bend as A
import ./lanes_grow_first.bend as F
import ./lanes_calm.bend as Cm
import ./lanes_grow_loaded.bend as Lo
import ./lanes_grow_lines.bend as Li
import ./lanes_grow_off.bend as Of
import ./lanes_grow_stood.bend as St
import ./lanes_pieces.bend as P
import ./lanes_used.bend as Us

def Turn(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat) -> N.Turn:
  N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}

# What the lane tells
# -------------------

# the lanes from 1 on have pieces, and their boards say how much of them is used
def Tells.pages(l: Nat, +cs: Mm.Buffers, +two: Nat, +r: Q.Host, +e: U32, +ks: S.Cells, +p: U32, +k: U32, +c: U32) -> Data:
  match l:
    case 0n:
      Unit
    case 1n++i:
      N.Board.pages(cs, two, Me.Bit(Q.Bank(r)), e, ks, p, k, c, i)

# all lanes go on
def Tells.on(+g: N.Prog, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +ts: A.Tasks(), +ks: S.Cells, +cs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(N.Board.now(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e, ts, l), Gc.And(Tells.pages(l, cs, N.Prog.two(g), r, e, ks, p, k, c), Gc.And(Gc.Alt({m == G.Mode.many() : U32}, N.Board.quiet(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e, l)),
    Gc.And(Gc.Alt(Gc.Le(1n, l), N.Firsts(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e, w, m, p, k, c)), N.Lined(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e, l)))))

# The state stays, and the lane counts as done
# --------------------------------------------

def first.not(l: Nat, h: Gc.Le(1n, l)) -> {Nat.is_eq(0n, l) == False{} : Bool}:
  match l h:
    case 0n h:
      K.ff(({Nat.is_eq(0n, 0n) == False{} : Bool}), h)
    case 1n+_ _:
      {==}

def read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +w0: Nat, +ts: A.Tasks(), +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +h0: Gc.Le(w0, 64n), +ho: Gc.Le(1n+l, o), h: N.Read.now(Turn(g, q, s, r, e, w), o, w0, ts, bs)) -> N.Read.now(Turn(g, q, s, r, e, w), o, w0, ts, cs):
  match h:
    case (a0, ((+m, (+p, (+k, (+c, a)))), (+t0, (a1, a2)))):
      +two = {N.Prog.two(g) : Nat}
      +o1 = {Equal.sym(U32, N.Other(Me.Bit(Q.Bank(r))), Me.Bit(Bool.not(Q.Bank(r))), Bk.other(Q.Bank(r))) : {Me.Bit(Bool.not(Q.Bank(r))) == N.Other(Me.Bit(Q.Bank(r))) : U32}}
      (Li.behind(o, w0, l, r, two, bs, cs, N.Other(Me.Bit(Q.Bank(r))), e, n, ho, h0, a0), ((m, (p, (k, (c, (%o1 : N.Firsts(cs, two, _, e, w0, m, p, k, c); F.firsts(l, r, two, bs, cs, Bool.not(Q.Bank(r)), e, w0, m, p, k, c, A.first(l, r, two, bs, cs, n), Inl{{==}}, (%Bk.other(Q.Bank(r)) : N.Firsts(bs, two, _, e, w0, m, p, k, c); a))))))),
        (t0, ((%o1 : N.Boards.now(w0, cs, two, _, e, t0); F.boards(w0, l, r, two, bs, cs, Bool.not(Q.Bank(r)), e, t0, n, h0, Inl{{==}}, (%Bk.other(Q.Bank(r)) : N.Boards.now(w0, bs, two, _, e, t0); a1))), a2))))

def pages(l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +n: A.Ended(l, r, two, bs, cs), +hl: Gc.Le(1n+l, 64n), t: Tells.pages(l, cs, two, r, e, ks, p, k, c), h: N.Boards.pages(Nat.sub(l, 1n), bs, two, Me.Bit(Q.Bank(r)), e, ks, p, k, c)) ->
  N.Boards.pages(Nat.sub(1n+l, 1n), cs, two, Me.Bit(Q.Bank(r)), e, ks, p, k, c):
  match l n hl t h:
    case 0n _ _ _ _:
      Unit{}
    case 1n++i +n +hl t h:
      +z = K.sub.zero(i)
      (t, F.pages(i, 1n+i, r, two, bs, cs, r, e, ks, p, k, c, n, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hl), Inr{K.le.refl(1n+i)}, (%z : N.Boards.pages(_, bs, two, Me.Bit(Q.Bank(r)), e, ks, p, k, c); h)))

def still.no(r: Q.Host, +q: Nat, a: {Q.Is.link(True{}, q) == False{} : Bool}, b: {Q.Is.link(False{}, q) == False{} : Bool}) -> {Q.Is.link(q) == False{} : Bool}:
  match r:
    case True{}:
      a
    case False{}:
      b

# an end writes neither the epoch of a lane, nor 17, nor 104: so all lanes stay calm, the lane l too
def calms(k: Nat, +l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: A.Ended(l, r, two, bs, cs), +hk: Gc.Le(1n+k, 64n), h: N.Lanes.calm(k, 0n, bs, two, e)) -> N.Lanes.calm(k, 0n, cs, two, e):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++p +hk Tuple{Inl{a}, _}:
      K.ff(N.Lanes.calm(1n+p, 0n, cs, two, e), a)
    case 1n++p +hk Tuple{Inr{a}, d}:
      +lt = {K.le.lt(1n+p, 64n, hk) : {Nat.is_lt(1n+p, 64n) == True{} : Bool}}
      (Inr{Cm.lane(bs, cs, two, e, 1n+p, +x => b => A.lane.link(l, r, two, bs, cs, 1n+p, 47n, x, n, lt, {==}, Q.loose.no(Nat.is_eq(1n+p, l), Q.Is.link(47n), still.no(r, 47n, {==}, {==})), b),
        b => A.lane.link(l, r, two, bs, cs, 1n+p, 17n, 0, n, lt, {==}, Q.loose.no(Nat.is_eq(1n+p, l), Q.Is.link(17n), still.no(r, 17n, {==}, {==})), b), b => A.lane.link(l, r, two, bs, cs, 1n+p, 104n, 0, n, lt, {==}, Q.loose.no(Nat.is_eq(1n+p, l), Q.Is.link(104n), still.no(r, 104n, {==}, {==})), b), a)},
        calms(p, l, r, two, bs, cs, e, n, K.le.trans(1n+p, 2n+p, 64n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hk), d))

def mode(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +ts: A.Tasks(), +m: U32, +n: A.Ended(l, r, two, bs, cs), +hl: Gc.Le(l, 64n), t: Gc.Alt({m == G.Mode.many() : U32}, N.Board.quiet(cs, two, Me.Bit(Q.Bank(r)), e, l)), h: N.Mode.now(bs, two, Me.Bit(Q.Bank(r)), e, ts, l, m)) -> N.Mode.now(cs, two, Me.Bit(Q.Bank(r)), e, ts, 1n+l, m):
  match t h:
    case Inl{a} _:
      Inl{a}
    case Inr{_} Inl{a}:
      Inl{a}
    case Inr{t} Inr{Tuple{a, Tuple{c, d}}}:
      Inr{(a, ((t, F.quiets(l, l, r, two, bs, cs, r, e, n, hl, Inr{K.le.refl(l)}, c)), calms(63n, l, r, two, bs, cs, e, n, {==}, d)))}

def firsts(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +w: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +n: A.Ended(l, r, two, bs, cs), t: Gc.Alt(Gc.Le(1n, l), N.Firsts(cs, two, Me.Bit(Q.Bank(r)), e, w, m, p, k, c)), h: N.Said.first(l, N.Firsts(bs, two, Me.Bit(Q.Bank(r)), e, w, m, p, k, c))) -> N.Said.first(1n+l, N.Firsts(cs, two, Me.Bit(Q.Bank(r)), e, w, m, p, k, c)):
  match t h:
    case Inr{a} _:
      Inr{a}
    case Inl{+a} Inl{+e0}:
      K.ff((N.Said.first(1n+l, N.Firsts(cs, two, Me.Bit(Q.Bank(r)), e, w, m, p, k, c))), (%e0 : Gc.Le(1n, _); a))
    case Inl{+a} Inr{b}:
      Inr{F.firsts(l, r, two, bs, cs, r, e, w, m, p, k, c, A.first(l, r, two, bs, cs, n), Inr{first.not(l, a)}, b)}

def pieces.word(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, +n: A.Ended(l, r, two, bs, cs), h: S.Link.is(bs, two, U32.add(G.At.pieces(), N.Other(Me.Bit(Q.Bank(r)))), x)) -> S.Link.is(cs, two, U32.add(G.At.pieces(), N.Other(Me.Bit(Q.Bank(r)))), x):
  %Equal.sym(U32, N.Other(Me.Bit(Q.Bank(r))), Me.Bit(Bool.not(Q.Bank(r))), Bk.other(Q.Bank(r))) : S.Link.is(cs, two, U32.add(G.At.pieces(), _), x)
  F.told(l, r, two, bs, cs, 52n, G.At.pieces(), Bool.not(Q.Bank(r)), x, A.first(l, r, two, bs, cs, n), Inl{{==}}, F.at.pieces(Bool.not(Q.Bank(r))), {==}, {==}, {==}, (%Bk.other(Q.Bank(r)) : S.Link.is(bs, two, U32.add(G.At.pieces(), _), x); h))

def pieces.read(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ks: S.Cells, +n: A.Ended(l, r, two, bs, cs), h: N.Read.pieces(bs, two, N.Other(Me.Bit(Q.Bank(r))), p, k, c, ks)) -> N.Read.pieces(cs, two, N.Other(Me.Bit(Q.Bank(r))), p, k, c, ks):
  match h:
    case Inl{Tuple{a, d}}:
      Inl{(pieces.word(l, r, two, bs, cs, N.Pieces.word(G.Mode.many(), p, k, c), n, a), d)}
    case Inr{Tuple{a, c}}:
      Inr{(pieces.word(l, r, two, bs, cs, 0, n, a), c)}

def echo.first(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +o: Nat, +i: Q.Sim(Nat.is_eq(0n, l), r, two, bs, cs), h: N.Echo.first(1n+o, bs, two, Me.Bit(Q.Bank(r)))) -> N.Echo.first(1n+l, cs, two, Me.Bit(Q.Bank(r))):
  match h:
    case Inl{a}:
      Inl{Q.link(Nat.is_eq(0n, l), r, two, bs, cs, 104n, 0, i, {==}, {==}, a)}
    case Inr{Tuple{+id, a}}:
      Inr{(id, Q.link(Nat.is_eq(0n, l), r, two, bs, cs, 104n, U32.add(S.Bytes(id), U32.shln(U32.add(2, N.Other(Me.Bit(Q.Bank(r)))), 2n)), i, {==}, {==}, a))}

def on.body(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n),
  t: Tells.on(g, r, e, w, l, N.All.tasks(a), ks, cs, m, p, k, c), h: Ln.Body.far(ix, Turn(g, q, s, r, e, w), l, a, ks, bs, m, p, k, c), x3: N.Said.first(l, N.Firsts(bs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e, w, m, p, k, c))) ->
  Gc.And(N.Body.far(ix, Turn(g, q, s, r, e, w), 1n+l, a, ks, cs, m, p, k, c), N.Said.first(1n+l, N.Firsts(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e, w, m, p, k, c))):
  match t h:
    case Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, t5}}}} Tuple{y1, Tuple{Tuple{Tuple{y2, yl}, y3}, Tuple{Tuple{y4, Tuple{y5, Tuple{u1, u2}}}, Tuple{y6, Tuple{Tuple{Tuple{y7, y8}, Tuple{y9, ye}}, Tuple{z1, Tuple{z2, z3}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +b = {Nat.is_eq(0n, l) : Bool}
      +i = A.first(l, r, two, bs, cs, n)
      +h64 = {K.le.trans(1n+l, w, 64n, hl, hw) : Gc.Le(1n+l, 64n)}
      +l64 = {K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), h64) : Gc.Le(l, 64n)}
      +ts = {N.All.tasks(a) : A.Tasks()}
      ((A.others(ix, g, q, s, e, w, 1n+l, l, r, a, ts, ks, bs, cs, p, k, c, n, an, hw, K.le.refl(1n+l), y1), (((((t1, F.boards(l, l, r, two, bs, cs, r, e, ts, n, l64, Inr{K.le.refl(l)}, y2))), Li.last(l, cs, two, Me.Bit(Q.Bank(r)), e, Li.before(l, r, two, bs, cs, Me.Bit(Q.Bank(r)), e, n, l64, yl), t5)), pages(l, r, two, bs, cs, e, ks, p, k, c, n, h64, t2, y3)),
        ((mode(l, r, two, bs, cs, e, ts, m, n, l64, t3, y4), (y5, (F.new(b, r, two, bs, cs, m, i, u1), F.asked(b, r, two, bs, cs, m, i, u2)))), (F.memory(g, q, ks, b, r, bs, cs, m, N.All.check(a), i, y6), (((Q.link(b, r, two, bs, cs, 47n, e, i, {==}, {==}, y7), F.asks(b, r, two, bs, cs, i, y8)), (F.root.idle(g, ts, ks, b, r, bs, cs, i, y9), echo.first(l, r, two, bs, cs, 0n, i, ye))),
          (Q.link(b, r, two, bs, cs, 49n, m, i, {==}, {==}, z1), (F.pieces(b, r, two, bs, cs, m, p, k, c, ks, i, z2), z3))))))), firsts(l, r, two, bs, cs, e, w, m, p, k, c, n, t4, x3))

def on.join(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +cs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Gc.And(N.Body.far(ix, Turn(g, q, s, r, e, w), 1n+l, a, ks, cs, m, p, k, c), N.Said.first(1n+l, N.Firsts(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e, w, m, p, k, c))),
  x1: N.Read.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), cs), x2: N.Deal.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), ks, cs), xp: N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(Q.Bank(r))), p, k, c, ks), bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), 1n+l, w), aw: N.Away.now(cs, N.Prog.two(g), w, N.Cells.lanes(ks))) -> N.Mid.on.far(ix, Turn(g, q, s, r, e, w), 1n+l, w0, a, cs):
  match h:
    case (b, f):
      (ks, (m, (p, (k, (c, (b, ((x1, (x2, (aw, xp))), (f, bank))))))))

# ALL LANES GO ON
def on(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), +h0: Gc.Le(w0, 64n), +bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), 1n+l, w),
  tells: @+ks: S.Cells -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Ln.Body.far(ix, Turn(g, q, s, r, e, w), l, a, ks, bs, m, p, k, c) -> N.Read.pieces(bs, N.Prog.two(g), N.Other(Me.Bit(Q.Bank(r))), p, k, c, ks) -> Tells.on(g, r, e, w, l, N.All.tasks(a), ks, cs, m, p, k, c), h: Ln.Open.on.far(ix, Turn(g, q, s, r, e, w), l, w0, a, bs)) -> N.Mid.on.far(ix, Turn(g, q, s, r, e, w), 1n+l, w0, a, cs):
  match h:
    case (+ks, (+m, (+p, (+k, (+c, (+body, ((x1, (x2, ((_, aw), +xp))), (x3, _)))))))):
      on.join(ix, g, q, s, r, e, w, l, w0, a, ks, cs, m, p, k, c, on.body(ix, g, q, s, r, e, w, l, a, ks, bs, cs, m, p, k, c, n, an, hl, hw, tells(ks)(m)(p)(k)(c)(body)(xp), body, x3),
        read(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), bs, cs, n, h0, K.le.refl(1n+l), x1), A.deal(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), ks, bs, cs, n, hw, x2), pieces.read(l, r, N.Prog.two(g), bs, cs, p, k, c, ks, n, xp), bank,
        Us.away.all(N.Prog.two(g), w, cs, N.Cells.lanes(ks), l, hl, Us.away.same(N.Prog.two(g), w, bs, cs, P.Lanes.less(N.Cells.lanes(ks), l), P.Lanes.less(N.Cells.lanes(ks), l), {==}, +z => z0 => Q.link(Nat.is_eq(0n, l), r, N.Prog.two(g), bs, cs, 84n, z, A.first(l, r, N.Prog.two(g), bs, cs, n), {==}, {==}, z0), aw)))

# THE FIRST LANE STOPPED THE OTHERS
# ---------------------------------

# the board of the lane is one of the epoch before
def Tells.known(l: Nat, +cs: Mm.Buffers, +two: Nat, +r: Q.Host, +e: U32) -> Data:
  match l:
    case 0n:
      Unit
    case 1n++i:
      Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(cs, 1n+i, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(Q.Bank(r)))), w), N.Board.epoch(w, e)))))

# e: the epoch before
def Tells.off(+g: N.Prog, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +cs: Mm.Buffers) -> Data:
  Gc.And(Tells.known(l, cs, N.Prog.two(g), r, e), Gc.Alt(Gc.Le(1n, l), Gc.And(N.Board.quiet(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), U32.inc(e), 0n), N.Firsts(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), U32.inc(e), w, 0, 0, 0, 0))))

def knowns(l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: A.Ended(l, r, two, bs, cs), +hl: Gc.Le(1n+l, 64n), t: Tells.known(l, cs, two, r, e), h: N.Boards.known(Nat.sub(l, 1n), bs, two, Me.Bit(Q.Bank(r)), e)) -> N.Boards.known(Nat.sub(1n+l, 1n), cs, two, Me.Bit(Q.Bank(r)), e):
  match l n hl t h:
    case 0n _ _ _ _:
      Unit{}
    case 1n++i +n +hl t h:
      +z = K.sub.zero(i)
      (t, F.knowns(i, 1n+i, r, two, bs, cs, r, e, n, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hl), Inr{K.le.refl(1n+i)}, (%z : N.Boards.known(_, bs, two, Me.Bit(Q.Bank(r)), e); h)))

# which lane it is
def Whose(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: Q.Host, +e: U32, +w: Nat, +a: S.All, +ks: S.Cells, +cs: Mm.Buffers) -> Data:
  Gc.And(N.Root.stood.far(ix, g, q, Me.Bit(Q.Bank(r)), e, a, ks, cs), Gc.And(N.Board.quiet(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), U32.inc(e), 0n), N.Firsts(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), U32.inc(e), w, 0, 0, 0, 0)))

# what the open state says of it
def Stood(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers) -> Data:
  Ln.Either.lane(l, Ln.Root.stood.far(ix, g, q, e, a, ks, bs), Gc.And(N.Root.stood.far(ix, g, q, Me.Bit(Q.Bank(r)), e, a, ks, bs), Gc.And(Gc.And(N.Boards.known(Nat.sub(l, 1n), bs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e), N.Board.quiet(bs, N.Prog.two(g), Me.Bit(Q.Bank(r)), U32.inc(e), 0n)), N.Firsts(bs, N.Prog.two(g), Me.Bit(Q.Bank(r)), U32.inc(e), w, 0, 0, 0, 0))))

# the board of the first lane, when the program is on the way back
def Backs(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: Q.Host, +e: U32, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  @+c: Ss.Call -> N.Root.back.far(ix, g, q, U32.inc(e), c, bs) -> S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.off()) -> {l == 0n : Nat} -> St.Boarded(g, r, e, c, cs)

def new.all(l: Nat, +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: Q.Host, +e: U32, +w: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), t: Gc.Alt(Gc.Le(1n, l), Gc.And(N.Board.quiet(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), U32.inc(e), 0n), N.Firsts(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), U32.inc(e), w, 0, 0, 0, 0))),
  board: Backs(ix, g, q, r, e, l, bs, cs), h: Stood(ix, g, q, r, e, w, l, a, ks, bs)) -> Whose(ix, g, q, r, e, w, a, ks, cs):
  match l n an t board h:
    case 0n _ _ Inl{x} _ _:
      K.ff((Whose(ix, g, q, r, e, w, a, ks, cs)), x)
    case 0n +n +an Inr{t} board h:
      (St.stood.first(ix, g, q, e, a, ks, 0n, r, bs, cs, n, an, +c => x => y => board(c)(x)(y)({==}), h), t)
    case 1n++i +n +an _ _ Tuple{a1, Tuple{Tuple{_, a2}, a3}}:
      +two = {N.Prog.two(g) : Nat}
      (St.stood(ix, g, q, e, a, ks, 1n+i, r, bs, cs, n, an, K.le.of_zero(i), x => Li.lined(1n+i, r, two, bs, cs, Me.Bit(Q.Bank(r)), U32.inc(e), 0n, n, {==}, {==}, x), a1), (F.quiet(1n+i, r, two, bs, cs, 0n, r, U32.inc(e), n, {==}, Inr{{==}}, a2), F.firsts(1n+i, r, two, bs, cs, r, U32.inc(e), w, 0, 0, 0, 0, A.first(1n+i, r, two, bs, cs, n), Inr{{==}}, a3)))

# the boards of the other lanes so far
def Behind(l: Nat, +bs: Mm.Buffers, +two: Nat, +r: Q.Host, +e: U32) -> Data:
  N.Boards.known(Nat.sub(l, 1n), bs, two, Me.Bit(Q.Bank(r)), e)

def behind(l: Nat, +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: Q.Host, +e: U32, +w: Nat, +a: S.All, +ks: S.Cells, +bs: Mm.Buffers, h: Stood(ix, g, q, r, e, w, l, a, ks, bs)) -> Behind(l, bs, N.Prog.two(g), r, e):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ Tuple{_, Tuple{Tuple{x, _}, _}}:
      x

def off.join(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +cs: Mm.Buffers, ot: N.Others.now(Turn(g, q, s, r, e, w), 1n+l, a, S.Tasks.rest(N.All.tasks(a)), ks, cs, p, k, c), kn: N.Boards.known(Nat.sub(1n+l, 1n), cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e),
  x1: N.Read.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), cs), x2: N.Deal.now(Turn(g, q, s, r, e, w), 1n+l, w0, N.All.tasks(a), ks, cs), xp: N.Old.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(Q.Bank(r))), p, k, c, ks), y: Whose(ix, g, q, r, e, w, a, ks, cs), ep: Gc.And(S.Link.is(cs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(cs, N.Prog.two(g))),
  bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), 1n+l, w), z: Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end())))) -> N.Mid.off.far(ix, Turn(g, q, s, r, e, w), 1n+l, w0, a, cs):
  match y:
    case (y1, (y2, y3)):
      (ks, (p, (k, (c, (K.le.of_zero(l), (ot, ((kn, y2), ((x1, (x2, xp)), (y1, (ep, (y3, (bank, z))))))))))))

def off(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), +h0: Gc.Le(w0, 64n), +bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), 1n+l, w),
  t: Tells.off(g, r, e, w, l, cs), board: Backs(ix, g, q, r, e, l, bs, cs), h: Ln.Open.off.far(ix, Turn(g, q, s, r, e, w), l, w0, a, bs)) -> N.Mid.off.far(ix, Turn(g, q, s, r, e, w), 1n+l, w0, a, cs):
  match t h:
    case Tuple{t1, t2} Tuple{+ks, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x1, Tuple{Tuple{x2, Tuple{x3, xp}}, Tuple{+x4, Tuple{Tuple{+x5, x6}, Tuple{_, x7}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +m = A.first(l, r, two, bs, cs, n)
      +ho = {K.le.refl(1n+l) : Gc.Le(1n+l, 1n+l)}
      off.join(ix, g, q, s, r, e, w, l, w0, a, ks, p, k, c, cs, Of.others(ix, g, q, s, e, w, 1n+l, l, r, a, S.Tasks.rest(N.All.tasks(a)), ks, bs, cs, p, k, c, n, an, hw, ho, x5, x1), knowns(l, r, two, bs, cs, e, n, K.le.trans(1n+l, w, 64n, hl, hw), t1, behind(l, ix, g, q, r, e, w, a, ks, bs, x4)),
        read(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), bs, cs, n, h0, ho, x2), A.deal(g, q, s, e, w, 1n+l, l, r, w0, N.All.tasks(a), ks, bs, cs, n, hw, x3), St.pieces(l, r, two, bs, cs, p, k, c, ks, n, xp),
        new.all(l, ix, g, q, r, e, w, a, ks, bs, cs, n, an, t2, board, x4), (Q.link(Nat.is_eq(0n, l), r, two, bs, cs, 47n, U32.inc(e), m, {==}, {==}, x5), F.asks(Nat.is_eq(0n, l), r, two, bs, cs, m, x6)), bank, x7)

# IN A STOP
# ---------

def Tells.stop(+g: N.Prog, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +cs: Mm.Buffers) -> Data:
  Gc.And(N.Board.quiet(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e, l), Gc.Alt(Gc.Le(1n, l), N.Firsts(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), e, w, G.Mode.stop(), 0, 0, 0)))

def stop(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), +h0: Gc.Le(w0, 64n), bank: N.Banks.now(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), 1n+l, w),
  t: Tells.stop(g, r, e, w, l, cs), h: Ln.Open.stop.far(ix, Turn(g, q, s, r, e, w), l, w0, a, bs)) -> N.Mid.stop.far(ix, Turn(g, q, s, r, e, w), 1n+l, w0, a, cs):
  match t h:
    case Tuple{t1, t2} Tuple{Tuple{+c, Tuple{+ck, Tuple{x1, x2}}}, Tuple{x3, Tuple{x4, Tuple{Tuple{x5, x6}, Tuple{Tuple{x7, x8}, Tuple{Tuple{x9, y1}, Tuple{y2, _}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +b = {Nat.is_eq(0n, l) : Bool}
      +m = A.first(l, r, two, bs, cs, n)
      +l64 = {K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), K.le.trans(1n+l, w, 64n, hl, hw)) : Gc.Le(l, 64n)}
      +o = {Equal.sym(U32, N.Other(Me.Bit(Q.Bank(r))), Me.Bit(Bool.not(Q.Bank(r))), Bk.other(Q.Bank(r))) : {Me.Bit(Bool.not(Q.Bank(r))) == N.Other(Me.Bit(Q.Bank(r))) : U32}}
      (((c, (ck, (x1, F.halts.all(ix, g, q, c, ck, l, r, bs, cs, n, an, x2)))), (A.lanes(63n, g, q, s, e, w, 1n+l, l, r, bs, cs, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, 0, 0, 0, n, hw, K.le.refl(1n+l), {==}, x3), ((t1, F.quiets(l, l, r, two, bs, cs, r, e, n, l64, Inr{K.le.refl(l)}, x4)),
          ((Q.link(b, r, two, bs, cs, 47n, e, m, {==}, {==}, x5), F.asks(b, r, two, bs, cs, m, x6)), (Q.link(b, r, two, bs, cs, 49n, G.Mode.stop(), m, {==}, {==}, x7), x8))))),
        (((%o : N.Firsts(cs, two, _, e, w0, G.Mode.stop(), 0, 0, 0); F.firsts(l, r, two, bs, cs, Bool.not(Q.Bank(r)), e, w0, G.Mode.stop(), 0, 0, 0, m, Inl{{==}}, (%Bk.other(Q.Bank(r)) : N.Firsts(bs, two, _, e, w0, G.Mode.stop(), 0, 0, 0); x9))),
            (%o : N.Boards.quiet(w0, cs, two, _, e); F.quiets(w0, l, r, two, bs, cs, Bool.not(Q.Bank(r)), e, n, h0, Inl{{==}}, (%Bk.other(Q.Bank(r)) : N.Boards.quiet(w0, bs, two, _, e); y1)))),
          (firsts(l, r, two, bs, cs, e, w, G.Mode.stop(), 0, 0, 0, n, t2, y2), bank)))

# WHAT THE HOST IS ASKED
# ----------------------

def question.high(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: U32, +m: Q.Sim(False{}, r, two, v, u), h: Gc.Alt({s == 0 : U32}, S.Control.is(v, 5, 0))) -> Gc.Alt({s == 0 : U32}, S.Control.is(u, 5, 0)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{Q.control.at(False{}, r, two, v, u, 5n, 0, m, {==}, {==}, a)}

def Question.end(+two: Nat, +v: Mm.Buffers, +s: U32, +z: U32) -> Data:
  Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt(Gc.Alt({s == 5 : U32}, {s == 6 : U32}), Gc.And(Gc.Alt({z == G.Mode.none() : U32}, {z == G.Mode.new() : U32}), S.Link.is(v, two, 20, 0)))))

def question.end(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: U32, +z: U32, +m: Q.Sim(False{}, r, two, v, u), h: Question.end(two, v, s, z)) -> Question.end(two, u, s, z):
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
def question(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: N.Question.now(v, two)) -> N.Question.now(u, two):
  match h:
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+z, Tuple{Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, b5}}}}, Tuple{c1, Tuple{c2, c3}}}}}}}}:
      (s, (x, (a, (p, (z, ((Q.control.at(False{}, r, two, v, u, 0n, s, m, {==}, {==}, b1), (Q.control.at(False{}, r, two, v, u, 3n, x, m, {==}, {==}, b2), (Q.link.at(False{}, r, two, v, u, 123n, a, m, {==}, {==}, b3), (Q.link.at(False{}, r, two, v, u, 89n, p, m, {==}, {==}, b4), Q.link.at(False{}, r, two, v, u, 49n, z, m, {==}, {==}, b5))))),
        (c1, (question.high(r, two, v, u, s, m, c2), question.end(r, two, v, u, s, z, m, c3)))))))))

def goes(-p: Data, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: N.Goes(p, v)) -> N.Goes(p, u):
  match h:
    case (+s, (a, b)):
      (s, (Q.control.at(False{}, r, two, v, u, 0n, s, m, {==}, {==}, a), b))

def fit(-p: Data, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +a: S.All, +m: Q.Sim(False{}, r, two, v, u), h: N.Asks.fit(p, two, a, v)) -> N.Asks.fit(p, two, a, u):
  match h:
    case Inl{x}:
      Inl{goes(p, r, two, v, u, m, x)}
    case Inr{Tuple{x, Tuple{+y, Tuple{d, e}}}}:
      Inr{(x, (y, (Q.link.at(False{}, r, two, v, u, 49n, y, m, {==}, {==}, d), e)))}

# the question, and that it fits the program
def Asked(-p: Data, +two: Nat, +a: S.All, +cs: Mm.Buffers) -> Data:
  Gc.And(N.Question.now(cs, two), N.Asks.fit(p, two, a, cs))

def asked(-p: Data, l: Nat, +r: Q.Host, +two: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, two, bs, cs), t: Gc.Alt(Gc.Le(1n, l), Asked(p, two, a, cs)), h: Gc.And(Ln.Either.lane(l, Ln.Question.open(bs, two), N.Question.now(bs, two)), N.Asks.fit(p, two, a, bs))) -> Asked(p, two, a, cs):
  match l n t h:
    case 0n _ Inl{x} _:
      K.ff((Asked(p, two, a, cs)), x)
    case 0n _ Inr{x} _:
      x
    case 1n++i +n _ Tuple{h, f}:
      +m = A.first(1n+i, r, two, bs, cs, n)
      (question(r, two, bs, cs, m, h), fit(p, r, two, bs, cs, a, m, f))

# THE STATE AFTER THE LANE
# ------------------------

# what the lane tells, whatever the state is. bs: when it has saved its words; cs: when it ended
def Tells(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  (@+ks: S.Cells -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Ln.Body.far(ix, Turn(g, q, s, r, e, w), l, a, ks, bs, m, p, k, c) -> N.Read.pieces(bs, N.Prog.two(g), N.Other(Me.Bit(Q.Bank(r))), p, k, c, ks) -> Tells.on(g, r, e, w, l, N.All.tasks(a), ks, cs, m, p, k, c)) &
    (Ln.Open.off.far(ix, Turn(g, q, s, r, e, w), l, w0, a, bs) -> Tells.off(g, r, e, w, l, cs)) &
      Backs(ix, g, q, r, e, l, bs, cs) &
        (Ln.Open.stop.far(ix, Turn(g, q, s, r, e, w), l, w0, a, bs) -> Tells.stop(g, r, e, w, l, cs)) & Gc.And(N.Banks.now(cs, N.Prog.two(g), Me.Bit(Q.Bank(r)), 1n+l, w), Gc.Alt(Gc.Le(1n, l), Asked(N.Stuck(g, s), N.Prog.two(g), a, cs)))

# LEMMA
def within(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Q.Host, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), t: Tells(ix, g, q, s, r, e, w, l, w0, a, bs, cs), h: Ln.Open.far(ix, Turn(g, q, s, r, e, w), l, w0, a, bs)) ->
  N.Within.far(ix, Turn(g, q, s, r, e, w), 1n+l, w0, a, cs):
  match t h:
    case Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{+bank, t5}}}}} Tuple{Tuple{Inl{x}, y}, Tuple{_, Tuple{+h0, z}}}:
      ((Inl{on(ix, g, q, s, r, e, w, l, w0, a, bs, cs, n, an, hl, hw, h0, bank, t1, x)}, Inr{asked(N.Stuck(g, s), l, r, N.Prog.two(g), a, bs, cs, n, t5, y)}), (h0, Lo.loaded(g, q, s, Me.Bit(Q.Bank(r)), e, w, l, r, bs, cs, n, z)))
    case Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{+bank, t5}}}}} Tuple{Tuple{Inr{Inl{+x}}, y}, Tuple{_, Tuple{+h0, z}}}:
      ((Inr{Inl{off(ix, g, q, s, r, e, w, l, w0, a, bs, cs, n, an, hl, hw, h0, bank, t2(x), t3, x)}}, Inr{asked(N.Stuck(g, s), l, r, N.Prog.two(g), a, bs, cs, n, t5, y)}), (h0, Lo.loaded(g, q, s, Me.Bit(Q.Bank(r)), e, w, l, r, bs, cs, n, z)))
    case Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{+bank, t5}}}}} Tuple{Tuple{Inr{Inr{+x}}, y}, Tuple{_, Tuple{+h0, z}}}:
      ((Inr{Inr{stop(ix, g, q, s, r, e, w, l, w0, a, bs, cs, n, an, hl, hw, h0, bank, t4(x), x)}}, Inr{asked(N.Stuck(g, s), l, r, N.Prog.two(g), a, bs, cs, n, t5, y)}), (h0, Lo.loaded(g, q, s, Me.Bit(Q.Bank(r)), e, w, l, r, bs, cs, n, z)))
