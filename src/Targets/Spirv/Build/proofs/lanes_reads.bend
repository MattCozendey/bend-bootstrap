# What a dispatch reads of the boards of the last one
# ===================================================
#
# For lanes_open.bend: a lane that the boards say is free does no work, offers nothing, and has the registers of a lane without a cell (N.Lane.waits). And when there are offers, the list of the boards that are read is no longer than
# the last dispatch was wide.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Li
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_fresh_code.bend as Fc
import ./lanes_boards.bend as B
import ./lanes_bridge.bend as Br
import ./lanes_now.bend as N

# A quiet board shows no offer
# ----------------------------

def open.low(w: U32) -> {As.Open(U32.and(w, 29)) == As.Open(w) : Nat}:
  match w:
    case U32{WCon{_, WCon{_, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}: {==}
    case U32{WCon{_, WCon{_, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}: {==}
    case U32{WCon{_, WCon{_, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}: {==}
    case U32{WCon{_, WCon{_, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}: {==}
    case U32{WCon{_, WCon{_, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}: {==}
    case U32{WCon{_, WCon{_, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}: {==}
    case U32{WCon{_, WCon{_, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}: {==}
    case U32{WCon{_, WCon{_, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}: {==}

def open.none(+w: U32, h: {U32.and(w, 29) == 0 : U32}) -> {As.Open(w) == 0n : Nat}:
  Equal.trans(Nat, As.Open(w), As.Open(U32.and(w, 29)), 0n, Equal.sym(Nat, As.Open(U32.and(w, 29)), As.Open(w), open.low(w)), Equal.cong(U32, Nat, z => As.Open(z), U32.and(w, 29), 0, h))

def one(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, +y: U32, a: Bt.Slot.is(bs, two, l, i, x), b: Bt.Slot.is(bs, two, l, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Bt.Slot(bs, two, l, i), Some{y}, Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, i), Some{x}, a), b))

def quiet.if(q: Bool, +p: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +eq: {Nat.is_eq(l, p) == q : Bool}, a: N.Board.quiet(bs, two, r, e, p), h: Gc.Le(1n+l, 1n+p), next: Gc.Le(1n+l, p) -> N.Board.quiet(bs, two, r, e, l)) -> N.Board.quiet(bs, two, r, e, l):
  match q:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, eq)) : N.Board.quiet(bs, two, r, e, _)
      a
    case False{}:
      next(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), eq)))

def quiet.at(k: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, a: N.Boards.quiet(k, bs, two, r, e), h: Gc.Le(1n+l, k)) -> N.Board.quiet(bs, two, r, e, l):
  match k a:
    case 0n _:
      K.ff(N.Board.quiet(bs, two, r, e, l), h)
    case 1n+(+p) Tuple{b, +more}:
      quiet.if(Nat.is_eq(l, p), p, l, bs, two, r, e, {==}, b, h, g => quiet.at(p, l, bs, two, r, e, more, g))

def shut.alt(+w: U32, +e: U32, a: Gc.Alt(Gc.And(N.Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), Gc.And(N.Board.epoch(w, e), {U32.and(w, 29) == 0 : U32}))) -> {As.Open(Bt.Counted(w, e)) == 0n : Nat}:
  match a:
    case Inl{(q, _)}:
      %B.counted.no(w, e, q) : {As.Open(_) == 0n : Nat}
      {==}
    case Inr{(q, z)}:
      %B.counted.yes(w, e, q) : {As.Open(_) == 0n : Nat}
      open.none(w, z)

def shut.one(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +w: U32, sm: Sw.Small(two), +sl: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), h: N.Board.quiet(bs, two, Me.Bit(b), e, l)) -> {As.Open(Bt.Counted(w, e)) == 0n : Nat}:
  match sm h:
    case Tuple{+f, _} Tuple{+v, Tuple{+vw, Tuple{+x, Tuple{lk, a}}}}:
      %one(bs, two, l, Bt.Place(b, 0n), x, w, Sw.link.slot(bs, l, two, v, Bt.Place(b, 0n), x, f, vw, (%B.place.zero(b) : S.Link.is(v, two, _, x); lk)), sl) : {As.Open(Bt.Counted(_, e)) == 0n : Nat}
      shut.alt(x, e, a)

# no board of the list shows an offer
def Shut(xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And({As.Open(x) == 0n : Nat}, Shut(rest))

def shut(xs: List<&2, U32>, +l: Nat, +k: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +sm: Sw.Small(two), h: Bt.Shown(xs, l, bs, two, b, e), +q: N.Boards.quiet(k, bs, two, Me.Bit(b), e), +le: Gc.Le(Nat.add(List.length(&2, U32, xs), l), k)) -> Shut(xs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+w, Tuple{+sl, ex}}, more}:
      ((%Equal.sym(U32, x, Bt.Counted(w, e), ex) : {As.Open(_) == 0n : Nat}; shut.one(bs, two, b, e, l, w, sm, sl, quiet.at(k, l, bs, two, Me.Bit(b), e, q, K.le.trans(1n+l, 1n+Nat.add(List.length(&2, U32, rest), l), k, K.le.right(List.length(&2, U32, rest), l), le)))),
        shut(rest, 1n+l, k, bs, two, b, e, sm, more, q, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, rest), 1n+l), 1n+Nat.add(List.length(&2, U32, rest), l), K.add.succ(List.length(&2, U32, rest), l)) : Gc.Le(_, k); le)))

def shut.nth(j: Nat, xs: List<&2, U32>, h: Shut(xs)) -> {As.Open(Gr.Nth(j, xs)) == 0n : Nat}:
  match j xs h:
    case _ Nil{} _: {==}
    case 0n Con{_, _} Tuple{a, _}: a
    case 1n+i Con{_, +rest} Tuple{_, d}: shut.nth(i, rest, d)

# there is no offer, or the list is no longer than the last dispatch was wide
def Wide(+xs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: U32) -> Data:
  Gc.Alt(Shut(xs), Hp.Ex(U32, x => Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), b), x), Gc.Le(List.length(&2, U32, xs), U32.to_nat(x)))))

# when the lane j shows the offer k, there is one
def wide(+xs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: U32, +w: Nat, +j: Nat, +k: Nat, lt: {Nat.is_lt(k, As.Open(Gr.Nth(j, xs))) == True{} : Bool}, le: Gc.Le(List.length(&2, U32, xs), w), h: Wide(xs, bs, two, b)) -> N.Read.wide(xs, bs, two, b, w):
  match h:
    case Inl{a}:
      K.lt.zero(N.Read.wide(xs, bs, two, b, w), k, (%shut.nth(j, xs, a) : {Nat.is_lt(k, _) == True{} : Bool}; lt))
    case Inr{a}:
      (le, a)

# A free lane
# -----------

def lined.at(n: Nat, +l: Nat, j: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, h: N.Lines(n, l, bs, two, b, e), le: Gc.Le(1n+j, n)) -> N.Lined(bs, two, b, e, Nat.add(j, l)):
  match n j h:
    case 0n +i _:
      K.ff(N.Lined(bs, two, b, e, Nat.add(i, l)), le)
    case 1n+p 0n Tuple{a, _}:
      a
    case 1n+(+p) 1n+(+i) Tuple{_, more}:
      %K.add.succ(i, l) : N.Lined(bs, two, b, e, _)
      lined.at(p, 1n+l, i, bs, two, b, e, more, le)

def At(+x: U32, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat) -> Data:
  Hp.Ex(U32, w => Gc.And(Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), {x == Bt.Counted(w, e) : U32}))

def nth.nil(i: Nat, h: {As.Free(Gr.Nth(i, Nil{})) == True{} : Bool}) -> Empty:
  match i:
    case 0n:
      K.ff(Empty, h)
    case 1n+_:
      K.ff(Empty, h)

def shown.at(xs: List<&2, U32>, +l: Nat, j: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, h: Bt.Shown(xs, l, bs, two, b, e), le: {As.Free(Gr.Nth(j, xs)) == True{} : Bool}) -> At(Gr.Nth(j, xs), bs, two, b, e, Nat.add(j, l)):
  match xs j h:
    case Nil{} +i _:
      Empty.absurd(At(Gr.Nth(i, Nil{}), bs, two, b, e, Nat.add(i, l)), nth.nil(i, le))
    case Con{_, _} 0n Tuple{a, _}:
      a
    case Con{_, +rest} 1n+(+i) Tuple{_, more}:
      %K.add.succ(i, l) : At(Gr.Nth(i, rest), bs, two, b, e, _)
      shown.at(rest, 1n+l, i, bs, two, b, e, more, le)

def still.if(q: Bool, +w: U32, +l: Nat, +v: Mm.Buffers, +two: Nat, -X: Data, h: {As.Free(Bool.pick(U32, q, w, 0)) == True{} : Bool}, a: Gc.Alt({q == False{} : Bool}, Gc.And(Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(l, v, two)), X))) -> N.Lane.still(l, v, two):
  match q a:
    case False{} _:
      K.ff(N.Lane.still(l, v, two), h)
    case True{} Inl{z}:
      K.ft(N.Lane.still(l, v, two), z)
    case True{} Inr{Tuple{Inl{z}, _}}:
      K.ff(N.Lane.still(l, v, two), Equal.trans(Bool, False{}, As.Free(w), True{}, Equal.sym(Bool, As.Free(w), False{}, z), h))
    case True{} Inr{Tuple{Inr{z}, _}}:
      z

def still(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +l: Nat, +w: U32, sm: Sw.Small(two), +sl: Bt.Slot.is(bs, two, l, Bt.Place(U32.is_eq(b, 1), 0n), w), +fr: {As.Free(Bt.Counted(w, e)) == True{} : Bool}, h: N.Lined(bs, two, b, e, l)) ->
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), N.Lane.still(l, v, two))):
  match sm h:
    case Tuple{+f, _} Tuple{+v, Tuple{+vw, Tuple{+x, Tuple{+lk, a}}}}:
      +i = Bt.Place(U32.is_eq(b, 1), 0n)
      +ex = {one(bs, two, l, i, w, x, sl, Sw.link.slot(bs, l, two, v, i, x, f, vw, lk)) : {w == x : U32}}
      (v, (vw, still.if(U32.is_eq(U32.shrn(x, 16n), U32.and(e, 65535)), x, l, v, two, Gc.And(Hp.Ex(Nat, f0 => Gc.And(S.Link.is(v, two, 44, Gr.U(f0)), N.Rows(As.Open(x), 0n, f0, v, two, U32.is_eq(b, 1)))), N.First.pages(l, x)), (%ex : {As.Free(Bt.Counted(_, e)) == True{} : Bool}; fr), a)))

def still.of(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +l: Nat, +xs: List<&2, U32>, +w0: Nat, sm: Sw.Small(two), +fr: {As.Free(Gr.Nth(l, xs)) == True{} : Bool}, sh: At(Gr.Nth(l, xs), bs, two, U32.is_eq(b, 1), e, Nat.add(l, 0n)),
  h: N.Lined(bs, two, b, e, Nat.add(l, 0n))) -> Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), N.Lane.still(l, v, two))):
  match sh:
    case (+w, (+sl, +ex)):
      still(bs, two, b, e, l, w, sm, (%K.add.zero(l) : Bt.Slot.is(bs, two, _, Bt.Place(U32.is_eq(b, 1), 0n), w); sl), (%ex : {As.Free(_) == True{} : Bool}; fr), (%K.add.zero(l) : N.Lined(bs, two, b, e, _); h))

# its registers
def Blank(+g: N.Prog, +v: Mm.Buffers) -> Data:
  Fc.Helper(N.Prog.nums(g), v)

def One(+l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(Gc.And(S.View.of(bs, 1n+l, N.Prog.two(g), v), Gc.And(N.Status.right(v), Blank(g, v))), Gc.Alt(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(l, cs, p, n, c))),
    Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(t, g, e, o, ts, said, cs, bs, v, p, n, c, l)))))

def lane.if(q: Bool, +k: Nat, +l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +eq: {Nat.is_eq(l, k) == q : Bool}, a: One(k, t, g, e, o, ts, said, cs, bs, p, n, c), h: Gc.Le(1n+l, 1n+k), next: Gc.Le(1n+l, k) -> One(l, t, g, e, o, ts, said, cs, bs, p, n, c)) ->
  One(l, t, g, e, o, ts, said, cs, bs, p, n, c):
  match q:
    case True{}:
      %Equal.sym(Nat, l, k, K.eq.nat(l, k, eq)) : One(_, t, g, e, o, ts, said, cs, bs, p, n, c)
      a
    case False{}:
      next(K.lt.le(l, k, K.lt.before(l, k, K.le.lt(l, 1n+k, h), eq)))

def lane.at(k: Nat, +l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, a: N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c), h: Gc.Le(1n+l, k)) -> One(l, t, g, e, o, ts, said, cs, bs, p, n, c):
  match k a:
    case 0n _:
      K.ff(One(l, t, g, e, o, ts, said, cs, bs, p, n, c), h)
    case 1n+(+q) Tuple{b, +more}:
      lane.if(Nat.is_eq(l, q), q, l, t, g, e, o, ts, said, cs, bs, p, n, c, {==}, b, h, z => lane.at(q, l, t, g, e, o, ts, said, cs, bs, p, n, c, more, z))

def room.piece(+g: N.Prog, +e: U32, +l: Nat, cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool, +no: {busy == False{} : Bool}, bl: Blank(g, v), h: N.Piece.now(g, e, l, cs, bs, v, p, k, c, busy)) -> N.Room.idle(N.Prog.nums(g), N.Prog.two(g), e, 1n+l, cs, v):
  match cs h:
    case S.Cells{+m0, +shown, +notes, +ss} Inl{(_, (+s, (eq, (_, (_, Inl{z})))))}:
      K.ff(N.Room.idle(N.Prog.nums(g), N.Prog.two(g), e, 1n+l, S.Cells{m0, shown, notes, ss}, v), Equal.trans(Bool, False{}, busy, True{}, Equal.sym(Bool, busy, False{}, no), z))
    case S.Cells{_, _, _, _} Inl{(_, (+s, (eq, (_, (_, Inr{z})))))}:
      Inr{(s, (eq, z))}
    case S.Cells{_, _, _, _} Inr{(m, _)}:
      Inl{(m, K.p2.fst(Fc.Blank(N.Prog.nums(g), v, Nt.Wd.raw{Nil{}}), Fc.Clear(v), bl))}

def room.one(+l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +no: {S.Nats.has(S.Tasks.lanes(ts), 1n+l) == False{} : Bool}, h: One(l, t, g, e, o, ts, said, cs, bs, p, n, c)) -> N.Room.at(1n+l, N.Prog.nums(g), N.Prog.two(g), e, cs, bs):
  match h:
    case (+v, ((vw, (_, bl)), Inl{(_, (m, _))})):
      (v, (vw, Inl{(m, K.p2.fst(Fc.Blank(N.Prog.nums(g), v, Nt.Wd.raw{Nil{}}), Fc.Clear(v), bl))}))
    case (+v, ((vw, (_, bl)), Inr{(_, (_, (_, (_, pc))))})):
      (v, (vw, room.piece(g, e, l, cs, bs, v, p, n, c, S.Nats.has(S.Tasks.lanes(ts), 1n+l), no, bl, pc)))

def room.root(+g: N.Prog, +e: U32, +ts: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, +no: {S.Nats.has(S.Tasks.lanes(ts), 0n) == False{} : Bool}, h: N.Root.idle(g, ts, cs, bs)) -> N.Room.at(0n, N.Prog.nums(g), N.Prog.two(g), e, cs, bs):
  match h:
    case Inl{z}:
      K.ff(N.Room.at(0n, N.Prog.nums(g), N.Prog.two(g), e, cs, bs), Equal.trans(Bool, False{}, S.Nats.has(S.Tasks.lanes(ts), 0n), True{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), 0n), False{}, no), z))
    case Inr{(_, (+s, (eq, z)))}:
      Inr{(s, (eq, z))}

def class.same(+bs: Mm.Buffers, +two: Nat, +c: U32, +l: S.Link.is(bs, two, G.At.class(), c), h: N.Root.now(bs, two)) -> Gc.Le(U32.to_nat(c), 3n):
  match h:
    case (_, ((+x, (a, b)), _)):
      +e = {K.some.inj(U32, x, c, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(bs, two, G.At.class()), Some{c}, Equal.sym(Maybe<&2, U32>, S.Link(bs, two, G.At.class()), Some{x}, a), l)) : {x == c : U32}}
      K.lt.le(U32.to_nat(c), 4n, (%Na.lt.to(c, 4) : S.Yes(_); (%e : S.Yes(U32.is_lt(_, 4)); b)))

# what the first lane, and each lane on its board, said of the pieces
def Told(+g: N.Prog, +b: U32, +e: U32, +w0: Nat, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(S.Yes(U32.is_lt(b, 2)), Gc.And(N.Boards.pages(Nat.sub(w0, 1n), bs, N.Prog.two(g), b, e, cs, p, k, c), Hp.Ex(U32, m => Gc.And(S.Link.is(bs, N.Prog.two(g), U32.add(G.At.pieces(), b), N.Pieces.word(m, p, k, c)), Gc.And(N.Pieces.are(bs, N.Prog.two(g), m, p, k, c, cs), N.Root.now(bs, N.Prog.two(g)))))))

def pages.if(q: Bool, +k: Nat, +i: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +cs: S.Cells, +p: U32, +n: U32, +c: U32, +eq: {Nat.is_eq(i, k) == q : Bool}, a: N.Board.pages(bs, two, b, e, cs, p, n, c, k), h: Gc.Le(1n+i, 1n+k), next: Gc.Le(1n+i, k) -> N.Board.pages(bs, two, b, e, cs, p, n, c, i)) -> N.Board.pages(bs, two, b, e, cs, p, n, c, i):
  match q:
    case True{}:
      %Equal.sym(Nat, i, k, K.eq.nat(i, k, eq)) : N.Board.pages(bs, two, b, e, cs, p, n, c, _)
      a
    case False{}:
      next(K.lt.le(i, k, K.lt.before(i, k, K.le.lt(i, 1n+k, h), eq)))

def pages.at(k: Nat, +i: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +cs: S.Cells, +p: U32, +n: U32, +c: U32, a: N.Boards.pages(k, bs, two, b, e, cs, p, n, c), h: Gc.Le(1n+i, k)) -> N.Board.pages(bs, two, b, e, cs, p, n, c, i):
  match k a:
    case 0n _:
      K.ff(N.Board.pages(bs, two, b, e, cs, p, n, c, i), h)
    case 1n+(+q) Tuple{x, +more}:
      pages.if(Nat.is_eq(i, q), q, i, bs, two, b, e, cs, p, n, c, {==}, x, h, z => pages.at(q, i, bs, two, b, e, cs, p, n, c, more, z))

def free.low(w: U32) -> {As.Free(U32.and(w, 1)) == As.Free(w) : Bool}:
  match w:
    case U32{WCon{True{}, _}}: {==}
    case U32{WCon{False{}, _}}: {==}

def free.none(-X: Data, +w: U32, h: {U32.and(w, 1) == 0 : U32}, f: {As.Free(w) == True{} : Bool}) -> X:
  K.ff(X, Equal.trans(Bool, False{}, As.Free(w), True{}, Equal.sym(Bool, As.Free(w), False{}, Equal.trans(Bool, As.Free(w), As.Free(U32.and(w, 1)), False{}, Equal.sym(Bool, As.Free(U32.and(w, 1)), As.Free(w), free.low(w)), Equal.cong(U32, Bool, z => As.Free(z), U32.and(w, 1), 0, h))), f))

def piece.alt(-P: Data, +x: U32, +e: U32, +cs: S.Cells, +p: U32, +n: U32, +c: U32, +i: Nat, +fr: {As.Free(Bt.Counted(x, e)) == True{} : Bool}, a: Gc.Alt(Gc.And(Gc.And(N.Board.epoch(x, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), N.Piece.free(i, cs, p, n, c)),
  Gc.And(Gc.And(N.Board.epoch(x, e), Gc.Alt(Gc.Le(1n+i, U32.to_nat(n)), Gc.And({U32.and(x, 1) == 0 : U32}, {U32.and(U32.shrn(x, 5n), 2047) == 0 : U32}))), P))) -> Gc.Le(1n+i, U32.to_nat(n)):
  match a:
    case Inl{((+q, _), _)}:
      K.ff(Gc.Le(1n+i, U32.to_nat(n)), (%Equal.sym(U32, 0, Bt.Counted(x, e), B.counted.no(x, e, q)) : {As.Free(_) == True{} : Bool}; fr))
    case Inr{((_, Inl{b}), _)}:
      b
    case Inr{((+q, Inr{(z, _)}), _)}:
      free.none(Gc.Le(1n+i, U32.to_nat(n)), x, z, (%Equal.sym(U32, x, Bt.Counted(x, e), B.counted.yes(x, e, q)) : {As.Free(_) == True{} : Bool}; fr))

def sub.none(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

# the board of the lane l says that it is free
def DueAt(+l: Nat, +bs: Mm.Buffers, +g: N.Prog, +b: U32, +e: U32) -> Data:
  Hp.Ex(U32, w => Gc.And(Bt.Slot.is(bs, N.Prog.two(g), l, Bt.Place(U32.is_eq(b, 1), 0n), w), {As.Free(Bt.Counted(w, e)) == True{} : Bool}))

def due.at(+bs: Mm.Buffers, +g: N.Prog, +b: U32, +e: U32, +l: Nat, +x: U32, +fr: {As.Free(x) == True{} : Bool}, sh: At(x, bs, N.Prog.two(g), U32.is_eq(b, 1), e, Nat.add(l, 0n))) -> DueAt(l, bs, g, b, e):
  match sh:
    case (+w, (+sl, +ex)):
      (w, ((%K.add.zero(l) : Bt.Slot.is(bs, N.Prog.two(g), _, Bt.Place(U32.is_eq(b, 1), 0n), w); sl), (%ex : {As.Free(_) == True{} : Bool}; fr)))

# a lane that is free on its board has a piece
def piece.there(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +cs: S.Cells, +p: U32, +n: U32, +c: U32, +i: Nat, +w: U32, sm: Sw.Small(two), +hb: S.Yes(U32.is_lt(b, 2)), +sl: Bt.Slot.is(bs, two, 1n+i, Bt.Place(U32.is_eq(b, 1), 0n), w), +fr: {As.Free(Bt.Counted(w, e)) == True{} : Bool}, h: N.Board.pages(bs, two, b, e, cs, p, n, c, i)) -> Gc.Le(1n+i, U32.to_nat(n)):
  match sm h:
    case Tuple{+f, _} Tuple{+x, Tuple{Tuple{+v, Tuple{+vw, +lk}}, a}}:
      +y = U32.is_eq(b, 1)
      +ij = Bt.Place(y, 0n)
      +lb = {(%Equal.sym(U32, Me.Bit(y), b, Br.bit.of(b, hb)) : S.Link.is(v, two, U32.add(109, U32.mul(5, _)), x); lk) : S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(y))), x)}
      +ex = {one(bs, two, 1n+i, ij, w, x, sl, Sw.link.slot(bs, 1n+i, two, v, ij, x, f, vw, (%B.place.zero(y) : S.Link.is(v, two, _, x); lb))) : {w == x : U32}}
      piece.alt(Gc.And(Gc.Le(U32.to_nat(U32.and(U32.shrn(x, 5n), 2047)), N.Piece.pages(c)), Gc.Alt({S.Spaces.of(N.Cells.lanes(cs), 1n+i) == None{} : Maybe<&2, S.Space>}, Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), 1n+i) == Some{s} : Maybe<&2, S.Space>}, Gc.Le(N.Space.old(s), Nat.add(Nat.mul(U32.to_nat(U32.and(U32.shrn(x, 5n), 2047)), N.Page.words()), N.Spot.start(N.Piece.spot(i, p, c)))))))),
        x, e, cs, p, n, c, i, (%ex : {As.Free(Bt.Counted(_, e)) == True{} : Bool}; fr), a)

# the lane 1 + i has its place in the piece, or the piece is a note
def Placed(+i: Nat, +y: Rt.Layout, +cs: S.Cells, +p: U32, +c: U32) -> Data:
  Gc.Alt(N.Notes.have(N.Cells.notes(cs), N.Piece.spot(i, p, c)), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), 1n+i) == Some{s} : Maybe<&2, S.Space>}, N.Piece.has(N.Piece.spot(i, p, c), S.Space.spans(y, s), N.Space.last(s)))))

def never(i: Nat, -X: Data, h: Gc.Le(1n+i, i)) -> X:
  match i:
    case 0n:
      K.ff(X, h)
    case 1n+q:
      never(q, X, h)

def noted(-X: Data, +n: U32, +i: Nat, +le: Gc.Le(1n+i, U32.to_nat(n)), h: Gc.Alt(Gc.Le(1n+U32.to_nat(n), 1n+i), X)) -> X:
  match h:
    case Inl{a}:
      never(i, X, K.le.trans(1n+i, U32.to_nat(n), i, le, a))
    case Inr{x}:
      x

def placed.now(+g: N.Prog, +e: U32, +i: Nat, cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +n: U32, +c: U32, +busy: Bool, +le: Gc.Le(1n+i, U32.to_nat(n)), h: N.Piece.now(g, e, i, cs, bs, v, p, n, c, busy)) -> Placed(i, N.Prog.layout(g), cs, p, c):
  match cs h:
    case S.Cells{_, _, _, _} Inl{(_, (+s, (eq, (has, _))))}:
      Inr{(s, (eq, has))}
    case S.Cells{_, _, +notes, _} Inr{(_, (_, a))}:
      Inl{noted(N.Notes.have(notes, N.Piece.spot(i, p, c)), n, i, le, a)}

def placed.free(+y: Rt.Layout, +i: Nat, cs: S.Cells, +p: U32, +n: U32, +c: U32, +le: Gc.Le(1n+i, U32.to_nat(n)), h: N.Piece.free(i, cs, p, n, c)) -> Placed(i, y, cs, p, c):
  match cs h:
    case S.Cells{_, _, +notes, _} Tuple{_, a}:
      Inl{noted(N.Notes.have(notes, N.Piece.spot(i, p, c)), n, i, le, a)}

def placed(+i: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +le: Gc.Le(1n+i, U32.to_nat(n)), h: One(i, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Placed(i, N.Prog.layout(g), cs, p, c):
  match h:
    case (+v, (_, Inl{(_, (_, f))})):
      placed.free(N.Prog.layout(g), i, cs, p, n, c, le, f)
    case (+v, (_, Inr{(_, (_, (_, (_, pc))))})):
      placed.now(g, e, i, cs, bs, v, p, n, c, S.Nats.has(S.Tasks.lanes(ts), 1n+i), le, pc)

def due.of(+i: Nat, +g: N.Prog, +b: U32, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +c: U32, +le: Gc.Le(1n+i, U32.to_nat(n)), +w: S.Link.is(bs, N.Prog.two(g), U32.add(G.At.pieces(), b), N.Pieces.word(m, p, n, c)), h: N.Pieces.are(bs, N.Prog.two(g), m, p, n, c, cs), +rn: N.Root.now(bs, N.Prog.two(g)), pl: Placed(i, N.Prog.layout(g), cs, p, c)) ->
  N.Due.piece(1n+i, N.Prog.layout(g), N.Prog.two(g), b, cs, bs):
  match h:
    case Inl{(+eq, (_, (_, (+l, (most, k63)))))}:
      (p, (n, (c, ((%eq : S.Link.is(bs, N.Prog.two(g), U32.add(G.At.pieces(), b), N.Pieces.word(_, p, n, c)); w), ((le, (k63, class.same(bs, N.Prog.two(g), c, l, rn))), (most, pl))))))
    case Inr{(_, (+z, _))}:
      K.ff(N.Due.piece(1n+i, N.Prog.layout(g), N.Prog.two(g), b, cs, bs), (%z : Gc.Le(1n+i, U32.to_nat(_)); le))

def before.one(w0: Nat, +i: Nat, h: Gc.Le(2n+i, w0)) -> Gc.Le(1n+i, Nat.sub(w0, 1n)):
  match w0:
    case 0n:
      K.ff(Gc.Le(1n+i, Nat.sub(0n, 1n)), h)
    case 1n+(+q):
      %Equal.sym(Nat, Nat.sub(q, 0n), q, sub.none(q)) : Gc.Le(1n+i, _)
      h

def due(l: Nat, +t: N.Turn, +g: N.Prog, +b: U32, +e: U32, +w0: Nat, +ts: List<&2, S.Task>, +vs: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +l0: Gc.Le(1n+l, w0), +l1: Gc.Le(1n+l, N.Lanes.most()), sh: DueAt(l, bs, g, b, e),
  la: N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, w0, ts, vs, cs, bs, p, n, c), h: Told(g, b, e, w0, cs, bs, p, n, c)) -> N.Due.piece(l, N.Prog.layout(g), N.Prog.two(g), b, cs, bs):
  match l sh h:
    case 0n _ _:
      Unit{}
    case 1n+(+i) Tuple{+w, Tuple{sl, fr}} Tuple{+hb, Tuple{pg, Tuple{+m, Tuple{pw, Tuple{pl, rn}}}}}:
      +le = {piece.there(bs, N.Prog.two(g), b, e, cs, p, n, c, i, w, sm, hb, sl, fr, pages.at(Nat.sub(w0, 1n), i, bs, N.Prog.two(g), b, e, cs, p, n, c, pg, before.one(w0, i, l0))) : Gc.Le(1n+i, U32.to_nat(n))}
      due.of(i, g, b, cs, bs, m, p, n, c, le, pw, pl, rn, placed(i, t, g, e, w0, ts, vs, cs, bs, p, n, c, le, lane.at(63n, i, t, g, e, w0, ts, vs, cs, bs, p, n, c, la, l1)))

# what the state says of all lanes before the first one has its turn
def Rooms(+g: N.Prog, +b: U32, +e: U32, +ts: List<&2, S.Task>, +vs: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>) -> Data:
  Hp.Ex(N.Turn, t => Hp.Ex(Nat, w0 => Hp.Ex(U32, p => Hp.Ex(U32, n => Hp.Ex(U32, c => Gc.And(Gc.And(Sw.Small(N.Prog.two(g)), Gc.And(Gc.Le(List.length(&2, U32, xs), w0), Gc.Le(w0, N.Lanes.most()))), Gc.And(N.Lines(w0, 0n, bs, N.Prog.two(g), b, e),
    Gc.And(N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, w0, ts, vs, cs, bs, p, n, c), Gc.And(N.Root.idle(g, ts, cs, bs), Told(g, b, e, w0, cs, bs, p, n, c))))))))))

def nth.in(l: Nat, xs: List<&2, U32>, h: {As.Free(Gr.Nth(l, xs)) == True{} : Bool}) -> Gc.Le(1n+l, List.length(&2, U32, xs)):
  match l xs:
    case +i Nil{}:
      K.ff(Gc.Le(1n+i, 0n), h)
    case 0n Con{_, +rest}:
      K.le.of_zero(List.length(&2, U32, rest))
    case 1n+(+i) Con{_, +rest}:
      nth.in(i, rest, h)

def room(l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, no: {S.Nats.has(S.Tasks.lanes(ts), l) == False{} : Bool}, le: Gc.Le(1n+l, N.Lanes.most()),
  a: N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, o, ts, said, cs, bs, p, n, c), r: N.Root.idle(g, ts, cs, bs)) -> N.Room.at(l, N.Prog.nums(g), N.Prog.two(g), e, cs, bs):
  match l:
    case 0n:
      room.root(g, e, ts, cs, bs, no, r)
    case 1n++i:
      room.one(i, t, g, e, o, ts, said, cs, bs, p, n, c, no, lane.at(63n, i, t, g, e, o, ts, said, cs, bs, p, n, c, a, le))

# LEMMA: the lane l that the boards say is free, and that no task has, waits
def waits(+g: N.Prog, +b: U32, +e: U32, +ts: List<&2, S.Task>, +vs: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>, +l: Nat, +fr: {As.Free(Gr.Nth(l, xs)) == True{} : Bool}, +no: {S.Nats.has(S.Tasks.lanes(ts), l) == False{} : Bool}, +sh2: N.Shows(xs, bs, N.Prog.two(g), b, e), h: Rooms(g, b, e, ts, vs, cs, bs, xs)) ->
  N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), b, e, l, cs, bs):
  match h:
    case (+t, (+w0, (+p, (+n, (+c, ((+sm, (+lw, +wm)), (ln, (+la, (rt, tl))))))))):
      +l0 = K.le.trans(1n+l, List.length(&2, U32, xs), w0, nth.in(l, xs, fr), lw)
      (still.of(bs, N.Prog.two(g), b, e, l, xs, w0, sm, fr, shown.at(xs, 0n, l, bs, N.Prog.two(g), U32.is_eq(b, 1), e, sh2, fr), lined.at(w0, 0n, l, bs, N.Prog.two(g), b, e, ln, l0)),
        (room(l, t, g, e, w0, ts, vs, cs, bs, p, n, c, no, K.le.trans(1n+l, w0, N.Lanes.most(), l0, wm), la, rt),
          due(l, t, g, b, e, w0, ts, vs, cs, bs, p, n, c, sm, l0, K.le.trans(1n+l, w0, N.Lanes.most(), l0, wm), due.at(bs, g, b, e, l, Gr.Nth(l, xs), fr, shown.at(xs, 0n, l, bs, N.Prog.two(g), U32.is_eq(b, 1), e, sh2, fr)), la, tl)))
