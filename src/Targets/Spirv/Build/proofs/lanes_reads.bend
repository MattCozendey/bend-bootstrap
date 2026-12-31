# What a dispatch reads of the boards of the last one
# ===================================================
#
# For lanes_open.bend: a lane that the boards say is free does no work, offers nothing, and has the registers of a lane without a cell (N.Lane.waits). And when there are offers, the list of the boards that are read is no longer than
# the last dispatch was wide.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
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
  Fc.Blank(N.Prog.nums(g), v, Nt.Wd.raw{Nil{}})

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
      Inl{(m, bl)}

def room.one(+l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +no: {S.Nats.has(S.Tasks.lanes(ts), 1n+l) == False{} : Bool}, h: One(l, t, g, e, o, ts, said, cs, bs, p, n, c)) -> N.Room.at(1n+l, N.Prog.nums(g), N.Prog.two(g), e, cs, bs):
  match h:
    case (+v, ((vw, (_, bl)), Inl{(_, (m, _))})):
      (v, (vw, Inl{(m, bl)}))
    case (+v, ((vw, (_, bl)), Inr{(_, (_, (_, (_, pc))))})):
      (v, (vw, room.piece(g, e, l, cs, bs, v, p, n, c, S.Nats.has(S.Tasks.lanes(ts), 1n+l), no, bl, pc)))

def room.root(+g: N.Prog, +e: U32, +ts: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, +no: {S.Nats.has(S.Tasks.lanes(ts), 0n) == False{} : Bool}, h: N.Root.idle(g, ts, cs, bs)) -> N.Room.at(0n, N.Prog.nums(g), N.Prog.two(g), e, cs, bs):
  match h:
    case Inl{z}:
      K.ff(N.Room.at(0n, N.Prog.nums(g), N.Prog.two(g), e, cs, bs), Equal.trans(Bool, False{}, S.Nats.has(S.Tasks.lanes(ts), 0n), True{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), 0n), False{}, no), z))
    case Inr{(_, (+s, (eq, z)))}:
      Inr{(s, (eq, z))}

# what the state says of all lanes before the first one has its turn
def Rooms(+g: N.Prog, +b: U32, +e: U32, +ts: List<&2, S.Task>, +vs: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>) -> Data:
  Hp.Ex(N.Turn, t => Hp.Ex(Nat, w0 => Hp.Ex(U32, p => Hp.Ex(U32, n => Hp.Ex(U32, c => Gc.And(Gc.And(Sw.Small(N.Prog.two(g)), Gc.And(Gc.Le(List.length(&2, U32, xs), w0), Gc.Le(w0, N.Lanes.most()))), Gc.And(N.Lines(w0, 0n, bs, N.Prog.two(g), b, e),
    Gc.And(N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, w0, ts, vs, cs, bs, p, n, c), N.Root.idle(g, ts, cs, bs)))))))))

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
def waits(+g: N.Prog, +b: U32, +e: U32, +ts: List<&2, S.Task>, +vs: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>, +l: Nat, +fr: {As.Free(Gr.Nth(l, xs)) == True{} : Bool}, +no: {S.Nats.has(S.Tasks.lanes(ts), l) == False{} : Bool}, sh: N.Shows(xs, bs, N.Prog.two(g), b, e), h: Rooms(g, b, e, ts, vs, cs, bs, xs)) ->
  N.Lane.waits(N.Prog.nums(g), N.Prog.two(g), e, l, cs, bs):
  match h:
    case (+t, (+w0, (+p, (+n, (+c, ((sm, (+lw, +wm)), (ln, (la, rt)))))))):
      +l0 = K.le.trans(1n+l, List.length(&2, U32, xs), w0, nth.in(l, xs, fr), lw)
      (still.of(bs, N.Prog.two(g), b, e, l, xs, w0, sm, fr, shown.at(xs, 0n, l, bs, N.Prog.two(g), U32.is_eq(b, 1), e, sh, fr), lined.at(w0, 0n, l, bs, N.Prog.two(g), b, e, ln, l0)),
        room(l, t, g, e, w0, ts, vs, cs, bs, p, n, c, no, K.le.trans(1n+l, w0, N.Lanes.most(), l0, wm), la, rt))
