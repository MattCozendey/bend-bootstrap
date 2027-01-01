# The turn of a lane, and what the lanes owe
# ==========================================
#
# Before the turn of the lane l no two lanes owe a half of the same record (Sole of ./lanes_sole.bend). So it is behind it (rest): the other lanes owe what they did, and the lane l owes a half only of an offer that it worked for (Re.Echo.right), and nobody owes a half of a record
# whose offer somebody works for (N.Echo.now).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sole.bend as So
import ./lanes_sole_law.bend as Ol
import ./lanes_sole_words.bend as Os
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_echo.bend as E
import ./lanes_rest_view.bend as V
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_saids.bend as Sd

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# LEMMA
def over(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +owns: Re.Nats(), +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Echo.right(g, l, ls, owns, u, w)) -> Re.Echo.over(g, l, ls, u):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, _}}:
      Inr{a}

# The words
# ---------

def spot(+two: Nat, +m: Nat, +p: Nat) -> {Gr.U(Nat.add(Nat.mul(m, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), p))) == E.Place(m, two, p) : U32}:
  Gr.nat(Nat.mul(m, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), p))

def slot.same(+two: Nat, +m: Nat, +p: Nat, +u: Mm.Buffers, +w: Mm.Buffers, s: Sp.Same(u, w, 0, E.Place(m, two, p))) -> {Bt.Slot(w, two, m, p) == Bt.Slot(u, two, m, p) : Mu()}:
  %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(m, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), p))), E.Place(m, two, p), spot(two, m, p)) : {Me.Read(w, 0, _) == Me.Read(u, 0, _) : Mu()}
  V.same.read(u, w, 0, E.Place(m, two, p), s)

def slot.of(+two: Nat, +m: Nat, +p: Nat, +x: U32, +u: Mm.Buffers, +hp: Gc.Le(1n+p, 128n), h: N.Lane.link(u, two, m, Gr.U(p), x)) -> Bt.Slot.is(u, two, m, p, x):
  %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(m, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), p))), E.Place(m, two, p), spot(two, m, p)) : {Me.Read(u, 0, _) == Some{x} : Mu()}
  E.link.read(two, m, p, x, u, hp, h)

def root(+u: Mm.Buffers, +two: Nat, +p: Nat, +x: U32, h: S.Link.is(u, two, Gr.U(p), x)) -> Bt.Slot.is(u, two, 0n, p, x):
  %Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), p)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(p)), Gr.nat(Sl.Slice.links(two), p)) : {Me.Read(u, 0, _) == Some{x} : Mu()}
  h

# what the turn says of all lanes
def Turn(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Re.Links.fine(ls), Gc.And(Re.Room(N.Prog.two(g)), Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)))

def like(+q: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +e: {Nat.is_eq(m, l) == q : Bool}, +hm: Gc.Le(1n+m, 64n), t: Turn(g, l, rs, ls, gone, cs, u, w), a: E.Left(q, ls, 47n), b: E.Left(q, ls, 104n)) -> Ol.Like(u, w, N.Prog.two(g), m):
  match t:
    case Tuple{+f, Tuple{+ro, +k}}:
      Os.like(u, w, N.Prog.two(g), m, slot.same(N.Prog.two(g), m, 47n, u, w, E.same(q, g, l, rs, ls, gone, cs, u, w, m, 47n, e, f, ro, hm, {==}, a, k)), slot.same(N.Prog.two(g), m, 104n, u, w, E.same(q, g, l, rs, ls, gone, cs, u, w, m, 104n, e, f, ro, hm, {==}, b, k)))

# the turn writes none of the words 47, 104 and 105 of the lane l
# ---------------------------------------------------------------

def like.any(q: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +e: {Nat.is_eq(m, l) == q : Bool}, +hm: Gc.Le(1n+m, 64n), t: Turn(g, l, rs, ls, gone, cs, u, w), th: E.Three(True{}, ls)) -> Ol.Like(u, w, N.Prog.two(g), m):
  match q th:
    case False{} _:
      like(False{}, g, l, rs, ls, gone, cs, u, w, m, e, hm, t, Inl{{==}}, Inl{{==}})
    case True{} Tuple{a, Tuple{b, _}}:
      like(True{}, g, l, rs, ls, gone, cs, u, w, m, e, hm, t, a, b)

def alike(n: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hn: Gc.Le(n, 64n), +t: Turn(g, l, rs, ls, gone, cs, u, w), +th: E.Three(True{}, ls)) -> Ol.Alike(n, u, w, N.Prog.two(g)):
  match n hn:
    case 0n _:
      Unit{}
    case 1n++(+m) +hn:
      (like.any(Nat.is_eq(m, l), g, l, rs, ls, gone, cs, u, w, m, {==}, hn, t, th), alike(m, g, l, rs, ls, gone, cs, u, w, K.le.trans(m, 1n+m, 64n, K.le.succ(m, m, K.le.refl(m)), hn), t, th))

# the lane l owed nothing, and may owe now
# ----------------------------------------

# y: the record that it owes now, when l2 is l
def Now(+g: N.Prog, +l: Nat, +w: Mm.Buffers, +e: U32, +l2: Nat, +y: Nat) -> Data:
  Gc.Alt(No(So.Owes(w, N.Prog.two(g), e, l)), Gc.And({So.Record(w, N.Prog.two(g), l) == y : Nat}, {l == l2 : Nat}))

def turned(q: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +l2: Nat, +y: Nat, +m: Nat, +eq: {Nat.is_eq(m, l) == q : Bool}, +hm: Gc.Le(1n+m, 64n), t: Turn(g, l, rs, ls, gone, cs, u, w), a: Now(g, l, w, e, l2, y)) -> Ol.Turned(u, w, N.Prog.two(g), e, l2, y, m):
  match q a:
    case False{} _:
      Inl{like(False{}, g, l, rs, ls, gone, cs, u, w, m, eq, hm, t, Inl{{==}}, Inl{{==}})}
    case True{} a:
      %Equal.sym(Nat, m, l, K.eq.nat(m, l, eq)) : Ol.Turned(u, w, N.Prog.two(g), e, l2, y, _)
      Inr{a}

def turns(n: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +l2: Nat, +y: Nat, +hn: Gc.Le(n, 64n), +t: Turn(g, l, rs, ls, gone, cs, u, w), +a: Now(g, l, w, e, l2, y)) -> Ol.Turns(n, u, w, N.Prog.two(g), e, l2, y):
  match n hn:
    case 0n _:
      Unit{}
    case 1n++(+m) +hn:
      (turned(Nat.is_eq(m, l), g, l, rs, ls, gone, cs, u, w, e, l2, y, m, {==}, hn, t, a), turns(m, g, l, rs, ls, gone, cs, u, w, e, l2, y, K.le.trans(m, 1n+m, 64n, K.le.succ(m, m, K.le.refl(m)), hn), t, a))

# Nobody owes a half of a record whose offer somebody works for
# -------------------------------------------------------------

# the lane m does not owe y
def Other(+u: Mm.Buffers, +two: Nat, +e: U32, +m: Nat, +y: Nat) -> Data:
  Gc.Alt(No(So.Owes(u, two, e, m)), No(Nat.is_eq(y, So.Record(u, two, m))))

def not.in(b: Bool, +xs: Re.Nats(), +z: Nat, +y: Nat, o: Gc.Alt(No(b), No(Nat.is_eq(y, z))), h: No(S.Nats.has(xs, y))) -> No(S.Nats.has(Ol.Front(b, z, xs), y)):
  match b o:
    case False{} _:
      h
    case True{} Inl{a}:
      K.ft(No(S.Nats.has(Ol.Front(True{}, z, xs), y)), a)
    case True{} Inr{+a}:
      %Equal.sym(Bool, Nat.is_eq(y, z), False{}, a) : No(Bool.or(_, S.Nats.has(xs, y)))
      h

def apart(b: Bool, +owns: Re.Nats(), +y: Nat, +id: Nat, +e: {Nat.is_eq(y, id) == b : Bool}, +no: S.Yes(Bool.not(S.Nats.has(owns, id))), h: S.Yes(S.Nats.has(owns, y))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      Ol.no.both(No(True{}), S.Nats.has(owns, id), (%K.eq.nat(y, id, e) : S.Yes(S.Nats.has(owns, _)); h), Ol.not.yes(S.Nats.has(owns, id), no))

# what is known of the offers
def Offers(+g: N.Prog, +cs: S.Cells, +ts: Re.Tasks(), +y: Nat) -> Data:
  Gc.And(Sd.Small(g, cs), S.Yes(S.Nats.has(S.Tasks.owns(ts), y)))

def echo(+t: N.Turn, +o: Nat, +g: N.Prog, +e: U32, +v: Mm.Buffers, +u: Mm.Buffers, +m: Nat, +cs: S.Cells, +ts: Re.Tasks(), +said: Re.Nats(), +y: Nat, c: (@+x: U32 -> S.Link.is(v, N.Prog.two(g), G.At.echo(), x) -> Bt.Slot.is(u, N.Prog.two(g), m, 104n, x)), k: Offers(g, cs, ts, y), h: N.Echo.now(t, o, N.Prog.two(g), v, u, N.Cells.notes(cs), ts, said)) -> Other(u, N.Prog.two(g), e, m, y):
  match k h:
    case _ Inl{a}:
      Inl{Os.free(u, N.Prog.two(g), e, m, c(0)(a))}
    case Tuple{f, +ow} Inr{(+id, (+i, (+x, (a, (_, ((+ti, _), (nt, (+no, _))))))))}:
      +two = N.Prog.two(g)
      Inr{(%Equal.sym(Nat, So.Record(u, two, m), id, Os.record(u, two, m, id, i, Sd.far.small(g, cs, id, nt, f), ti, c(Os.At(id, i))(a))) : No(Nat.is_eq(y, _)); apart(Nat.is_eq(y, id), S.Tasks.owns(ts), y, id, {==}, no, ow))}

def lane(+t: N.Turn, +o: Nat, +g: N.Prog, +e: U32, +u: Mm.Buffers, +i: Nat, +cs: S.Cells, +ts: Re.Tasks(), +said: Re.Nats(), +y: Nat, +p: U32, +n: U32, +c: U32, +k: Offers(g, cs, ts, y), h: Re.Own.lane(t, g, e, o, ts, said, cs, u, p, n, c, i)) -> Other(u, N.Prog.two(g), e, 1n+i, y):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inl{Tuple{Tuple{+x, Tuple{lx, lt}}, _}}}}:
      Inl{Os.older(u, N.Prog.two(g), e, 1n+i, x, slot.of(N.Prog.two(g), 1n+i, 47n, x, u, {==}, (v, (vw, lx))), Q.lt.ne(x, e, lt))}
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inr{Tuple{_, Tuple{_, Tuple{ec, _}}}}}}:
      echo(t, o, g, e, v, u, 1n+i, cs, ts, said, y, +x => b => slot.of(N.Prog.two(g), 1n+i, 104n, x, u, {==}, (v, (vw, b))), k, ec)

def other(+t: N.Turn, +o: Nat, +g: N.Prog, +l: Nat, +e: U32, +u: Mm.Buffers, +i: Nat, +cs: S.Cells, +ts: Re.Tasks(), +said: Re.Nats(), +y: Nat, +p: U32, +n: U32, +c: U32, +k: Offers(g, cs, ts, y), +z: No(So.Owes(u, N.Prog.two(g), e, l)), h: Gc.Alt({1n+i == l : Nat}, Re.Own.lane(t, g, e, o, ts, said, cs, u, p, n, c, i))) -> Other(u, N.Prog.two(g), e, 1n+i, y):
  match h:
    case Inl{a}:
      Inl{(%Equal.sym(Nat, 1n+i, l, a) : No(So.Owes(u, N.Prog.two(g), e, _)); z)}
    case Inr{a}:
      lane(t, o, g, e, u, i, cs, ts, said, y, p, n, c, k, a)

def nobody(j: Nat, +t: N.Turn, +o: Nat, +g: N.Prog, +l: Nat, +e: U32, +u: Mm.Buffers, +cs: S.Cells, +ts: Re.Tasks(), +said: Re.Nats(), +y: Nat, +p: U32, +n: U32, +c: U32, +k: Offers(g, cs, ts, y), +z: No(So.Owes(u, N.Prog.two(g), e, l)), r: Other(u, N.Prog.two(g), e, 0n, y), h: Re.Lanes.but(j, l, t, g, e, o, ts, said, cs, u, p, n, c)) -> No(S.Nats.has(So.Owed(1n+j, u, N.Prog.two(g), e), y)):
  match j h:
    case 0n _:
      not.in(So.Owes(u, N.Prog.two(g), e, 0n), Nil{}, So.Record(u, N.Prog.two(g), 0n), y, r, {==})
    case 1n++(+i) Tuple{a, b}:
      not.in(So.Owes(u, N.Prog.two(g), e, 1n+i), So.Owed(1n+i, u, N.Prog.two(g), e), So.Record(u, N.Prog.two(g), 1n+i), y, other(t, o, g, l, e, u, i, cs, ts, said, y, p, n, c, k, z, a), nobody(i, t, o, g, l, e, u, cs, ts, said, y, p, n, c, k, z, r, b))

def first(l: Nat, +t: N.Turn, +o: Nat, +g: N.Prog, +e: U32, +u: Mm.Buffers, +cs: S.Cells, +ts: Re.Tasks(), +said: Re.Nats(), +y: Nat, k: Offers(g, cs, ts, y), z: No(So.Owes(u, N.Prog.two(g), e, l)), h: Al.Not.first(l, N.Echo.now(t, o, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said))) -> Other(u, N.Prog.two(g), e, 0n, y):
  match l z h:
    case 0n z _:
      Inl{z}
    case 1n+_ _ h:
      echo(t, o, g, e, u, u, 0n, cs, ts, said, y, +x => b => root(u, N.Prog.two(g), 104n, x, b), k, h)

def noted.if(b: Bool, +id: Nat, +x: Nat, +rest: Re.Nats(), +cs: S.Cells, +e: {Nat.is_eq(id, x) == b : Bool}, a: Gc.Spots.has(N.Cells.notes(cs), x, S.Record.words()), h: S.Yes(Bool.or(Nat.is_eq(id, x), S.Nats.has(rest, id))), go: S.Yes(S.Nats.has(rest, id)) -> Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words())) -> Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()):
  match b:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Gc.Spots.has(N.Cells.notes(cs), _, S.Record.words())
      a
    case False{}:
      go((%e : S.Yes(Bool.or(_, S.Nats.has(rest, id))); h))

def noted(xs: Re.Nats(), +id: Nat, +cs: S.Cells, n: Rr.Noted(xs, cs), h: S.Yes(S.Nats.has(xs, id))) -> Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()):
  match xs n h:
    case Nil{} _ h:
      K.ff(Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), h)
    case Con{+x, +rest} Tuple{a, more} h:
      noted.if(Nat.is_eq(id, x), id, x, rest, cs, {==}, a, h, k => noted(rest, id, cs, more, k))

def turn(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> Turn(g, l, rs, ls, gone, cs, u, w):
  match h:
    case Tuple{Tuple{_, r}, Tuple{k, Tuple{_, Tuple{_, Tuple{f, _}}}}}:
      (f, (r, k))

def small(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +re: N.Cells.real(N.Prog.layout(g), u, cs), h: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> Sd.Small(g, cs):
  match h:
    case Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, f}}}}}}:
      Sd.small(g, cs, u, w, Qu.sizes(Re.Zones(g, l, cs, rs, ls, gone), u, w, 1, k, {==}), re, f)

def rest.of(+t: N.Turn, +o: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +n: U32, +c: U32, +tu: Turn(g, l, rs, ls, gone, cs, u, w), +sl: Sd.Small(g, cs), +nt: Rr.Noted(S.Tasks.owns(ts), cs),
  ov: Re.Echo.right(g, l, ls, S.Tasks.owns(ts), u, w), ec: Al.Not.first(l, N.Echo.now(t, o, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said)), la: Re.Lanes.but(63n, l, t, g, e, o, ts, said, cs, u, p, n, c), +so: So.Sole(u, N.Prog.two(g), e)) -> So.Sole(w, N.Prog.two(g), e):
  match ov:
    case Inl{Tuple{a, Tuple{b, d}}}:
      Ol.same(u, w, N.Prog.two(g), e, alike(64n, g, l, rs, ls, gone, cs, u, w, {==}, tu, E.three.of(ls, (a, (b, d)))), so)
    case Inr{Tuple{_, Inl{a}}}:
      Ol.once(u, w, N.Prog.two(g), e, 64n, 0n, turns(64n, g, l, rs, ls, gone, cs, u, w, e, 64n, 0n, {==}, tu, Inl{Os.free(w, N.Prog.two(g), e, l, slot.of(N.Prog.two(g), l, 104n, 0, w, {==}, a))}), Inr{{==}}, so)
    case Inr{Tuple{+z, Inr{Tuple{+id, Tuple{+i, Tuple{ti, Tuple{+ow, a}}}}}}}:
      +z0 = {Os.free(u, N.Prog.two(g), e, l, slot.of(N.Prog.two(g), l, 104n, 0, u, {==}, z)) : No(So.Owes(u, N.Prog.two(g), e, l))}
      Ol.once(u, w, N.Prog.two(g), e, l, id, turns(64n, g, l, rs, ls, gone, cs, u, w, e, l, id, {==}, tu, Inr{(Os.record(w, N.Prog.two(g), l, id, i, Sd.far.small(g, cs, id, noted(S.Tasks.owns(ts), id, cs, nt, ow), sl), ti, slot.of(N.Prog.two(g), l, 104n, Os.At(id, i), w, {==}, a)), {==})}),
        Inl{nobody(63n, t, o, g, l, e, u, cs, ts, said, id, p, n, c, (sl, ow), z0, first(l, t, o, g, e, u, cs, ts, said, id, (sl, ow), z0, ec), la)}, so)

# LEMMA
def rest(+t: N.Turn, +o: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +n: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), +nt: Rr.Noted(S.Tasks.owns(ts), cs),
  ov: Re.Echo.right(g, l, ls, S.Tasks.owns(ts), u, w), ec: Al.Not.first(l, N.Echo.now(t, o, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said)), la: Re.Lanes.but(63n, l, t, g, e, o, ts, said, cs, u, p, n, c), +so: So.Sole(u, N.Prog.two(g), e)) -> So.Sole(w, N.Prog.two(g), e):
  rest.of(t, o, g, l, rs, ls, gone, cs, u, w, e, ts, said, p, n, c, turn(g, l, rs, ls, gone, cs, cs2, u, w, st), small(g, l, rs, ls, gone, cs, cs2, u, w, re, st), nt, ov, ec, la, so)

def noted.left(xs: Re.Nats(), +ys: Re.Nats(), +cs: S.Cells, h: Rr.Noted(List.append(&2, Nat, xs, ys), cs)) -> Rr.Noted(xs, cs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Tuple{a, r}:
      (a, noted.left(rest, ys, cs, r))

def owns.noted(+a: S.All, +cs: S.Cells, h: Al.Ids.noted(a, cs)) -> Rr.Noted(S.Tasks.owns(N.All.tasks(a)), cs):
  match h:
    case Tuple{_, Tuple{_, b}}:
      noted.left(S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a)), cs, b)

# LEMMA: rest, for the offers and the numbers of a state
def state(+t: N.Turn, +o: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +a: S.All, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), n1: Al.Ids.noted(a, cs),
  ov: Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w), ec: Al.Not.first(l, N.Echo.now(t, o, N.Prog.two(g), u, u, N.Cells.notes(cs), N.All.tasks(a), S.Said.ids(N.All.said(a)))), la: Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, t, g, e, o, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, k, c), +so: So.Sole(u, N.Prog.two(g), e)) -> So.Sole(w, N.Prog.two(g), e):
  rest(t, o, g, l, rs, ls, gone, cs, cs2, u, w, e, N.All.tasks(a), S.Said.ids(N.All.said(a)), p, k, c, st, re, owns.noted(a, cs, n1), ov, ec, la, so)
