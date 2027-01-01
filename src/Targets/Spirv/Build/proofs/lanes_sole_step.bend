# After the turn of one lane no two lanes owe the same offer
# ==========================================================
#
# LEMMA sole, for Sole of ./lanes_sole.bend. The turn of the lane l changes no echo of another lane. The lane l keeps its own, or had none: then it owes now a half of a record that its task owned, and no other lane owes one of these (N.Echo.now of ./lanes_now.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_echo.bend as E
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_saids.bend as Sd
import ./lanes_rest_all.bend as Al
import ./lanes_sole.bend as Ec
import ./lanes_sole_none.bend as No
import ./lanes_sole_place.bend as Pc
import ./lanes_sole_stays.bend as St

# The words of a lane
# -------------------

def flat(+m: Nat, +two: Nat, +p: Nat) -> {Gr.U(Nat.add(Nat.mul(m, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), p))) == E.Place(m, two, p) : U32}:
  Gr.nat(Nat.mul(m, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), p))

def read(+bs: Mm.Buffers, +two: Nat, +m: Nat, +p: Nat, +x: U32, +h: {Me.Read(bs, 0, E.Place(m, two, p)) == Some{x} : No.Mu()}) -> Bt.Slot.is(bs, two, m, p, x):
  %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(m, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), p))), E.Place(m, two, p), flat(m, two, p)) : {Me.Read(bs, 0, _) == Some{x} : No.Mu()}
  h

def both(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +m: Nat, +p: Nat, h: Sp.Same(u, w, 0, E.Place(m, two, p))) -> {Bt.Slot(w, two, m, p) == Bt.Slot(u, two, m, p) : No.Mu()}:
  match h:
    case Tuple{e, _}:
      %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(m, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), p))), E.Place(m, two, p), flat(m, two, p)) : {Me.Read(w, 0, _) == Me.Read(u, 0, _) : No.Mu()}
      e

# a word of a link, as the state says it
def owe(+bs: Mm.Buffers, +two: Nat, +m: Nat, +x: U32, +h: N.Lane.link(bs, two, m, G.At.echo(), x)) -> Bt.Slot.is(bs, two, m, 104n, x):
  read(bs, two, m, 104n, x, E.link.read(two, m, 104n, x, bs, {==}, h))

def clock(+bs: Mm.Buffers, +two: Nat, +m: Nat, +x: U32, +h: N.Lane.link(bs, two, m, G.At.epoch(), x)) -> Bt.Slot.is(bs, two, m, 47n, x):
  read(bs, two, m, 47n, x, E.link.read(two, m, 47n, x, bs, {==}, h))

# The lanes that the turn leaves alone
# ------------------------------------

def kept(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +m: Nat, +a: {Bt.Slot(w, two, m, 47n) == Bt.Slot(u, two, m, 47n) : No.Mu()}, +b: {Bt.Slot(w, two, m, 104n) == Bt.Slot(u, two, m, 104n) : No.Mu()}) -> St.Lane(u, w, two, e, e, m):
  +f = {Equal.cong(No.Mu(), U32, x => Maybe.default(&2, U32, x, 0), Bt.Slot(w, two, m, 47n), Bt.Slot(u, two, m, 47n), a) : {Ec.Link(w, two, m, 47) == Ec.Link(u, two, m, 47) : U32}}
  +g = {Equal.cong(No.Mu(), U32, x => Maybe.default(&2, U32, x, 0), Bt.Slot(w, two, m, 104n), Bt.Slot(u, two, m, 104n), b) : {Ec.Link(w, two, m, 104) == Ec.Link(u, two, m, 104) : U32}}
  Inr{((%Equal.sym(U32, Ec.Link(w, two, m, 47), Ec.Link(u, two, m, 47), f) : {Bool.and(U32.is_eq(_, e), U32.is_ne(Ec.Link(w, two, m, 104), 0)) == St.Is(u, two, e, m) : Bool};
    %Equal.sym(U32, Ec.Link(w, two, m, 104), Ec.Link(u, two, m, 104), g) : {Bool.and(U32.is_eq(Ec.Link(u, two, m, 47), e), U32.is_ne(_, 0)) == St.Is(u, two, e, m) : Bool};
    {==}), g)}

# the two words of the lane m, when it is not l, or l wrote none of them
def lane(+q: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +m: Nat, +eq: {Nat.is_eq(m, l) == q : Bool}, +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(1n+m, 64n), +b1: E.Left(q, ls, 47n), +b2: E.Left(q, ls, 104n), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> St.Lane(u, w, N.Prog.two(g), e, e, m):
  kept(u, w, N.Prog.two(g), e, m, both(u, w, N.Prog.two(g), m, 47n, E.same(q, g, l, rs, ls, gone, cs, u, w, m, 47n, eq, fine, room, hm, {==}, b1, k)),
    both(u, w, N.Prog.two(g), m, 104n, E.same(q, g, l, rs, ls, gone, cs, u, w, m, 104n, eq, fine, room, hm, {==}, b2, k)))

def but.if(q: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +m: Nat, +eq: {Nat.is_eq(m, l) == q : Bool}, +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(1n+m, 64n), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> St.But(q, St.Lane(u, w, N.Prog.two(g), e, e, m)):
  match q eq:
    case True{} _:
      Unit{}
    case False{} +eq:
      lane(False{}, g, l, rs, ls, gone, cs, u, w, e, m, eq, fine, room, hm, Inl{{==}}, Inl{{==}}, k)

def less.but(n: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hn: Gc.Le(n, 64n), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> St.Less.but(n, l, u, w, N.Prog.two(g), e, e):
  match n hn:
    case 0n _:
      Unit{}
    case 1n++m +hn:
      ((%Q.neq.sym(m, l) : St.But(_, St.Lane(u, w, N.Prog.two(g), e, e, m)); but.if(Nat.is_eq(m, l), g, l, rs, ls, gone, cs, u, w, e, m, {==}, fine, room, hn, k)),
        less.but(m, g, l, rs, ls, gone, cs, u, w, e, fine, room, K.le.trans(m, 1n+m, 64n, K.le.succ(m, m, K.le.refl(m)), hn), k))

# with what is said of l it is said of each lane
def fill.if(q: Bool, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +m: Nat, +eq: {Nat.is_eq(l, m) == q : Bool}, +own: St.Lane(u, w, two, e, e, l), h: St.But(q, St.Lane(u, w, two, e, e, m))) -> St.Lane(u, w, two, e, e, m):
  match q h:
    case True{} _:
      (%K.eq.nat(l, m, eq) : St.Lane(u, w, two, e, e, _); own)
    case False{} h:
      h

def fill(n: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +own: St.Lane(u, w, two, e, e, l), h: St.Less.but(n, l, u, w, two, e, e)) -> St.Less(n, u, w, two, e, e):
  match n h:
    case 0n _:
      Unit{}
    case 1n++m Tuple{a, r}:
      (fill.if(Nat.is_eq(l, m), l, u, w, two, e, m, {==}, own, a), fill(m, l, u, w, two, e, own, r))

# Nobody else owes what the lane owned
# ------------------------------------

# what the lane m owes is not the offer id
def Clear(+bs: Mm.Buffers, +two: Nat, +e: U32, +id: Nat, +m: Nat) -> Data:
  Gc.Alt(No.Free(bs, two, e, m), {Nat.is_eq(id, St.Id(St.Owe(bs, two, m))) == False{} : Bool})

def Clears(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +id: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++m:
      Gc.And(Clear(bs, two, e, id, m), Clears(m, bs, two, e, id))

def clear.if(c: Bool, +a: U32, +l: Nat, +r: Ec.Lates(), +x: Nat, +e: {Nat.is_eq(x, St.Id(a)) == False{} : Bool}, +h: St.No(r, x)) -> St.No(St.With(c, a, l, r), x):
  match c:
    case False{}:
      h
    case True{}:
      St.no.con(a, l, r, x, e, h)

def clear.of(+c: Bool, +a: U32, +l: Nat, +r: Ec.Lates(), +x: Nat, e: Gc.Alt({c == False{} : Bool}, {Nat.is_eq(x, St.Id(a)) == False{} : Bool}), +h: St.No(r, x)) -> St.No(St.With(c, a, l, r), x):
  match e:
    case Inl{f}:
      %Equal.sym(Bool, c, False{}, f) : St.No(St.With(_, a, l, r), x)
      h
    case Inr{+f}:
      clear.if(c, a, l, r, x, f, h)

def clears(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +id: Nat, h: Clears(n, bs, two, e, id)) -> St.No(Ec.Echoes(n, bs, two, e), id):
  match n h:
    case 0n _:
      {==}
    case 1n++m Tuple{a, r}:
      clear.of(St.Is(bs, two, e, m), St.Owe(bs, two, m), m, Ec.Echoes(m, bs, two, e), id, a, clears(m, bs, two, e, id, r))

def differ.if(q: Bool, +owns: Re.Nats(), +id: Nat, +x: Nat, +e: {Nat.is_eq(id, x) == q : Bool}, +a: S.Yes(S.Nats.has(owns, id)), +b: S.Yes(Bool.not(S.Nats.has(owns, x)))) -> {q == False{} : Bool}:
  match q e:
    case False{} _:
      {==}
    case True{} +e:
      K.ff({True{} == False{} : Bool}, (%a : {Bool.not(_) == True{} : Bool}; %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : S.Yes(Bool.not(S.Nats.has(owns, _))); b))

def seen(+bs: Mm.Buffers, +two: Nat, +m: Nat, +v: Mm.Buffers, +vw: S.View.of(bs, m, two, v)) -> @+y: U32 -> @h: S.Link.is(v, two, G.At.echo(), y) -> Bt.Slot.is(bs, two, m, 104n, y):
  +y => +h => owe(bs, two, m, y, (v, (vw, h)))

def seen.first(+bs: Mm.Buffers, +two: Nat) -> @+y: U32 -> @h: S.Link.is(bs, two, G.At.echo(), y) -> Bt.Slot.is(bs, two, 0n, 104n, y):
  +y => h => No.to.slot(bs, two, 104n, 104, y, {==}, h)

# the lane m owes nothing, or one that nobody works for
def told(+bs: Mm.Buffers, +g: N.Prog, +cs: S.Cells, +t: N.Turn, +o: Nat, +v: Mm.Buffers, +m: Nat, +e: U32, +ts: Re.Tasks(), +said: Re.Nats(), +id: Nat, +ow: S.Yes(S.Nats.has(S.Tasks.owns(ts), id)), +sm: Sd.Small(g, cs), sl: @+y: U32 -> @h: S.Link.is(v, N.Prog.two(g), G.At.echo(), y) -> Bt.Slot.is(bs, N.Prog.two(g), m, 104n, y), h: N.Echo.now(t, o, N.Prog.two(g), v, bs, N.Cells.notes(cs), ts, said)) -> Clear(bs, N.Prog.two(g), e, id, m):
  match h:
    case Inl{a}:
      Inl{No.free.zero(bs, N.Prog.two(g), e, m, sl(0)(a))}
    case Inr{(+x, (+i, (+y, (a, (_, ((b, _), (+n, (+d, _))))))))}:
      +k = U32.add(S.Bytes(x), U32.shln(i, 2n))
      +r = {Equal.trans(Nat, St.Id(St.Owe(bs, N.Prog.two(g), m)), St.Id(k), x, Equal.cong(U32, Nat, z => St.Id(z), St.Owe(bs, N.Prog.two(g), m), k, No.told(bs, N.Prog.two(g), m, 104, k, sl(k)(a))), Pc.place(x, i, b, Sd.far.small(g, cs, x, n, sm))) : {St.Id(St.Owe(bs, N.Prog.two(g), m)) == x : Nat}}
      Inr{(%Equal.sym(Nat, St.Id(St.Owe(bs, N.Prog.two(g), m)), x, r) : {Nat.is_eq(id, _) == False{} : Bool}; differ.if(Nat.is_eq(id, x), S.Tasks.owns(ts), id, x, {==}, ow, d))}

def other(+bs: Mm.Buffers, +g: N.Prog, +cs: S.Cells, +t: N.Turn, +o: Nat, +i: Nat, +l: Nat, +e: U32, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +n: U32, +c: U32, +id: Nat, +ow: S.Yes(S.Nats.has(S.Tasks.owns(ts), id)), +sm: Sd.Small(g, cs), +z: No.Free(bs, N.Prog.two(g), e, l), h: Gc.Alt({1n+i == l : Nat}, Re.Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i))) -> Clear(bs, N.Prog.two(g), e, id, 1n+i):
  match h:
    case Inl{+q}:
      %Equal.sym(Nat, 1n+i, l, q) : Clear(bs, N.Prog.two(g), e, id, _)
      Inl{z}
    case Inr{Tuple{+v, Tuple{Tuple{+vw, _}, Inl{Tuple{Tuple{+x, Tuple{+lx, +lt}}, _}}}}}:
      Inl{No.free.old(bs, N.Prog.two(g), e, 1n+i, x, clock(bs, N.Prog.two(g), 1n+i, x, (v, (vw, lx))), Q.lt.ne(x, e, lt))}
    case Inr{Tuple{+v, Tuple{Tuple{+vw, _}, Inr{Tuple{_, Tuple{_, Tuple{ec, _}}}}}}}:
      told(bs, g, cs, t, o, v, 1n+i, e, ts, said, id, ow, sm, seen(bs, N.Prog.two(g), 1n+i, v, vw), ec)

def first(l: Nat, +bs: Mm.Buffers, +g: N.Prog, +cs: S.Cells, +t: N.Turn, +o: Nat, +e: U32, +ts: Re.Tasks(), +said: Re.Nats(), +id: Nat, +ow: S.Yes(S.Nats.has(S.Tasks.owns(ts), id)), +sm: Sd.Small(g, cs), +z: No.Free(bs, N.Prog.two(g), e, l), h: Al.Not.first(l, N.Echo.now(t, o, N.Prog.two(g), bs, bs, N.Cells.notes(cs), ts, said))) -> Clear(bs, N.Prog.two(g), e, id, 0n):
  match l z h:
    case 0n z _:
      Inl{z}
    case 1n+_ _ h:
      told(bs, g, cs, t, o, bs, 0n, e, ts, said, id, ow, sm, seen.first(bs, N.Prog.two(g)), h)

def others(k: Nat, +bs: Mm.Buffers, +g: N.Prog, +cs: S.Cells, +t: N.Turn, +o: Nat, +l: Nat, +e: U32, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +n: U32, +c: U32, +id: Nat, +ow: S.Yes(S.Nats.has(S.Tasks.owns(ts), id)), +sm: Sd.Small(g, cs), +z: No.Free(bs, N.Prog.two(g), e, l), f: Clear(bs, N.Prog.two(g), e, id, 0n), h: Re.Lanes.but(k, l, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Clears(1n+k, bs, N.Prog.two(g), e, id):
  match k h:
    case 0n _:
      (f, Unit{})
    case 1n++i Tuple{a, r}:
      (other(bs, g, cs, t, o, i, l, e, ts, said, p, n, c, id, ow, sm, z, a), others(i, bs, g, cs, t, o, l, e, ts, said, p, n, c, id, ow, sm, z, f, r))

def pass(+k: Nat, +bs: Mm.Buffers, +g: N.Prog, +cs: S.Cells, +t: N.Turn, +o: Nat, +l: Nat, +e: U32, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +n: U32, +c: U32, +id: Nat, +ow: S.Yes(S.Nats.has(S.Tasks.owns(ts), id)), +sm: Sd.Small(g, cs), +z: No.Free(bs, N.Prog.two(g), e, l), ec: Al.Not.first(l, N.Echo.now(t, o, N.Prog.two(g), bs, bs, N.Cells.notes(cs), ts, said)), h: Re.Lanes.but(k, l, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Clears(1n+k, bs, N.Prog.two(g), e, id):
  others(k, bs, g, cs, t, o, l, e, ts, said, p, n, c, id, ow, sm, z, first(l, bs, g, cs, t, o, e, ts, said, id, ow, sm, z, ec), h)

# The lane itself
# ---------------

# a half 2 or 3 that the turn writes is of an offer that somebody works for
def owned.at(+id: Nat, +i: U32, +owns: Re.Nats(), b: Gc.Alt({i == 2 : U32}, {i == 3 : U32}), h: Gc.Alt(S.Yes(S.Nats.has(owns, id)), Gc.And({U32.is_eq(i, 2) == False{} : Bool}, {U32.is_eq(i, 3) == False{} : Bool}))) -> S.Yes(S.Nats.has(owns, id)):
  match b h:
    case _ Inl{a}:
      a
    case Inl{e} Inr{Tuple{f, _}}:
      K.ft(S.Yes(S.Nats.has(owns, id)), (%e : {U32.is_eq(_, 2) == False{} : Bool}; f))
    case Inr{e} Inr{Tuple{_, f}}:
      K.ft(S.Yes(S.Nats.has(owns, id)), (%e : {U32.is_eq(_, 3) == False{} : Bool}; f))

def owned(rs: Re.Recs(), +id: Nat, +owns: Re.Nats(), h: Re.Recs.says(rs, id), wk: Rr.Works(rs, owns)) -> S.Yes(S.Nats.has(owns, id)):
  match rs h wk:
    case Nil{} h _:
      Empty.absurd(S.Yes(S.Nats.has(owns, id)), h)
    case Con{Re.Rec{+x, +i, _}, _} Inl{Tuple{e, b}} Tuple{a, _}:
      %e : S.Yes(S.Nats.has(owns, _))
      owned.at(x, i, owns, b, a)
    case Con{Re.Rec{_, _, _}, rest} Inr{h} Tuple{_, r}:
      owned(rest, id, owns, h, r)

def noted(rs: Re.Recs(), +id: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Recs.says(rs, id), n: Re.Recs.now(rs, cs, u, w)) -> Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()):
  match rs h n:
    case Nil{} h _:
      Empty.absurd(Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), h)
    case Con{Re.Rec{+x, _, _}, _} Inl{Tuple{e, _}} Tuple{Tuple{a, _}, _}:
      %e : Gc.Spots.has(N.Cells.notes(cs), _, S.Record.words())
      a
    case Con{Re.Rec{_, _, _}, rest} Inr{h} Tuple{_, Tuple{_, r}}:
      noted(rest, id, cs, u, w, h, r)

def off.clock() -> E.Offs(47n):
  (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Inl{{==}}))))))

def off.echo() -> E.Offs(104n):
  (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Inr{{==}}))))))

def after(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +t: N.Turn, +o: Nat, +e: U32, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +n: U32, +c: U32, +hl: Gc.Le(1n+l, 64n), +room: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +rn: Re.Recs.now(rs, cs, u, w), +fine: Re.Links.fine(ls), +sm: Sd.Small(g, cs), wk: Rr.Works(rs, S.Tasks.owns(ts)), over: Re.Echo.over(g, l, rs, ls, u, w),
  ec: Al.Not.first(l, N.Echo.now(t, o, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said)), la: Re.Lanes.but(63n, l, t, g, e, o, ts, said, cs, u, p, n, c), so: Ec.Sole(64n, u, N.Prog.two(g), e)) -> Ec.Sole(64n, w, N.Prog.two(g), e):
  match over:
    case Inl{Tuple{+a, Tuple{_, +b}}}:
      St.stays(64n, u, w, N.Prog.two(g), e, e, fill(64n, l, u, w, N.Prog.two(g), e, lane(True{}, g, l, rs, ls, gone, cs, u, w, e, l, K.eq.refl(l), fine, room, hl, Inr{(off.clock(), b)}, Inr{(off.echo(), a)}, k), less.but(64n, g, l, rs, ls, gone, cs, u, w, e, fine, room, {==}, k)), so)
    case Inr{Tuple{_, Inl{+z}}}:
      St.stays(64n, u, w, N.Prog.two(g), e, e, fill(64n, l, u, w, N.Prog.two(g), e, Inl{No.free.zero(w, N.Prog.two(g), e, l, owe(w, N.Prog.two(g), l, 0, z))}, less.but(64n, g, l, rs, ls, gone, cs, u, w, e, fine, room, {==}, k)), so)
    case Inr{Tuple{+z, Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{b, +h}}}}}}}:
      +y = U32.add(S.Bytes(id), U32.shln(i, 2n))
      St.begins(64n, l, u, w, N.Prog.two(g), e, e, id, Inr{Equal.trans(Nat, St.Id(St.Owe(w, N.Prog.two(g), l)), St.Id(y), id, Equal.cong(U32, Nat, q => St.Id(q), St.Owe(w, N.Prog.two(g), l), y, No.told(w, N.Prog.two(g), l, 104, y, owe(w, N.Prog.two(g), l, y, x))), Pc.place(id, i, b, Sd.far.small(g, cs, id, noted(rs, id, cs, u, w, h, rn), sm)))},
        less.but(64n, g, l, rs, ls, gone, cs, u, w, e, fine, room, {==}, k),
        clears(64n, u, N.Prog.two(g), e, id, pass(63n, u, g, cs, t, o, l, e, ts, said, p, n, c, id, owned(rs, id, S.Tasks.owns(ts), h, wk), sm, No.free.zero(u, N.Prog.two(g), e, l, owe(u, N.Prog.two(g), l, 0, z)), ec, la)), so)

# LEMMA. t: the turn. The other lanes say it with N.Echo.now
def sole(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +t: N.Turn, +o: Nat, +e: U32, +ts: Re.Tasks(), +said: Re.Nats(), +p: U32, +n: U32, +c: U32, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), wk: Rr.Works(rs, S.Tasks.owns(ts)), over: Re.Echo.over(g, l, rs, ls, u, w),
  ec: Al.Not.first(l, N.Echo.now(t, o, N.Prog.two(g), u, u, N.Cells.notes(cs), ts, said)), la: Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, t, g, e, o, ts, said, cs, u, p, n, c), so: Ec.Sole(N.Lanes.most(), u, N.Prog.two(g), e)) -> Ec.Sole(N.Lanes.most(), w, N.Prog.two(g), e):
  match st:
    case Tuple{Tuple{+hl, +room}, Tuple{+k, Tuple{_, Tuple{Tuple{_, +rn}, Tuple{+fine, Tuple{_, +mf}}}}}}:
      after(g, l, rs, ls, gone, cs, u, w, t, o, e, ts, said, p, n, c, hl, room, k, rn, fine, Sd.small(g, cs, u, w, Qu.sizes(Re.Zones(g, l, cs, rs, ls, gone), u, w, 1, k, {==}), re, mf), wk, over, ec, la, so)
