# What stays of the state: the record of another task
# ===================================================
#
# For ./lanes_rest_boards.bend. LEMMA at: a task still has its record, with the frames that it had, when the turn writes nothing into it but harmless words (Re.Recs.harmless).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_ground.bend as Gd
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_shown.bend as Rh
import ./lanes_rest_seen.bend as Sn

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The state before the turn
# -------------------------

def Spans(+y: Rt.Layout, +cs: S.Cells) -> Re.Spots():
  S.Spaces.spans(N.Cells.lanes(cs), y)

def Places(+y: Rt.Layout, +cs: S.Cells) -> Data:
  Gc.And(Gc.And(Gc.And(S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), Ap.Apart(N.Cells.notes(cs), Spans(y, cs))), Gc.And(Gc.And(Ap.Apart(Se.Cells.shown(cs), N.Cells.notes(cs)), Ap.Apart(Se.Cells.shown(cs), Spans(y, cs))), S.Yes(S.Spots.are_apart(Spans(y, cs))))),
    Gc.And(Hp.Spots.apart(N.Cells.notes(cs), 0n, 4n), Hp.Spots.apart(Spans(y, cs), 0n, 4n)))

def lows.of(+b: Re.Spots(), +c: Re.Spots(), -A: Data, h: Gc.And(A, Hp.Spots.apart(Ap.app(b, c), 0n, 4n))) -> Gc.And(Hp.Spots.apart(b, 0n, 4n), Hp.Spots.apart(c, 0n, 4n)):
  match h:
    case Tuple{_, r}:
      Ap.apart.app(b, c, 0n, 4n, r)

def lows(+a: Re.Spots(), +b: Re.Spots(), +c: Re.Spots(), h: Hp.Spots.apart(Ap.app(a, Ap.app(b, c)), 0n, 4n)) -> Gc.And(Hp.Spots.apart(b, 0n, 4n), Hp.Spots.apart(c, 0n, 4n)):
  lows.of(b, c, Hp.Spots.apart(a, 0n, 4n), Ap.apart.app(a, Ap.app(b, c), 0n, 4n, h))

def places(+y: Rt.Layout, cs: S.Cells, +f: S.Cells.fine(y, cs)) -> Places(y, cs):
  match cs f:
    case S.Cells{+m, +shown, +notes, +ss} Tuple{+f1, Tuple{+f2, +a}}:
      +all = S.Spaces.spans(ss, y)
      (Sn.parts.are(shown, notes, all, K.and.r(S.Spots.miss(Ap.app(shown, Ap.app(notes, all)), S.Low.words()), S.Spots.are_apart(Ap.app(shown, Ap.app(notes, all))), a)), lows(shown, notes, all, Ap.places.low(y, m, shown, notes, ss, (f1, (f2, a)))))

# what the turn did, for the places of the memory
def Did(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Places(y, cs), Gc.And(Re.All.had(gone, N.Cells.notes(cs)), Gc.And(Re.Recs.now(rs, cs, u, w), Gc.And(S.Wrote(S.Cells.mem(cs), S.Cells.mem(cs2), Pl.Wrote.at(y, l, N.Cells.lanes(cs), rs, gone)), Hp.Spots.more(Se.Cells.shown(cs), Se.Cells.shown(cs2))))))

def did(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Cells.step(y, l, rs, gone, cs, cs2), r: Re.Recs.now(rs, cs, u, w)) -> Did(y, l, rs, gone, cs, cs2, u, w):
  match cs cs2 h:
    case S.Cells{+m, +shown, +notes, +ss} S.Cells{_, _, _, _} Tuple{Tuple{f, _}, Tuple{Tuple{Tuple{+js, Tuple{e, _}}, _}, Tuple{Tuple{_, Tuple{g, _}}, Tuple{_, wr}}}}:
      (places(y, S.Cells{m, shown, notes, ss}, f), (g, (r, (wr, (js, e)))))

# What is shown
# -------------

def mem(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, d: Did(y, l, rs, gone, cs, cs2, u, w), h: Hp.Spots.apart(Re.Own.spans(N.Cells.lanes(cs), l, y), a, n), +g: Hp.Spots.apart(N.Cells.notes(cs), a, n)) -> {Hp.Mem.words(n, S.Cells.mem(cs2), a) == Hp.Mem.words(n, S.Cells.mem(cs), a) : List<&2, Nt.Wd>}:
  match d:
    case Tuple{_, Tuple{+gn, Tuple{+r, Tuple{wr, _}}}}:
      Pl.wrote.mem(y, l, N.Cells.lanes(cs), rs, gone, cs, u, w, S.Cells.mem(cs), S.Cells.mem(cs2), a, n, r, h, Cl.had.apart(gone, N.Cells.notes(cs), a, n, gn, g), Cl.recs.far(rs, cs, u, w, a, n, r, g), wr)

def sames(ps: Re.Spots(), +y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +d: Did(y, l, rs, gone, cs, cs2, u, w), h: Ap.Apart(ps, Re.Own.spans(N.Cells.lanes(cs), l, y)), m: Ap.Apart(ps, N.Cells.notes(cs))) -> Hp.Spots.same(ps, S.Cells.mem(cs), S.Cells.mem(cs2)):
  match ps h m:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, r} Tuple{z, q}:
      (mem(y, l, rs, gone, cs, cs2, u, w, a, n, d, x, z), sames(rest, y, l, rs, gone, cs, cs2, u, w, d, r, q))

def shown(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +d: Did(y, l, rs, gone, cs, cs2, u, w)) -> Hp.Spots.same(Se.Cells.shown(cs), S.Cells.mem(cs), S.Cells.mem(cs2)):
  match d:
    case Tuple{Tuple{Tuple{_, Tuple{Tuple{+a, +b}, _}}, _}, _}:
      sames(Se.Cells.shown(cs), y, l, rs, gone, cs, cs2, u, w, d, Sn.owns(Se.Cells.shown(cs), N.Cells.lanes(cs), l, y, b), a)

def low(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +d: Did(y, l, rs, gone, cs, cs2, u, w)) -> Rh.Low(S.Cells.mem(cs), S.Cells.mem(cs2)):
  match d:
    case Tuple{Tuple{_, Tuple{+a, +b}}, _}:
      mem(y, l, rs, gone, cs, cs2, u, w, 2n, 2n, d, Cl.own(N.Cells.lanes(cs), l, y, 2n, 2n, Ap.one.within(0n, 4n, 4n, 2n, 2n, Spans(y, cs), {==}, {==}, {==}, b)), Ap.one.within(0n, 4n, 4n, 2n, 2n, N.Cells.notes(cs), {==}, {==}, {==}, a))

# The first word of the record
# ----------------------------

def Six(+n: Nat) -> Data:
  No(Nat.is_eq(6n, Nat.mul(n, N.Page.words())))

def six(n: Nat) -> Six(n):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# a piece has not the size of a record
def sizes(l: Nat, +g: N.Prog, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, r: Re.Gone.right(l, g, gone, cs, u)) -> Cl.Sizes(gone, 6n):
  match l r:
    case _ Inl{e}:
      %Equal.sym(Re.Spots(), gone, Nil{}, e) : Cl.Sizes(_, 6n)
      Unit{}
    case 0n Inr{no}:
      Empty.absurd(Cl.Sizes(gone, 6n), no)
    case 1n++j Inr{Tuple{+p, Tuple{+c, Tuple{_, Tuple{e, _}}}}}:
      %Equal.sym(Re.Spots(), gone, [N.Piece.spot(j, p, c)], e) : Cl.Sizes(_, 6n)
      (six(N.Piece.pages(c)), Unit{})

def one(ls: Re.Spots(), +a: Nat, h: Hp.Spots.apart(ls, a, 6n)) -> Hp.Spots.apart(ls, a, 1n):
  Ap.one.within(a, Nat.add(6n, a), 6n, a, 1n, ls, K.le.refl(a), K.le.right(5n, a), K.le.refl(Nat.add(6n, a)), h)

def Off(+a: Nat, +id: Nat, +i: U32) -> Data:
  Pl.Far(a, 1n, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), 1n)

def off.other(+a: Nat, +b: Nat, h: Pl.Far(a, 6n, b, 1n)) -> Pl.Far(a, 1n, b, 1n):
  match h:
    case Inl{e}:
      Inl{K.le.trans(1n+a, 6n+a, b, K.le.right(5n, a), e)}
    case Inr{e}:
      Inr{e}

def off.at(+a: Nat, +i: U32, +j: U32, +e: {i == j : U32}, h: Off(a, a, j)) -> Off(a, a, i):
  %Equal.sym(U32, i, j, e) : Off(a, a, _)
  h

def off.harmless(+a: Nat, +i: U32, +x: U32, +u: Mm.Buffers, h: Gc.Alt(Re.Half.unread(i), Re.Half.none(u, a, i, x))) -> Off(a, a, i):
  match h:
    case Inl{Inl{e}}:
      off.at(a, i, 9, e, Inl{K.le.right(3n, a)})
    case Inl{Inr{e}}:
      off.at(a, i, 10, e, Inl{K.le.right(4n, a)})
    case Inr{Tuple{Inl{e}, _}}:
      off.at(a, i, 2, e, Inl{K.le.refl(a)})
    case Inr{Tuple{Inr{e}, _}}:
      off.at(a, i, 3, e, Inl{K.le.refl(a)})

def off.if(b: Bool, +cs: S.Cells, +u: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +id: Nat, +i: U32, +x: U32, +e: {Nat.is_eq(a, id) == b : Bool}, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +iz: S.Yes(S.Nats.has(ids, a)), h: Gc.Alt(No(S.Nats.has(ids, id)), Gc.Alt(Re.Half.unread(i), Re.Half.none(u, id, i, x))),
  +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +j: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) -> Off(a, id, i):
  match b h:
    case False{} _:
      off.other(a, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), Pl.one.of(a, 6n, id, U32.to_nat(U32.shrn(i, 1n)), Pl.half.six(i, hi), Cl.has.other(N.Cells.notes(cs), a, 6n, id, 6n, e, are, g, j)))
    case True{} Inl{no}:
      K.ft(Off(a, id, i), Equal.trans(Bool, True{}, S.Nats.has(ids, a), False{}, Equal.sym(Bool, S.Nats.has(ids, a), True{}, iz), (%Equal.sym(Nat, a, id, K.eq.nat(a, id, e)) : No(S.Nats.has(ids, _)); no)))
    case True{} Inr{q}:
      %K.eq.nat(a, id, e) : Off(a, _, i)
      off.harmless(a, i, x, u, (%Equal.sym(Nat, a, id, K.eq.nat(a, id, e)) : Gc.Alt(Re.Half.unread(i), Re.Half.none(u, _, i, x)); q))

def offs(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +iz: S.Yes(S.Nats.has(ids, a)), h: Re.Recs.harmless(rs, ids, u), r: Re.Recs.now(rs, cs, u, w), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) -> Hp.Spots.apart(Re.Rec.spots(rs), a, 1n):
  match rs h r:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+id, +i, +x}, +rest} Tuple{h0, h1} Tuple{Tuple{j, hi}, Tuple{_, r1}}:
      (off.if(Nat.is_eq(a, id), cs, u, ids, a, id, i, x, {==}, hi, iz, h0, are, g, j), offs(rest, cs, u, w, ids, a, iz, h1, r1, are, g))

def word(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +iz: S.Yes(S.Nats.has(ids, a)), +h: Re.Recs.harmless(rs, ids, u), +z: Cl.Sizes(gone, 6n), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), d: Did(y, l, rs, gone, cs, cs2, u, w)) -> {Nt.Mem.get(S.Cells.mem(cs2), a) == Nt.Mem.get(S.Cells.mem(cs), a) : Nt.Wd}:
  match d:
    case Tuple{Tuple{Tuple{Tuple{+are, +na}, _}, _}, Tuple{+gn, Tuple{+r, Tuple{wr, _}}}}:
      +own = Re.Own.spans(N.Cells.lanes(cs), l, y)
      +notes = N.Cells.notes(cs)
      Gd.point(1n, S.Cells.mem(cs), S.Cells.mem(cs2), a, a, Pl.wrote.words(S.Cells.mem(cs), S.Cells.mem(cs2), Pl.Wrote.at(y, l, N.Cells.lanes(cs), rs, gone), a, 1n,
        P.apart.join(own, List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)), a, 1n, one(own, a, Cl.apart.at(notes, own, a, 6n, Sn.owns(notes, N.Cells.lanes(cs), l, y, na), g)),
          P.apart.join(gone, Re.Rec.spots(rs), a, 1n, one(gone, a, Cl.note.gone(gone, notes, a, 6n, gn, z, are, g)), offs(rs, cs, u, w, ids, a, iz, h, r, are, g))), wr), K.le.refl(a), K.le.refl(a))

# The record
# ----------

def none(gs: Re.Spots(), +a: Nat, +n: Nat, z: Cl.Sizes(gs, n), h: Gc.Spots.has(gs, a, n)) -> Empty:
  match gs z h:
    case Nil{} _ no:
      no
    case Con{Gc.Spot{+b, +k}, _} Tuple{ne, _} Inl{Tuple{_, e}}:
      K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(n, k), False{}, (%Equal.sym(Nat, k, n, e) : {True{} == Nat.is_eq(n, _) : Bool}; Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n))), ne))
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, r} Inr{q}:
      none(rest, a, n, r, q)

def still(+cs2: S.Cells, +gone: Re.Spots(), +a: Nat, +z: Cl.Sizes(gone, 6n), h: Gc.Alt(Gc.Spots.has(N.Cells.notes(cs2), a, 6n), Gc.Spots.has(gone, a, 6n))) -> Gc.Spots.has(N.Cells.notes(cs2), a, 6n):
  match h:
    case Inl{x}:
      x
    case Inr{x}:
      Empty.absurd(Gc.Spots.has(N.Cells.notes(cs2), a, 6n), none(gone, a, 6n, z, x))

def Has(+cs: S.Cells, +a: Nat, +z: Gc.Tree) -> Data:
  Gc.And(Gc.Spots.has(N.Cells.notes(cs), a, 6n), S.Holds.shown(S.Cells.mem(cs), Se.Cells.shown(cs), z, a))

def has.in(cs: S.Cells, +a: Nat, +f: Fl.Frame, +fs: S.Frames(), h: S.Record.at(cs, a, f, fs)) -> Has(cs, a, Rl.Frames.tree(Con{f, fs})):
  match cs:
    case S.Cells{_, _, _, _}:
      h

def has.out(cs: S.Cells, +a: Nat, +f: Fl.Frame, +fs: S.Frames(), h: Has(cs, a, Rl.Frames.tree(Con{f, fs}))) -> S.Record.at(cs, a, f, fs):
  match cs:
    case S.Cells{_, _, _, _}:
      h

def more(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, d: Did(y, l, rs, gone, cs, cs2, u, w)) -> Hp.Spots.more(Se.Cells.shown(cs), Se.Cells.shown(cs2)):
  match d:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, m}}}}:
      m

def has(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +t: Gc.Tree, +iz: S.Yes(S.Nats.has(ids, a)), +h: Re.Recs.harmless(rs, ids, u), +z: Cl.Sizes(gone, 6n), +st: Re.Cells.step(y, l, rs, gone, cs, cs2), +d: Did(y, l, rs, gone, cs, cs2, u, w), q: Has(cs, a, t)) -> Has(cs2, a, t):
  match q:
    case Tuple{+g, p}:
      (still(cs2, gone, a, z, Pi.note(y, l, rs, gone, cs, cs2, a, 6n, st, g)), Rh.shown(S.Cells.mem(cs), S.Cells.mem(cs2), Se.Cells.shown(cs), Se.Cells.shown(cs2), t, a, shown(y, l, rs, gone, cs, cs2, u, w, d), low(y, l, rs, gone, cs, cs2, u, w, d), more(y, l, rs, gone, cs, cs2, u, w, d), word(y, l, rs, gone, cs, cs2, u, w, ids, a, iz, h, z, g, d), p))

# LEMMA. ids: records in which the turn writes only harmless words
def at(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +f: Fl.Frame, +fs: S.Frames(), +iz: S.Yes(S.Nats.has(ids, a)), +h: Re.Recs.harmless(rs, ids, u), +st: Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), +gr: Re.Gone.right(l, g, gone, cs, u), +r: Re.Recs.now(rs, cs, u, w),
  q: S.Record.at(cs, a, f, fs)) -> S.Record.at(cs2, a, f, fs):
  +y = N.Prog.layout(g)
  has.out(cs2, a, f, fs, has(y, l, rs, gone, cs, cs2, u, w, ids, a, Rl.Frames.tree(Con{f, fs}), iz, h, sizes(l, g, gone, cs, u, gr), st, did(y, l, rs, gone, cs, cs2, u, w, st, r), has.in(cs, a, f, fs, q)))
