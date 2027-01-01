# A lane says in a record that it gave its task up: the record, and who reads it
# ==============================================================================
#
# The one word that a lane writes in the memory when it gives its task up is the half 6 or 7 of the record of the offer that it waits for. ./lanes_rest_all.bend has no such turn: its premises (Recs.right) say that no such half of a record
# becomes 1. So the clauses that may see it are proven here again. Rs: what the turn writes.
#
#   at       LEMMA: each record has its frames as before
#   half     LEMMA: a half of a record is as before, or it is this one and is 1 now
#   flags    LEMMA: who gave a task up
#   right    LEMMAS: what the values and the quiet records ask of the turn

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
import ../../../../Shared/proofs/numop.bend as Q
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/state.bend as Ls
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_half.bend as Hh
import ./lanes_rest_record.bend as Rd
import ./lanes_rest_flags.bend as Fl2

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Six(+i: U32) -> Data:
  Gc.Alt({i == 6 : U32}, {i == 7 : U32})

def Rs(+id: Nat, +i: U32) -> Re.Recs():
  [Re.Rec{id, i, 1}]

# The first word of a record
# --------------------------

def off(+a: Nat, +i: U32, h: Six(i)) -> Rd.Off(a, a, i):
  match h:
    case Inl{e}:
      Rd.off.at(a, i, 6, e, Inl{K.le.right(2n, a)})
    case Inr{e}:
      Rd.off.at(a, i, 7, e, Inl{K.le.right(2n, a)})

def off.if(b: Bool, +cs: S.Cells, +a: Nat, +id: Nat, +i: U32, +e: {Nat.is_eq(a, id) == b : Bool}, +hi: Gc.Le(1n+U32.to_nat(i), 12n), h: Six(i), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +j: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) -> Rd.Off(a, id, i):
  match b:
    case False{}:
      Rd.off.other(a, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), Pl.one.of(a, 6n, id, U32.to_nat(U32.shrn(i, 1n)), Pl.half.six(i, hi), Cl.has.other(N.Cells.notes(cs), a, 6n, id, 6n, e, are, g, j)))
    case True{}:
      %K.eq.nat(a, id, e) : Rd.Off(a, _, i)
      off(a, i, h)

def offs(+id: Nat, +i: U32, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +h: Six(i), r: Re.Recs.now(Rs(id, i), cs, u, w), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) -> Hp.Spots.apart(Re.Rec.spots(Rs(id, i)), a, 1n):
  match r:
    case Tuple{Tuple{j, hi}, _}:
      (off.if(Nat.is_eq(a, id), cs, a, id, i, {==}, hi, h, are, g, j), Unit{})

def word(+y: Rt.Layout, +l: Nat, +id: Nat, +i: U32, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +h: Six(i), +z: Cl.Sizes(gone, 6n), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), d: Rd.Did(y, l, Rs(id, i), gone, cs, cs2, u, w)) -> {Nt.Mem.get(S.Cells.mem(cs2), a) == Nt.Mem.get(S.Cells.mem(cs), a) : Nt.Wd}:
  match d:
    case Tuple{Tuple{Tuple{Tuple{+are, +na}, _}, _}, Tuple{+gn, Tuple{+r, Tuple{wr, _}}}}:
      +own = Re.Own.spans(N.Cells.lanes(cs), l, y)
      +notes = N.Cells.notes(cs)
      +rs = Rs(id, i)
      Gd.point(1n, S.Cells.mem(cs), S.Cells.mem(cs2), a, a, Pl.wrote.words(S.Cells.mem(cs), S.Cells.mem(cs2), Pl.Wrote.at(y, l, N.Cells.lanes(cs), rs, gone), a, 1n,
        P.apart.join(own, List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)), a, 1n, Rd.one(own, a, Cl.apart.at(notes, own, a, 6n, Sn.owns(notes, N.Cells.lanes(cs), l, y, na), g)),
          P.apart.join(gone, Re.Rec.spots(rs), a, 1n, Rd.one(gone, a, Cl.note.gone(gone, notes, a, 6n, gn, z, are, g)), offs(id, i, cs, u, w, a, h, r, are, g))), wr), K.le.refl(a), K.le.refl(a))

def has(+y: Rt.Layout, +l: Nat, +id: Nat, +i: U32, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +t: Gc.Tree, +h: Six(i), +z: Cl.Sizes(gone, 6n), +st: Re.Cells.step(y, l, Rs(id, i), gone, cs, cs2), +d: Rd.Did(y, l, Rs(id, i), gone, cs, cs2, u, w), q: Rd.Has(cs, a, t)) -> Rd.Has(cs2, a, t):
  match q:
    case Tuple{+g, p}:
      +rs = Rs(id, i)
      (Rd.still(cs2, gone, a, z, Pi.note(y, l, rs, gone, cs, cs2, a, 6n, st, g)), Rh.shown(S.Cells.mem(cs), S.Cells.mem(cs2), Se.Cells.shown(cs), Se.Cells.shown(cs2), t, a, Rd.shown(y, l, rs, gone, cs, cs2, u, w, d), Rd.low(y, l, rs, gone, cs, cs2, u, w, d), Rd.more(y, l, rs, gone, cs, cs2, u, w, d), word(y, l, id, i, gone, cs, cs2, u, w, a, h, z, g, d), p))

# LEMMA
def at(+g: N.Prog, +l: Nat, +id: Nat, +i: U32, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: Six(i), +st: Re.Cells.step(N.Prog.layout(g), l, Rs(id, i), gone, cs, cs2), +gr: Re.Gone.right(l, g, gone, cs, u), +r: Re.Recs.now(Rs(id, i), cs, u, w), q: S.Record.at(cs, a, f, fs)) -> S.Record.at(cs2, a, f, fs):
  +y = N.Prog.layout(g)
  Rd.has.out(cs2, a, f, fs, has(y, l, id, i, gone, cs, cs2, u, w, a, Rl.Frames.tree(Con{f, fs}), h, Rd.sizes(l, g, gone, cs, u, gr), st, Rd.did(y, l, Rs(id, i), gone, cs, cs2, u, w, st, r), Rd.has.in(cs, a, f, fs, q)))

# The halves
# ----------

def One(+x: U32) -> Data:
  {x == 1 : U32}

# LEMMA
def half(+g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +j: U32, +hj: Gc.Le(1n+U32.to_nat(j), 12n), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +hm: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +hn: Gc.Spots.has(N.Cells.notes(cs2), a, 6n), +st: Re.Step(g, l, Rs(id, i), ls, gone, cs, cs2, u, w)) -> Hh.Half(u, w, a, j, x => One(x)):
  Hh.half(g, l, Rs(id, i), ls, gone, cs, cs2, u, w, a, j, x => One(x), hj, rl, hm, hn, (Inr{{==}}, Unit{}), st)

def same.of(+u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +j: U32, h: Hh.Half(u, w, a, j, x => Empty)) -> {Me.Read(w, 1, U32.add(Ls.At(a), j)) == Me.Read(u, 1, U32.add(Ls.At(a), j)) : Maybe<&2, U32>}:
  match h:
    case Inl{e}:
      e
    case Inr{Tuple{_, Tuple{_, no}}}:
      match no:

# a half that the turn does not write
def same(+g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +j: U32, +hj: Gc.Le(1n+U32.to_nat(j), 12n), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +hm: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +hn: Gc.Spots.has(N.Cells.notes(cs2), a, 6n), +st: Re.Step(g, l, Rs(id, i), ls, gone, cs, cs2, u, w), +ne: Gc.Alt(No(Nat.is_eq(a, id)), No(U32.is_eq(j, i)))) -> {Me.Read(w, 1, U32.add(Ls.At(a), j)) == Me.Read(u, 1, U32.add(Ls.At(a), j)) : Maybe<&2, U32>}:
  same.of(u, w, a, j, Hh.half(g, l, Rs(id, i), ls, gone, cs, cs2, u, w, a, j, x => Empty, hj, rl, hm, hn, (Inl{ne}, Unit{}), st))

def calm(+g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +j: U32, +x: U32, +hj: Gc.Le(1n+U32.to_nat(j), 12n), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +hm: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +hn: Gc.Spots.has(N.Cells.notes(cs2), a, 6n), +st: Re.Step(g, l, Rs(id, i), ls, gone, cs, cs2, u, w), +ne: Gc.Alt(No(Nat.is_eq(a, id)), No(U32.is_eq(j, i))), h: S.Note.is(u, a, j, x)) -> S.Note.is(w, a, j, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(w, 1, U32.add(Ls.At(a), j)), Me.Read(u, 1, U32.add(Ls.At(a), j)), Some{x}, same(g, l, id, i, ls, gone, cs, cs2, u, w, a, j, hj, rl, hm, hn, st, ne), h)

def flag.of(+u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +j: U32, h: Hh.Half(u, w, a, j, x => One(x)), q: N.Flag.right(u, a, j)) -> N.Flag.right(w, a, j):
  match h q:
    case Inl{+e} Inl{x}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(w, 1, U32.add(Ls.At(a), j)), Me.Read(u, 1, U32.add(Ls.At(a), j)), Some{0}, e, x)}
    case Inl{+e} Inr{x}:
      Inr{Equal.trans(Maybe<&2, U32>, Me.Read(w, 1, U32.add(Ls.At(a), j)), Me.Read(u, 1, U32.add(Ls.At(a), j)), Some{1}, e, x)}
    case Inr{Tuple{+x, Tuple{a1, b}}} _:
      Inr{(%b : S.Note.is(w, a, j, _); a1)}

# LEMMA. A flag of any record is still 0 or 1
def flag(+g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +j: U32, +hj: Gc.Le(1n+U32.to_nat(j), 12n), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +hm: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +hn: Gc.Spots.has(N.Cells.notes(cs2), a, 6n), +st: Re.Step(g, l, Rs(id, i), ls, gone, cs, cs2, u, w), h: N.Flag.right(u, a, j)) -> N.Flag.right(w, a, j):
  flag.of(u, w, a, j, half(g, l, id, i, ls, gone, cs, cs2, u, w, a, j, hj, rl, hm, hn, st), h)

def not.at(+a: Nat, +id: Nat, +ids: Re.Nats(), +h: S.Yes(S.Nats.has(ids, a)), +n: No(S.Nats.has(ids, id))) -> No(Nat.is_eq(a, id)):
  Fl2.ne(Nat.is_eq(a, id), ids, a, id, {==}, h, n)

def flags.one(b: Bool, +ids: Re.Nats(), +g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +lefts: Re.Nats(), +st: Re.Step(g, l, Rs(id, i), ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), wh: Gc.Alt(S.Yes(S.Nats.has(lefts, id)), No(S.Nats.has(ids, id))), +j: Nat, +e: {Nat.is_eq(j, id) == b : Bool}, +a: S.Yes(S.Nats.has(ids, j)), +hm: Gc.Spots.has(N.Cells.notes(cs), j, 6n), +hn: Gc.Spots.has(N.Cells.notes(cs2), j, 6n), h: Gc.Alt(S.Yes(S.Nats.has(lefts, j)), Gc.And(S.Note.is(u, j, 6, 0), S.Note.is(u, j, 7, 0)))) ->
  Gc.Alt(S.Yes(S.Nats.has(lefts, j)), Gc.And(S.Note.is(w, j, 6, 0), S.Note.is(w, j, 7, 0))):
  match b wh h:
    case _ _ Inl{x}:
      Inl{x}
    case False{} _ Inr{Tuple{x, y}}:
      Inr{(calm(g, l, id, i, ls, gone, cs, cs2, u, w, j, 6, 0, {==}, rl, hm, hn, st, Inl{e}, x), calm(g, l, id, i, ls, gone, cs, cs2, u, w, j, 7, 0, {==}, rl, hm, hn, st, Inl{e}, y))}
    case True{} Inl{+z} Inr{_}:
      Inl{(%Equal.sym(Nat, j, id, K.eq.nat(j, id, e)) : S.Yes(S.Nats.has(lefts, _)); z)}
    case True{} Inr{+z} Inr{_}:
      K.ft(Gc.Alt(S.Yes(S.Nats.has(lefts, j)), Gc.And(S.Note.is(w, j, 6, 0), S.Note.is(w, j, 7, 0))), Equal.trans(Bool, True{}, Nat.is_eq(j, id), False{}, Equal.sym(Bool, Nat.is_eq(j, id), True{}, e), not.at(j, id, ids, a, z)))

# LEMMA. This record is one that a lane waits for and gave up, or nobody speaks of it
def flags(js: Re.Nats(), +ids: Re.Nats(), +g: N.Prog, +l: Nat, +id: Nat, +i: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +lefts: Re.Nats(), +st: Re.Step(g, l, Rs(id, i), ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +wh: Gc.Alt(S.Yes(S.Nats.has(lefts, id)), No(S.Nats.has(ids, id))), s: Fl2.Subs(js, ids), m: Rr.Noted(js, cs), n: Rr.Noted(js, cs2), h: N.Flags.now(js, lefts, u)) -> N.Flags.now(js, lefts, w):
  match js s m n h:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{+j, +rest} Tuple{+a, s} Tuple{+hm, m} Tuple{+hn, n} Tuple{+b, h}:
      (flags.one(Nat.is_eq(j, id), ids, g, l, id, i, ls, gone, cs, cs2, u, w, lefts, st, rl, wh, j, {==}, a, hm, hn, b), flags(rest, ids, g, l, id, i, ls, gone, cs, cs2, u, w, lefts, st, rl, wh, s, m, n, h))

# the half 6 or 7 is no result
def freshes(+ids: Re.Nats(), +id: Nat, +i: U32, +t: N.Turn, +o: Nat, +owns: Re.Nats(), +w: Mm.Buffers, h: Six(i)) -> Rr.Freshes(Rs(id, i), ids, t, o, owns, w):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 6, e) : Rr.Freshes(Rs(id, _), ids, t, o, owns, w)
      (Inr{Inl{({==}, {==})}}, Unit{})
    case Inr{+e}:
      %Equal.sym(U32, i, 7, e) : Rr.Freshes(Rs(id, _), ids, t, o, owns, w)
      (Inr{Inl{({==}, {==})}}, Unit{})

# What the values and the quiet records ask
# -----------------------------------------

def values(+ids: Re.Nats(), +id: Nat, +i: U32, h: Six(i)) -> Rr.Values(Rs(id, i), ids):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 6, e) : Rr.Values(Rs(id, _), ids)
      (Inr{(({==}, {==}), Inl{({==}, {==})})}, Unit{})
    case Inr{+e}:
      %Equal.sym(U32, i, 7, e) : Rr.Values(Rs(id, _), ids)
      (Inr{(({==}, {==}), Inl{({==}, {==})})}, Unit{})

def quiets(+ids: Re.Nats(), +id: Nat, +i: U32, h: Six(i)) -> Rr.Quiets(Rs(id, i), ids):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 6, e) : Rr.Quiets(Rs(id, _), ids)
      (Inr{Inl{(({==}, {==}), ({==}, {==}))}}, Unit{})
    case Inr{+e}:
      %Equal.sym(U32, i, 7, e) : Rr.Quiets(Rs(id, _), ids)
      (Inr{Inl{(({==}, {==}), ({==}, {==}))}}, Unit{})
