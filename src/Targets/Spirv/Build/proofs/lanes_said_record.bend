# The first lane says what it owes: a record
# ==============================================
#
# As ./lanes_rest_record.bend, when the turn writes only halves that no task reads, whatever they say: the word may be 2, and a task may want its record.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ./lanes_ground.bend as Gd
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_shown.bend as Rh
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_record.bend as Old
import ./lanes_said_off.bend as Pf

def off.harmless(+a: Nat, +i: U32, +x: U32, +u: Mm.Buffers, h: Pf.Half.off(i)) -> Old.Off(a, a, i):
  match h:
    case Inl{Inl{e}}:
      Old.off.at(a, i, 9, e, Inl{K.le.right(3n, a)})
    case Inl{Inr{e}}:
      Old.off.at(a, i, 10, e, Inl{K.le.right(4n, a)})
    case Inr{Inl{e}}:
      Old.off.at(a, i, 2, e, Inl{K.le.refl(a)})
    case Inr{Inr{e}}:
      Old.off.at(a, i, 3, e, Inl{K.le.refl(a)})

def off.if(b: Bool, +cs: S.Cells, +u: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +id: Nat, +i: U32, +x: U32, +e: {Nat.is_eq(a, id) == b : Bool}, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +iz: S.Yes(S.Nats.has(ids, a)), h: Gc.Alt(Old.No(S.Nats.has(ids, id)), Pf.Half.off(i)),
  +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +j: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) -> Old.Off(a, id, i):
  match b h:
    case False{} _:
      Old.off.other(a, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), Pl.one.of(a, 6n, id, U32.to_nat(U32.shrn(i, 1n)), Pl.half.six(i, hi), Cl.has.other(N.Cells.notes(cs), a, 6n, id, 6n, e, are, g, j)))
    case True{} Inl{no}:
      K.ft(Old.Off(a, id, i), Equal.trans(Bool, True{}, S.Nats.has(ids, a), False{}, Equal.sym(Bool, S.Nats.has(ids, a), True{}, iz), (%Equal.sym(Nat, a, id, K.eq.nat(a, id, e)) : Old.No(S.Nats.has(ids, _)); no)))
    case True{} Inr{q}:
      %K.eq.nat(a, id, e) : Old.Off(a, _, i)
      off.harmless(a, i, x, u, (%Equal.sym(Nat, a, id, K.eq.nat(a, id, e)) : Pf.Half.off(i); q))

def offs(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +iz: S.Yes(S.Nats.has(ids, a)), h: Pf.Recs.off(rs, ids), r: Re.Recs.now(rs, cs, u, w), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) -> Hp.Spots.apart(Re.Rec.spots(rs), a, 1n):
  match rs h r:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+id, +i, +x}, +rest} Tuple{h0, h1} Tuple{Tuple{j, hi}, Tuple{_, r1}}:
      (off.if(Nat.is_eq(a, id), cs, u, ids, a, id, i, x, {==}, hi, iz, h0, are, g, j), offs(rest, cs, u, w, ids, a, iz, h1, r1, are, g))

def word(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +iz: S.Yes(S.Nats.has(ids, a)), +h: Pf.Recs.off(rs, ids), +z: Cl.Sizes(gone, 6n), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), d: Old.Did(y, l, rs, gone, cs, cs2, u, w)) -> {Nt.Mem.get(S.Cells.mem(cs2), a) == Nt.Mem.get(S.Cells.mem(cs), a) : Nt.Wd}:
  match d:
    case Tuple{Tuple{Tuple{Tuple{+are, +na}, _}, _}, Tuple{+gn, Tuple{+r, Tuple{wr, _}}}}:
      +own = Re.Own.spans(N.Cells.lanes(cs), l, y)
      +notes = N.Cells.notes(cs)
      Gd.point(1n, S.Cells.mem(cs), S.Cells.mem(cs2), a, a, Pl.wrote.words(S.Cells.mem(cs), S.Cells.mem(cs2), Pl.Wrote.at(y, l, N.Cells.lanes(cs), rs, gone), a, 1n,
        P.apart.join(own, List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)), a, 1n, Old.one(own, a, Cl.apart.at(notes, own, a, 6n, Sn.owns(notes, N.Cells.lanes(cs), l, y, na), g)),
          P.apart.join(gone, Re.Rec.spots(rs), a, 1n, Old.one(gone, a, Cl.note.gone(gone, notes, a, 6n, gn, z, are, g)), offs(rs, cs, u, w, ids, a, iz, h, r, are, g))), wr), K.le.refl(a), K.le.refl(a))

def has(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +t: Gc.Tree, +iz: S.Yes(S.Nats.has(ids, a)), +h: Pf.Recs.off(rs, ids), +z: Cl.Sizes(gone, 6n), +st: Re.Cells.step(y, l, rs, gone, cs, cs2), +d: Old.Did(y, l, rs, gone, cs, cs2, u, w), q: Old.Has(cs, a, t)) -> Old.Has(cs2, a, t):
  match q:
    case Tuple{+g, p}:
      (Old.still(cs2, gone, a, z, Pi.note(y, l, rs, gone, cs, cs2, a, 6n, st, g)), Rh.shown(S.Cells.mem(cs), S.Cells.mem(cs2), Se.Cells.shown(cs), Se.Cells.shown(cs2), t, a, Old.shown(y, l, rs, gone, cs, cs2, u, w, d), Old.low(y, l, rs, gone, cs, cs2, u, w, d), Old.more(y, l, rs, gone, cs, cs2, u, w, d), word(y, l, rs, gone, cs, cs2, u, w, ids, a, iz, h, z, g, d), p))

def at(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +f: Fl.Frame, +fs: S.Frames(), +iz: S.Yes(S.Nats.has(ids, a)), +h: Pf.Recs.off(rs, ids), +st: Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), +gr: Re.Gone.right(l, g, gone, cs, u), +r: Re.Recs.now(rs, cs, u, w),
  q: S.Record.at(cs, a, f, fs)) -> S.Record.at(cs2, a, f, fs):
  +y = N.Prog.layout(g)
  Old.has.out(cs2, a, f, fs, has(y, l, rs, gone, cs, cs2, u, w, ids, a, Rl.Frames.tree(Con{f, fs}), iz, h, Old.sizes(l, g, gone, cs, u, gr), st, Old.did(y, l, rs, gone, cs, cs2, u, w, st, r), Old.has.in(cs, a, f, fs, q)))
