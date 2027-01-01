# The first lane says what it owes: a note
# ============================================
#
# As ./lanes_rest_notes.bend, when the turn writes only halves that no task reads, whatever they say: the word may be 2, and a task may want its record.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_said_clear.bend as Cls
import ./lanes_rest_notes.bend as Old
import ./lanes_said_off.bend as Pf

def late(+u: Mm.Buffers, +id: Nat, +i: U32, +k: U32, h: Pf.Half.off(i)) -> Gc.Le(1n, U32.to_nat(U32.shrn(i, 1n))):
  match h:
    case Inl{Inl{+e}}:
      %Equal.sym(U32, i, 9, e) : Gc.Le(1n, U32.to_nat(U32.shrn(_, 1n)))
      {==}
    case Inl{Inr{+e}}:
      %Equal.sym(U32, i, 10, e) : Gc.Le(1n, U32.to_nat(U32.shrn(_, 1n)))
      {==}
    case Inr{Inl{+e}}:
      %Equal.sym(U32, i, 2, e) : Gc.Le(1n, U32.to_nat(U32.shrn(_, 1n)))
      {==}
    case Inr{Inr{+e}}:
      %Equal.sym(U32, i, 3, e) : Gc.Le(1n, U32.to_nat(U32.shrn(_, 1n)))
      {==}

def frame.if(b: Bool, +cs: S.Cells, +u: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +id: Nat, +i: U32, +k: U32, +e: {Nat.is_eq(a, id) == b : Bool}, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +iz: S.Yes(S.Nats.has(ids, a)), h: Gc.Alt(Old.No(S.Nats.has(ids, id)), Pf.Half.off(i)),
  +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +j: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) -> Pl.Far(a, 1n, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), 1n):
  match b h:
    case True{} Inl{no}:
      K.ft((Pl.Far(a, 1n, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), 1n)), Equal.trans(Bool, True{}, S.Nats.has(ids, a), False{}, Equal.sym(Bool, S.Nats.has(ids, a), True{}, iz), (%Equal.sym(Nat, a, id, K.eq.nat(a, id, e)) : Old.No(S.Nats.has(ids, _)); no)))
    case True{} Inr{r}:
      %K.eq.nat(a, id, e) : Pl.Far(a, 1n, Nat.add(U32.to_nat(U32.shrn(i, 1n)), _), 1n)
      Old.above(a, U32.to_nat(U32.shrn(i, 1n)), late(u, id, i, k, r))
    case False{} _:
      Old.shrink(a, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), 1n, Pl.one.of(a, 6n, id, U32.to_nat(U32.shrn(i, 1n)), Pl.half.six(i, hi), Cl.has.other(N.Cells.notes(cs), a, 6n, id, 6n, e, are, g, j)))

def frame.recs(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +iz: S.Yes(S.Nats.has(ids, a)), h: Pf.Recs.off(rs, ids), r: Re.Recs.now(rs, cs, u, w), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) ->
  Hp.Spots.apart(Re.Rec.spots(rs), a, 1n):
  match rs h r:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+id, +i, +k}, rest} Tuple{h0, h1} Tuple{Tuple{j, hi}, Tuple{_, r1}}:
      (frame.if(Nat.is_eq(a, id), cs, u, ids, a, id, i, k, {==}, hi, iz, h0, are, g, j), frame.recs(rest, cs, u, w, ids, a, iz, h1, r1, are, g))

def frame(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, h: Old.World(g, l, rs, ls, gone, cs, cs2, u, w), +iz: S.Yes(S.Nats.has(ids, a)), +hs: Pf.Recs.off(rs, ids), +j: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) ->
  {Nt.Mem.get(S.Cells.mem(cs2), a) == Nt.Mem.get(S.Cells.mem(cs), a) : Nt.Wd}:
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+r, Tuple{_, Tuple{+had, +wr}}}}}}, Tuple{Tuple{Tuple{+are, +ap}, _}, Tuple{_, Tuple{_, Tuple{+z, _}}}}}:
      +y = N.Prog.layout(g)
      +ss = N.Cells.lanes(cs)
      Kp.words.first(1n, S.Cells.mem(cs), S.Cells.mem(cs2), a, {==}, Pl.wrote.words(S.Cells.mem(cs), S.Cells.mem(cs2), Pl.Wrote.at(y, l, ss, rs, gone), a, 1n, P.apart.join(Re.Own.spans(ss, l, y), List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)), a, 1n,
        Old.one.word(Re.Own.spans(ss, l, y), a, Cl.own(ss, l, y, a, 6n, Cl.apart.at(N.Cells.notes(cs), S.Spaces.spans(ss, y), a, 6n, ap, j))), P.apart.join(gone, Re.Rec.spots(rs), a, 1n, Old.one.word(gone, a, Cl.note.gone(gone, N.Cells.notes(cs), a, 6n, had, z, are, j)), frame.recs(rs, cs, u, w, ids, a, iz, hs, r, are, j))), wr))

def half(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +p: Nat, +hp: Cl.Half.read(p), h: Old.World(g, l, rs, ls, gone, cs, cs2, u, w), +iz: S.Yes(S.Nats.has(ids, a)), +hs: Pf.Recs.off(rs, ids), +j: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) ->
  {Me.Read(u, 1, Gr.U(Nat.add(Nat.double(a), p))) == Me.Read(w, 1, Gr.U(Nat.add(Nat.double(a), p))) : Old.Mu()}:
  match h:
    case Tuple{Tuple{+kp, Tuple{_, Tuple{_, Tuple{+r, Tuple{+rf, Tuple{+had, _}}}}}}, Tuple{Tuple{Tuple{+are, +ap}, Tuple{_, Tuple{_, Tuple{Tuple{_, +he}, Tuple{_, Tuple{+fn, _}}}}}}, Tuple{_, Tuple{_, Tuple{+z, _}}}}}:
      +y = N.Prog.layout(g)
      +ss = N.Cells.lanes(cs)
      Me2.flip(u, w, Gr.U(Nat.add(Nat.double(a), p)), Pl.word(g, l, rs, ls, gone, cs, u, w, a, 6n, p, Nm.fits.le(Nu.n32(), Nat.add(Nat.double(a), p), Nat.add(Nat.double(a), 12n), K.le.mono(Nat.double(a), p, 12n, K.le.trans(p, 1n+p, 12n, K.le.succ(p, p, K.le.refl(p)), Cl.read.few(p, hp))), Cl.fit.at(N.Cells.notes(cs), a, 6n, fn, j)),
        Cl.read.few(p, hp), rf, Wh.join(ss, l, y, a, 6n, Cl.own(ss, l, y, a, 6n, Cl.apart.at(N.Cells.notes(cs), S.Spaces.spans(ss, y), a, 6n, ap, j)), Cl.apart.at(N.Cells.notes(cs), Wh.Of(ss, l), a, 6n, Wh.notes(y, cs, l, he), j)), Cl.note.gone(gone, N.Cells.notes(cs), a, 6n, had, z, are, j), Cls.skip(rs, cs, u, w, ids, a, p, hp, iz, hs, r, are, j), kp))
