# The first lane says what it owes: a half beside the new ones is as before
# =============================================================================
#
# As ./lanes_rest_clear.bend, when the turn writes only halves that no task reads, whatever they say: the word may be 2, and a task may want its record.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Old
import ./lanes_said_off.bend as Pf

def harmless(+u: Mm.Buffers, +id: Nat, +i: U32, +x: U32, +p: Nat, +hp: Old.Half.read(p), h: Pf.Half.off(i)) -> Gc.Alt(Gc.Le(1n+p, U32.to_nat(i)), Gc.Le(1n+U32.to_nat(i), p)):
  match h:
    case Inl{Inl{+e}}:
      %Equal.sym(U32, i, 9, e) : Gc.Alt(Gc.Le(1n+p, U32.to_nat(_)), Gc.Le(1n+U32.to_nat(_), p))
      Old.high(p, 9n, hp, {==})
    case Inl{Inr{+e}}:
      %Equal.sym(U32, i, 10, e) : Gc.Alt(Gc.Le(1n+p, U32.to_nat(_)), Gc.Le(1n+U32.to_nat(_), p))
      Old.high(p, 10n, hp, {==})
    case Inr{Inl{+e}}:
      %Equal.sym(U32, i, 2, e) : Gc.Alt(Gc.Le(1n+p, U32.to_nat(_)), Gc.Le(1n+U32.to_nat(_), p))
      Old.middle(p, 2n, hp, {==}, {==})
    case Inr{Inr{+e}}:
      %Equal.sym(U32, i, 3, e) : Gc.Alt(Gc.Le(1n+p, U32.to_nat(_)), Gc.Le(1n+U32.to_nat(_), p))
      Old.middle(p, 3n, hp, {==}, {==})

def skip.if(b: Bool, +cs: S.Cells, +u: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +id: Nat, +i: U32, +x: U32, +p: Nat, +e: {Nat.is_eq(a, id) == b : Bool}, +hp: Old.Half.read(p), +hi: Gc.Le(1n+U32.to_nat(i), 12n), +iz: S.Yes(S.Nats.has(ids, a)), h: Gc.Alt(Old.No(S.Nats.has(ids, id)), Pf.Half.off(i)),
  +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +j: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) ->
  Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(id), U32.to_nat(i))), Gc.Le(1n+Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(a), p))):
  match b h:
    case True{} Inl{no}:
      K.ft((Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(id), U32.to_nat(i))), Gc.Le(1n+Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(a), p)))),
        Equal.trans(Bool, True{}, S.Nats.has(ids, a), False{}, Equal.sym(Bool, S.Nats.has(ids, a), True{}, iz), (%Equal.sym(Nat, a, id, K.eq.nat(a, id, e)) : Old.No(S.Nats.has(ids, _)); no)))
    case True{} Inr{r}:
      %K.eq.nat(a, id, e) : Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(_), U32.to_nat(i))), Gc.Le(1n+Nat.add(Nat.double(_), U32.to_nat(i)), Nat.add(Nat.double(a), p)))
      Old.side(Nat.double(a), p, U32.to_nat(i), harmless(u, id, i, x, p, hp, r))
    case False{} _:
      Pl.skip.one(a, 6n, p, id, U32.to_nat(i), Old.read.few(p, hp), hi, Old.has.other(N.Cells.notes(cs), a, 6n, id, 6n, e, are, g, j))

def skip(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +p: Nat, +hp: Old.Half.read(p), +iz: S.Yes(S.Nats.has(ids, a)), h: Pf.Recs.off(rs, ids), r: Re.Recs.now(rs, cs, u, w), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) ->
  Pl.Skip(rs, Nat.add(Nat.double(a), p)):
  match rs h r:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+id, +i, +x}, rest} Tuple{h0, h1} Tuple{Tuple{j, hi}, Tuple{_, r1}}:
      (skip.if(Nat.is_eq(a, id), cs, u, ids, a, id, i, x, p, {==}, hp, hi, iz, h0, are, g, j), skip(rest, cs, u, w, ids, a, p, hp, iz, h1, r1, are, g))
