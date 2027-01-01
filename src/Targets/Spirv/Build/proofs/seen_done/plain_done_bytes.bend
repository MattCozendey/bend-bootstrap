# done_bytes.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./plain_turn_bytes.bend as By0
import ../../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Shared/proofs/kit.bend as K

def bytes.all(+own9: Ow.Own, xs: List<&2, Word(8n)>, +rs: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(By.Back(rs, xs))), a), end), +h: By.words(By.Back(rs, xs), m, a)) ->
  {Nt.Mem.bytes(By.len(xs), By.len(rs), a, m, pages) == Some{xs} : Maybe<&2, List<&2, Word(8n)>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.Mem.byte(own9, m, pages, Nt.Place.of(By.len(rs), a)), Some{Nt.Wd.word{8n, x}}, By0.byte.at(own9, By.len(rs), By.Back(rs, Con{x, rest}), x, m, pages, end, a, e, le, By.back.next(rs, x, rest), h)) :
        {Nt.Bytes.con(_, Nt.Mem.bytes(By.len(rest), 1n+By.len(rs), a, m, pages)) == Some{Con{x, rest}} : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nt.Mem.bytes(By.len(rest), 1n+By.len(rs), a, m, pages), Some{rest}, bytes.all(own9, rest, Con{x, rs}, m, pages, end, a, e, le, h)) : {Nt.Bytes.con(Some{Nt.Wd.word{8n, x}}, _) == Some{Con{x, rest}} : Maybe<&2, List<&2, Word(8n)>>}
      {==}

def read.all(+own9: Ow.Own, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +get: {Nt.Mem.get(m, 0n) == Nt.Wd.slot{a, By.len(bs)} : Nt.Wd}, +fits: {Nt.Nat.fits8(a) == True{} : Bool}, +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), +h: By.words(bs, m, a)) ->
  {Nt.Mem.read(m, pages, Nt.Mem.get(m, 0n)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, 0n), Nt.Wd.slot{a, By.len(bs)}, get) : {Nt.Mem.read(m, pages, _) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Bool, Nt.Mem.has_bytes(a, By.len(bs), pages), True{}, K.and.i(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(By.len(bs)), a), Nat.mul(pages, Nt.Page.words())), fits, (%e : Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), _); le))) :
    {Nt.State.read.if(_, Nt.Mem.bytes(By.len(bs), 0n, a, m, pages)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}
  bytes.all(own9, bs, Nil{}, m, pages, end, a, e, le, h)
