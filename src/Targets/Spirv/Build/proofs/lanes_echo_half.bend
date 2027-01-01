import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_half.bend as H
import ./lanes_saved.bend as Sa

# The half that an echo does not owe
# ==================================
#
# N.Echo.now of ./lanes_now.bend says of the other half of its record that the word is there. LEMMAS stay and calm: a turn of another lane does not write this half, as nobody works for the offer (Rr.Works of ./lanes_rest_records.bend).

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Two(+i: U32) -> Data:
  Gc.Alt({i == 2 : U32}, {i == 3 : U32})

# 5 - i is one of the two halves too
def other(+i: U32, h: Two(i)) -> Two(U32.sub(5, i)):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 2, e) : Two(U32.sub(5, _))
      Inr{{==}}
    case Inr{+e}:
      %Equal.sym(U32, i, 3, e) : Two(U32.sub(5, _))
      Inl{{==}}

def low(+i: U32, h: Two(i)) -> Gc.Le(1n+U32.to_nat(i), 12n):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 2, e) : Gc.Le(1n+U32.to_nat(_), 12n)
      {==}
    case Inr{+e}:
      %Equal.sym(U32, i, 3, e) : Gc.Le(1n+U32.to_nat(_), 12n)
      {==}

def not.same(b: Bool, +owns: Re.Nats(), +id: Nat, +k: Nat, +e: {Nat.is_eq(id, k) == b : Bool}, +no: S.Yes(Bool.not(S.Nats.has(owns, id))), h: S.Yes(S.Nats.has(owns, k))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft(No(True{}), Equal.trans(Bool, True{}, S.Nats.has(owns, id), False{}, Equal.sym(Bool, S.Nats.has(owns, id), True{}, (%Equal.sym(Nat, id, k, K.eq.nat(id, k, e)) : S.Yes(S.Nats.has(owns, _)); h)), K.not.t(S.Nats.has(owns, id), no)))

def good(+owns: Re.Nats(), +id: Nat, +i: U32, +k: Nat, +j: U32, +no: S.Yes(Bool.not(S.Nats.has(owns, id))), p: Two(i), h: Gc.Alt(S.Yes(S.Nats.has(owns, k)), Gc.And(No(U32.is_eq(j, 2)), No(U32.is_eq(j, 3))))) -> Gc.Alt(Gc.Alt(No(Nat.is_eq(id, k)), No(U32.is_eq(i, j))), Empty):
  match p h:
    case _ Inl{o}:
      Inl{Inl{not.same(Nat.is_eq(id, k), owns, id, k, {==}, no, o)}}
    case Inl{+e} Inr{Tuple{n, _}}:
      Inl{Inr{(%Equal.sym(U32, i, 2, e) : No(U32.is_eq(_, j)); Q.eq.sym(j, 2, False{}, n))}}
    case Inr{+e} Inr{Tuple{_, n}}:
      Inl{Inr{(%Equal.sym(U32, i, 3, e) : No(U32.is_eq(_, j)); Q.eq.sym(j, 3, False{}, n))}}

def goods(rs: Re.Recs(), +owns: Re.Nats(), +id: Nat, +i: U32, +no: S.Yes(Bool.not(S.Nats.has(owns, id))), +p: Two(i), h: Rr.Works(rs, owns)) -> H.Goods(rs, id, i, x => Empty):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+k, +j, _}, +rest} Tuple{a, r}:
      (good(owns, id, i, k, j, no, p, a), goods(rest, owns, id, i, no, p, r))

def same(+u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +x: U32, a: S.Note.is(u, id, i, x), h: H.Half(u, w, id, i, z => Empty)) -> S.Note.is(w, id, i, x):
  match h:
    case Inl{e}:
      Equal.trans(Maybe<&2, U32>, Me.Read(w, 1, U32.add(Ls.At(id), i)), Me.Read(u, 1, U32.add(Ls.At(id), i)), Some{x}, e, a)
    case Inr{Tuple{_, Tuple{_, z}}}:
      Empty.absurd(S.Note.is(w, id, i, x), z)

# LEMMA
def stay(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +owns: Re.Nats(), +id: Nat, +i: U32, +x: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +wk: Rr.Works(rs, owns),
  +hm: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +hn: Gc.Spots.has(N.Cells.notes(cs2), id, 6n), +no: S.Yes(Bool.not(S.Nats.has(owns, id))), h: Gc.And(Two(i), S.Note.is(u, id, U32.sub(5, i), x))) -> Gc.And(Two(i), S.Note.is(w, id, U32.sub(5, i), x)):
  match h:
    case Tuple{+p, a}:
      +q = other(i, p)
      (p, same(u, w, id, U32.sub(5, i), x, a, H.half(g, l, rs, ls, gone, cs, cs2, u, w, id, U32.sub(5, i), z => Empty, low(U32.sub(5, i), q), rl, hm, hn, goods(rs, owns, id, U32.sub(5, i), no, q, wk), st)))

def clear(+y: Rt.Layout, +l: Nat, cs: S.Cells, +id: Nat, h: S.Cells.fine(y, cs), n: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) -> H.Clear(y, l, Nil{}, cs, id):
  match cs h n:
    case S.Cells{+m, +shown, +notes, +ss} +h +n:
      H.clear.of(y, l, Nil{}, m, shown, notes, ss, notes, id, n, n, Unit{}, h)

# LEMMA. The turn gives nothing back, and writes only these records
def calm(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +owns: Re.Nats(), +id: Nat, +i: U32, +x: U32, +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, Nil{}), u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +fi: S.Cells.fine(N.Prog.layout(g), cs), +nw: Re.Recs.now(rs, cs, u, w), +wk: Rr.Works(rs, owns),
  +hm: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +no: S.Yes(Bool.not(S.Nats.has(owns, id))), h: Gc.And(Two(i), S.Note.is(u, id, U32.sub(5, i), x))) -> Gc.And(Two(i), S.Note.is(w, id, U32.sub(5, i), x)):
  match h:
    case Tuple{+p, a}:
      +q = other(i, p)
      (p, same(u, w, id, U32.sub(5, i), x, a, H.half.clear(g, l, rs, ls, Nil{}, cs, u, w, id, U32.sub(5, i), z => Empty, low(U32.sub(5, i), q), k, rl, nw, goods(rs, owns, id, U32.sub(5, i), no, q, wk), clear(N.Prog.layout(g), l, cs, id, fi, hm))))

# The cells are in the memory, apart
def Held(+g: N.Prog, +u: Mm.Buffers, +cs: S.Cells) -> Data:
  Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), S.Cells.fine(N.Prog.layout(g), cs))

# LEMMA. The turn writes no record
def quiet(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +x: U32, +k: Sa.Keeps(Re.Zones(g, l, cs, Nil{}, ls, Nil{}), u, w), he: Held(g, u, cs), +hm: Gc.Spots.has(N.Cells.notes(cs), id, 6n), h: Gc.And(Two(i), S.Note.is(u, id, U32.sub(5, i), x))) -> Gc.And(Two(i), S.Note.is(w, id, U32.sub(5, i), x)):
  match he:
    case Tuple{+rl, +fi}:
      calm(g, l, Nil{}, ls, cs, u, w, Nil{}, id, i, x, k, rl, fi, Unit{}, Unit{}, hm, {==}, h)
