# How far the turn is, after the answer of the host
# =================================================
#
# The rank (./lanes_rank.bend) falls or stays when the host answers: no offer is lost by it, and the words of the first lane that count are as before. If the host gives pages, less pages are left to ask for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as B
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as Wr
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_digits.bend as D
import ./lanes_table.bend as T
import ./lanes_went.bend as W
import ./lanes_rank.bend as Rk
import ./lanes_sees.bend as Se
import ./lanes_areas.bend as Aa
import ./lanes_rest_off_low.bend as Ol
import ./lanes_rest_notes.bend as Rn
import ./lanes_grow.bend as Q
import ./lanes_grow_held.bend as He

def Mu() -> Data:
  Maybe<&2, U32>

# No offer is lost
# ----------------

def Rec(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +i: U32) -> Data:
  {Me.Read(v, 1, U32.add(Ls.At(id), i)) == Me.Read(u, 1, U32.add(Ls.At(id), i)) : Mu()}

def is.lost(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, a: Rec(v, u, id, 2), b: Rec(v, u, id, 3)) -> {W.Is.lost(v, id) == W.Is.lost(u, id) : Bool}:
  %a : {W.Is.lost(v, id) == Bool.or(Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, _, 0)), 3n), Nat.is_eq(W.Note.at(u, id, 3), 3n)) : Bool}
  %b : {W.Is.lost(v, id) == Bool.or(Nat.is_eq(W.Note.at(v, id, 2), 3n), Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, _, 0)), 3n)) : Bool}
  {==}

def at(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +i: U32, h: {Me.Read(v, 1, Gr.U(Nat.add(Nat.double(id), U32.to_nat(i)))) == Me.Read(u, 1, Gr.U(Nat.add(Nat.double(id), U32.to_nat(i)))) : Mu()}) -> Rec(v, u, id, i):
  %Equal.sym(U32, U32.add(Ls.At(id), i), Gr.U(Nat.add(Nat.double(id), U32.to_nat(i))), Rn.index(id, i)) : {Me.Read(v, 1, _) == Me.Read(u, 1, _) : Mu()}
  h

def record(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, h: S.Words.both(12n, v, 1, Nat.double(id), u, 1, Nat.double(id))) -> {W.Is.lost(v, id) == W.Is.lost(u, id) : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{c, Tuple{b, _}}}}}}}}}}:
      is.lost(v, u, id, at(v, u, id, 2, b), at(v, u, id, 3, c))

def losts(ids: W.Nats(), +ks: List<&2, Gc.Spot>, +v: Mm.Buffers, +u: Mm.Buffers, +b: Se.Spots.both(ks, v, u), h: N.Noted(ids, ks)) -> {W.Lost.of(ids, v) == W.Lost.of(ids, u) : W.Nats()}:
  match ids h:
    case Nil{} _:
      {==}
    case Con{+j, +rest} Tuple{hm, hr}:
      %record(v, u, j, Ol.in.both(ks, j, 6n, v, u, Aa.has.in(ks, j, 6n, hm), b)) : {W.Lost.of(Con{j, rest}, v) == Bool.pick(W.Nats(), _, Con{j, W.Lost.of(rest, u)}, W.Lost.of(rest, u)) : W.Nats()}
      %losts(rest, ks, v, u, b, hr) : {W.Lost.of(Con{j, rest}, v) == Bool.pick(W.Nats(), W.Is.lost(v, j), Con{j, _}, _) : W.Nats()}
      {==}

# The turns that are left
# -----------------------

def last(xs: W.Nats(), +q: Nat, +r: Nat, +b: Nat, +p: Nat, +le: T.Le(q, r)) -> T.Le(D.Num(Rk.On(xs, [q]), b, p), D.Num(Rk.On(xs, [r]), b, p)):
  match xs:
    case Nil{}:
      B.le.add2(q, Nat.mul(p, b), r, Nat.mul(p, b), le, K.le.refl(Nat.mul(p, b)))
    case Con{+x, +rest}:
      last(rest, q, r, b, Nat.add(x, Nat.mul(p, b)), le)

def tail(+two: Nat, +a: S.All, +o: Nat, +w: Nat, +q: Nat, +r: Nat, +bs: Mm.Buffers, +b: Nat, +le: T.Le(q, r)) -> T.Le(D.Num(Rk.Parts(two, a, o, w, q, bs), b, 0n), D.Num(Rk.Parts(two, a, o, w, r, bs), b, 0n)):
  last(Rk.On(W.Before(two, a, bs), Con{o, Rk.On(W.Place(two, a, bs), Con{w, [W.Hand.of(a, W.At(two, bs, G.At.idle())), W.Passes(N.All.tasks(a))]})}), q, r, b, 0n, le)

# FACT: with fewer turns left in the call the turn is not further from its end
def fewer(+t: N.Turn, +turns: Nat, +a: S.All, +r: Nat, +q: Nat, +bs: Mm.Buffers, +n: Nat, +le: T.Le(q, r), h: Rk.Rank(t, turns, a, r, bs, n)) -> Rk.Rank(t, turns, a, q, bs, n):
  match t h:
    case N.Turn{+g, +x0, +s, +r0, +e, +w0} Tuple{+most, Tuple{+o, Tuple{+ta, Tuple{st, Tuple{i, l}}}}}:
      +b = {Rk.Base(most, turns) : Nat}
      +two = {N.Prog.two(g) : Nat}
      (most, (o, (ta, (st, (i, K.le.trans(D.Num(Rk.Parts(two, a, o, T.Sum(ta), q, bs), b, 0n), D.Num(Rk.Parts(two, a, o, T.Sum(ta), r, bs), b, 0n), n, tail(two, a, o, T.Sum(ta), q, r, bs, b, le), l))))))
