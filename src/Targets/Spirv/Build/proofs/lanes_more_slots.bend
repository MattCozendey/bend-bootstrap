# The new records have room
# =========================
#
# slots: the links of the entries are in the slice, and each record has its 48 bytes in the memory, when the memory has 6 words for each entry behind the free memory a. q: the pages of the memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ./lanes_make_numbers.bend as Mn
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ./lanes_records_links.bend as Rl
import ./lanes_saves_on.bend as So
import ./lanes_show_code.bend as Sc
import ./lanes_shows_links.bend as Sh
import ./lanes_shows_tight.bend as Ti

def Len(es: Rs.Ones()) -> Nat:
  List.length(&2, Rs.One, es)

def high(+lk: Nat, +x: U32, +p: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+p, 128n), +e: {x == Rl.Link(lk, p) : U32}) -> {U32.is_le(64, x) == True{} : Bool}:
  %Equal.sym(U32, x, Rl.Link(lk, p), e) : {U32.is_le(64, _) == True{} : Bool}
  %Equal.sym(U32, Gr.U(Nat.add(lk, p)), U32.add(Gr.U(lk), Gr.U(p)), Gr.nat(lk, p)) : {U32.is_le(64, _) == True{} : Bool}
  Sh.high(lk, p, k, l)

def rec.small(+i: Nat, +l: Gc.Le(1n+i, 8n)) -> Gc.Le(1n+Rl.Rec(i), 128n):
  K.le.trans(1n+Rl.Rec(i), 1n+Rl.Phase(i), 128n, Li.le([Nat.double(i)], [], Li.E.a{Li.E.k{65n}, Li.E.v{0n}}, Li.E.a{Li.E.k{66n}, Li.E.v{0n}}, Unit{}, {==}), Rl.few(i, l))

def off(+lk: Nat, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+i, 8n)) -> Rc.Off(Gr.U(lk), Gr.U(i)):
  (high(lk, Rc.Rec.at(Gr.U(lk), Gr.U(i)), Rl.Rec(i), k, rec.small(i, l), Rl.rec.is(lk, i)), high(lk, Rc.Phase.at(Gr.U(lk), Gr.U(i)), Rl.Phase(i), k, Rl.few(i, l), Rl.phase.is(lk, i)))

def in(+two: Nat, +v: Mm.Buffers, +x: U32, +p: Nat, +s: So.Sized(two, v), +l: Gc.Le(1n+p, 128n), +e: {x == Rl.Link(Sl.Slice.links(two), p) : U32}) -> W.In(v, 0, x):
  +lk = Sl.Slice.links(two)
  %Equal.sym(U32, x, Rl.Link(lk, p), e) : W.In(v, 0, _)
  %Equal.sym(U32, Gr.U(Nat.add(lk, p)), U32.add(Gr.U(lk), Gr.U(p)), Gr.nat(lk, p)) : W.In(v, 0, _)
  So.link.at(two, v, p, s, l)

def room(+a: Nat, +n: Nat, +t: Nat, +h: Gc.Le(Nat.add(Nat.add(6n, Nat.mul(n, 6n)), a), t)) -> Rs.Room(a, Nat.double(t)):
  Li.le([a, Nat.mul(n, 6n), t], [Li.Two{Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{12n}}, Li.E.d{Li.E.v{2n}}, (h, (h, Unit{})), {==})

# LEMMA of entries from i on
def from(es: Rs.Ones(), +i: Nat, +two: Nat, +v: Mm.Buffers, +a: Nat, +t: Nat, +s: So.Sized(two, v), +l: Gc.Le(Nat.add(Len(es), i), 8n), +h: Gc.Le(Nat.add(Nat.mul(Len(es), 6n), a), t)) -> Rs.Slots(es, Gr.U(i), Gr.U(Sl.Slice.links(two)), v, a, Nat.double(t)):
  match es:
    case Nil{}:
      Unit{}
    case Con{+e, +rest}:
      +lk = Sl.Slice.links(two)
      +n = Len(rest)
      +li = {K.le.trans(1n+i, 1n+Nat.add(n, i), 8n, K.le.right(n, i), l) : Gc.Le(1n+i, 8n)}
      +k = {So.links.of(two, v, s) : Rl.Links(lk)}
      +nx = {Ti.next.most(e, a) : Gc.Le(Rs.Next(e, a), Nat.add(6n, a))}
      ((off(lk, i, k, li), ((in(two, v, Rc.Rec.at(Gr.U(lk), Gr.U(i)), Rl.Rec(i), s, rec.small(i, li), Rl.rec.is(lk, i)), in(two, v, Rc.Phase.at(Gr.U(lk), Gr.U(i)), Rl.Phase(i), s, Rl.few(i, li), Rl.phase.is(lk, i))), room(a, n, t, h))),
        from(rest, 1n+i, two, v, Rs.Next(e, a), t, s, (%Equal.sym(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), K.add.succ(n, i)) : Gc.Le(_, 8n); l),
          Li.le([Nat.mul(n, 6n), a, t, Rs.Next(e, a)], [Li.Two{Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.v{3n}, Li.E.a{Li.E.k{6n}, Li.E.v{1n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.v{2n}, (h, (nx, Unit{})), {==})))

# LAW
def slots(+es: Rs.Ones(), +two: Nat, +v: Mm.Buffers, +hp: Nat, +q: Nat, +s: So.Sized(two, v), +e: {Nat.is_eq(Len(es), 8n) == True{} : Bool}, +h: Gc.Le(Nat.add(48n, hp), Mn.T(13n, q))) -> Rs.Slots(es, 0, Gr.U(Sl.Slice.links(two)), v, hp, Ra.Halves(q)):
  +n = {K.eq.nat(Len(es), 8n, e) : {Len(es) == 8n : Nat}}
  %Mn.twice.up(1n, 13n, q) : Rs.Slots(es, 0, Gr.U(Sl.Slice.links(two)), v, hp, _)
  from(es, 0n, two, v, hp, Mn.T(13n, q), s, (%Equal.sym(Nat, Len(es), 8n, n) : Gc.Le(Nat.add(_, 0n), 8n); {==}), (%Equal.sym(Nat, Len(es), 8n, n) : Gc.Le(Nat.add(Nat.mul(_, 6n), hp), Mn.T(13n, q)); h))

def six(a: Nat, b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, 6n), Nat.mul(b, 6n)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.mul(b0, 6n))
    case 1n+(+a0) 1n+(+b0):
      K.le.mono(6n, Nat.mul(a0, 6n), Nat.mul(b0, 6n), six(a0, b0, h))
    case 1n+(+a0) 0n:
      K.ff(Gc.Le(Nat.mul(1n+a0, 6n), 0n), h)

# the records end before 48 words
def eight(+es: Rs.Ones(), +hp: Nat, +c: Gc.Le(Rl.Count(es), 8n)) -> Gc.Le(Rs.All.end(es, hp), Nat.add(48n, hp)):
  K.le.trans(Rs.All.end(es, hp), Nat.add(Nat.mul(Rl.Count(es), 6n), hp), Nat.add(48n, hp), Ti.end.most(es, hp), Li.le([Nat.mul(Rl.Count(es), 6n), hp], [Li.Two{Li.E.v{0n}, Li.E.k{48n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{48n}, Li.E.v{1n}}, (six(Rl.Count(es), 8n, c), Unit{}), {==}))

# the links of the slice are none of the registers
def far(+lk: Nat, +k: Rl.Links(lk)) -> Sc.Far(Gr.U(lk)):
  (Sh.high(lk, 100n, k, {==}), (Sh.high(lk, 101n, k, {==}), Sh.high(lk, 89n, k, {==})))

def beyond(+lk: Nat, +k: Rl.Links(lk)) -> Sc.Beyond(Gr.U(lk)):
  (Sh.high(lk, 87n, k, {==}), Sh.high(lk, 89n, k, {==}))
