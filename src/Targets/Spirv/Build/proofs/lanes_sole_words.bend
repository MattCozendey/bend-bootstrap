# What a lane owes, from its words
# ================================
#
# For the turn of a lane (./lanes_sole_law.bend): the words 47 and 104 behind the machine of a lane say whether it owes a word, and of which record. The address of the half i of the record id says id again (record).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_make_numbers.bend as Mn
import ./lanes_sole.bend as So
import ./lanes_sole_law.bend as Sl

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def and.no(a: Bool, +b: Bool, h: No(b)) -> No(Bool.and(a, b)):
  match a:
    case False{}:
      {==}
    case True{}:
      h

# LEMMA: both words are the same
def like(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +m: Nat, a: {Bt.Slot(w, two, m, 47n) == Bt.Slot(u, two, m, 47n) : Mu()}, b: {Bt.Slot(w, two, m, 104n) == Bt.Slot(u, two, m, 104n) : Mu()}) -> Sl.Like(u, w, two, m):
  (Equal.cong(Mu(), U32, x => Maybe.default(&2, U32, x, 0), Bt.Slot(w, two, m, 47n), Bt.Slot(u, two, m, 47n), a), Equal.cong(Mu(), U32, x => Maybe.default(&2, U32, x, 0), Bt.Slot(w, two, m, 104n), Bt.Slot(u, two, m, 104n), b))

def link(+bs: Mm.Buffers, +two: Nat, +m: Nat, +i: U32, +x: U32, h: Bt.Slot.is(bs, two, m, U32.to_nat(i), x)) -> {So.Link(bs, two, m, i) == x : U32}:
  Equal.cong(Mu(), U32, y => Maybe.default(&2, U32, y, 0), Bt.Slot(bs, two, m, U32.to_nat(i)), Some{x}, h)

# LEMMA: the word 104 is 0
def free(+bs: Mm.Buffers, +two: Nat, +e: U32, +m: Nat, h: Bt.Slot.is(bs, two, m, 104n, 0)) -> No(So.Owes(bs, two, e, m)):
  %Equal.sym(U32, So.Link(bs, two, m, G.At.echo()), 0, link(bs, two, m, G.At.echo(), 0, h)) : No(Bool.and(U32.is_eq(So.Link(bs, two, m, G.At.epoch()), e), U32.is_ne(_, 0)))
  and.no(U32.is_eq(So.Link(bs, two, m, G.At.epoch()), e), False{}, {==})

# LEMMA: the lane knows another epoch
def older(+bs: Mm.Buffers, +two: Nat, +e: U32, +m: Nat, +x: U32, h: Bt.Slot.is(bs, two, m, 47n, x), n: No(U32.is_eq(x, e))) -> No(So.Owes(bs, two, e, m)):
  %Equal.sym(U32, So.Link(bs, two, m, G.At.epoch()), x, link(bs, two, m, G.At.epoch(), x, h)) : No(Bool.and(U32.is_eq(_, e), U32.is_ne(So.Link(bs, two, m, G.At.echo()), 0)))
  %Equal.sym(Bool, U32.is_eq(x, e), False{}, n) : No(Bool.and(_, U32.is_ne(So.Link(bs, two, m, G.At.echo()), 0)))
  {==}

# The address of a half
# ---------------------

# the address of the word i of the record id, in bytes
def At(+id: Nat, +i: U32) -> U32:
  U32.add(S.Bytes(id), U32.shln(i, 2n))

def Two(+i: U32) -> Data:
  Gc.Alt({i == 2 : U32}, {i == 3 : U32})

def At.low(+m: Nat) -> {U32.sub(Gr.U(Nat.add(8n, m)), 8) == Gr.U(m) : U32}:
  Gr.cancel(U32.sub(Gr.U(Nat.add(8n, m)), 8), Gr.U(m), 8, Equal.trans(U32, U32.add(U32.sub(Gr.U(Nat.add(8n, m)), 8), 8), Gr.U(Nat.add(8n, m)), U32.add(Gr.U(m), 8), Gr.back(Gr.U(Nat.add(8n, m)), 8),
    Equal.trans(U32, Gr.U(Nat.add(8n, m)), U32.add(8, Gr.U(m)), U32.add(Gr.U(m), 8), Gr.nat(8n, m), Gr.comm(8, Gr.U(m)))))

def thirds.zero(+id: Nat) -> {Q.halved(3n, Mn.T(3n, id)) == id : Nat}:
  %Q.bit.half(False{}, id) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(Nat.double(id)))))) == _ : Nat}
  %Q.bit.half(False{}, Nat.double(id)) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(Nat.double(id)))))) == Q.half(_) : Nat}
  %Q.bit.half(False{}, Nat.double(Nat.double(id))) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(Nat.double(id)))))) == Q.half(Q.half(_)) : Nat}
  {==}

def thirds.four(+id: Nat) -> {Q.halved(3n, Nat.add(4n, Mn.T(3n, id))) == id : Nat}:
  +m = {1n+Nat.double(id) : Nat}
  %Q.bit.half(True{}, id) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(m))))) == _ : Nat}
  %Q.bit.half(False{}, m) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(m))))) == Q.half(_) : Nat}
  %Q.bit.half(False{}, Nat.double(m)) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(m))))) == Q.half(Q.half(_)) : Nat}
  {==}

# the address fits in 32 bits, with room for one more record
def Far(+id: Nat) -> Data:
  Mn.Fits(Mn.T(3n, 2n+id))

def fits.more(+a: Nat, +id: Nat, +h: Far(id), +l: Gc.Le(a, 16n)) -> Mn.Fits(Nat.add(a, Mn.T(3n, id))):
  Nu.fits.le(Nm.n32(), Nat.add(a, Mn.T(3n, id)), Mn.T(3n, 2n+id), (%K.add.comm(Mn.T(3n, id), a) : Gc.Le(_, Nat.add(16n, Mn.T(3n, id))); %K.add.comm(Mn.T(3n, id), 16n) : Gc.Le(Nat.add(Mn.T(3n, id), a), _); K.le.mono(Mn.T(3n, id), a, 16n, l)), h)

def id.fits(+id: Nat, +h: Far(id)) -> Mn.Fits(id):
  Nu.fits.le(Nm.n32(), id, Nat.add(0n, Mn.T(3n, id)), (%Mn.eight(id) : Gc.Le(id, _); K.le.add(id, Nat.mul(7n, id))), fits.more(0n, id, h, {==}))

def number(+n: Nat, +h: Mn.Fits(n)) -> {U32.to_nat(Gr.U(n)) == n : Nat}:
  %Nu.u32.from(n) : {U32.to_nat(_) == n : Nat}
  Us.to.from(n, h)

def third(+n: Nat, +id: Nat, +e: {Q.halved(3n, n) == id : Nat}, +f: Mn.Fits(n), +g: Mn.Fits(id)) -> {U32.to_nat(U32.shrn(Gr.U(n), 3n)) == id : Nat}:
  %Equal.sym(U32, U32.shrn(Gr.U(n), 3n), Gr.U(Q.halved(3n, n)), Mn.right(3n, n, f)) : {U32.to_nat(_) == id : Nat}
  %Equal.sym(Nat, Q.halved(3n, n), id, e) : {U32.to_nat(Gr.U(_)) == id : Nat}
  number(id, g)

def Back(+x: U32) -> Nat:
  U32.to_nat(U32.shrn(U32.sub(x, 8), 3n))

def half.two(+id: Nat, +h: Far(id)) -> {Back(U32.add(S.Bytes(id), 8)) == id : Nat}:
  +t = Mn.T(3n, id)
  %Equal.sym(U32, S.Bytes(id), Gr.U(t), Mn.bytes(id)) : {Back(U32.add(_, 8)) == id : Nat}
  %Gr.comm(8, Gr.U(t)) : {Back(_) == id : Nat}
  %Gr.nat(8n, t) : {Back(_) == id : Nat}
  %Equal.sym(U32, U32.sub(Gr.U(Nat.add(8n, t)), 8), Gr.U(t), At.low(t)) : {U32.to_nat(U32.shrn(_, 3n)) == id : Nat}
  third(t, id, thirds.zero(id), fits.more(0n, id, h, {==}), id.fits(id, h))

def half.three(+id: Nat, +h: Far(id)) -> {Back(U32.add(S.Bytes(id), 12)) == id : Nat}:
  +t = Mn.T(3n, id)
  %Equal.sym(U32, S.Bytes(id), Gr.U(t), Mn.bytes(id)) : {Back(U32.add(_, 12)) == id : Nat}
  %Gr.comm(12, Gr.U(t)) : {Back(_) == id : Nat}
  %Gr.nat(12n, t) : {Back(_) == id : Nat}
  %Equal.sym(U32, U32.sub(Gr.U(Nat.add(8n, Nat.add(4n, t))), 8), Gr.U(Nat.add(4n, t)), At.low(Nat.add(4n, t))) : {U32.to_nat(U32.shrn(_, 3n)) == id : Nat}
  third(Nat.add(4n, t), id, thirds.four(id), fits.more(4n, id, h, {==}), id.fits(id, h))

def back(+id: Nat, +i: U32, +h: Far(id), t: Two(i)) -> {Back(At(id, i)) == id : Nat}:
  match t:
    case Inl{e}:
      %Equal.sym(U32, i, 2, e) : {Back(At(id, _)) == id : Nat}
      half.two(id, h)
    case Inr{e}:
      %Equal.sym(U32, i, 3, e) : {Back(At(id, _)) == id : Nat}
      half.three(id, h)

# LEMMA: the word 104 is the address of the half i of the record id
def record(+bs: Mm.Buffers, +two: Nat, +m: Nat, +id: Nat, +i: U32, +h: Far(id), t: Two(i), s: Bt.Slot.is(bs, two, m, 104n, At(id, i))) -> {So.Record(bs, two, m) == id : Nat}:
  %Equal.sym(U32, So.Link(bs, two, m, G.At.echo()), At(id, i), link(bs, two, m, G.At.echo(), At(id, i), s)) : {Back(_) == id : Nat}
  back(id, i, h, t)
