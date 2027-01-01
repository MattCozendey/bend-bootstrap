# The record that an echo says
# ============================
#
# LEMMA place: the address of the word 2 or 3 of the record id says the place id, when it fits in 32 bits.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_make_numbers.bend as Mn
import ./lanes_sole.bend as Ec

def Half(z: Bool) -> Nat:
  Bool.pick(Nat, z, 4n, 0n)

def Which(z: Bool) -> U32:
  Bool.pick(U32, z, 3, 2)

# the address of the word 2 or 3 of the record id
def Addr(+id: Nat, +i: U32) -> U32:
  U32.add(S.Bytes(id), U32.shln(i, 2n))

def addr(z: Bool, +id: Nat) -> {Addr(id, Which(z)) == Gr.U(Nat.add(8n, Nat.add(Half(z), Mn.T(3n, id)))) : U32}:
  match z:
    case False{}:
      %Equal.sym(U32, S.Bytes(id), Gr.U(Mn.T(3n, id)), Mn.bytes(id)) : {U32.add(_, 8) == Gr.U(Nat.add(8n, Mn.T(3n, id))) : U32}
      %Equal.sym(U32, Gr.U(Nat.add(8n, Mn.T(3n, id))), U32.add(8, Gr.U(Mn.T(3n, id))), Gr.nat(8n, Mn.T(3n, id))) : {U32.add(Gr.U(Mn.T(3n, id)), 8) == _ : U32}
      Gr.comm(Gr.U(Mn.T(3n, id)), 8)
    case True{}:
      %Equal.sym(U32, S.Bytes(id), Gr.U(Mn.T(3n, id)), Mn.bytes(id)) : {U32.add(_, 12) == Gr.U(Nat.add(12n, Mn.T(3n, id))) : U32}
      %Equal.sym(U32, Gr.U(Nat.add(12n, Mn.T(3n, id))), U32.add(12, Gr.U(Mn.T(3n, id))), Gr.nat(12n, Mn.T(3n, id))) : {U32.add(Gr.U(Mn.T(3n, id)), 12) == _ : U32}
      Gr.comm(Gr.U(Mn.T(3n, id)), 12)

def less(+n: Nat) -> {U32.sub(Gr.U(Nat.add(8n, n)), 8) == Gr.U(n) : U32}:
  Gr.cancel(U32.sub(Gr.U(Nat.add(8n, n)), 8), Gr.U(n), 8, Equal.trans(U32, U32.add(U32.sub(Gr.U(Nat.add(8n, n)), 8), 8), Gr.U(Nat.add(8n, n)), U32.add(Gr.U(n), 8), Gr.back(Gr.U(Nat.add(8n, n)), 8),
    Equal.trans(U32, Gr.U(Nat.add(8n, n)), U32.add(8, Gr.U(n)), U32.add(Gr.U(n), 8), Gr.nat(8n, n), Gr.comm(8, Gr.U(n)))))

def third(z: Bool, +id: Nat) -> {Q.halved(3n, Nat.add(Half(z), Mn.T(3n, id))) == id : Nat}:
  match z:
    case False{}:
      %Q.bit.half(False{}, id) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(Nat.double(id)))))) == _ : Nat}
      %Q.bit.half(False{}, Nat.double(id)) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(Nat.double(id)))))) == Q.half(_) : Nat}
      %Q.bit.half(False{}, Nat.double(Nat.double(id))) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(Nat.double(id)))))) == Q.half(Q.half(_)) : Nat}
      {==}
    case True{}:
      +m = {1n+Nat.double(id) : Nat}
      %Q.bit.half(True{}, id) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(m))))) == _ : Nat}
      %Q.bit.half(False{}, m) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(m))))) == Q.half(_) : Nat}
      %Q.bit.half(False{}, Nat.double(m)) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(m))))) == Q.half(Q.half(_)) : Nat}
      {==}

# the bytes of the record after the next fit: Far of ./lanes_rest_echo.bend
def Far(+id: Nat) -> Data:
  {Nm.fits(Nu.n32(), Nat.double(Nat.double(Nat.double(Nat.add(2n, id))))) == True{} : Bool}

def half.low(z: Bool, +t: Nat) -> Gc.Le(Nat.add(Half(z), t), Nat.add(16n, t)):
  match z:
    case False{}:
      K.le.right(16n, t)
    case True{}:
      K.le.right(12n, t)

def half.fits(+z: Bool, +id: Nat, +f: Far(id)) -> Mn.Fits(Nat.add(Half(z), Mn.T(3n, id))):
  +t = Mn.T(3n, id)
  Nm.fits.le(Nu.n32(), Nat.add(Half(z), t), Nat.add(16n, t), half.low(z, t), f)

def id.fits(+id: Nat, +f: Far(id)) -> Mn.Fits(id):
  Nm.fits.le(Nu.n32(), id, Nat.add(0n, Mn.T(3n, id)), (%Mn.eight(id) : Gc.Le(id, _); K.le.add(id, Nat.mul(7n, id))), half.fits(False{}, id, f))

def number(+n: Nat, +h: Mn.Fits(n)) -> {U32.to_nat(Gr.U(n)) == n : Nat}:
  %Nm.u32.from(n) : {U32.to_nat(_) == n : Nat}
  Us.to.from(n, h)

def place.of(+n: Nat, +id: Nat, +e: {Q.halved(3n, n) == id : Nat}, +f: Mn.Fits(n), +g: Mn.Fits(id)) -> {Ec.Place(Gr.U(n)) == id : Nat}:
  %Equal.sym(U32, U32.shrn(Gr.U(n), 3n), Gr.U(Q.halved(3n, n)), Mn.right(3n, n, f)) : {U32.to_nat(_) == id : Nat}
  %Equal.sym(Nat, Q.halved(3n, n), id, e) : {U32.to_nat(Gr.U(_)) == id : Nat}
  number(id, g)

def place.bit(+z: Bool, +id: Nat, +f: Far(id)) -> {Ec.Place(U32.sub(Addr(id, Which(z)), 8)) == id : Nat}:
  +n = Nat.add(Half(z), Mn.T(3n, id))
  %Equal.sym(U32, Addr(id, Which(z)), Gr.U(Nat.add(8n, n)), addr(z, id)) : {Ec.Place(U32.sub(_, 8)) == id : Nat}
  %Equal.sym(U32, U32.sub(Gr.U(Nat.add(8n, n)), 8), Gr.U(n), less(n)) : {Ec.Place(_) == id : Nat}
  place.of(n, id, third(z, id), half.fits(z, id, f), id.fits(id, f))

# LEMMA
def place(+id: Nat, +i: U32, h: Gc.Alt({i == 2 : U32}, {i == 3 : U32}), +f: Far(id)) -> {Ec.Place(U32.sub(Addr(id, i), 8)) == id : Nat}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, i, 2, e) : {Ec.Place(U32.sub(Addr(id, _), 8)) == id : Nat}
      place.bit(False{}, id, f)
    case Inr{e}:
      %Equal.sym(U32, i, 3, e) : {Ec.Place(U32.sub(Addr(id, _), 8)) == id : Nat}
      place.bit(True{}, id, f)
