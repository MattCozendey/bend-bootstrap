# The way into a stop: the numbers
# ================================
#
# Halt of ../../Machine/group.bend counts the gaps in bytes and in pages (Gaps of ../../Machine/proofs/halt_text.bend), and gives them to the collector in words. Here: that is the size of the gaps of lanes_halt_start.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/halt_text.bend as Ht
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/floats/mul.bend as Fu
import ../../Machine/proofs/floats/common.bend as Fc
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_halt_gaps.bend as Hg
import ./lanes_halt_pieces.bend as Hq
import ./lanes_halt_into.bend as Hi
import ./lanes_halt_start.bend as Hs

# Addresses
# ---------

def near.up(+a: Nat, +b: Nat, +le: Gc.Le(a, b), +h: Mn.Near(b)) -> Mn.Near(a):
  K.le.trans(a, b, Mn.T(13n, U32.to_nat(65535)), le, h)

def bytes.fits(+a: Nat, +h: Mn.Near(a)) -> Mn.Fits(Mn.T(3n, a)):
  +c = U32.to_nat(65535)
  Nu.fits.le(Nm.n32(), Mn.T(3n, a), Nat.add(Mn.T(3n, a), c), K.le.add(Mn.T(3n, a), c), Mn.near.fits(a, h))

# LEMMA: the number of an address
def to.bytes(+a: Nat, +h: Mn.Near(a)) -> {U32.to_nat(S.Bytes(a)) == Mn.T(3n, a) : Nat}:
  %Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)) : {U32.to_nat(_) == Mn.T(3n, a) : Nat}
  Pc.to.u(Mn.T(3n, a), bytes.fits(a, h))

def halved.times2(k: Nat, +n: Nat) -> {Q.halved(k, Q.times2(k, n)) == n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      %Q.times2.out(j, n) : {Q.halved(1n+j, _) == n : Nat}
      %Equal.sym(Nat, Q.half(Nat.double(Q.times2(j, n))), Q.times2(j, n), Q.bit.half(False{}, Q.times2(j, n))) : {Q.halved(j, _) == n : Nat}
      halved.times2(j, n)

# LEMMA: in words
def to.words(+a: Nat, +h: Mn.Near(a)) -> {O.Right(S.Bytes(a), 3n) == Gr.U(a) : U32}:
  %Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)) : {O.Right(_, 3n) == Gr.U(a) : U32}
  %Equal.sym(U32, O.Right(Gr.U(Mn.T(3n, a)), 3n), Gr.U(Q.halved(3n, Mn.T(3n, a))), Mn.right(3n, Mn.T(3n, a), bytes.fits(a, h))) : {_ == Gr.U(a) : U32}
  Equal.cong(Nat, U32, n => Gr.U(n), Q.halved(3n, Mn.T(3n, a)), a, halved.times2(3n, a))

# The rest of the nursery
# -----------------------

def sub.over(a: Nat, b: Nat, h: Gc.Le(a, b)) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      sub.over(p, q, h)

def bytes.sub(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> {U32.sub(S.Bytes(b), S.Bytes(a)) == S.Bytes(Nat.sub(b, a)) : U32}:
  %K.le.sub(a, b, h) : {U32.sub(S.Bytes(_), S.Bytes(a)) == S.Bytes(Nat.sub(b, a)) : U32}
  %Mn.bytes.add(Nat.sub(b, a), a) : {U32.sub(_, S.Bytes(a)) == S.Bytes(Nat.sub(b, a)) : U32}
  Gr.forth(S.Bytes(Nat.sub(b, a)), S.Bytes(a))

def lt.bytes(+a: Nat, +b: Nat, +ha: Mn.Near(a), +hb: Mn.Near(b)) -> {U32.is_lt(S.Bytes(a), S.Bytes(b)) == Nat.is_lt(Mn.T(3n, a), Mn.T(3n, b)) : Bool}:
  %Equal.sym(Bool, U32.is_lt(S.Bytes(a), S.Bytes(b)), Nat.is_lt(U32.to_nat(S.Bytes(a)), U32.to_nat(S.Bytes(b))), Na.lt.to(S.Bytes(a), S.Bytes(b))) : {_ == Nat.is_lt(Mn.T(3n, a), Mn.T(3n, b)) : Bool}
  %Equal.sym(Nat, U32.to_nat(S.Bytes(a)), Mn.T(3n, a), to.bytes(a, ha)) : {Nat.is_lt(_, U32.to_nat(S.Bytes(b))) == Nat.is_lt(Mn.T(3n, a), Mn.T(3n, b)) : Bool}
  %Equal.sym(Nat, U32.to_nat(S.Bytes(b)), Mn.T(3n, b), to.bytes(b, hb)) : {Nat.is_lt(Mn.T(3n, a), _) == Nat.is_lt(Mn.T(3n, a), Mn.T(3n, b)) : Bool}
  {==}
