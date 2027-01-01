# The room behind a piece is enough for the registers to and full
# ===============================================================
#
# Rt.major (../../../../Compiler/Runtime/lanes.bend) sets the register to of a lane to top + 2u + x, where x is the slack or half of the old space, and full to top + u / 2 + slack, which is no more, as x is the slack or more. Both may point past the piece of the lane. LEMMA tops: they stay below the page 65535,
# by the spare pages behind the pieces (Pieces.are and Due.piece of ./lanes_now.bend). So their addresses in bytes are below 2^32, and the high halves of the two registers stay 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Link/proofs/frames.bend as Fm
import ./lanes_now.bend as N
import ./lanes_enter_numbers.bend as En
import ./lanes_make_numbers.bend as Mn
import ./lanes_first.bend as Fi

def words.le(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Mn.W(a), Mn.W(b)):
  %Equal.sym(Nat, Mn.W(a), Mn.T(13n, a), Fm.mul.times2(13n, a)) : Gc.Le(_, Mn.W(b))
  %Equal.sym(Nat, Mn.W(b), Mn.T(13n, b), Fm.mul.times2(13n, b)) : Gc.Le(Mn.T(13n, a), _)
  Dou.times2.le(13n, a, b, h)

# a piece and the slack, and two pieces, are no more than the spare pages
def Two(+c: U32) -> Data:
  Gc.And(Gc.Le(Nat.add(N.Piece.pages(c), 8n), N.Spare.pages(c)), Gc.Le(Nat.add(N.Piece.pages(c), N.Piece.pages(c)), N.Spare.pages(c)))

def two(+c: U32, h: Mn.Class(c)) -> Two(c):
  match h:
    case Inl{e}:
      %Equal.sym(U32, c, 0, e) : Two(_)
      ({==}, {==})
    case Inr{Inl{e}}:
      %Equal.sym(U32, c, 1, e) : Two(_)
      ({==}, {==})
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, c, 2, e) : Two(_)
      ({==}, {==})
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, c, 3, e) : Two(_)
      ({==}, {==})

# x is the slack, or half of an old space
def Spread(+c: U32, +x: Nat) -> Data:
  Gc.Alt(Gc.Le(x, Mn.W(8n)), Gc.Le(Nat.add(x, x), Mn.W(N.Piece.pages(c))))

def sum(+a: Nat, +b: Nat, +s: Nat, +u: Nat, +x: Nat, +hu: Gc.Le(u, Mn.W(a)), +hx: Gc.Le(x, Mn.W(b)), +h: Gc.Le(Nat.add(a, b), s)) -> Gc.Le(Nat.add(u, x), Mn.W(s)):
  K.le.trans(Nat.add(u, x), Mn.W(Nat.add(a, b)), Mn.W(s), (%Equal.sym(Nat, Mn.W(Nat.add(a, b)), Nat.add(Mn.W(a), Mn.W(b)), Mn.words.add(a, b)) : Gc.Le(Nat.add(u, x), _); L.le.both(u, Mn.W(a), x, Mn.W(b), hu, hx)), words.le(Nat.add(a, b), s, h))

def spread(+c: U32, +u: Nat, +x: Nat, +hu: Gc.Le(Nat.add(u, u), Mn.W(N.Piece.pages(c))), h: Two(c), xs: Spread(c, x)) -> Gc.Le(Nat.add(Nat.add(u, u), x), Mn.W(N.Spare.pages(c))):
  match h xs:
    case Tuple{a, _} Inl{b}:
      sum(N.Piece.pages(c), 8n, N.Spare.pages(c), Nat.add(u, u), x, hu, b, a)
    case Tuple{_, a} Inr{b}:
      sum(N.Piece.pages(c), N.Piece.pages(c), N.Spare.pages(c), Nat.add(u, u), x, hu, K.le.trans(x, Nat.add(x, x), Mn.W(N.Piece.pages(c)), K.le.add(x, x), b), a)

# the end of the piece i, and the spare pages
def ends(+i: Nat, +p: U32, +k: U32, +c: U32, +ik: Gc.Le(1n+i, U32.to_nat(k)), +pm: Gc.Le(Nat.add(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(k), N.Piece.pages(c)), U32.to_nat(p))), U32.to_nat(65535))) ->
  Gc.Le(Nat.add(Nat.add(N.Piece.pages(c), En.Page(i, p, c)), N.Spare.pages(c)), U32.to_nat(65535)):
  +x = N.Piece.pages(c)
  +z = Nat.mul(i, x)
  +y = Nat.mul(U32.to_nat(k), x)
  +s = N.Spare.pages(c)
  +q = U32.to_nat(p)
  +l = {Fi.le.times(1n+i, U32.to_nat(k), x, ik) : Gc.Le(Nat.add(x, z), y)}
  K.le.trans(Nat.add(Nat.add(x, Nat.add(q, z)), s), Nat.add(s, Nat.add(y, q)), U32.to_nat(65535), Li.le([x, z, y, q, s], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{3n}, Li.E.v{1n}}}, Li.E.v{4n}}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (l, Unit{}), {==}), pm)

# LEMMA, for to, so for full too. The lane 1 + i has the piece i of k pieces of the class c from the page p on, and top is in it. A full old space moves there and back, so u is no more than half of the piece
def tops(+i: Nat, +p: U32, +k: U32, +c: U32, +cl: Mn.Class(c), +ik: Gc.Le(1n+i, U32.to_nat(k)), +pm: Gc.Le(Nat.add(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(k), N.Piece.pages(c)), U32.to_nat(p))), U32.to_nat(65535)), +top: Nat, +u: Nat, +x: Nat,
  +ht: Gc.Le(top, Mn.W(Nat.add(N.Piece.pages(c), En.Page(i, p, c)))), +hu: Gc.Le(Nat.add(u, u), Mn.W(N.Piece.pages(c))), +xs: Spread(c, x)) -> Mn.Near(Nat.add(Nat.add(top, Nat.add(u, u)), x)):
  +e = Nat.add(N.Piece.pages(c), En.Page(i, p, c))
  +s = N.Spare.pages(c)
  %Equal.sym(Nat, Nat.add(Nat.add(top, Nat.add(u, u)), x), Nat.add(top, Nat.add(Nat.add(u, u), x)), K.add.assoc(top, Nat.add(u, u), x)) : Mn.Near(_)
  K.le.trans(Nat.add(top, Nat.add(Nat.add(u, u), x)), Mn.W(Nat.add(e, s)), Mn.T(13n, U32.to_nat(65535)),
    (%Equal.sym(Nat, Mn.W(Nat.add(e, s)), Nat.add(Mn.W(e), Mn.W(s)), Mn.words.add(e, s)) : Gc.Le(Nat.add(top, Nat.add(Nat.add(u, u), x)), _); L.le.both(top, Mn.W(e), Nat.add(Nat.add(u, u), x), Mn.W(s), ht, spread(c, u, x, hu, two(c, cl), xs))),
    Mn.whole.near(Nat.add(e, s), ends(i, p, k, c, ik, pm)))
