# lanes: the places of the memory after Pieces.make
# =================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Machine/group.bend as G
import ../../Machine/proofs/floats/mul.bend as Fu
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/slot_view.bend as Sw
import ../../tuning.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_fresh.bend as Fr
import ./lanes_areas.bend as Ae
import ./lanes_checkpoint.bend as Ck
import ./lanes_checkpoint_proof.bend as Cp
import ./lanes_make.bend as Mk
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_regs.bend as Mr

# Lists of places
# ---------------

def within.app(xs: H.Spots(), +ys: H.Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(xs, lo, hi), g: Ap.Within(ys, lo, hi)) -> Ap.Within(Ap.app(xs, ys), lo, hi):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{c, t}:
      (c, within.app(rest, ys, lo, hi, t, g))

def within.con(+a: Nat, +n: Nat, +xs: H.Spots(), +ys: H.Spots(), +lo: Nat, +hi: Nat, c: Gc.And(Gc.Le(lo, a), Gc.Le(Nat.add(n, a), hi)), h: Gc.And(Ap.Within(xs, lo, hi), Ap.Within(ys, lo, hi))) -> Gc.And(Ap.Within(Con{Gc.Spot{a, n}, xs}, lo, hi), Ap.Within(ys, lo, hi)):
  match h:
    case (x, y):
      ((c, x), y)

def within.split(xs: H.Spots(), +ys: H.Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(Ap.app(xs, ys), lo, hi)) -> Gc.And(Ap.Within(xs, lo, hi), Ap.Within(ys, lo, hi)):
  match xs h:
    case Nil{} g:
      (Unit{}, g)
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{c, t}:
      within.con(a, n, rest, ys, lo, hi, c, within.split(rest, ys, lo, hi, t))

def real.app(xs: H.Spots(), +ys: H.Spots(), h: N.Places.real(xs), g: N.Places.real(ys)) -> N.Places.real(Ap.app(xs, ys)):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{c, t}:
      (c, real.app(rest, ys, t, g))

def real.cells(ps: H.Spots(), +lo: Nat, +hi: Nat, +l4: Gc.Le(4n, lo), h: Ap.Within(ps, lo, hi)) -> N.Places.real(H.Spots.cells(ps)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t}:
      real.cells(rest, lo, hi, l4, t)
    case Con{Gc.Spot{+a, 1n+(+n)}, rest} Tuple{Tuple{l, _}, t}:
      ((K.le.trans(4n, lo, a, l4, l), K.le.of_zero(n)), real.cells(rest, lo, hi, l4, t))

def real.pieces(n: Nat, +b: Nat, +p: Nat, +l4: Gc.Le(4n, b), +l1: Gc.Le(1n, p)) -> N.Places.real(Fr.Pieces(n, b, p)):
  match n:
    case 0n:
      Unit{}
    case 1n+m:
      ((l4, l1), real.pieces(m, Nat.add(p, b), p, K.le.trans(4n, b, Nat.add(p, b), l4, K.le.right(p, b)), l1))

# between the words lo and hi, whole
def widen(+ps: H.Spots(), +lo: Nat, +hi: Nat, +top: Nat, +le: Gc.Le(hi, top), h: Ap.Within(ps, lo, hi)) -> Ap.Within(ps, 0n, top):
  Sh.within.low(ps, 0n, lo, top, K.le.of_zero(lo), Ap.within.up(ps, lo, hi, top, le, h))

# The pieces are notes
# --------------------

def have.app(xs: H.Spots(), +ys: H.Spots(), +a: Gc.Spot, h: N.Notes.have(xs, a)) -> N.Notes.have(Ap.app(xs, ys), a):
  match xs h:
    case Nil{} e:
      match e:
    case Con{x, _} Inl{e}:
      Inl{e}
    case Con{x, rest} Inr{t}:
      Inr{have.app(rest, ys, a, t)}

def noted.more(k: Nat, +l: Nat, +p: U32, +c: U32, +x: Gc.Spot, +xs: H.Spots(), h: Mk.Pieces.noted(k, l, p, c, xs)) -> Mk.Pieces.noted(k, l, p, c, Con{x, xs}):
  match k h:
    case 0n _:
      Unit{}
    case 1n+j Tuple{a, t}:
      (Inr{a}, noted.more(j, 1n+l, p, c, x, xs, t))

def next.page(+l: Nat, +p: U32, +c: U32) -> {Nat.add(Mk.Piece.words(c), Mn.W(Nat.add(U32.to_nat(p), Nat.mul(l, N.Piece.pages(c))))) == Mn.W(Nat.add(U32.to_nat(p), Nat.mul(1n+l, N.Piece.pages(c)))) : Nat}:
  +pp = N.Piece.pages(c)
  +o = Nat.mul(l, pp)
  +q = U32.to_nat(p)
  %Mn.words.add(pp, Nat.add(q, o)) : {_ == Mn.W(Nat.add(q, Nat.add(pp, o))) : Nat}
  Equal.cong(Nat, Nat, x => Mn.W(x), Nat.add(pp, Nat.add(q, o)), Nat.add(q, Nat.add(pp, o)), Li.eq([pp, q, o], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Unit{}, {==}, {==}))

def noted(k: Nat, +l: Nat, +p: U32, +c: U32, +notes: H.Spots()) -> Mk.Pieces.noted(k, l, p, c, Ap.app(Fr.Pieces(k, Mn.W(Nat.add(U32.to_nat(p), Nat.mul(l, N.Piece.pages(c)))), Mk.Piece.words(c)), notes)):
  match k:
    case 0n:
      Unit{}
    case 1n+(+j):
      +b = Mn.W(Nat.add(U32.to_nat(p), Nat.mul(l, N.Piece.pages(c))))
      +w = Mk.Piece.words(c)
      (Inl{{==}}, noted.more(j, 1n+l, p, c, Gc.Spot{b, w}, Ap.app(Fr.Pieces(j, Nat.add(w, b), w), notes),
        (%Equal.sym(Nat, Nat.add(w, b), Mn.W(Nat.add(U32.to_nat(p), Nat.mul(1n+l, N.Piece.pages(c)))), next.page(l, p, c)) : Mk.Pieces.noted(j, 1n+l, p, c, Ap.app(Fr.Pieces(j, _, w), notes)); noted(j, 1n+l, p, c, notes))))

def noted.first(+k: Nat, +p: U32, +c: U32, +notes: H.Spots()) -> Mk.Pieces.noted(k, 0n, p, c, Ap.app(Fr.Pieces(k, Mk.First.word(p), Mk.Piece.words(c)), notes)):
  %K.add.zero(U32.to_nat(p)) : Mk.Pieces.noted(k, 0n, p, c, Ap.app(Fr.Pieces(k, Mn.W(_), Mk.Piece.words(c)), notes))
  noted(k, 0n, p, c, notes)

# The nursery behind a checkpoint is a hole
# -----------------------------------------

def cells.of(ps: H.Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ps, a, n)) -> Hp.Spots.apart(H.Spots.cells(ps), a, n):
  Sh.cells.apart(ps, a, n, h)

# a place that starts where x does, and is not longer
def less(ls: H.Spots(), +a: Nat, +n: Nat, +j: Nat, +le: Gc.Le(j, n), h: Hp.Spots.apart(ls, a, n)) -> Hp.Spots.apart(ls, a, j):
  match ls h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, +k}, rest} Tuple{Inl{x}, t}:
      (Inl{K.le.trans(Nat.add(j, a), Nat.add(n, a), b, Li.le([j, a, n], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (le, Unit{}), {==}), x)}, less(rest, a, n, j, le, t))
    case Con{Gc.Spot{+b, +k}, rest} Tuple{Inr{x}, t}:
      (Inr{x}, less(rest, a, n, j, le, t))

# places from hi on are apart from one that ends there
def behind.apart(ps: H.Spots(), +lo: Nat, +hi: Nat, +a: Nat, +n: Nat, +le: Gc.Le(Nat.add(n, a), lo), h: Ap.Within(ps, lo, hi)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, +k}, rest} Tuple{Tuple{l, _}, t}:
      (Inl{K.le.trans(Nat.add(n, a), lo, b, le, l)}, behind.apart(rest, lo, hi, a, n, le, t))

# The size of the memory
# ----------------------

def q.most(+q: Nat, +h: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}) -> Gc.Le(q, U32.to_nat(65535)):
  (%Equal.sym(Nat, 1n+U32.to_nat(65535), Mn.T(16n, 1n), Mn.most()) : Gc.Le(1n+q, _); K.lt.le(q, Mn.T(16n, 1n), h))

def half.size(+q: Nat, +h: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}) -> {U32.to_nat(U32.shrn(U32.mul(U32.from_nat(q), 16384), 1n)) == Mn.W(q) : Nat}:
  +f16 = {Wr.lt.fits.of(Nm.n16(), q, K.lt.le(q, Mn.T(16n, 1n), h)) : {Nu.fits(Nm.n16(), q) == True{} : Bool}}
  +f = {Nu.fits.le(Nm.n32(), Mn.T(14n, q), Mn.T(16n, q), (%Mn.twice.up(14n, 2n, q) : Gc.Le(Mn.T(14n, q), _); Dou.times2.le(14n, q, Mn.T(2n, q), K.le.trans(q, Nat.double(q), Nat.double(Nat.double(q)), Ar.le.double(q), Ar.le.double(Nat.double(q))))), Dou.fits.times2(16n, Nm.n16(), q, f16)) : Mn.Fits(Mn.T(14n, q))}
  +w = Mn.W(q)
  %Equal.sym(U32, U32.mul(U32.from_nat(q), 16384), Gr.U(Mn.T(14n, q)), Fm.u32.mul.page(q, f16)) : {U32.to_nat(U32.shrn(_, 1n)) == w : Nat}
  %Nu.u32.from(Mn.T(14n, q)) : {U32.to_nat(U32.shrn(_, 1n)) == w : Nat}
  %Equal.sym(U32, U32.shrn(U32.from_nat(Mn.T(14n, q)), 1n), U32.from_nat(Q.halved(1n, Mn.T(14n, q))), U321.shrn(1n, Mn.T(14n, q), f)) : {U32.to_nat(_) == w : Nat}
  %Q.times2.out(13n, q) : {U32.to_nat(U32.from_nat(Q.half(_))) == w : Nat}
  %Equal.sym(Nat, Q.half(Nat.double(Mn.T(13n, q))), Mn.T(13n, q), Sw.half.double(Mn.T(13n, q))) : {U32.to_nat(U32.from_nat(_)) == w : Nat}
  %Fm.mul.times2(13n, q) : {U32.to_nat(U32.from_nat(_)) == w : Nat}
  U321.to.from(w, Nu.fits.le(Nm.n32(), w, Nat.add(Mn.T(3n, w), U32.to_nat(65535)), K.le.trans(w, Mn.T(3n, w), Nat.add(Mn.T(3n, w), U32.to_nat(65535)), K.le.trans(w, Nat.double(w), Mn.T(3n, w), Ar.le.double(w), K.le.trans(Nat.double(w), Nat.double(Nat.double(w)), Mn.T(3n, w), Ar.le.double(Nat.double(w)), Ar.le.double(Nat.double(Nat.double(w))))), K.le.add(Mn.T(3n, w), U32.to_nat(65535))), Mn.near.fits(w, Mn.whole.near(q, q.most(q, h)))))
