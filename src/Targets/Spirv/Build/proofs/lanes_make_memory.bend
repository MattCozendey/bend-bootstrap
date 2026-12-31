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
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as Wr2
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
      (K.le.trans(4n, lo, a, l4, l), real.cells(rest, lo, hi, l4, t))

def real.pieces(n: Nat, +b: Nat, +p: Nat, +l4: Gc.Le(4n, b)) -> N.Places.real(Fr.Pieces(n, b, p)):
  match n:
    case 0n:
      Unit{}
    case 1n+m:
      (l4, real.pieces(m, Nat.add(p, b), p, K.le.trans(4n, b, Nat.add(p, b), l4, K.le.right(p, b))))

def real.con(+a: Nat, +n: Nat, +xs: H.Spots(), +ys: H.Spots(), c: Gc.Le(4n, a), h: Gc.And(N.Places.real(xs), N.Places.real(ys))) -> Gc.And(N.Places.real(Con{Gc.Spot{a, n}, xs}), N.Places.real(ys)):
  match h:
    case (p, q):
      ((c, p), q)

def real.split(xs: H.Spots(), +ys: H.Spots(), h: N.Places.real(Ap.app(xs, ys))) -> Gc.And(N.Places.real(xs), N.Places.real(ys)):
  match xs h:
    case Nil{} g:
      (Unit{}, g)
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{c, t}:
      real.con(a, n, rest, ys, c, real.split(rest, ys, t))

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

# The places after the pieces came
# --------------------------------
#
# In pages: the pieces start at the page p, there are n of them with pp pages, the nursery has np pages, and the program uses p2 pages. q: the pages that the host gave

def Vn(+p: Nat, +n: Nat, +pp: Nat) -> Nat:
  Mn.Next(n, pp, p)

def Bare(+k: Nat, +base: Nat, +v: Nat, +np: Nat, +p2: Nat, +next: Nt.Wd) -> S.Space:
  Sh.Space.empty(k, Mn.W(v), Nat.sub(Mn.W(Nat.add(np, v)), 64n), base, Mn.W(Nat.add(np, v)), Mn.W(p2), next)

def words.le(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Mn.W(a), Mn.W(b)):
  %Equal.sym(Nat, Mn.W(a), Mn.T(13n, a), Fm.mul.times2(13n, a)) : Gc.Le(_, Mn.W(b))
  %Equal.sym(Nat, Mn.W(b), Mn.T(13n, b), Fm.mul.times2(13n, b)) : Gc.Le(Mn.T(13n, a), _)
  Dou.times2.le(13n, a, b, h)

def base.is(+base: Nat, +w4: Gc.Le(4n, Nat.sub(base, S.Watch.words()))) -> Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base):
  %K.add.comm(Nat.sub(base, S.Watch.words()), S.Watch.words()) : Gc.Le(_, base)
  Ae.sub.le(base, S.Watch.words(), K.le.trans(1n, 4n, Nat.sub(base, S.Watch.words()), {==}, w4))

# the three places of the lane end before the word x
def spans.within(+k: Nat, +base: Nat, +v: Nat, +np: Nat, +p2: Nat, +next: Nt.Wd, +x: Nat, +w4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +bx: Gc.Le(base, x), +qp: Gc.Le(Mn.W(Nat.add(np, v)), Mn.W(p2)), +px: Gc.Le(Mn.W(p2), x), +s64: Gc.Le(64n, Mn.W(Nat.add(np, v)))) -> Ap.Within(S.Spaces.spans([S.Lane{0n, Bare(k, base, v, np, p2, next)}], Tu.layout()), 0n, x):
  +w = Mn.W(Nat.add(np, v))
  +e = {K.le.sub(64n, w, s64) : {Nat.add(64n, Nat.sub(w, 64n)) == w : Nat}}
  +vq = {words.le(v, Nat.add(np, v), K.le.right(np, v)) : Gc.Le(Mn.W(v), w)}
  ((K.le.of_zero(Nat.sub(base, S.Watch.words())), K.le.trans(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, x, base.is(base, w4), bx)),
    ((K.le.of_zero(Mn.W(v)), (%Equal.sym(Nat, Nat.add(64n, Nat.sub(w, 64n)), w, e) : Gc.Le(Nat.add(Nat.sub(_, Mn.W(v)), Mn.W(v)), x); K.le.trans(Nat.add(Nat.sub(w, Mn.W(v)), Mn.W(v)), w, x, Sh.sub.end(Mn.W(v), w, vq), K.le.trans(w, Mn.W(p2), x, qp, px)))),
      ((K.le.of_zero(w), K.le.trans(Nat.add(Nat.sub(Mn.W(p2), w), w), Mn.W(p2), x, Sh.sub.end(w, Mn.W(p2), qp), px)), Unit{})))

def Held(+hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots()) -> S.Space:
  Ck.Before(hp, lim, base, old, hp, from, to, top, full, end, next, olds)

# LEMMA: all places are there
def places(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +olds: H.Spots(), +old: Nat, +top: Nat, +mark: Nat, +k: Nat, +base: Nat, +p: Nat, +n: Nat, +pp: Nat, +np: Nat, +p2: Nat, +next: Nt.Wd, +q: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +s0: S.Space,
  +sz: {Wr2.Size(cs, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, +so: {Wr2.Size(bs, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, +lq: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, was: N.Cells.real(Tu.layout(), bs, S.Cells{m, shown, notes, [S.Lane{0n, s0}]}),
  +ag: Gc.Spots.aged(olds, old, top, mark), +w4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +bo: Gc.Le(base, old), +tp: Gc.Le(top, Mn.W(p)), +l1: Gc.Le(1n, pp), +qp: Gc.Le(Mn.W(Nat.add(np, Vn(p, n, pp))), Mn.W(p2)), +pq: Gc.Le(p2, q), +s64: Gc.Le(64n, Mn.W(Nat.add(np, Vn(p, n, pp))))) ->
    N.Cells.real(Tu.layout(), cs, S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes), [S.Lane{0n, Bare(k, base, Vn(p, n, pp), np, p2, next)}]}):
  (+ra, (+x, (+ex, +wi))) = was
  +v = Vn(p, n, pp)
  +w = Mn.W(Nat.add(np, v))
  +hi = Mn.W(q)
  +ps = {S.Spaces.spans([S.Lane{0n, s0}], Tu.layout()) : H.Spots()}
  +wq = {(%half.size(q, lq) : Ap.Within(Ap.app(shown, Ap.app(notes, ps)), 0n, _); %K.some.inj(U32, x, U32.mul(U32.from_nat(q), 16384), Equal.trans(Maybe<&2, U32>, Some{x}, Wr2.Size(bs, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Equal.sym(Maybe<&2, U32>, Wr2.Size(bs, 1), Some{x}, ex), so)) : Ap.Within(Ap.app(shown, Ap.app(notes, ps)), 0n, U32.to_nat(U32.shrn(_, 1n))); wi) : Ap.Within(Ap.app(shown, Ap.app(notes, ps)), 0n, hi)}
  +r1 = {real.split(shown, Ap.app(notes, ps), ra) : Gc.And(N.Places.real(shown), N.Places.real(Ap.app(notes, ps)))}
  +r2 = {real.split(notes, ps, L.snd(N.Places.real(shown), N.Places.real(Ap.app(notes, ps)), r1)) : Gc.And(N.Places.real(notes), N.Places.real(ps))}
  +rs = {L.fst(N.Places.real(shown), N.Places.real(Ap.app(notes, ps)), r1) : N.Places.real(shown)}
  +rn = {L.fst(N.Places.real(notes), N.Places.real(ps), r2) : N.Places.real(notes)}
  +w1 = {within.split(shown, Ap.app(notes, ps), 0n, hi, wq) : Gc.And(Ap.Within(shown, 0n, hi), Ap.Within(Ap.app(notes, ps), 0n, hi))}
  +w2 = {within.split(notes, ps, 0n, hi, L.snd(Ap.Within(shown, 0n, hi), Ap.Within(Ap.app(notes, ps), 0n, hi), w1)) : Gc.And(Ap.Within(notes, 0n, hi), Ap.Within(ps, 0n, hi))}
  +b4 = {K.le.trans(4n, Nat.sub(base, S.Watch.words()), base, w4, K.sub.le(base, S.Watch.words())) : Gc.Le(4n, base)}
  +o4 = {K.le.trans(4n, base, old, b4, bo) : Gc.Le(4n, old)}
  +ot = {Ap.aged.le(olds, old, top, mark, ag) : Gc.Le(old, top)}
  +p4 = {K.le.trans(4n, old, Mn.W(p), o4, K.le.trans(old, top, Mn.W(p), ot, tp)) : Gc.Le(4n, Mn.W(p))}
  +pv = {words.le(p, v, K.le.right(Nat.mul(n, pp), p)) : Gc.Le(Mn.W(p), Mn.W(v))}
  +vw = {words.le(v, Nat.add(np, v), K.le.right(np, v)) : Gc.Le(Mn.W(v), w)}
  +ph = {words.le(p2, q, pq) : Gc.Le(Mn.W(p2), hi)}
  +wh = {K.le.trans(w, Mn.W(p2), hi, qp, ph) : Gc.Le(w, hi)}
  +vh = {K.le.trans(Mn.W(v), w, hi, vw, wh) : Gc.Le(Mn.W(v), hi)}
  +th = {K.le.trans(top, Mn.W(p), hi, tp, K.le.trans(Mn.W(p), Mn.W(v), hi, pv, vh)) : Gc.Le(top, hi)}
  +cw = {Sh.cells.within(olds, old, top, Ap.aged.within(olds, old, top, mark, ag)) : Ap.Within(H.Spots.cells(olds), old, top)}
  +pw = {(%Mn.end.is(n, pp, p) : Ap.Within(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), Mn.W(p), _); Fr.pieces.within(n, Mn.W(p), Mn.W(pp))) : Ap.Within(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), Mn.W(p), Mn.W(v))}
  (real.app(Ap.app(H.Spots.cells(olds), shown), Ap.app(Ap.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes), S.Spaces.spans([S.Lane{0n, Bare(k, base, v, np, p2, next)}], Tu.layout())), real.app(H.Spots.cells(olds), shown, real.cells(olds, old, top, o4, Ap.aged.within(olds, old, top, mark, ag)), rs),
      real.app(Ap.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes), S.Spaces.spans([S.Lane{0n, Bare(k, base, v, np, p2, next)}], Tu.layout()), real.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes, real.pieces(n, Mn.W(p), Mn.W(pp), p4), rn), (w4, (K.le.trans(4n, Mn.W(p), Mn.W(v), p4, pv), (K.le.trans(4n, Mn.W(v), w, K.le.trans(4n, Mn.W(p), Mn.W(v), p4, pv), vw), Unit{}))))),
    (U32.mul(U32.from_nat(q), 16384), (sz, (%Equal.sym(Nat, U32.to_nat(U32.shrn(U32.mul(U32.from_nat(q), 16384), 1n)), hi, half.size(q, lq)) : Ap.Within(Ap.app(Ap.app(H.Spots.cells(olds), shown), Ap.app(Ap.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes), S.Spaces.spans([S.Lane{0n, Bare(k, base, v, np, p2, next)}], Tu.layout()))), 0n, _);
      within.app(Ap.app(H.Spots.cells(olds), shown), Ap.app(Ap.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes), S.Spaces.spans([S.Lane{0n, Bare(k, base, v, np, p2, next)}], Tu.layout())), 0n, hi,
        within.app(H.Spots.cells(olds), shown, 0n, hi, widen(H.Spots.cells(olds), old, top, hi, th, cw), L.fst(Ap.Within(shown, 0n, hi), Ap.Within(Ap.app(notes, ps), 0n, hi), w1)),
        within.app(Ap.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes), S.Spaces.spans([S.Lane{0n, Bare(k, base, v, np, p2, next)}], Tu.layout()), 0n, hi,
          within.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes, 0n, hi, widen(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), Mn.W(p), Mn.W(v), hi, vh, pw), L.fst(Ap.Within(notes, 0n, hi), Ap.Within(ps, 0n, hi), w2)),
          spans.within(k, base, v, np, p2, next, hi, w4, K.le.trans(base, old, hi, bo, K.le.trans(old, top, hi, ot, th)), qp, ph, s64)))))))

# what nobody else has, but for the lane: its nursery
def Spans3(+hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat) -> H.Spots():
  [Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}, Gc.Spot{hp, Nat.sub(Nat.add(64n, lim), hp)}, Gc.Spot{old, Nat.sub(end, old)}]

def own.shown(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, h: P.Free(Spans3(hp, lim, base, old, end), y, shown, notes, ss, 0n)) -> Hp.Spots.apart(shown, hp, Nat.sub(Nat.add(64n, lim), hp)):
  ((_, (a, _)), _) = h
  a

def own.notes(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, h: P.Free(Spans3(hp, lim, base, old, end), y, shown, notes, ss, 0n)) -> Hp.Spots.apart(notes, hp, Nat.sub(Nat.add(64n, lim), hp)):
  (_, ((_, (a, _)), _)) = h
  a

# LEMMA: the nursery of the checkpoint is a hole. j: how many words the lane says
def hole(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +mark: Nat, +p: Nat, +n: Nat, +pp: Nat, +j: Nat, +fine: S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}),
  +ag: Gc.Spots.aged(olds, old, top, mark), +tp: Gc.Le(top, Mn.W(p)), +no: Gc.Le(Nat.add(64n, lim), old), +jn: Gc.Le(Nat.add(j, hp), Nat.add(64n, lim))) -> Hp.Spots.apart(Ap.app(Ap.app(H.Spots.cells(olds), shown), Ap.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes)), hp, j):
  +y = Tu.layout()
  +s = Held(hp, lim, base, old, from, to, top, full, end, next, olds)
  +ss = {[S.Lane{0n, s}] : List<&2, S.Lane>}
  +n0 = Nat.sub(Nat.add(64n, lim), hp)
  +fr = {P.free.own(y, m, shown, notes, ss, 0n, s, {==}, fine) : P.Free(S.Space.spans(y, s), y, shown, notes, ss, 0n)}
  +jh = {K.le.trans(Nat.add(j, hp), Nat.add(64n, lim), old, jn, no) : Gc.Le(Nat.add(j, hp), old)}
  +ot = {Ap.aged.le(olds, old, top, mark, ag) : Gc.Le(old, top)}
  +jp = {K.le.trans(Nat.add(j, hp), old, Mn.W(p), jh, K.le.trans(old, top, Mn.W(p), ot, tp)) : Gc.Le(Nat.add(j, hp), Mn.W(p))}
  +hn = {K.le.trans(hp, Nat.add(j, hp), Nat.add(64n, lim), K.le.right(j, hp), jn) : Gc.Le(hp, Nat.add(64n, lim))}
  +jl = {Li.le([j, hp, n0, lim], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.a{Li.E.k{64n}, Li.E.v{3n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}], Li.E.v{0n}, Li.E.v{2n}, (jn, ((%Equal.sym(Nat, Nat.add(hp, n0), Nat.add(64n, lim), K.le.sub(hp, Nat.add(64n, lim), hn)) : Gc.Le(Nat.add(64n, lim), _); K.le.refl(Nat.add(64n, lim))), Unit{})), {==}) : Gc.Le(j, n0)}
  P.apart.join(Ap.app(H.Spots.cells(olds), shown), Ap.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes), hp, j,
    P.apart.join(H.Spots.cells(olds), shown, hp, j, behind.apart(H.Spots.cells(olds), old, top, hp, j, jh, Sh.cells.within(olds, old, top, Ap.aged.within(olds, old, top, mark, ag))), less(shown, hp, n0, j, jl, own.shown(y, shown, notes, ss, hp, lim, base, old, end, fr))),
    P.apart.join(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes, hp, j, behind.apart(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), Mn.W(p), Fr.Pieces.end(n, Mn.W(p), Mn.W(pp)), hp, j, jp, Fr.pieces.within(n, Mn.W(p), Mn.W(pp))), less(notes, hp, n0, j, jl, own.notes(y, shown, notes, ss, hp, lim, base, old, end, fr))))
