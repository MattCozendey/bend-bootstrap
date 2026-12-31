# The pages that a lane says of its piece
# ========================================
#
# Report counts the pages from the start of the piece to the old space of the lane, from the word 42 and from where the lane thinks that its piece starts. When the lane reads the word of the pieces that the state means,
# they are at most those of a piece, and the old space is behind so many pages. A lane that has not used its piece in this epoch says 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/proofs/up.bend as Up
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/floats/digits.bend as Dg
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as Aa
import ./lanes_main.bend as M
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_memory.bend as Me
import ./lanes_make_common.bend as Mc
import ./lanes_report.bend as Lr
import ./lanes_end_ids.bend as Id
import ./lanes_end_piece.bend as Pi

# The old space is in the memory
# ------------------------------

def in.pick(b: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +hi: Nat, +s0: S.Space, +s: S.Space, e: Ap.Next(rest, l, s0, s, b), a: Ap.Within(S.Space.spans(y, s0), 0n, hi), ih: Ap.Of(rest, l, s) -> Ap.Within(S.Space.spans(y, s), 0n, hi)) -> Ap.Within(S.Space.spans(y, s), 0n, hi):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Ap.Within(S.Space.spans(y, _), 0n, hi)
      a
    case False{}:
      ih(e)

def in.of(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +hi: Nat, +s: S.Space, e: Ap.Of(ss, l, s), h: Ap.Within(S.Spaces.spans(ss, y), 0n, hi)) -> Ap.Within(S.Space.spans(y, s), 0n, hi):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Ap.Within(S.Space.spans(y, s), 0n, hi), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      +r = {Me.within.split(S.Space.spans(y, s0), S.Spaces.spans(rest, y), 0n, hi, h) : Gc.And(Ap.Within(S.Space.spans(y, s0), 0n, hi), Ap.Within(S.Spaces.spans(rest, y), 0n, hi))}
      in.pick(Nat.is_eq(k, l), rest, y, l, hi, s0, s, e, K.p2.fst(Ap.Within(S.Space.spans(y, s0), 0n, hi), Ap.Within(S.Spaces.spans(rest, y), 0n, hi), r), e0 => in.of(rest, y, l, hi, s, e0, K.p2.snd(Ap.Within(S.Space.spans(y, s0), 0n, hi), Ap.Within(S.Spaces.spans(rest, y), 0n, hi), r)))

# the old space of s is from lo to hi
def old.in(+y: Rt.Layout, s: S.Space, +lo: Nat, +hi: Nat, h: Ap.Within(S.Space.spans(y, s), lo, hi)) -> Gc.And(Gc.Le(lo, N.Space.old(s)), Gc.Le(N.Space.old(s), hi)):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, _} Tuple{_, Tuple{_, Tuple{Tuple{a, b}, _}}}:
      (a, K.le.trans(old, Nat.add(Nat.sub(Gc.Regs.end(r), old), old), hi, K.le.right(Nat.sub(Gc.Regs.end(r), old), old), b))

def old.near.at(+n: U32, +pg: Up.Paged(n), +o: Nat, h: Gc.And(Gc.Le(0n, o), Gc.Le(o, U32.to_nat(U32.shrn(n, 1n))))) -> Mn.Near(o):
  match h:
    case (_, b):
      K.le.trans(o, U32.to_nat(U32.shrn(n, 1n)), Mn.T(13n, U32.to_nat(65535)), b, Id.half.pages(n, pg))

def old.near(+y: Rt.Layout, +bs: Mm.Buffers, c: S.Cells, +l: Nat, +s: S.Space, w: M.Whole(bs, 1), h: N.Cells.real(y, bs, c), e: Ap.Of(N.Cells.lanes(c), l, s)) -> Mn.Near(N.Space.old(s)):
  match c w h e:
    case S.Cells{+m, +shown, +notes, +ss} Tuple{+n, Tuple{+a, +pg}} Tuple{_, Tuple{+p, Tuple{b, +wi}}} e:
      +hi = {U32.to_nat(U32.shrn(n, 1n)) : Nat}
      +sp = {S.Spaces.spans(ss, y) : Id.Spots()}
      +w0 = {(%Equal.sym(U32, n, p, Id.size.one(bs, n, p, a, b)) : Ap.Within(Ap.app(shown, Ap.app(notes, sp)), 0n, U32.to_nat(U32.shrn(_, 1n))); wi) : Ap.Within(Ap.app(shown, Ap.app(notes, sp)), 0n, hi)}
      +w1 = {K.p2.snd(Ap.Within(shown, 0n, hi), Ap.Within(Ap.app(notes, sp), 0n, hi), Me.within.split(shown, Ap.app(notes, sp), 0n, hi, w0)) : Ap.Within(Ap.app(notes, sp), 0n, hi)}
      old.near.at(n, pg, N.Space.old(s), old.in(y, s, 0n, hi, in.of(ss, y, l, hi, s, e, K.p2.snd(Ap.Within(notes, 0n, hi), Ap.Within(sp, 0n, hi), Me.within.split(notes, sp, 0n, hi, w1)))))

# How many pages
# --------------

def cancel(w: Nat, +a: Nat, +b: Nat, h: Gc.Le(Nat.add(w, a), Nat.add(w, b))) -> Gc.Le(a, b):
  match w:
    case 0n:
      h
    case 1n+p:
      cancel(p, a, b, h)

def pages.mono(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Mn.Pages(a), Mn.Pages(b)):
  +c = U32.to_nat(65535)
  +x = {Mn.T(3n, a) : Nat}
  +z = {Mn.T(3n, b) : Nat}
  Dg.halved.mono(16n, Nat.add(x, c), Nat.add(z, c), (%Equal.sym(Nat, Nat.add(x, c), Nat.add(c, x), K.add.comm(x, c)) : Gc.Le(_, Nat.add(z, c)); %Equal.sym(Nat, Nat.add(z, c), Nat.add(c, z), K.add.comm(z, c)) : Gc.Le(Nat.add(c, x), _); K.le.mono(c, x, z, Dou.times2.le(3n, a, b, h))))

# the pages from the page a on, up to the word o
def Count(+o: U32, +lo: U32) -> U32:
  O.Right(U32.add(U32.sub(o, lo), 65535), 16n)

def Counts(+o: Nat, +a: Nat, +g: Nat, +q: U32) -> Data:
  Gc.And(Gc.Le(U32.to_nat(q), g), Gc.Le(o, Nat.add(Mn.W(U32.to_nat(q)), Mn.W(a))))

def less(+t: Nat, +g: Nat, +h: Gc.Le(t, Mn.W(g))) -> Gc.Le(Mn.Pages(t), g):
  %Mn.whole(g) : Gc.Le(Mn.Pages(t), _)
  pages.mono(t, Mn.W(g), h)

def past(+o: Nat, +a: Nat, +t: Nat, +e: {Nat.add(Mn.W(a), t) == o : Nat}, +n: Mn.Near(t)) -> Gc.Le(o, Nat.add(Mn.W(Mn.Pages(t)), Mn.W(a))):
  %e : Gc.Le(_, Nat.add(Mn.W(Mn.Pages(t)), Mn.W(a)))
  %K.add.comm(Mn.W(a), Mn.W(Mn.Pages(t))) : Gc.Le(Nat.add(Mn.W(a), t), _)
  K.le.mono(Mn.W(a), t, Mn.W(Mn.Pages(t)), Mc.top.word(t, n))

def count(+o: Nat, +a: Nat, +g: Nat, +n: Mn.Near(o), +l: Gc.Le(Mn.W(a), o), +h: Gc.Le(o, Nat.add(Mn.W(g), Mn.W(a)))) -> Counts(o, a, g, Count(S.Bytes(o), O.Left(Gr.U(a), 16n))):
  +w = {Mn.W(a) : Nat}
  +t = {Nat.sub(o, w) : Nat}
  +e = {K.le.sub(w, o, l) : {Nat.add(w, t) == o : Nat}}
  +nt = {K.le.trans(t, o, Mn.T(13n, U32.to_nat(65535)), K.sub.le(o, w), n) : Mn.Near(t)}
  +p = {Mn.Pages(t) : Nat}
  +lt = {less(t, g, cancel(w, t, Mn.W(g), (%Equal.sym(Nat, Nat.add(w, t), o, e) : Gc.Le(_, Nat.add(w, Mn.W(g))); %K.add.comm(Mn.W(g), w) : Gc.Le(o, _); h))) : Gc.Le(p, g)}
  +en = {Mn.small.to(p, Mn.pages.most(t, nt)) : {U32.to_nat(Gr.U(p)) == p : Nat}}
  +eq = {(%Mn.page(a) : {Count(S.Bytes(o), _) == Gr.U(p) : U32}; %e : {Count(S.Bytes(_), S.Bytes(w)) == Gr.U(p) : U32}; %Mn.bytes.add(t, w) : {Count(_, S.Bytes(w)) == Gr.U(p) : U32};
    %Equal.sym(U32, U32.sub(U32.add(S.Bytes(t), S.Bytes(w)), S.Bytes(w)), S.Bytes(t), Gr.forth(S.Bytes(t), S.Bytes(w))) : {O.Right(U32.add(_, 65535), 16n) == Gr.U(p) : U32}; Mn.up(t, nt)) : {Count(S.Bytes(o), O.Left(Gr.U(a), 16n)) == Gr.U(p) : U32}}
  %Equal.sym(U32, Count(S.Bytes(o), O.Left(Gr.U(a), 16n)), Gr.U(p), eq) : Counts(o, a, g, _)
  ((%Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, en) : Gc.Le(_, g); lt), (%Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, en) : Gc.Le(o, Nat.add(Mn.W(_), Mn.W(a))); past(o, a, t, e, nt)))

# Where the piece starts
# ----------------------

# what Group.decide computes for the lane 1 + i from the word x of the pieces
def Lo.of(+x: U32, +i: Nat) -> U32:
  O.Left(U32.add(U32.and(x, 65535), U32.mul(Gr.U(i), O.Right(64, U32.to_nat(U32.and(O.Right(x, 24n), 31))))), 16n)

def Page(+i: Nat, +p: U32, +c: U32) -> Nat:
  Nat.add(U32.to_nat(p), Nat.mul(i, N.Piece.pages(c)))

def piece.of(m: Nat, h: Gc.Le(m, 3n)) -> Gc.And({O.Right(64, U32.to_nat(U32.and(Gr.U(m), 31))) == Gr.U(N.Piece.pages(Gr.U(m))) : U32}, Gc.Le(N.Piece.pages(Gr.U(m)), 64n)):
  match m h:
    case 0n _:
      ({==}, {==})
    case 1n _:
      ({==}, {==})
    case 2n _:
      ({==}, {==})
    case 3n _:
      ({==}, {==})
    case 4n+(+m) h:
      K.ff(Gc.And({O.Right(64, U32.to_nat(U32.and(Gr.U(4n+m), 31))) == Gr.U(N.Piece.pages(Gr.U(4n+m))) : U32}, Gc.Le(N.Piece.pages(Gr.U(4n+m)), 64n)), h)

def piece(+c: U32, +h: Gc.Le(U32.to_nat(c), 3n)) -> Gc.And({O.Right(64, U32.to_nat(U32.and(c, 31))) == Gr.U(N.Piece.pages(c)) : U32}, Gc.Le(N.Piece.pages(c), 64n)):
  %Ar.as.nat(c) : Gc.And({O.Right(64, U32.to_nat(U32.and(_, 31))) == Gr.U(N.Piece.pages(_)) : U32}, Gc.Le(N.Piece.pages(_), 64n))
  piece.of(U32.to_nat(c), h)

def lo.of(+x: U32, +i: Nat, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(i, 448n), +hc: {O.Right(64, U32.to_nat(U32.and(c, 31))) == Gr.U(N.Piece.pages(c)) : U32}, t: Pi.Told(x, p, k, c)) -> {Lo.of(x, i) == O.Left(Gr.U(Page(i, p, c)), 16n) : U32}:
  match t:
    case (+a, (_, +b)):
      +g = {N.Piece.pages(c) : Nat}
      %Equal.sym(U32, U32.and(x, 65535), p, a) : {O.Left(U32.add(_, U32.mul(Gr.U(i), O.Right(64, U32.to_nat(U32.and(O.Right(x, 24n), 31))))), 16n) == O.Left(Gr.U(Page(i, p, c)), 16n) : U32}
      %Equal.sym(U32, O.Right(x, 24n), c, b) : {O.Left(U32.add(p, U32.mul(Gr.U(i), O.Right(64, U32.to_nat(U32.and(_, 31))))), 16n) == O.Left(Gr.U(Page(i, p, c)), 16n) : U32}
      %Equal.sym(U32, O.Right(64, U32.to_nat(U32.and(c, 31))), Gr.U(g), hc) : {O.Left(U32.add(p, U32.mul(Gr.U(i), _)), 16n) == O.Left(Gr.U(Page(i, p, c)), 16n) : U32}
      %Equal.sym(U32, U32.mul(Gr.U(i), Gr.U(g)), Gr.U(Nat.mul(i, g)), P.mul(i, g, hi)) : {O.Left(U32.add(p, _), 16n) == O.Left(Gr.U(Page(i, p, c)), 16n) : U32}
      %Equal.sym(U32, Gr.U(Page(i, p, c)), U32.add(Gr.U(U32.to_nat(p)), Gr.U(Nat.mul(i, g))), Gr.nat(U32.to_nat(p), Nat.mul(i, g))) : {O.Left(U32.add(p, Gr.U(Nat.mul(i, g))), 16n) == O.Left(_, 16n) : U32}
      %Ar.as.nat(p) : {O.Left(U32.add(_, Gr.U(Nat.mul(i, g))), 16n) == O.Left(U32.add(Gr.U(U32.to_nat(p)), Gr.U(Nat.mul(i, g))), 16n) : U32}
      {==}

# What the board says
# -------------------

# as N.Board.pages, for the number q
def Right(+q: U32, +ks: S.Cells, +i: Nat, +p: U32, +c: U32) -> Data:
  Gc.And(Gc.Le(U32.to_nat(q), 64n), Gc.Alt({S.Spaces.of(N.Cells.lanes(ks), 1n+i) == None{} : Maybe<&2, S.Space>}, Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 1n+i) == Some{s} : Maybe<&2, S.Space>},
    Gc.And(Gc.Le(U32.to_nat(q), N.Piece.pages(c)), Gc.Le(N.Space.old(s), Nat.add(Nat.mul(U32.to_nat(q), N.Page.words()), N.Spot.start(N.Piece.spot(i, p, c)))))))))

def right.of(+q: U32, +ks: S.Cells, +i: Nat, +p: U32, +c: U32, +s: S.Space, e: {S.Spaces.of(N.Cells.lanes(ks), 1n+i) == Some{s} : Maybe<&2, S.Space>}, +hg: Gc.Le(N.Piece.pages(c), 64n), h: Counts(N.Space.old(s), Page(i, p, c), N.Piece.pages(c), q)) -> Right(q, ks, i, p, c):
  match h:
    case (+a, b):
      (K.le.trans(U32.to_nat(q), N.Piece.pages(c), 64n, a, hg), Inr{(s, (e, (a, b)))})
