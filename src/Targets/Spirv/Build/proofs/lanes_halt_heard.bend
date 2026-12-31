# What the first lane hears of the pieces is what the others have used
# ====================================================================
#
# At the start of a dispatch the first lane adds the pages that the boards of the last one show (Pages of ../../Machine/proofs/board_text.bend), and Owner.start of ../../Machine/group.bend keeps the sum in its slice. Here: this is
# Hears of lanes_halt_text.bend, which Halt counts with. A lane was away, and has said too little: then all pages of the pieces count.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/floats/mul.bend as Fu
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_boards.bend as Bd
import ./lanes_make_numbers.bend as Mn
import ./lanes_halt_pieces.bend as Hq
import ./lanes_halt_numbers.bend as Hn
import ./lanes_halt_text.bend as Ht

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

def Xs() -> Data:
  List<&2, U32>

# What is known of the lanes
# --------------------------

# the pages that a board shows
def Field(+x: U32) -> U32:
  U32.and(U32.shrn(x, 5n), 2047)

# the piece of the lane 1 + l: it is a note and the lane has no memory, or it ends the memory of the lane, whose old space is in it
def Held(+rest: Lanes(), +notes: Spots(), +p: U32, +c: U32, +l: Nat) -> Data:
  Gc.Alt(Gc.And({S.Spaces.of(rest, 1n+l) == None{} : Maybe<&2, S.Space>}, N.Notes.have(notes, N.Piece.spot(l, p, c))),
    Hp.Ex(S.Space, s => Gc.And(Ap.Of(rest, 1n+l, s), Gc.And({N.Space.last(s) == Nat.add(Hq.Long(c), Hq.From(l, p, c)) : Nat}, Gc.Le(N.Space.old(s), Nat.add(Hq.Long(c), Hq.From(l, p, c)))))))

# n pieces, from that of the lane 1 + l on
def Held.all(n: Nat, +rest: Lanes(), +notes: Spots(), +p: U32, +c: U32, +l: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+j:
      Gc.And(Held(rest, notes, p, c, l), Held.all(j, rest, notes, p, c, 1n+l))

# only the first n boards show pages
def Rest.none(n: Nat, xs: Xs()) -> Data:
  match n xs:
    case _ Nil{}:
      Unit
    case 0n Con{+x, more}:
      Gc.And({Field(x) == 0 : U32}, Rest.none(0n, more))
    case 1n+j Con{_, more}:
      Rest.none(j, more)

# the pages of n lanes
def Us(n: Nat, xs: Xs()) -> List<&2, Nat>:
  match n xs:
    case 0n _:
      Nil{}
    case 1n+j Nil{}:
      Con{0n, Us(j, Nil{})}
    case 1n+j Con{+x, more}:
      Con{U32.to_nat(Field(x)), Us(j, more)}

def Whole(n: Nat, +c: U32) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+j:
      Con{N.Piece.pages(c), Whole(j, c)}

# The sums
# --------

def us.count(n: Nat, xs: Xs()) -> {n == List.length(&2, Nat, Us(n, xs)) : Nat}:
  match n xs:
    case 0n _:
      {==}
    case 1n+(+j) Nil{}:
      Equal.cong(Nat, Nat, i => 1n+i, j, List.length(&2, Nat, Us(j, Nil{})), us.count(j, Nil{}))
    case 1n+(+j) Con{_, +more}:
      Equal.cong(Nat, Nat, i => 1n+i, j, List.length(&2, Nat, Us(j, more)), us.count(j, more))

def whole.count(n: Nat, +c: U32) -> {n == List.length(&2, Nat, Whole(n, c)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, i => 1n+i, j, List.length(&2, Nat, Whole(j, c)), whole.count(j, c))

def whole.sum(n: Nat, +c: U32) -> {Nat.mul(n, N.Piece.pages(c)) == Hn.Sum(Whole(n, c)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, i => Nat.add(N.Piece.pages(c), i), Nat.mul(j, N.Piece.pages(c)), Hn.Sum(Whole(j, c)), whole.sum(j, c))

def none.sum(xs: Xs(), +t: U32, h: Rest.none(0n, xs)) -> {Bt.Pages(xs, t) == t : U32}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +more} Tuple{+e, r}:
      %Equal.sym(U32, Field(x), 0, e) : {Bt.Pages(more, U32.add(t, _)) == t : U32}
      %Equal.sym(U32, U32.add(t, 0), t, Gr.zero(t)) : {Bt.Pages(more, _) == t : U32}
      none.sum(more, t, r)

# the sum as the first lane makes it
def sum(n: Nat, xs: Xs(), +t: Nat, +h: Rest.none(n, xs), +le: Gc.Le(n, List.length(&2, U32, xs))) -> {Bt.Pages(xs, Gr.U(t)) == Gr.U(Nat.add(t, Hn.Sum(Us(n, xs)))) : U32}:
  match n xs h le:
    case 0n +xs0 h0 _:
      %Equal.sym(Nat, Nat.add(t, 0n), t, K.add.zero(t)) : {Bt.Pages(xs0, Gr.U(t)) == Gr.U(_) : U32}
      none.sum(xs0, Gr.U(t), h0)
    case 1n+(+j) Nil{} _ e:
      K.ff({Gr.U(t) == Gr.U(Nat.add(t, Hn.Sum(Us(1n+j, Nil{})))) : U32}, e)
    case 1n+(+j) Con{+x, +more} h0 +e:
      +f = U32.to_nat(Field(x))
      +s = Hn.Sum(Us(j, more))
      %Pc.u.to(Field(x)) : {Bt.Pages(more, U32.add(Gr.U(t), _)) == Gr.U(Nat.add(t, Nat.add(f, s))) : U32}
      %Gr.nat(t, f) : {Bt.Pages(more, _) == Gr.U(Nat.add(t, Nat.add(f, s))) : U32}
      %K.add.assoc(t, f, s) : {Bt.Pages(more, Gr.U(Nat.add(t, f))) == Gr.U(_) : U32}
      sum(j, more, Nat.add(t, f), h0, e)

# One lane
# --------

def one.free(+rest: Lanes(), +notes: Spots(), +p: U32, +c: U32, +l: Nat, +u: Nat, +le: Gc.Le(u, N.Piece.pages(c)), +no: {S.Spaces.of(rest, 1n+l) == None{} : Maybe<&2, S.Space>}, h: Held(rest, notes, p, c, l)) -> Hq.Piece.used(rest, notes, p, c, l, u):
  match h:
    case Inl{Tuple{_, g}}:
      (le, Inl{g})
    case Inr{Tuple{+s, Tuple{+o, _}}}:
      K.none.some(S.Space, Hq.Piece.used(rest, notes, p, c, l, u), s, Equal.trans(Maybe<&2, S.Space>, None{}, S.Spaces.of(rest, 1n+l), Some{s}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(rest, 1n+l), None{}, no), o))

# the clause of the state for the lane 1 + l (N.Board.pages of lanes_now.bend, with the epoch in both branches, and no pages for a lane without a piece). n: how many pieces there are
def Told(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +rest: Lanes(), +notes: Spots(), +p: U32, +n: U32, +c: U32, +l: Nat) -> Data:
  Hp.Ex(U32, w => Gc.And(N.Lane.link(bs, two, 1n+l, U32.add(109, U32.mul(5, Me.Bit(b))), w), Gc.Alt(Gc.And(N.Board.epoch(w, U32.sub(e, 1)), {S.Spaces.of(rest, 1n+l) == None{} : Maybe<&2, S.Space>}),
    Gc.And(N.Board.epoch(w, e), Gc.And(Gc.Alt(Gc.Le(1n+l, U32.to_nat(n)), {Field(w) == 0 : U32}), Gc.And(Gc.Le(U32.to_nat(Field(w)), N.Piece.pages(c)), Gc.Alt({S.Spaces.of(rest, 1n+l) == None{} : Maybe<&2, S.Space>}, Hp.Ex(S.Space, s => Gc.And(Ap.Of(rest, 1n+l, s),
      Gc.Le(N.Space.old(s), Nat.add(Hq.Pages(U32.to_nat(Field(w))), Hq.From(l, p, c))))))))))))

# j lanes from 1 + l on
def Told.all(j: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +rest: Lanes(), +notes: Spots(), +p: U32, +n: U32, +c: U32, +l: Nat) -> Data:
  match j:
    case 0n:
      Unit
    case 1n+i:
      Gc.And(Told(bs, two, b, e, rest, notes, p, n, c, l), Told.all(i, bs, two, b, e, rest, notes, p, n, c, 1n+l))

# what the first lane has read of it
def Read(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +x: U32) -> Data:
  Hp.Ex(U32, w => Gc.And(Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), {x == Bt.Counted(w, e) : U32}))

# so it is this
def Says(+x: U32, +rest: Lanes(), +p: U32, +n: U32, +c: U32, +l: Nat) -> Data:
  Gc.And(Gc.Alt(Gc.Le(1n+l, U32.to_nat(n)), {Field(x) == 0 : U32}), Gc.And(Gc.Le(U32.to_nat(Field(x)), N.Piece.pages(c)), Gc.Alt({S.Spaces.of(rest, 1n+l) == None{} : Maybe<&2, S.Space>}, Hp.Ex(S.Space, s => Gc.And(Ap.Of(rest, 1n+l, s),
    Gc.Le(N.Space.old(s), Nat.add(Hq.Pages(U32.to_nat(Field(x))), Hq.From(l, p, c))))))))

def slot.one(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, +y: U32, a: Bt.Slot.is(bs, two, l, i, x), b: Bt.Slot.is(bs, two, l, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Bt.Slot(bs, two, l, i), Some{y}, Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, i), Some{x}, a), b))

def says(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +rest: Lanes(), +notes: Spots(), +p: U32, +n: U32, +c: U32, +l: Nat, +x: U32, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), r: Read(bs, two, b, e, 1n+l, x), t: Told(bs, two, b, e, rest, notes, p, n, c, l)) -> Says(x, rest, p, n, c, l):
  match r t:
    case Tuple{+w, Tuple{+sl, +ex}} Tuple{+w1, Tuple{Tuple{+v, Tuple{+vw, +lk}}, Inl{Tuple{+ep, +no}}}}:
      +ew = {slot.one(bs, two, 1n+l, Bt.Place(b, 0n), w1, w, Sw.link.slot(bs, 1n+l, two, v, Bt.Place(b, 0n), w1, f, vw, (%Bd.place.zero(b) : S.Link.is(v, two, _, w1); lk)), sl) : {w1 == w : U32}}
      +e0 = {Equal.trans(U32, x, Bt.Counted(w, e), 0, ex, Equal.sym(U32, 0, Bt.Counted(w, e), Bd.counted.no(w, e, (%ew : N.Board.epoch(_, U32.sub(e, 1)); ep)))) : {x == 0 : U32}}
      %Equal.sym(U32, x, 0, e0) : Says(_, rest, p, n, c, l)
      (Inr{{==}}, (K.le.of_zero(N.Piece.pages(c)), Inl{no}))
    case Tuple{+w, Tuple{+sl, +ex}} Tuple{+w1, Tuple{Tuple{+v, Tuple{+vw, +lk}}, Inr{Tuple{+ep, +g}}}}:
      +ew = {slot.one(bs, two, 1n+l, Bt.Place(b, 0n), w1, w, Sw.link.slot(bs, 1n+l, two, v, Bt.Place(b, 0n), w1, f, vw, (%Bd.place.zero(b) : S.Link.is(v, two, _, w1); lk)), sl) : {w1 == w : U32}}
      +e1 = {Equal.trans(U32, w1, w, x, ew, Equal.trans(U32, w, Bt.Counted(w, e), x, Bd.counted.yes(w, e, (%ew : N.Board.epoch(_, e); ep)), Equal.sym(U32, x, Bt.Counted(w, e), ex))) : {w1 == x : U32}}
      %e1 : Says(_, rest, p, n, c, l)
      g

def same.space(+rest: Lanes(), +l: Nat, +s: S.Space, +t: S.Space, a: Ap.Of(rest, l, s), b: Ap.Of(rest, l, t)) -> {s == t : S.Space}:
  K.some.inj(S.Space, s, t, Equal.trans(Maybe<&2, S.Space>, Some{s}, S.Spaces.of(rest, l), Some{t}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(rest, l), Some{s}, a), b))

def one.space(+rest: Lanes(), +notes: Spots(), +p: U32, +c: U32, +l: Nat, +u: Nat, +le: Gc.Le(u, N.Piece.pages(c)), +s: S.Space, +o: Ap.Of(rest, 1n+l, s), +ol: Gc.Le(N.Space.old(s), Nat.add(Hq.Pages(u), Hq.From(l, p, c))), h: Held(rest, notes, p, c, l)) -> Hq.Piece.used(rest, notes, p, c, l, u):
  match h:
    case Inl{Tuple{+no, _}}:
      K.none.some(S.Space, Hq.Piece.used(rest, notes, p, c, l, u), s, Equal.trans(Maybe<&2, S.Space>, None{}, S.Spaces.of(rest, 1n+l), Some{s}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(rest, 1n+l), None{}, no), o))
    case Inr{Tuple{+t, Tuple{+o2, Tuple{+la, _}}}}:
      (le, Inr{(s, (o, ((%same.space(rest, 1n+l, t, s, o2, o) : {N.Space.last(_) == Nat.add(Hq.Long(c), Hq.From(l, p, c)) : Nat}; la), ol)))})

def one(+rest: Lanes(), +notes: Spots(), +p: U32, +n: U32, +c: U32, +l: Nat, +x: U32, h: Held(rest, notes, p, c, l), a: Says(x, rest, p, n, c, l)) -> Hq.Piece.used(rest, notes, p, c, l, U32.to_nat(Field(x))):
  match a:
    case Tuple{_, Tuple{+le, Inl{+no}}}:
      one.free(rest, notes, p, c, l, U32.to_nat(Field(x)), le, no, h)
    case Tuple{_, Tuple{+le, Inr{Tuple{+s, Tuple{+o, +ol}}}}}:
      one.space(rest, notes, p, c, l, U32.to_nat(Field(x)), le, s, o, ol, h)

# a lane without a piece
def one.none(+n: U32, +l: Nat, +x: U32, +le: Gc.Le(U32.to_nat(n), l), a: Gc.Alt(Gc.Le(1n+l, U32.to_nat(n)), {Field(x) == 0 : U32})) -> {Field(x) == 0 : U32}:
  match a:
    case Inl{e}:
      K.ff({Field(x) == 0 : U32}, L.le.cycle(l, U32.to_nat(n), e, le))
    case Inr{e}:
      e

# All lanes
# ---------

# xs: what the lanes from 1 + l on show
def All.says(xs: Xs(), +rest: Lanes(), +p: U32, +n: U32, +c: U32, +l: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, more}:
      Gc.And(Says(x, rest, p, n, c, l), All.says(more, rest, p, n, c, 1n+l))

def all.says(xs: Xs(), +j: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +rest: Lanes(), +notes: Spots(), +p: U32, +n: U32, +c: U32, +l: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +le: Gc.Le(List.length(&2, U32, xs), j), sh: Bt.Shown(xs, 1n+l, bs, two, b, e), t: Told.all(j, bs, two, b, e, rest, notes, p, n, c, l)) -> All.says(xs, rest, p, n, c, l):
  match xs j le sh t:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{_, _} 0n h _ _:
      K.ff(All.says(xs, rest, p, n, c, l), h)
    case Con{+x, +more} 1n+(+i) +h Tuple{r, sr} Tuple{t0, tr}:
      (says(bs, two, b, e, rest, notes, p, n, c, l, x, f, r, t0), all.says(more, i, bs, two, b, e, rest, notes, p, n, c, 1n+l, f, h, sr, tr))

def none.at(xs: Xs(), +rest: Lanes(), +p: U32, +n: U32, +c: U32, +l: Nat, +le: Gc.Le(U32.to_nat(n), l), a: All.says(xs, rest, p, n, c, l)) -> Rest.none(0n, xs):
  match xs a:
    case Nil{} _:
      Unit{}
    case Con{+x, +more} Tuple{Tuple{z, _}, r}:
      (one.none(n, l, x, le, z), none.at(more, rest, p, n, c, 1n+l, K.le.trans(U32.to_nat(n), l, 1n+l, le, L.le.up(1n, l)), r))

# j lanes of the n have their turn here yet
def none.of(j: Nat, xs: Xs(), +rest: Lanes(), +p: U32, +n: U32, +c: U32, +l: Nat, +en: {U32.to_nat(n) == Nat.add(l, j) : Nat}, a: All.says(xs, rest, p, n, c, l)) -> Rest.none(j, xs):
  match j xs a:
    case _ Nil{} _:
      Unit{}
    case 0n Con{+x, +more} +a0:
      none.at(Con{x, more}, rest, p, n, c, l, L.le.eq(U32.to_nat(n), l, Equal.trans(Nat, U32.to_nat(n), Nat.add(l, 0n), l, en, K.add.zero(l))), a0)
    case 1n+(+i) Con{_, +more} Tuple{_, r}:
      none.of(i, more, rest, p, n, c, 1n+l, Equal.trans(Nat, U32.to_nat(n), Nat.add(l, 1n+i), Nat.add(1n+l, i), en, K.add.succ(l, i)), r)

def used.of(j: Nat, xs: Xs(), +rest: Lanes(), +notes: Spots(), +p: U32, +n: U32, +c: U32, +l: Nat, +le: Gc.Le(j, List.length(&2, U32, xs)), a: All.says(xs, rest, p, n, c, l), h: Held.all(j, rest, notes, p, c, l)) -> Hq.Pieces.used(Us(j, xs), rest, notes, p, c, l):
  match j xs le a h:
    case 0n _ _ _ _:
      Unit{}
    case 1n+(+i) Nil{} e _ _:
      K.ff(Hq.Pieces.used(Us(1n+i, Nil{}), rest, notes, p, c, l), e)
    case 1n+(+i) Con{+x, +more} +e Tuple{a0, ar} Tuple{h0, hr}:
      (one(rest, notes, p, n, c, l, x, h0, a0), used.of(i, more, rest, notes, p, n, c, 1n+l, e, ar, hr))

# all pages of the pieces, when a lane was away
def one.whole(+rest: Lanes(), +notes: Spots(), +p: U32, +c: U32, +l: Nat, h: Held(rest, notes, p, c, l)) -> Hq.Piece.used(rest, notes, p, c, l, N.Piece.pages(c)):
  match h:
    case Inl{Tuple{_, g}}:
      (K.le.refl(N.Piece.pages(c)), Inl{g})
    case Inr{g}:
      (K.le.refl(N.Piece.pages(c)), Inr{g})

def used.whole(j: Nat, +rest: Lanes(), +notes: Spots(), +p: U32, +c: U32, +l: Nat, h: Held.all(j, rest, notes, p, c, l)) -> Hq.Pieces.used(Whole(j, c), rest, notes, p, c, l):
  match j h:
    case 0n _:
      Unit{}
    case 1n+(+i) Tuple{h0, hr}:
      (one.whole(rest, notes, p, c, l, h0), used.whole(i, rest, notes, p, c, 1n+l, hr))

def whole.mul(+n: U32, +c: U32, +hc: Mn.Class(c)) -> {U32.mul(n, Pt.Piece.of(c)) == Gr.U(Hn.Sum(Whole(U32.to_nat(n), c))) : U32}:
  +g = N.Piece.pages(c)
  +k = U32.to_nat(n)
  %Equal.sym(U32, Pt.Piece.of(c), Gr.U(g), Mn.piece.pages(c, hc)) : {U32.mul(n, _) == Gr.U(Hn.Sum(Whole(k, c))) : U32}
  %Pc.u.to(n) : {U32.mul(_, Gr.U(g)) == Gr.U(Hn.Sum(Whole(k, c))) : U32}
  %Equal.sym(U32, U32.mul(Gr.U(k), Gr.U(g)), Gr.U(Nat.mul(k, g)), Fu.u32.mul(k, g, Na.to.fits(n))) : {_ == Gr.U(Hn.Sum(Whole(k, c))) : U32}
  Equal.cong(Nat, U32, t => Gr.U(t), Nat.mul(k, g), Hn.Sum(Whole(k, c)), whole.sum(k, c))

# LEMMA: what the first lane hears. x: its own board, with no pages; xs: those of the others. used, aw: the words of its slice. The other lanes were all there, or aw says that one was away
def heard(+bs: Mm.Buffers, +us: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +rest: Lanes(), +notes: Spots(), +p: U32, +n: U32, +c: U32, +x: U32, +xs: Xs(), +j: Nat, +used: U32, +aw: U32, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +hc: Mn.Class(c), +ez: {Field(x) == 0 : U32}, +sh: Bt.Shown(xs, 1n, bs, two, b, e), +le: Gc.Le(List.length(&2, U32, xs), j),
  +to: Told.all(j, bs, two, b, e, rest, notes, p, n, c, 0n), +he: Held.all(U32.to_nat(n), rest, notes, p, c, 0n), +l1: S.Link.is(us, two, G.At.used(), used), +l2: S.Link.is(us, two, G.At.away.now(), aw), +eu: {used == Bt.Pages(Con{x, xs}, 0) : U32},
  w: Gc.Alt({aw == 1 : U32}, Gc.And({aw == 0 : U32}, Gc.Le(U32.to_nat(n), List.length(&2, U32, xs))))) -> Hp.Ex(List<&2, Nat>, ns => Ht.Heard(us, two, G.Mode.many(), rest, notes, p, n, c, ns, used, aw)):
  match w:
    case Inl{+e1}:
      (Whole(U32.to_nat(n), c), (l1, (l2, (used.whole(U32.to_nat(n), rest, notes, p, c, 0n, he), (whole.count(U32.to_nat(n), c), ((%Equal.sym(U32, aw, 1, e1) : {Me.Pick(_, U32.mul(n, Pt.Piece.of(c)), used) == Gr.U(Hn.Sum(Whole(U32.to_nat(n), c))) : U32}; whole.mul(n, c, hc)), hc))))))
    case Inr{Tuple{+e0, +ln}}:
      +sa = {all.says(xs, j, bs, two, b, e, rest, notes, p, n, c, 0n, f, le, sh, to) : All.says(xs, rest, p, n, c, 0n)}
      (Us(U32.to_nat(n), xs), (l1, (l2, (used.of(U32.to_nat(n), xs, rest, notes, p, n, c, 0n, ln, sa, he), (us.count(U32.to_nat(n), xs), ((%Equal.sym(U32, aw, 0, e0) : {Me.Pick(_, U32.mul(n, Pt.Piece.of(c)), used) == Gr.U(Hn.Sum(Us(U32.to_nat(n), xs))) : U32};
        Equal.trans(U32, used, Bt.Pages(Con{x, xs}, 0), Gr.U(Hn.Sum(Us(U32.to_nat(n), xs))), eu, (%Equal.sym(U32, Field(x), 0, ez) : {Bt.Pages(xs, U32.add(0, _)) == Gr.U(Hn.Sum(Us(U32.to_nat(n), xs))) : U32}; sum(U32.to_nat(n), xs, 0n, none.of(U32.to_nat(n), xs, rest, p, n, c, 0n, {==}, sa), ln)))), hc))))))
