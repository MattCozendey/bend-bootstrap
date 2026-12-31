# The way into a stop: the pieces of the other lanes
# ==================================================
#
# What the state says of the pieces (Piece.now and Board.pages of lanes_now.bend) gives that their unused ends hold nothing that a stop keeps (Bares of lanes_halt_gaps.bend): the end of a piece is in the old space of its
# lane, or the whole piece is a note. Then the places of the first lane are those of a stop.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_halt_gaps.bend as Hg

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

def Near(+y: Rt.Layout, +lim: Nat) -> Nat:
  Nat.add(Rt.Layout.spare(y), lim)

# where the piece of the lane 1 + l starts, and how many words it has
def From(+l: Nat, +p: U32, +c: U32) -> Nat:
  Nat.mul(Nat.add(U32.to_nat(p), Nat.mul(l, N.Piece.pages(c))), N.Page.words())

def Long(+c: U32) -> Nat:
  Nat.mul(N.Piece.pages(c), N.Page.words())

def Pages(+u: Nat) -> Nat:
  Nat.mul(u, N.Page.words())

# What is known
# -------------

# the lane 1 + l has used u pages of its piece, at most: its old space starts there or before, and ends where the piece does. Or it has no memory of this epoch, then its piece is a note
def Piece.used(+rest: Lanes(), +notes: Spots(), +p: U32, +c: U32, +l: Nat, +u: Nat) -> Data:
  Gc.And(Gc.Le(u, N.Piece.pages(c)), Gc.Alt(N.Notes.have(notes, N.Piece.spot(l, p, c)),
    Hp.Ex(S.Space, s => Gc.And(Ap.Of(rest, 1n+l, s), Gc.And({N.Space.last(s) == Nat.add(Long(c), From(l, p, c)) : Nat}, Gc.Le(N.Space.old(s), Nat.add(Pages(u), From(l, p, c))))))))

# those from l on
def Pieces.used(us: List<&2, Nat>, +rest: Lanes(), +notes: Spots(), +p: U32, +c: U32, +l: Nat) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+u, more}:
      Gc.And(Piece.used(rest, notes, p, c, l, u), Pieces.used(more, rest, notes, p, c, 1n+l))

# in words
def Words(us: List<&2, Nat>) -> List<&2, Nat>:
  match us:
    case Nil{}:
      Nil{}
    case Con{+u, more}:
      Con{Pages(u), Words(more)}

# each place starts at b or later
def From.all(ps: Spots(), +b: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, _}, rest}:
      Gc.And(Gc.Le(b, a), From.all(rest, b))

# What the other lanes have is apart from the shown cells and from the nursery of the first lane, w words from start on; and the notes too. The hole behind the checkpoint has hn words from b on; old: where the old space of the first lane starts
def Apart.all(+y: Rt.Layout, +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +w: Nat, +b: Nat, +hn: Nat, +old: Nat) -> Data:
  Gc.And(Gc.And(Ap.Apart(notes, ks), Gc.And(Hp.Spots.apart(notes, start, w), Gc.And(Gc.And(From.all(notes, b), Hp.Spots.apart(notes, b, hn)), S.Spots.below(notes, old)))),
    Gc.And(Ap.Apart(S.Spaces.spans(rest, y), ks), Gc.And(Hp.Spots.apart(S.Spaces.spans(rest, y), start, w), Gc.And(N.Spaces.past(rest, Nat.add(hn, b)), S.Spots.below(S.Spaces.spans(rest, y), old)))))

# The proof
# ---------

def part.way(+start: Nat, +w: Nat, +a: Nat, +n: Nat, +x: Nat, +j: Nat, +lo: Gc.Le(a, x), +hi: Gc.Le(Nat.add(j, x), Nat.add(n, a)), h: Gc.Alt(Gc.Le(Nat.add(n, a), start), Gc.Le(Nat.add(w, start), a))) -> Gc.Alt(Gc.Le(Nat.add(j, x), start), Gc.Le(Nat.add(w, start), x)):
  match h:
    case Inl{e}:
      Inl{K.le.trans(Nat.add(j, x), Nat.add(n, a), start, hi, e)}
    case Inr{e}:
      Inr{K.le.trans(Nat.add(w, start), a, x, e, lo)}

# a part of a place that holds nothing holds nothing
def bare.part(+ks: Spots(), +start: Nat, +w: Nat, +hd: Nat, +old: Nat, +a: Nat, +n: Nat, +x: Nat, +j: Nat, +lo: Gc.Le(a, x), +hi: Gc.Le(Nat.add(j, x), Nat.add(n, a)), h: Hg.Bare(Hg.Room{ks, start, w, hd, old}, a, n)) -> Hg.Bare(Hg.Room{ks, start, w, hd, old}, x, j):
  (s, (c, (+l, +e))) = h
  (Ap.one.within(a, Nat.add(n, a), n, x, j, ks, lo, hi, K.le.refl(Nat.add(n, a)), s), (part.way(start, w, a, n, x, j, lo, hi, c), (K.le.trans(hd, a, x, l, lo), K.le.trans(Nat.add(j, x), Nat.add(n, a), old, hi, e))))

def no.note(-G: Type, h: Empty) -> G:
  match h:

def Bare.at(+e: Hg.Room, s: Gc.Spot) -> Data:
  match s:
    case Gc.Spot{+a, +n}:
      Hg.Bare(e, a, n)

def past.hole(+b: Nat, +hn: Nat, +a: Nat, +n: Nat, +one: Gc.Le(1n, n), +l: Gc.Le(b, a), h: Gc.Alt(Gc.Le(Nat.add(hn, b), a), Gc.Le(Nat.add(n, a), b))) -> Gc.Le(Nat.add(hn, b), a):
  match h:
    case Inl{e}:
      e
    case Inr{e}:
      K.ff(Gc.Le(Nat.add(hn, b), a), L.lin([a, b, n], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{2n}}], (e, (l, (one, Unit{}))), {==}))

# what is said of a note that is the first one
def Note.at(+x: Gc.Spot, +ks: Spots(), +start: Nat, +w: Nat, +b: Nat, +hn: Nat, +old: Nat, +rest: Spots()) -> Data:
  Gc.And(Ap.Apart(Con{x, rest}, ks), Gc.And(Hp.Spots.apart(Con{x, rest}, start, w), Gc.And(From.all(Con{x, rest}, b), Gc.And(Hp.Spots.apart(Con{x, rest}, b, hn), S.Spots.below(Con{x, rest}, old)))))

def note.at(+a: Nat, +n: Nat, +ks: Spots(), +start: Nat, +w: Nat, +b: Nat, +hn: Nat, +old: Nat, +rest: Spots(), +one: Gc.Le(1n, n), h: Note.at(Gc.Spot{a, n}, ks, start, w, b, hn, old, rest)) -> Hg.Bare(Hg.Room{ks, start, w, Nat.add(hn, b), old}, a, n):
  ((x1, _), ((x2, _), ((x3, _), ((x5, _), (x4, _))))) = h
  (x1, (Ap.swap(Gc.Le(Nat.add(w, start), a), Gc.Le(Nat.add(n, a), start), x2), (past.hole(b, hn, a, n, one, x3, x5), (%K.add.comm(a, n) : Gc.Le(_, old); x4))))

def note.has(notes: Spots(), +a: Nat, +n: Nat, +ks: Spots(), +start: Nat, +w: Nat, +b: Nat, +hn: Nat, +old: Nat, +one: Gc.Le(1n, n), h: N.Notes.have(notes, Gc.Spot{a, n}), ap: Ap.Apart(notes, ks), nu: Hp.Spots.apart(notes, start, w), fr: From.all(notes, b), ho: Hp.Spots.apart(notes, b, hn), be: S.Spots.below(notes, old)) ->
  Hg.Bare(Hg.Room{ks, start, w, Nat.add(hn, b), old}, a, n):
  match notes h ap nu fr ho be:
    case Nil{} e _ _ _ _ _:
      no.note(Hg.Bare(Hg.Room{ks, start, w, Nat.add(hn, b), old}, a, n), e)
    case Con{+x, +rest} Inl{+e} y1 y2 y3 y4 y5:
      note.at(a, n, ks, start, w, b, hn, old, rest, one, (%e : Note.at(_, ks, start, w, b, hn, old, rest); (y1, (y2, (y3, (y4, y5))))))
    case Con{Gc.Spot{_, _}, +rest} Inr{t} Tuple{_, r1} Tuple{_, r2} Tuple{_, r3} Tuple{_, r5} Tuple{_, r4}:
      note.has(rest, a, n, ks, start, w, b, hn, old, one, t, r1, r2, r3, r5, r4)

# the old space of one lane of rest
def Old.bare(+ks: Spots(), +start: Nat, +w: Nat, +hd: Nat, +old: Nat, +s: S.Space) -> Data:
  Hg.Bare(Hg.Room{ks, start, w, hd, old}, N.Space.old(s), Nat.sub(N.Space.last(s), N.Space.old(s)))

def old.pick(b: Bool, +more: Lanes(), +l: Nat, +s0: S.Space, +s: S.Space, +ks: Spots(), +start: Nat, +w: Nat, +hd: Nat, +old: Nat, e: Ap.Next(more, l, s0, s, b), h: Old.bare(ks, start, w, hd, old, s0), ih: Ap.Of(more, l, s) -> Old.bare(ks, start, w, hd, old, s)) -> Old.bare(ks, start, w, hd, old, s):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Old.bare(ks, start, w, hd, old, _)
      h
    case False{}:
      ih(e)

def old.has(rest: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, +ks: Spots(), +start: Nat, +w: Nat, +hd: Nat, +old: Nat, e: Ap.Of(rest, l, s), ap: Ap.Apart(S.Spaces.spans(rest, y), ks), nu: Hp.Spots.apart(S.Spaces.spans(rest, y), start, w), pa: N.Spaces.past(rest, hd), be: S.Spots.below(S.Spaces.spans(rest, y), old)) -> Old.bare(ks, start, w, hd, old, s):
  match rest e ap nu pa be:
    case Nil{} e0 _ _ _ _:
      K.none.some(S.Space, Old.bare(ks, start, w, hd, old, s), s, e0)
    case Con{S.Lane{+k, S.Space{+st, +lim, +base, +od, +r, +ly}}, +more} e0 Tuple{_, Tuple{_, Tuple{x1, r1}}} Tuple{_, Tuple{_, Tuple{x2, r2}}} Tuple{Tuple{_, x3}, r3} Tuple{_, Tuple{_, Tuple{x4, r4}}}:
      +n = Nat.sub(Gc.Regs.end(r), od)
      old.pick(Nat.is_eq(k, l), more, l, S.Space{st, lim, base, od, r, ly}, s, ks, start, w, hd, old, e0,
        (x1, (Ap.swap(Gc.Le(Nat.add(w, start), od), Gc.Le(Nat.add(n, od), start), x2), (x3, (%K.add.comm(od, n) : Gc.Le(_, old); x4)))), e1 => old.has(more, y, l, s, ks, start, w, hd, old, e1, r1, r2, r3, r4))

def lane.bare(+ks: Spots(), +start: Nat, +w: Nat, +hd: Nat, +old: Nat, +p: U32, +c: U32, +l: Nat, +u: Nat, +s: S.Space, +le: Gc.Le(Pages(u), Long(c)), +e: {N.Space.last(s) == Nat.add(Long(c), From(l, p, c)) : Nat}, +o: Gc.Le(N.Space.old(s), Nat.add(Pages(u), From(l, p, c))), h: Old.bare(ks, start, w, hd, old, s)) ->
  Hg.Bare(Hg.Room{ks, start, w, hd, old}, Nat.add(Pages(u), From(l, p, c)), Nat.sub(Long(c), Pages(u))):
  +od = N.Space.old(s)
  +en = Nat.add(Long(c), From(l, p, c))
  bare.part(ks, start, w, hd, old, od, Nat.sub(N.Space.last(s), od), Nat.add(Pages(u), From(l, p, c)), Nat.sub(Long(c), Pages(u)), o,
    K.le.trans(Nat.add(Nat.sub(Long(c), Pages(u)), Nat.add(Pages(u), From(l, p, c))), en, Nat.add(Nat.sub(N.Space.last(s), od), od), Hg.tail.end(Pages(u), From(l, p, c), Long(c), le), (%e : Gc.Le(_, Nat.add(Nat.sub(N.Space.last(s), od), od)); Ap.end.up(od, N.Space.last(s)))), h)

def long.one(+c: U32, +big: Gc.Le(1n, N.Piece.pages(c))) -> Gc.Le(1n, Long(c)):
  K.le.trans(1n, Nat.mul(1n, N.Page.words()), Long(c), {==}, L.le.mul(1n, N.Piece.pages(c), N.Page.words(), big))

def piece.bare(+y: Rt.Layout, +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +w: Nat, +b: Nat, +hn: Nat, +old: Nat, +p: U32, +c: U32, +l: Nat, +u: Nat, +big: Gc.Le(1n, N.Piece.pages(c)), ap: Apart.all(y, ks, notes, rest, start, w, b, hn, old), h: Piece.used(rest, notes, p, c, l, u)) ->
  Gc.And(Gc.Le(Pages(u), Long(c)), Hg.Bare(Hg.Room{ks, start, w, Nat.add(hn, b), old}, Nat.add(Pages(u), From(l, p, c)), Nat.sub(Long(c), Pages(u)))):
  match ap h:
    case Tuple{Tuple{a1, Tuple{a2, Tuple{Tuple{a3, a5}, a4}}}, _} Tuple{+le, Inl{e}}:
      +lw = L.le.mul(u, N.Piece.pages(c), N.Page.words(), le)
      (lw, bare.part(ks, start, w, Nat.add(hn, b), old, From(l, p, c), Long(c), Nat.add(Pages(u), From(l, p, c)), Nat.sub(Long(c), Pages(u)), L.le.up(Pages(u), From(l, p, c)), Hg.tail.end(Pages(u), From(l, p, c), Long(c), lw),
        note.has(notes, From(l, p, c), Long(c), ks, start, w, b, hn, old, long.one(c, big), e, a1, a2, a3, a5, a4)))
    case Tuple{_, Tuple{b1, Tuple{b2, Tuple{b3, b4}}}} Tuple{+le, Inr{Tuple{+s, Tuple{of, Tuple{+e, +o}}}}}:
      +lw = L.le.mul(u, N.Piece.pages(c), N.Page.words(), le)
      (lw, lane.bare(ks, start, w, Nat.add(hn, b), old, p, c, l, u, s, lw, e, o, old.has(rest, y, 1n+l, s, ks, start, w, Nat.add(hn, b), old, of, b1, b2, b3, b4)))

# the next piece
def from.next(+l: Nat, +p: U32, +c: U32) -> {From(1n+l, p, c) == Nat.add(Long(c), From(l, p, c)) : Nat}:
  +g = N.Piece.pages(c)
  +q = U32.to_nat(p)
  +j = Nat.mul(l, g)
  +e = {L.le.anti(Nat.add(q, Nat.add(g, j)), Nat.add(g, Nat.add(q, j)), L.lin([q, g, j], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, [], Unit{}, {==}),
    L.lin([q, g, j], L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==})) : {Nat.add(q, Nat.add(g, j)) == Nat.add(g, Nat.add(q, j)) : Nat}}
  Equal.trans(Nat, From(1n+l, p, c), Nat.mul(Nat.add(g, Nat.add(q, j)), N.Page.words()), Nat.add(Long(c), From(l, p, c)), Equal.cong(Nat, Nat, n => Nat.mul(n, N.Page.words()), Nat.add(q, Nat.add(g, j)), Nat.add(g, Nat.add(q, j)), e), L.mul.add(g, Nat.add(q, j), N.Page.words()))

# LEMMA: the unused end of each piece holds nothing that a stop keeps
def bares(us: List<&2, Nat>, +y: Rt.Layout, +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +w: Nat, +b: Nat, +hn: Nat, +old: Nat, +p: U32, +c: U32, +l: Nat, +big: Gc.Le(1n, N.Piece.pages(c)), +ap: Apart.all(y, ks, notes, rest, start, w, b, hn, old), h: Pieces.used(us, rest, notes, p, c, l)) ->
  Hg.Bares(Words(us), Hg.Room{ks, start, w, Nat.add(hn, b), old}, From(l, p, c), Long(c)):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +more} Tuple{x, r}:
      (piece.bare(y, ks, notes, rest, start, w, b, hn, old, p, c, l, u, big, ap, x), (%from.next(l, p, c) : Hg.Bares(Words(more), Hg.Room{ks, start, w, Nat.add(hn, b), old}, _, Long(c)); bares(more, y, ks, notes, rest, start, w, b, hn, old, p, c, 1n+l, big, ap, r)))
