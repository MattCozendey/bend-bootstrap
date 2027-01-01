# The word 34 and the pages, from one state to the next
# =====================================================
#
# For N.Question.pages of ./lanes_now.bend, which N.Question.now and Question.open of ./lanes_lane.bend say. LEMMA move: it stays when the word 34 and the size of the memory stay. LEMMA ends: from before the end of the turn of the first lane to behind it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Mu() -> Data:
  Maybe<&2, U32>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def exact(+u: Mm.Buffers, +w: Mm.Buffers, f: @+q: U32 -> S.Control.is(u, 34, q) -> S.Control.is(w, 34, q), +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: N.Pages.exact(u)) -> N.Pages.exact(w):
  (+q, (a, (l, s))) = h
  (q, (f(q)(a), (l, Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{U32.mul(q, 16384)}, sz, s))))

# LEMMA
def move(+u: Mm.Buffers, +w: Mm.Buffers, +own: U32, +p: U32, +m: U32, f: @+q: U32 -> S.Control.is(u, 34, q) -> S.Control.is(w, 34, q), +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: N.Question.pages(u, own, p, m)) -> N.Question.pages(w, own, p, m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{e}:
      Inr{exact(u, w, f, sz, e)}

# whether the end of the turn asks for the lane: At.short is 1, and the status is 0
def asks(b: Bool, +s: U32, +p: U32, +m: U32, +e: {(U32.is_eq(p, 1) && U32.is_eq(s, 0)) == b : Bool}, +no: No(U32.is_eq(p, 1)), +n2: No(U32.is_eq(p, 2))) -> No(U32.is_eq(Bool.pick(U32, b, 2, p), 2)):
  match b:
    case True{}:
      K.ft(No(U32.is_eq(2, 2)), Equal.trans(Bool, True{}, U32.is_eq(p, 1), False{}, Equal.sym(Bool, U32.is_eq(p, 1), True{}, K.and.l(U32.is_eq(p, 1), U32.is_eq(s, 0), e)), no))
    case False{}:
      n2

# LEMMA
def ends(+u: Mm.Buffers, +w: Mm.Buffers, +s: U32, +p: U32, +m: U32, +n2: No(U32.is_eq(p, 2)), f: @+q: U32 -> S.Control.is(u, 34, q) -> S.Control.is(w, 34, q), +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: N.Question.pages.first(u, p, m)) -> N.Question.pages(w, 2, Bool.pick(U32, U32.is_eq(p, 1) && U32.is_eq(s, 0), 2, p), m):
  match h:
    case Inl{Tuple{+a, Tuple{b, _}}}:
      Inl{(asks(U32.is_eq(p, 1) && U32.is_eq(s, 0), s, p, m, {==}, a, n2), b)}
    case Inr{e}:
      Inr{exact(u, w, f, sz, e)}

# LEMMA
def first(+u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +m: U32, f: @+q: U32 -> S.Control.is(u, 34, q) -> S.Control.is(w, 34, q), +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: N.Question.pages.first(u, p, m)) -> N.Question.pages.first(w, p, m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{e}:
      Inr{exact(u, w, f, sz, e)}

# LEMMA: the end of the turn asks for nothing
def over(+u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +m: U32, +n2: No(U32.is_eq(p, 2)), f: @+q: U32 -> S.Control.is(u, 34, q) -> S.Control.is(w, 34, q), +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: N.Question.pages.first(u, p, m)) -> N.Question.pages(w, 2, p, m):
  match h:
    case Inl{Tuple{_, Tuple{b, _}}}:
      Inl{(n2, b)}
    case Inr{e}:
      Inr{exact(u, w, f, sz, e)}

# LEMMA: in the mode many the word is exact
def many(+u: Mm.Buffers, +p: U32, +m: U32, +e: {m == G.Mode.many() : U32}, h: N.Question.pages.first(u, p, m)) -> N.Pages.exact(u):
  match h:
    case Inl{Tuple{_, Tuple{_, +n}}}:
      K.ft(N.Pages.exact(u), (%e : No(U32.is_eq(_, G.Mode.many())); n))
    case Inr{x}:
      x

# LEMMA: nobody asks for the lane
def none(+w: Mm.Buffers, +own: U32, +p: U32, +m: U32, a: No(U32.is_eq(p, own)), b: No(U32.is_eq(m, G.Mode.asked()))) -> N.Question.pages(w, own, p, m):
  Inl{(a, b)}

# LEMMA
def words(+bs: Mm.Buffers, +two: Nat, h: N.Question.now(bs, two)) -> N.Question.words(bs, two):
  match h:
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{w, Tuple{q, Tuple{f, Tuple{y, _}}}}}}}}}:
      (s, (x, (a, (p, (m, (w, (q, (f, y))))))))

def short.at(+bs: Mm.Buffers, +p: U32, +sh: U32, +e: {p == sh : U32}, h: Gc.Alt(No(U32.is_eq(p, 1)), N.Pages.exact(bs))) -> Gc.Alt(No(U32.is_eq(sh, 1)), N.Pages.exact(bs)):
  %e : Gc.Alt(No(U32.is_eq(_, 1)), N.Pages.exact(bs))
  h

# LEMMA: for the word that is known already
def short(+bs: Mm.Buffers, +two: Nat, +sh: U32, +l: S.Link.is(bs, two, G.At.short(), sh), h: Hp.Ex(U32, p => Gc.And(S.Link.is(bs, two, G.At.short(), p), Gc.Alt(No(U32.is_eq(p, 1)), N.Pages.exact(bs))))) -> Gc.Alt(No(U32.is_eq(sh, 1)), N.Pages.exact(bs)):
  match h:
    case Tuple{+p, Tuple{+a, b}}:
      short.at(bs, p, sh, K.some.inj(U32, p, sh, Equal.trans(Mu(), Some{p}, S.Link(bs, two, G.At.short()), Some{sh}, Equal.sym(Mu(), S.Link(bs, two, G.At.short()), Some{p}, a), l)), b)
