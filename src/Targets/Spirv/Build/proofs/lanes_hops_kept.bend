# The numbers of pages along a way
# ================================
#
# For ./lanes_hops_walk.bend. At the start of a function the words 34 and 38 of the lane say how many pages there are (Count.true of ./lanes_ways.bend). Alike of ./lanes_follow.bend says less: in front of an answer the word may be an old one.
# So the walk carries Knows: the word 34 is the number of the pages, or the model has as many pages as the lane. Then the next start of a function, where the model knows its pages, gives the number.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order_inc.bend as Od
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/lane_start.bend as Ln
import ./lanes_done_grow.bend as Dg
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_ways.bend as Wy
import ./lanes_follow.bend as F
import ./lanes_follow_keeps.bend as Kp
import ./lanes_follow_paged.bend as Pd
import ./lanes_like_rest.bend as Lr
import ./lanes_hops_begin.bend as Hb

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# Pages
# -----

# a buffer has one number of pages
def one(+v: Mm.Buffers, +b: U32, +p: U32, +q: U32, a: F.Pages(v, b, p), c: F.Pages(v, b, q)) -> {p == q : U32}:
  (+lp, ep) = a
  (+lq, eq) = c
  Dg.same.page(p, q, lp, lq, K.some.inj(U32, U32.mul(p, 16384), U32.mul(q, 16384), Equal.trans(Mu(), Some{U32.mul(p, 16384)}, W.Size(v, b), Some{U32.mul(q, 16384)}, Equal.sym(Mu(), W.Size(v, b), Some{U32.mul(p, 16384)}, ep), eq)))

def pages.to(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +p: U32, +e: F.Size.same(v, u, b), h: F.Pages(v, b, p)) -> F.Pages(u, b, p):
  (l, s) = h
  (l, Equal.trans(Mu(), W.Size(u, b), W.Size(v, b), Some{U32.mul(p, 16384)}, e, s))

def count.to(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +b: U32, +w: F.Word.same(v, u, i), +e: F.Size.same(v, u, b), h: Wy.Count.true(v, i, b)) -> Wy.Count.true(u, i, b):
  (+p, (c, g)) = h
  (p, (Equal.trans(Mu(), Me.Read(u, 0, i), Me.Read(v, 0, i), Some{p}, w, c), pages.to(v, u, b, p, e, g)))

# the model has as many pages of the memory as the lane
def Even(+m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Gc.And(F.Pages(m, 1, p), F.Pages(v, 1, p)))

def Grows(+m: Mm.Buffers, +m1: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(F.Pages(m, 1, p), F.Pages(m1, 1, q)), Yes(U32.is_le(p, q)))))

# the model gets no fewer pages and never more than the lane: when it has as many, it stays so
def even.to(+m: Mm.Buffers, +v: Mm.Buffers, +m1: Mm.Buffers, +u: Mm.Buffers, +e: F.Size.same(v, u, 1), +g: Grows(m, m1), +l: F.Pages.like(True{}, m1, u), h: Even(m, v)) -> Even(m1, u):
  (+p0, (+q0, ((+a0, +b0), +l0))) = g
  (_, (+p1, (+q1, (+l1, ((+a1, +b1), _))))) = l
  (+p, (+a, +b)) = h
  +c = pages.to(v, u, 1, p, e, b)
  +e1 = one(m, 1, p0, p, a0, a)
  +e2 = one(m1, 1, p1, q0, a1, b0)
  +e3 = one(u, 1, q1, p, b1, c)
  +x1 = {(%e1 : Yes(U32.is_le(_, q0)); l0) : Yes(U32.is_le(p, q0))}
  +x2 = {(%e2 : Yes(U32.is_le(_, p)); %e3 : Yes(U32.is_le(p1, _)); l1) : Yes(U32.is_le(q0, p))}
  (p, ((%Equal.sym(U32, p, q0, Kp.antisym(p, q0, x1, x2)) : F.Pages(m1, 1, _); b0), c))

# What the walk carries
# ---------------------

# the word 34 is the number of the pages, or the next answer writes it, or the next look of the model gives it
def Said(+m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt(F.Wants(v), Gc.Alt(Wy.Count.true(v, 34, 1), Even(m, v)))

# an answer waits
def Late(waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match waits:
    case False{}:
      Unit
    case True{}:
      Gc.Alt(Even(m, v), F.Untold(m, 38))

def Knows(host: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match host:
    case False{}:
      Unit
    case True{}:
      Gc.And(Said(m, v), Late(waits, m, v))

def no.wants(-G: Type, +v: Mm.Buffers, +v0: S.Control.is(v, 0, 0), h: F.Wants(v)) -> G:
  (a, _) = h
  K.ff(G, Equal.cong(U32, Bool, x => U32.is_eq(x, 4), 0, 4, Lr.val(v, 0, 0, 4, v0, a)))

# a step of the lane that leaves the word and the size
def said.to(+m: Mm.Buffers, +v: Mm.Buffers, +m1: Mm.Buffers, +u: Mm.Buffers, +v0: S.Control.is(v, 0, 0), +w: F.Word.same(v, u, 34), +e: F.Size.same(v, u, 1), +g: Grows(m, m1), +l: F.Pages.like(True{}, m1, u), h: Said(m, v)) -> Said(m1, u):
  match h:
    case Inl{a}:
      no.wants(Said(m1, u), v, v0, a)
    case Inr{Inl{a}}:
      Inr{Inl{count.to(v, u, 34, 1, w, e, a)}}
    case Inr{Inr{a}}:
      Inr{Inr{even.to(m, v, m1, u, e, g, l, a)}}

def Is.even(+m: Mm.Buffers, +v: Mm.Buffers, h: Even(m, v)) -> Said(m, v):
  Inr{Inr{h}}

# The host answers
# ----------------

def true.of(+w: Mm.Buffers, +q: U32, +a: S.Control.is(w, 34, q), +b: F.Pages(w, 1, q)) -> Wy.Count.true(w, 34, 1):
  (q, (a, b))

def size.of(+v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +e: {p == q : U32}, +a: F.Pages(v, 1, p), +b: F.Pages(w, 1, q)) -> F.Size.same(v, w, 1):
  (_, s) = a
  (_, t) = b
  %Equal.sym(Mu(), W.Size(v, 1), Some{U32.mul(p, 16384)}, s) : {W.Size(w, 1) == _ : Mu()}
  %Equal.sym(U32, p, q, e) : {W.Size(w, 1) == Some{U32.mul(_, 16384)} : Mu()}
  t

# the lane does not ask for pages of the memory: it asks for nothing, or for arrays
def Else(+v: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, 0, 0), S.Control.is(v, 3, 2))

def else.no(-G: Type, +v: Mm.Buffers, o: Else(v), +h: F.Wants(v)) -> G:
  match o:
    case Inl{a}:
      no.wants(G, v, a, h)
    case Inr{a}:
      Pd.two.one(G, v, K.p2.snd(S.Control.is(v, 0, 4), S.Control.is(v, 3, 1), h), a)

def same.to(+m: Mm.Buffers, +v: Mm.Buffers, +m1: Mm.Buffers, +u: Mm.Buffers, +o: Else(v), +w: F.Word.same(v, u, 34), +e: F.Size.same(v, u, 1), +g: Grows(m, m1), +l: F.Pages.like(True{}, m1, u), h: Said(m, v)) -> Said(m1, u):
  match h:
    case Inl{a}:
      else.no(Said(m1, u), v, o, a)
    case Inr{Inl{a}}:
      Inr{Inl{count.to(v, u, 34, 1, w, e, a)}}
    case Inr{Inr{a}}:
      Inr{Inr{even.to(m, v, m1, u, e, g, l, a)}}

# what Answers of ./lanes_follow.bend says of the word 34
def Third(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32) -> Data:
  Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(F.Word.same(v, w, 34), S.Control.is(w, 34, q))), Gc.And(Gc.Alt(S.Control.is(w, 34, q), Gc.And(F.Wants(v), F.Word.same(v, w, 34))), Gc.And(Yes(U32.is_le(p, q)), Yes(U32.is_le(q, Md.Cap(most))))))

def third(+most: U32, +m: Mm.Buffers, +v: Mm.Buffers, +m1: Mm.Buffers, +u: Mm.Buffers, +p: U32, +q: U32, +o: Else(v), +a: F.Pages(v, 1, p), +b: F.Pages(u, 1, q), +g: Grows(m, m1), +l: F.Pages.like(True{}, m1, u), h: Third(most, v, u, p, q), s: Said(m, v)) -> Said(m1, u):
  match h:
    case Inl{Tuple{+e, Inl{w}}}:
      same.to(m, v, m1, u, o, w, size.of(v, u, p, q, e, a, b), g, l, s)
    case Inl{Tuple{_, Inr{w}}}:
      Inr{Inl{true.of(u, q, w, b)}}
    case Inr{Tuple{Inl{w}, _}}:
      Inr{Inl{true.of(u, q, w, b)}}
    case Inr{Tuple{Inr{Tuple{+w, _}}, _}}:
      else.no(Said(m1, u), v, o, w)

# the host writes: the program asked for no pages of the memory
def answered(+most: U32, +m: Mm.Buffers, +v: Mm.Buffers, +m1: Mm.Buffers, +u: Mm.Buffers, +o: Else(v), +g: Grows(m, m1), +l: F.Pages.like(True{}, m1, u), a: F.Answers(True{}, most, v, u), s: Said(m, v)) -> Said(m1, u):
  (_, (_, (+p, (+q, ((pa, pb), h))))) = a
  third(most, m, v, m1, u, p, q, o, pa, pb, g, l, h, s)

# the model stays where it is
def grows.refl(+m: Mm.Buffers, +v: Mm.Buffers, l: F.Pages.like(True{}, m, v)) -> Grows(m, m):
  (_, (+p, (_, (_, ((+a, _), _))))) = l
  (p, (p, ((a, a), Od.u32.le_refl(p))))

# what the model has behind the answer (Fed of ./lanes_follow.bend)
def fed(+most: U32, +m: Mm.Buffers, +v: Mm.Buffers, +m1: Mm.Buffers, +u: Mm.Buffers, +g: Grows(m, m1), +l: F.Pages.like(True{}, m1, u), +a: F.Answers(True{}, most, v, u), +s: Said(m, v), h: Gc.Alt(Gc.And(S.Control.is(v, 3, 2), F.Untold(m1, 38)), Even(m1, u))) -> Gc.And(Said(m1, u), Gc.Alt(Even(m1, u), F.Untold(m1, 38))):
  match h:
    case Inl{Tuple{+x, y}}:
      (answered(most, m, v, m1, u, Inr{x}, g, l, a, s), Inr{y})
    case Inr{+x}:
      (Inr{Inr{x}}, Inl{x})

# At the start of a function
# --------------------------

def no.untold(-G: Type, +m: Mm.Buffers, +i: U32, +b: U32, h: Wy.Count.true(m, i, b), g: F.Untold(m, i)) -> G:
  (+p, (a, (l, _))) = h
  K.ff(G, (%Lr.val(m, i, p, 65536, a, g) : Yes(U32.is_lt(_, 65536)); l))

# the model says how many pages it has (Counts of ../../Link/proofs/state.bend)
def count.of(+m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, h: Ls.Counts(True{}, m, b, i, p)) -> Wy.Count.true(m, Ls.At(1n+i), b):
  (+q, (_, (lt, (e, (_, (r, _)))))) = h
  (U32.from_nat(q), (r, (Gw.page.small(q, lt), e)))

def even.at(+m: Mm.Buffers, +v: Mm.Buffers, +p1: U32, +q1: U32, +p: U32, +v0: S.Control.is(v, 0, 0), +l1: Yes(U32.is_le(p1, q1)), +e1: {p1 == p : U32}, +e2: {q1 == p : U32}, +b: F.Pages(v, 1, p), +a: F.Pages(m, 1, p),
  t: Gc.Alt(F.Word.same(m, v, 34), Gc.Alt(F.Wants(v), Gc.Alt(Hp.Ex(U32, z => Gc.And(S.Control.is(v, 34, z), Gc.And(Yes(U32.is_le(p1, z)), Yes(U32.is_le(z, q1))))), F.Untold(m, 34)))), +c: Wy.Count.true(m, 34, 1)) -> Wy.Count.true(v, 34, 1):
  match t:
    case Inl{w}:
      (+q, (r, +g)) = c
      (p, ((%one(m, 1, q, p, g, a) : S.Control.is(v, 34, _); Equal.trans(Mu(), Me.Read(v, 0, 34), Me.Read(m, 0, 34), Some{q}, w, r)), b))
    case Inr{Inl{w}}:
      no.wants(Wy.Count.true(v, 34, 1), v, v0, w)
    case Inr{Inr{Inl{Tuple{+z, Tuple{r, Tuple{+x, +y}}}}}}:
      (p, ((%Equal.sym(U32, p, z, Kp.antisym(p, z, (%e1 : Yes(U32.is_le(_, z)); x), (%e2 : Yes(U32.is_le(z, _)); y))) : S.Control.is(v, 34, _); r), b))
    case Inr{Inr{Inr{w}}}:
      no.untold(Wy.Count.true(v, 34, 1), m, 34, 1, c, w)

def even.true(+m: Mm.Buffers, +v: Mm.Buffers, +v0: S.Control.is(v, 0, 0), +c: Wy.Count.true(m, 34, 1), +l: F.Pages.like(True{}, m, v), h: Even(m, v)) -> Wy.Count.true(v, 34, 1):
  (_, (+p1, (+q1, (+l1, ((+a1, +b1), t))))) = l
  (+p, (+a, +b)) = h
  even.at(m, v, p1, q1, p, v0, l1, one(m, 1, p1, p, a1, a), one(v, 1, q1, p, b1, b), b, a, t, c)

def said.true(+m: Mm.Buffers, +v: Mm.Buffers, +v0: S.Control.is(v, 0, 0), +c: Wy.Count.true(m, 34, 1), +l: F.Pages.like(True{}, m, v), h: Said(m, v)) -> Wy.Count.true(v, 34, 1):
  match h:
    case Inl{a}:
      no.wants(Wy.Count.true(v, 34, 1), v, v0, a)
    case Inr{Inl{a}}:
      a
    case Inr{Inr{a}}:
      even.true(m, v, v0, c, l, a)

def arrays.at(+m: Mm.Buffers, +v: Mm.Buffers, +e: F.Size.same(m, v, 2), +c: Wy.Count.true(m, 38, 2), h: Gc.Alt(F.Word.same(m, v, 38), Gc.Alt(Hp.Ex(U32, x => Gc.And(F.Pages(v, 2, x), S.Control.is(v, 38, x))), F.Untold(m, 38)))) -> Wy.Count.true(v, 38, 2):
  match h:
    case Inl{w}:
      count.to(m, v, 38, 2, w, e, c)
    case Inr{Inl{Tuple{+x, Tuple{a, b}}}}:
      (x, (b, a))
    case Inr{Inr{w}}:
      no.untold(Wy.Count.true(v, 38, 2), m, 38, 2, c, w)

def arrays.true(+m: Mm.Buffers, +v: Mm.Buffers, +c: Wy.Count.true(m, 38, 2), l: F.Pages.like(True{}, m, v)) -> Wy.Count.true(v, 38, 2):
  ((e, h), _) = l
  arrays.at(m, v, e, c, h)

# LEMMA. Where the model knows its pages, the lane does
def told(host: Bool, +waits: Bool, +top: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +pg: Nat, +fl: Nat, +v0: S.Control.is(v, 0, 0), cl: Hb.Clean(host, top, v), +l: F.Pages.like(host, m, v), h: Knows(host, waits, m, v), c1: Ls.Counts(host, m, 1, 16n, pg), c2: Ls.Counts(host, m, 2, 18n, fl)) -> Gc.And(Hb.Told(host, m, v, 34, 1), Hb.Told(host, m, v, 38, 2)):
  match host cl l h c1 c2:
    case True{} _ +l0 Tuple{s, _} d1 d2:
      (said.true(m, v, v0, count.of(m, 1, 16n, pg, d1), l0, s), arrays.true(m, v, count.of(m, 2, 18n, fl, d2), l0))
    case False{} Tuple{_, Tuple{_, Tuple{p, q}}} Tuple{w1, w2} _ _ _:
      ((Hb.paged.any(False{}, Nat.double(top), v, p), w1), (q, w2))
