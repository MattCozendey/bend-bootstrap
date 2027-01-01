# Steps that keep the room of a lane keep it together
# ====================================================
#
# LEMMA on: what the steps of a call kept so far (Kept of ./lanes_keeps.bend), and what one step more keeps.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order.bend as Od
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_keeps.bend as Kp

def Mu() -> Data:
  Maybe<&2, U32>

def Bs() -> Data:
  Mm.Buffers

# a read is the same through two steps
def two(+x: Mu(), +y: Mu(), +z: Mu(), h: {y == x : Mu()}, k: {z == y : Mu()}) -> {z == x : Mu()}:
  Equal.trans(Mu(), z, y, x, k, h)

# what a read is, when a step leaves it
def was(+x: Mu(), +y: Mu(), +a: U32, k: {y == x : Mu()}, h: {x == Some{a} : Mu()}) -> {y == Some{a} : Mu()}:
  Equal.trans(Mu(), y, x, Some{a}, k, h)

def one(+x: Mu(), +a: U32, +b: U32, h: {x == Some{a} : Mu()}, k: {x == Some{b} : Mu()}) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Mu(), Some{a}, x, Some{b}, Equal.sym(Mu(), x, Some{a}, h), k))

def same.all(ps: List<&2, U32>, +v: Bs(), +u: Bs(), +w: Bs(), h: Kp.Same.all(ps, v, u), k: Kp.Same.all(ps, u, w)) -> Kp.Same.all(ps, v, w):
  match ps h k:
    case Nil{} _ _:
      Unit{}
    case Con{+p, rest} Tuple{+a, hs} Tuple{+b, ks}:
      (two(Me.Read(v, 0, p), Me.Read(u, 0, p), Me.Read(w, 0, p), a, b), same.all(rest, v, u, w, hs, ks))

def zero.of(+x: Mu(), +y: Mu(), +z: Mu(), h: Gc.Alt({y == x : Mu()}, {y == Some{0} : Mu()}), k: Gc.Alt({z == y : Mu()}, {z == Some{0} : Mu()})) -> Gc.Alt({z == x : Mu()}, {z == Some{0} : Mu()}):
  match h k:
    case _ Inr{+b}:
      Inr{b}
    case Inl{+a} Inl{+b}:
      Inl{two(x, y, z, a, b)}
    case Inr{+a} Inl{+b}:
      Inr{was(y, z, 0, b, a)}

def zero.all(ps: List<&2, U32>, +v: Bs(), +u: Bs(), +w: Bs(), h: Kp.Zero.all(ps, v, u), k: Kp.Zero.all(ps, u, w)) -> Kp.Zero.all(ps, v, w):
  match ps h k:
    case Nil{} _ _:
      Unit{}
    case Con{+p, rest} Tuple{+a, hs} Tuple{+b, ks}:
      (zero.of(Me.Read(v, 0, p), Me.Read(u, 0, p), Me.Read(w, 0, p), a, b), zero.all(rest, v, u, w, hs, ks))

# f: that the words 56 and 57 stay
def old(+v: Bs(), +u: Bs(), +w: Bs(), +f6: Kp.Same(0, 56, v, u), +f7: Kp.Same(0, 57, v, u), h: Kp.Old(v, u), k: Kp.Old(u, w)) -> Kp.Old(v, w):
  match h k:
    case _ Inr{Tuple{+a, +b}}:
      Inr{(two(Me.Read(v, 0, 56), Me.Read(u, 0, 56), Me.Read(w, 0, 42), f6, a), two(Me.Read(v, 0, 57), Me.Read(u, 0, 57), Me.Read(w, 0, 43), f7, b))}
    case Inl{Tuple{+c, +d}} Inl{Tuple{+a, +b}}:
      Inl{(two(Me.Read(v, 0, 42), Me.Read(u, 0, 42), Me.Read(w, 0, 42), c, a), two(Me.Read(v, 0, 43), Me.Read(u, 0, 43), Me.Read(w, 0, 43), d, b))}
    case Inr{Tuple{+c, +d}} Inl{Tuple{+a, +b}}:
      Inr{(two(Me.Read(v, 0, 56), Me.Read(u, 0, 42), Me.Read(w, 0, 42), c, a), two(Me.Read(v, 0, 57), Me.Read(u, 0, 43), Me.Read(w, 0, 43), d, b))}

# The end of the memory
# ---------------------

# a number that goes up twice, through two reads
def up.of(+x: Mu(), +y: Mu(), +z: Mu(), +a: U32, +b: U32, +c: U32, +d: U32, +ea: {x == Some{a} : Mu()}, +eb: {y == Some{b} : Mu()}, +l: S.Yes(U32.is_le(a, b)), +ec: {y == Some{c} : Mu()}, +ed: {z == Some{d} : Mu()}, +r: S.Yes(U32.is_le(c, d))) -> S.Yes(U32.is_le(a, d)):
  Od.le.trans(a, b, d, l, %Equal.sym(U32, b, c, one(y, b, c, eb, ec)) : S.Yes(U32.is_le(_, d)); r)

def sizes(+v: Bs(), +u: Bs(), +w: Bs(), h: Kp.Sizes(v, u), k: Kp.Sizes(u, w)) -> Kp.Sizes(v, w):
  (+a, (+b, (+ea, (+eb, +l)))) = h
  (+c, (+d, (+ec, (+ed, +r)))) = k
  (a, (d, (ea, (ed, up.of(W.Size(v, 1), W.Size(u, 1), W.Size(w, 1), a, b, c, d, ea, eb, l, ec, ed, r)))))

def up(+v: Bs(), +u: Bs(), +w: Bs(), h: Kp.Up(v, u), k: Kp.Up(u, w)) -> Kp.Up(v, w):
  (+a, (+b, (+ea, (+eb, +l)))) = h
  (+c, (+d, (+ec, (+ed, +r)))) = k
  (a, (d, (ea, (ed, up.of(Me.Read(v, 0, 28), Me.Read(u, 0, 28), Me.Read(w, 0, 28), a, b, c, d, ea, eb, l, ec, ed, r)))))

def up.left(+v: Bs(), +u: Bs(), +w: Bs(), +e: {Me.Read(u, 0, 28) == Me.Read(v, 0, 28) : Mu()}, k: Kp.Up(u, w)) -> Kp.Up(v, w):
  (+c, (+d, (+ec, +r))) = k
  (c, (d, (was(Me.Read(u, 0, 28), Me.Read(v, 0, 28), c, Equal.sym(Mu(), Me.Read(u, 0, 28), Me.Read(v, 0, 28), e), ec), r)))

def up.right(+v: Bs(), +u: Bs(), +w: Bs(), h: Kp.Up(v, u), +e: {Me.Read(w, 0, 28) == Me.Read(u, 0, 28) : Mu()}) -> Kp.Up(v, w):
  (+a, (+b, (+ea, (+eb, +l)))) = h
  (a, (b, (ea, (was(Me.Read(u, 0, 28), Me.Read(w, 0, 28), b, e, eb), l))))

def paged(+u: Bs(), +w: Bs(), +e: {Me.Read(w, 0, 28) == Me.Read(u, 0, 28) : Mu()}, +f: {Me.Read(w, 0, 29) == Me.Read(u, 0, 29) : Mu()}, s: Kp.Sizes(u, w), h: Kp.Paged(u)) -> Kp.Paged(w):
  (+a, (+b, (+ea, (+eb, +l)))) = s
  (+p, (+n, ((+x, +y), ((+c, +d), (+z, +r))))) = h
  (p, (b, ((was(Me.Read(u, 0, 28), Me.Read(w, 0, 28), U32.mul(p, 65536), e, x), was(Me.Read(u, 0, 29), Me.Read(w, 0, 29), 0, f, y)), ((c, d), (eb,
    Od.le.trans(U32.mul(p, 16384), n, b, r, %one(W.Size(u, 1), a, n, ea, z) : S.Yes(U32.is_le(_, b)); l))))))

def grows(+v: Bs(), +u: Bs(), +w: Bs(), s: Kp.Sizes(u, w), h: Kp.Grows(v, u), k: Kp.Grows(u, w)) -> Kp.Grows(v, w):
  match h k:
    case Inl{Tuple{+a, +b}} Inl{Tuple{+c, +d}}:
      Inl{(two(Me.Read(v, 0, 28), Me.Read(u, 0, 28), Me.Read(w, 0, 28), a, c), two(Me.Read(v, 0, 29), Me.Read(u, 0, 29), Me.Read(w, 0, 29), b, d))}
    case Inl{Tuple{+a, _}} Inr{Tuple{x, y}}:
      Inr{(up.left(v, u, w, a, x), y)}
    case Inr{Tuple{x, y}} Inl{Tuple{+c, +d}}:
      Inr{(up.right(v, u, w, x, c), paged(u, w, c, d, s, y))}
    case Inr{Tuple{x, _}} Inr{Tuple{z, t}}:
      Inr{(up(v, u, w, x, z), t)}

def ends(l: Nat, +v: Bs(), +u: Bs(), +w: Bs(), h: Kp.Ends(l, v, u), k: Kp.Ends(l, u, w)) -> Kp.Ends(l, v, w):
  match l h k:
    case 0n Tuple{Tuple{+a, +b}, _} Tuple{Tuple{+c, +d}, +r}:
      ((sizes(v, u, w, a, c), grows(v, u, w, c, b, d)), r)
    case 1n+_ +x +y:
      same.all([28, 29, 30, 31], v, u, w, x, y)

# The words that count
# --------------------

def count(+i: U32, +v: Bs(), +u: Bs(), +w: Bs(), h: Kp.Count(i, v, u), k: Kp.Count(i, u, w)) -> Kp.Count(i, v, w):
  (_, +a) = h
  (+x, +b) = k
  (x, zero.of(Me.Read(v, 1, U32.add(i, 1)), Me.Read(u, 1, U32.add(i, 1)), Me.Read(w, 1, U32.add(i, 1)), a, b))

def Two(+b: U32, +v: Bs(), +u: Bs()) -> Data:
  Gc.And(Kp.Count(U32.sub(U32.shrn(b, 2n), 1920), v, u), Kp.Count(U32.sub(U32.shrn(b, 2n), 2), v, u))

def counts.of(+b: U32, +v: Bs(), +u: Bs(), +w: Bs(), h: Two(b, v, u), k: Two(b, u, w)) -> Two(b, v, w):
  (+p, +q) = h
  (+x, +y) = k
  (count(U32.sub(U32.shrn(b, 2n), 1920), v, u, w, p, x), count(U32.sub(U32.shrn(b, 2n), 2), v, u, w, q, y))

def counts(+v: Bs(), +u: Bs(), +w: Bs(), +f: Kp.Same(0, 54, v, u), h: Kp.Counts(v, u), k: Kp.Counts(u, w)) -> Kp.Counts(v, w):
  (+b, (+eb, +p)) = h
  (+c, (+ec, +r)) = k
  (b, (eb, counts.of(b, v, u, w, p, %one(Me.Read(u, 0, 54), c, b, ec, was(Me.Read(v, 0, 54), Me.Read(u, 0, 54), b, f, eb)) : Two(_, u, w); r)))

# Together
# --------

def Three(+v: Bs(), +u: Bs()) -> Data:
  Gc.And(Kp.Same(0, 54, v, u), Gc.And(Kp.Same(0, 56, v, u), Kp.Same(0, 57, v, u)))

def fix(+v: Bs(), +u: Bs(), h: Kp.Same.all(Kp.Fixed(), v, u)) -> Three(v, u):
  (_, (_, (_, (_, (+a, (_, (+b, (+c, _)))))))) = h
  (a, (b, c))

def trans.of(+l: Nat, +v: Bs(), +u: Bs(), +w: Bs(), h: Kp.Keeps(l, v, u), k: Kp.Keeps(l, u, w), t: Three(v, u)) -> Kp.Keeps(l, v, w):
  ((+a, (+b, +c)), (+d, +e)) = h
  ((+a2, (+b2, +c2)), (+d2, +e2)) = k
  (+f, (+g, +i)) = t
  ((same.all(Kp.Fixed(), v, u, w, a, a2), (zero.all(Kp.Zeros(), v, u, w, b, b2), old(v, u, w, g, i, c, c2))), (ends(l, v, u, w, d, d2), counts(v, u, w, f, e, e2)))

def trans(+l: Nat, +v: Bs(), +u: Bs(), +w: Bs(), +h: Kp.Keeps(l, v, u), +k: Kp.Keeps(l, u, w)) -> Kp.Keeps(l, v, w):
  trans.of(l, v, u, w, h, k, fix(v, u, K.p2.fst(Kp.Same.all(Kp.Fixed(), v, u), Gc.And(Kp.Zero.all(Kp.Zeros(), v, u), Kp.Old(v, u)), K.p2.fst(Gc.And(Kp.Same.all(Kp.Fixed(), v, u), Gc.And(Kp.Zero.all(Kp.Zeros(), v, u), Kp.Old(v, u))), Gc.And(Kp.Ends(l, v, u), Kp.Counts(v, u)), h))))

# LEMMA
def on(+l: Nat, +v: Bs(), +u: Bs(), +w: Bs(), h: Kp.Kept(l, v, u), +k: Kp.Keeps(l, u, w)) -> Kp.Kept(l, v, w):
  match h:
    case Inl{+e}:
      Inr{%e : Kp.Keeps(l, _, w); k}
    case Inr{+x}:
      Inr{trans(l, v, u, w, x, k)}
