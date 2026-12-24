# Build: how many bytes the code of a program has
# ===============================================
#
# A function whose code has m bytes takes m + 2 of them in a module, or up to m + 5 when m is
# 2^14 or more; and a number without a function takes 4. So with the load of the objects
# (m + 7 for each function, ../../Flat/proofs/plain.bend) one knows the size of all numbers.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/index.bend as Ix
import ../../shared/wasm/host.bend as H
import ../../Naive/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Flat/proofs/plain.bend as Pl
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_nat.bend as T
import ../../Link/proofs/num_form.bend as Fo
import ../../Link/proofs/num_func.bend as F
import ../../Link/proofs/num_slots.bend as L
import ../../Link/proofs/num_parts.bend as P
import ../../Link/proofs/num_module.bend as M
import ../../Link/proofs/num_whole.bend as W
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ./status_sums.bend as Su
import ./plain_form.bend as Pf
import ./plain_sum.bend as Ps

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Halves
# ------

def half.mono(a: Nat, b: Nat, h: Le(a, b)) -> Le(Q.half(a), Q.half(b)):
  match a b:
    case 0n +c:
      Li.le.zero(Q.half(c))
    case 1n+0n +c:
      Li.le.zero(Q.half(c))
    case 1n+(1n+_) 0n:
      K.ff(Le(Q.half(a), Q.half(0n)), h)
    case 1n+(1n+_) 1n+0n:
      K.ff(Le(Q.half(a), Q.half(1n)), h)
    case 1n+(1n+c) 1n+(1n+d):
      half.mono(c, d, h)

def le.next(+a: Nat) -> Le(a, 1n+a):
  Li.lin([a], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})

def half.add(a: Nat, +b: Nat) -> Le(Nat.add(Q.half(a), Q.half(b)), Q.half(Nat.add(a, b))):
  match a:
    case 0n:
      K.le.refl(Q.half(b))
    case 1n+0n:
      half.mono(b, 1n+b, le.next(b))
    case 1n+(1n+c):
      half.add(c, b)

def halved.mono(k: Nat, +a: Nat, +b: Nat, h: Le(a, b)) -> Le(Q.halved(k, a), Q.halved(k, b)):
  match k:
    case 0n:
      h
    case 1n++j:
      halved.mono(j, Q.half(a), Q.half(b), half.mono(a, b, h))

def halved.add(k: Nat, +a: Nat, +b: Nat) -> Le(Nat.add(Q.halved(k, a), Q.halved(k, b)), Q.halved(k, Nat.add(a, b))):
  match k:
    case 0n:
      K.le.refl(Nat.add(a, b))
    case 1n++j:
      +c = Q.half(a)
      +d = Q.half(b)
      K.le.trans(Nat.add(Q.halved(j, c), Q.halved(j, d)), Q.halved(j, Nat.add(c, d)), Q.halved(j, Q.half(Nat.add(a, b))), halved.add(j, c, d), halved.mono(j, Nat.add(c, d), Q.half(Nat.add(a, b)), half.add(a, b)))

# The functions of an object
# --------------------------

def Bs() -> Data:
  List<&2, Ob.Body>

def Len(bs: Bs()) -> Nat:
  List.length(&2, Ob.Body, bs)

def bodies(bs: Bs()) -> Le(Nat.add(So.Bodies.room(bs), Nat.mul(36n, Len(bs))), Pl.Bodies.load(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{Ob.Body{_, +m, _}, +rest}:
      +r = So.Bodies.room(rest)
      +c = Len(rest)
      +l = Pl.Bodies.load(rest)
      Li.lin([m, r, c, l], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{36n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.mul{36n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}},
        Li.Ex.add{Li.Ex.add{Li.Ex.k{52n}, Li.Ex.v{0n}}, Li.Ex.v{3n}},
        {==}, (bodies(rest), {==}))

# The objects of a program
# ------------------------

# how many bytes the function f is with its size
def Room(f: Lk.Func) -> Nat:
  match f:
    case Lk.Func{_, _, _, _, _, _, w, _}:
      w

def Load(ps: List<&2, Nb.Part>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Nb.Part{_, o}, rest}:
      Nat.add(Pl.Obj.load(o), Load(rest))

def Count(ps: List<&2, Nb.Part>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Nb.Part{_, o}, rest}:
      Nat.add(Lk.Obj.count(o), Count(rest))

def fns.room(bs: Bs(), +h: Nt.Home, +u: Nat) -> {Ps.Fs(~Room, F.Fns.of(bs, h, u, Nil{})) == So.Bodies.room(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Nat, Nat, n => Nat.add(Lk.Body.room(b), n), Ps.Fs(~Room, F.Fns.of(rest, h, 1n+u, Nil{})), So.Bodies.room(rest), fns.room(rest, h, 1n+u))

def home.room(+h: Nt.Home, +o: Ob.Obj) -> {Ps.Home(~Room, h, o) == So.Bodies.room(Oj.Obj.bs(o)) : Nat}:
  Equal.trans(Nat, Ps.Home(~Room, h, o), So.Bodies.room(Lk.Obj.bodies(o)), So.Bodies.room(Oj.Obj.bs(o)), fns.room(Lk.Obj.bodies(o), h, 0n), Su.bodies.room(o))

def obj(o: Ob.Obj) -> Le(Nat.add(So.Bodies.room(Oj.Obj.bs(o)), Nat.mul(36n, Lk.Obj.count(o))), Pl.Obj.load(o)):
  match o:
    case Ob.Obj{_, _, +bs, _}:
      bodies(bs)

# FACT: the bytes of all functions of the objects, and 36 for each function
def parts(ps: List<&2, Nb.Part>) -> Le(Nat.add(Ps.Homes(~Room, ps), Nat.mul(36n, Count(ps))), Load(ps)):
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{+h, +o}, +rest}:
      +x = So.Bodies.room(Oj.Obj.bs(o))
      +r = Ps.Homes(~Room, rest)
      +c = Lk.Obj.count(o)
      +d = Count(rest)
      +m = Pl.Obj.load(o)
      +l = Load(rest)
      %Equal.sym(Nat, Ps.Home(~Room, h, o), x, home.room(h, o)) : Le(Nat.add(Nat.add(_, r), Nat.mul(36n, Nat.add(c, d))), Nat.add(m, l))
      Li.lin([x, c, m, r, d, l], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{36n, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{36n, Li.Ex.v{4n}}}, Li.Ex.v{5n}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.mul{36n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}},
        Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}},
        {==}, (obj(o), (parts(rest), {==})))

# All numbers
# -----------

def slots(ss: L.Ss()) -> Le(Nat.add(Lk.Slots.size(ss), Nat.mul(18n, L.Fill(ss))), Nat.add(Ps.Ss(~Room, ss), Nat.mul(18n, L.Len(ss)))):
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      Li.lin([Lk.Slots.size(rest), L.Fill(rest), Ps.Ss(~Room, rest), L.Len(rest)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{18n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{18n, Li.Ex.v{3n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{18n}, Li.Ex.v{0n}}, Li.Ex.mul{18n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{18n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}, {==}, (slots(rest), {==}))
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, _, +w, _}}, +rest}:
      Li.lin([Lk.Slots.size(rest), L.Fill(rest), Ps.Ss(~Room, rest), L.Len(rest), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{18n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{18n, Li.Ex.v{3n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Ex.mul{18n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}, Li.Ex.mul{18n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}, {==}, (slots(rest), {==}))

def size.plus(a: Lk.Sum, b: Lk.Sum) -> {M.Size(P.Plus(a, b)) == Nat.add(M.Size(a), M.Size(b)) : Nat}:
  match a b:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

# FACT: a number without a function takes 18 bytes
def sum(ps: P.Ps()) -> Le(Nat.add(M.Size(P.Sum(ps)), Nat.mul(18n, P.Fill(ps))), Nat.add(Ps.Ps(~Room, ps), Nat.mul(18n, P.Total(ps)))):
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      +s = Lk.Slots.size(ss)
      +t = M.Size(P.Sum(rest))
      %Equal.sym(Nat, M.Size(P.Plus(Lk.Slots.sum(ss, i), P.Sum(rest))), Nat.add(s, t), size.plus(Lk.Slots.sum(ss, i), P.Sum(rest))) : Le(Nat.add(_, Nat.mul(18n, Nat.add(L.Fill(ss), P.Fill(rest)))), Nat.add(Nat.add(Ps.Ss(~Room, ss), Ps.Ps(~Room, rest)), Nat.mul(18n, Nat.add(L.Len(ss), P.Total(rest)))))
      Li.lin([s, L.Fill(ss), Ps.Ss(~Room, ss), L.Len(ss), t, P.Fill(rest), Ps.Ps(~Room, rest), P.Total(rest)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{18n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{18n, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{18n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.mul{18n, Li.Ex.v{7n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.mul{18n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{5n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{6n}}, Li.Ex.mul{18n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{7n}}}}, {==}, (slots(ss), (sum(rest), {==})))
