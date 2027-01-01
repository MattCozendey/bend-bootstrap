# Build: how many bytes the code of a program has
# ===============================================
#
# A function whose code has m bytes takes m + 2 of them in a module, or up to m + 5 when m is
# 2^14 or more; and a number without a function takes 4. So with the load of the objects
# (m + 7 for each function, ../../Flat/proofs/plain.bend) one knows the size of all numbers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/object.bend as Oj
import ../../../../Shared/proofs/nat.bend as T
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
import ../../../../Shared/proofs/u32.bend as U321
import ../../Flat/proofs/plain.bend as Pla
import ../../../shared/parts.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nu

# Halves
# ------

def half.mono(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Q.half(a), Q.half(b)) == True{} : Bool}:
  match a b:
    case 0n +c:
      Li.le.zero(Q.half(c))
    case 1n+0n +c:
      Li.le.zero(Q.half(c))
    case 1n+(1n+_) 0n:
      K.ff({Nat.is_le(Q.half(a), Q.half(0n)) == True{} : Bool}, h)
    case 1n+(1n+_) 1n+0n:
      K.ff({Nat.is_le(Q.half(a), Q.half(1n)) == True{} : Bool}, h)
    case 1n+(1n+c) 1n+(1n+d):
      half.mono(c, d, h)

def le.next(+a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  Li.lin([a], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})

def half.add(a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(Q.half(a), Q.half(b)), Q.half(Nat.add(a, b))) == True{} : Bool}:
  match a:
    case 0n:
      K.le.refl(Q.half(b))
    case 1n+0n:
      half.mono(b, 1n+b, le.next(b))
    case 1n+(1n+c):
      half.add(c, b)

def halved.mono(k: Nat, +a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Q.halved(k, a), Q.halved(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++j:
      halved.mono(j, Q.half(a), Q.half(b), half.mono(a, b, h))

def halved.add(k: Nat, +a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(Q.halved(k, a), Q.halved(k, b)), Q.halved(k, Nat.add(a, b))) == True{} : Bool}:
  match k:
    case 0n:
      K.le.refl(Nat.add(a, b))
    case 1n++j:
      +c = Q.half(a)
      +d = Q.half(b)
      K.le.trans(Nat.add(Q.halved(j, c), Q.halved(j, d)), Q.halved(j, Nat.add(c, d)), Q.halved(j, Q.half(Nat.add(a, b))), halved.add(j, c, d), halved.mono(j, Nat.add(c, d), Q.half(Nat.add(a, b)), half.add(a, b)))

# One function
# ------------

def seven(+q: Nat, +h: {N.fits(7n, q) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(q), 128) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(q), 128), Nat.is_lt(U32.to_nat(U32.from_nat(q)), U32.to_nat(128)), T.lt.to(U32.from_nat(q), 128)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(q)), q, U321.to.from(q, N.fits.more(7n, Nu.n25(), q, h))) : {Nat.is_lt(_, U32.to_nat(128)) == True{} : Bool}
  W.fits.two(7n, q, h)

def tail.one(+m: Nat, +h: {N.fits(14n, m) == True{} : Bool}) -> {Lk.Uleb.room.go(4n, U32.shrn(U32.from_nat(m), 7n)) == 1n : Nat}:
  +q = Q.halved(7n, m)
  %Equal.sym(U32, U32.shrn(U32.from_nat(m), 7n), U32.from_nat(q), U321.shrn(7n, m, N.fits.more(14n, Nu.n18(), m, h))) : {Lk.Uleb.room.go(4n, _) == 1n : Nat}
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(q), 128), True{}, seven(q, Pf.halved.fits(7n, 7n, m, h))) : {Lk.Room.if(_, u => Lk.Uleb.room.go(3n, U32.shrn(U32.from_nat(q), 7n))) == 1n : Nat}
  {==}

def room.two(b: Bool, +n: Nat, h: {n == 1n : Nat}) -> {Nat.is_le(Lk.Room.if(b, u => n), 2n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Nat, n, 1n, h) : {Nat.is_le(1n+_, 2n) == True{} : Bool}
      {==}

# the size of a code of fewer than 2^14 bytes takes at most 2 bytes
def uleb.two(+m: Nat, h: {N.fits(14n, m) == True{} : Bool}) -> {Nat.is_le(Lk.Uleb.room(U32.from_nat(m)), 2n) == True{} : Bool}:
  room.two(U32.is_lt(U32.from_nat(m), 128), Lk.Uleb.room.go(4n, U32.shrn(U32.from_nat(m), 7n)), tail.one(m, h))

def body.if(q: Nat, +m: Nat, e: {Q.halved(14n, m) == q : Nat}) -> {Nat.is_le(Nat.add(Nat.mul(4n, Lk.Sized.room(m)), Nu.n19()), Nat.add(Nat.mul(4n, 7n+m), Nat.mul(11n, q))) == True{} : Bool}:
  match q:
    case 0n:
      Li.lin([Lk.Uleb.room(U32.from_nat(m)), m], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{Nu.n19()}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{1n}}}, Li.Ex.mul{11n, Li.Ex.k{0n}}}, {==}, (uleb.two(m, Fo.zero.fits(14n, m, e)), {==}))
    case 1n++j:
      Li.lin([Lk.Uleb.room(U32.from_nat(m)), m, j], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{Nu.n19()}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{1n}}}, Li.Ex.mul{11n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, {==}, (Sm.room.le(5n, U32.from_nat(m)), {==}))

# The functions of an object
# --------------------------

def Bs() -> Data:
  List<&2, Ob.Body>

def Len(bs: Bs()) -> Nat:
  List.length(&2, Ob.Body, bs)

# what a load of x bytes has at most: 3 more for each 2^14 of them
def Large(+x: Nat) -> Nat:
  Q.halved(14n, x)

def bodies(bs: Bs()) -> {Nat.is_le(Nat.add(Nat.mul(4n, So.Bodies.room(bs)), Nat.mul(Nu.n19(), Len(bs))), Nat.add(Nat.mul(4n, Pla.Bodies.load(bs)), Nat.mul(11n, Large(Pla.Bodies.load(bs))))) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Ob.Body{_, +m, _}, +rest}:
      +l = Pla.Bodies.load(rest)
      +x = Lk.Sized.room(m)
      +r = So.Bodies.room(rest)
      +c = Len(rest)
      +k = Large(Nat.add(7n+m, l))
      +a = Large(m)
      +b = Large(l)
      Li.lin([x, m, a, r, c, l, b, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{Nu.n19()}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{1n}}}, Li.Ex.mul{11n, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{Nu.n19(), Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.mul{11n, Li.Ex.v{6n}}}}, Li.Hy{11n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{6n}}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.mul{Nu.n19(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{1n}}, Li.Ex.v{5n}}}, Li.Ex.mul{11n, Li.Ex.v{7n}}}, {==}, (body.if(Q.halved(14n, m), m, {==}), (bodies(rest), (K.le.trans(Nat.add(a, b), Large(Nat.add(m, l)), k, halved.add(14n, m, l), halved.mono(14n, Nat.add(m, l), Nat.add(7n+m, l), Li.lin([m, l], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==}))), {==}))))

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
    case Con{Pt.Part{_, o}, rest}:
      Nat.add(Pla.Obj.load(o), Load(rest))

def Count(ps: List<&2, Nb.Part>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Pt.Part{_, o}, rest}:
      Nat.add(Lk.Obj.count(o), Count(rest))

def fns.room(bs: Bs(), +h: Nt.Home, +u: Nat) -> {Ps.Fs(~Room, F.Fns.of(bs, h, u, Nil{})) == So.Bodies.room(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Nat, Nat, n => Nat.add(Lk.Body.room(b), n), Ps.Fs(~Room, F.Fns.of(rest, h, 1n+u, Nil{})), So.Bodies.room(rest), fns.room(rest, h, 1n+u))

def home.room(+h: Nt.Home, +o: Ob.Obj) -> {Ps.Home(~Room, h, o) == So.Bodies.room(Oj.Obj.bs(o)) : Nat}:
  Equal.trans(Nat, Ps.Home(~Room, h, o), So.Bodies.room(Lk.Obj.bodies(o)), So.Bodies.room(Oj.Obj.bs(o)), fns.room(Lk.Obj.bodies(o), h, 0n), Su.bodies.room(o))

def obj(o: Ob.Obj) -> {Nat.is_le(Nat.add(Nat.mul(4n, So.Bodies.room(Oj.Obj.bs(o))), Nat.mul(Nu.n19(), Lk.Obj.count(o))), Nat.add(Nat.mul(4n, Pla.Obj.load(o)), Nat.mul(11n, Large(Pla.Obj.load(o))))) == True{} : Bool}:
  match o:
    case Ob.Obj{_, _, +bs, _}:
      bodies(bs)

# FACT: the bytes of all functions of the objects, and 19 for each function
def parts(ps: List<&2, Nb.Part>) -> {Nat.is_le(Nat.add(Nat.mul(4n, Ps.Homes(~Room, ps)), Nat.mul(Nu.n19(), Count(ps))), Nat.add(Nat.mul(4n, Load(ps)), Nat.mul(11n, Large(Load(ps))))) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Pt.Part{+h, +o}, +rest}:
      +x = So.Bodies.room(Oj.Obj.bs(o))
      +r = Ps.Homes(~Room, rest)
      +c = Lk.Obj.count(o)
      +d = Count(rest)
      +m = Pla.Obj.load(o)
      +l = Load(rest)
      +a = Large(m)
      +b = Large(l)
      +k = Large(Nat.add(m, l))
      %Equal.sym(Nat, Ps.Home(~Room, h, o), x, home.room(h, o)) : {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(_, r)), Nat.mul(Nu.n19(), Nat.add(c, d))), Nat.add(Nat.mul(4n, Nat.add(m, l)), Nat.mul(11n, k))) == True{} : Bool}
      Li.lin([x, c, m, a, r, d, l, b, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n19(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.mul{11n, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.mul{Nu.n19(), Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.mul{11n, Li.Ex.v{7n}}}}, Li.Hy{11n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{7n}}, Li.Ex.v{8n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}}, Li.Ex.mul{Nu.n19(), Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{5n}}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{6n}}}, Li.Ex.mul{11n, Li.Ex.v{8n}}}, {==}, (obj(o), (parts(rest), (halved.add(14n, m, l), {==}))))

# All numbers
# -----------

def slots(ss: L.Ss()) -> {Nat.is_le(Nat.add(Lk.Slots.size(ss), Nat.mul(4n, L.Fill(ss))), Nat.add(Ps.Ss(~Room, ss), Nat.mul(4n, L.Len(ss)))) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      Li.lin([Lk.Slots.size(rest), L.Fill(rest), Ps.Ss(~Room, rest), L.Len(rest)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}, {==}, (slots(rest), {==}))
    case Con{Lk.Slot.fn{Lk.Func{_, _, _, _, _, _, +w, _}}, +rest}:
      Li.lin([Lk.Slots.size(rest), L.Fill(rest), Ps.Ss(~Room, rest), L.Len(rest), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}, {==}, (slots(rest), {==}))

def size.plus(a: Lk.Sum, b: Lk.Sum) -> {M.Size(P.Plus(a, b)) == Nat.add(M.Size(a), M.Size(b)) : Nat}:
  match a b:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

# FACT: a number without a function takes 4 bytes
def sum(ps: P.Ps()) -> {Nat.is_le(Nat.add(M.Size(P.Sum(ps)), Nat.mul(4n, P.Fill(ps))), Nat.add(Ps.Ps(~Room, ps), Nat.mul(4n, P.Total(ps)))) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      +s = Lk.Slots.size(ss)
      +t = M.Size(P.Sum(rest))
      %Equal.sym(Nat, M.Size(P.Plus(Lk.Slots.sum(ss, i), P.Sum(rest))), Nat.add(s, t), size.plus(Lk.Slots.sum(ss, i), P.Sum(rest))) : {Nat.is_le(Nat.add(_, Nat.mul(4n, Nat.add(L.Fill(ss), P.Fill(rest)))), Nat.add(Nat.add(Ps.Ss(~Room, ss), Ps.Ps(~Room, rest)), Nat.mul(4n, Nat.add(L.Len(ss), P.Total(rest))))) == True{} : Bool}
      Li.lin([s, L.Fill(ss), Ps.Ss(~Room, ss), L.Len(ss), t, P.Fill(rest), Ps.Ps(~Room, rest), P.Total(rest)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.mul{4n, Li.Ex.v{7n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{5n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{6n}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{7n}}}}, {==}, (slots(ss), (sum(rest), {==})))
