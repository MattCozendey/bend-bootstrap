# The number of dispatches that a turn takes with lanes
# =====================================================
#
# UNFINISHED: only that Went of lanes_went.bend is what a dispatch does is not proven here; Lane.law has to say it. The number of handover/progress.txt. Rank(t, most, a, r, bs, n): the parts of the state, the most important one first,
# are the digits of a number that is at most n. FACT falls: each dispatch makes it less, whatever the driver chose and whether other lanes answer. FACT begins: at the start of a turn n is Cap, which knows only how many steps of Flow
# the turn takes, and the most turns of a call. So a turn takes at most Cap dispatches.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as B
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/proofs/left.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_digits.bend as D
import ./lanes_table.bend as T
import ./lanes_went.bend as W
import ./lanes_costs.bend as C
import ./lanes_fold.bend as F
import ./lanes_forward.bend as Fo
import ./lanes_gone.bend as Go

def Ns() -> Data:
  D.Ns()

def On(+xs: Ns(), +ys: Ns()) -> Ns():
  List.append(&2, Nat, xs, ys)

# Two lists of parts
# ------------------

def Long(xs: Ns(), ys: Ns()) -> Data:
  match xs ys:
    case Nil{} Nil{}:
      Unit
    case Con{_, r} Con{_, q}:
      Long(r, q)
    case _ _:
      {False{} == True{} : Bool}

# xs comes before ys, or it is ys and nothing moved
def Below(+moved: Bool, xs: Ns(), ys: Ns()) -> Data:
  match xs ys:
    case Nil{} Nil{}:
      {moved == False{} : Bool}
    case Con{+x, r} Con{+y, q}:
      Either<&2, &2, K.P2(T.Le(1n+x, y), Long(r, q)), K.P2({x == y : Nat}, Below(moved, r, q))>
    case _ _:
      {False{} == True{} : Bool}

def long.of(xs: Ns(), ys: Ns(), +m: Bool, h: Below(m, xs, ys)) -> Long(xs, ys):
  match xs ys h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{_, +r} Con{_, +q} Inl{x}:
      (_, l) = x
      l
    case Con{_, +r} Con{_, +q} Inr{x}:
      (_, b) = x
      long.of(r, q, m, b)
    case Nil{} Con{+y, +q} +z:
      K.ff(Long(Nil{}, Con{y, q}), z)
    case Con{+x, +r} Nil{} +z:
      K.ff(Long(Con{x, r}, Nil{}), z)

def long.then(xs: Ns(), ys: Ns(), zs: Ns(), h: Long(xs, ys), k: Long(ys, zs)) -> Long(xs, zs):
  match xs ys zs:
    case Nil{} Nil{} Nil{}:
      Unit{}
    case Con{_, +r} Con{_, +q} Con{_, +p}:
      long.then(r, q, p, h, k)
    case Nil{} Con{+y, +q} +zs0:
      K.ff(Long(Nil{}, zs0), h)
    case Con{+x, +r} Nil{} +zs0:
      K.ff(Long(Con{x, r}, zs0), h)
    case Nil{} Nil{} Con{+z, +p}:
      K.ff(Long(Nil{}, Con{z, p}), k)
    case Con{+x, +r} Con{+y, +q} Nil{}:
      K.ff(Long(Con{x, r}, Nil{}), k)

def Lower(+x: Nat, +y: Nat, +r: Ns(), +q: Ns()) -> Data:
  K.P2(T.Le(1n+x, y), Long(r, q))

def Equals(+m: Bool, +x: Nat, +y: Nat, +r: Ns(), +q: Ns()) -> Data:
  K.P2({x == y : Nat}, Below(m, r, q))

def low.low(+x: Nat, +y: Nat, +z: Nat, +r: Ns(), +q: Ns(), +p: Ns(), u: Lower(x, y, r, q), v: Lower(y, z, q, p)) -> Lower(x, z, r, p):
  (l, f) = u
  (m, g) = v
  (K.le.trans(1n+x, y, z, l, K.le.trans(y, 1n+y, z, K.le.succ(y, y, K.le.refl(y)), m)), long.then(r, q, p, f, g))

def low.same(+b: Bool, +x: Nat, +y: Nat, +z: Nat, +r: Ns(), +q: Ns(), +p: Ns(), u: Lower(x, y, r, q), v: Equals(b, y, z, q, p)) -> Lower(x, z, r, p):
  (l, f) = u
  (e, g) = v
  ((%e : T.Le(1n+x, _); l), long.then(r, q, p, f, long.of(q, p, b, g)))

def same.low(+a: Bool, +x: Nat, +y: Nat, +z: Nat, +r: Ns(), +q: Ns(), +p: Ns(), u: Equals(a, x, y, r, q), v: Lower(y, z, q, p)) -> Lower(x, z, r, p):
  (e, f) = u
  (m, g) = v
  ((%Equal.sym(Nat, x, y, e) : T.Le(1n+_, z); m), long.then(r, q, p, long.of(r, q, a, f), g))

def same.same(+a: Bool, +b: Bool, +x: Nat, +y: Nat, +z: Nat, +r: Ns(), +q: Ns(), +p: Ns(), u: Equals(a, x, y, r, q), v: Equals(b, y, z, q, p), ih: Below(a, r, q) -> Below(b, q, p) -> Below(Bool.or(b, a), r, p)) -> Equals(Bool.or(b, a), x, z, r, p):
  (e, f) = u
  (d, g) = v
  (Equal.trans(Nat, x, y, z, e, d), ih(f)(g))

def below.con(+x: Nat, +y: Nat, +z: Nat, +r: Ns(), +q: Ns(), +p: Ns(), +a: Bool, +b: Bool, h: Below(a, Con{x, r}, Con{y, q}), k: Below(b, Con{y, q}, Con{z, p}), ih: Below(a, r, q) -> Below(b, q, p) -> Below(Bool.or(b, a), r, p)) -> Below(Bool.or(b, a), Con{x, r}, Con{z, p}):
  match h k:
    case Inl{u} Inl{v}:
      Inl{low.low(x, y, z, r, q, p, u, v)}
    case Inl{u} Inr{v}:
      Inl{low.same(b, x, y, z, r, q, p, u, v)}
    case Inr{u} Inl{v}:
      Inl{same.low(a, x, y, z, r, q, p, u, v)}
    case Inr{u} Inr{v}:
      Inr{same.same(a, b, x, y, z, r, q, p, u, v, ih)}

# FACT: one after the other
def below.then(xs: Ns(), ys: Ns(), zs: Ns(), +a: Bool, +b: Bool, h: Below(a, xs, ys), k: Below(b, ys, zs)) -> Below(Bool.or(b, a), xs, zs):
  match xs ys zs:
    case Nil{} Nil{} Nil{}:
      F.no.join(b, a, k, h)
    case Con{+x, +r} Con{+y, +q} Con{+z, +p}:
      below.con(x, y, z, r, q, p, a, b, h, k, f => g => below.then(r, q, p, a, b, f, g))
    case Nil{} Con{+y, +q} +zs0:
      K.ff(Below(Bool.or(b, a), Nil{}, zs0), h)
    case Con{+x, +r} Nil{} +zs0:
      K.ff(Below(Bool.or(b, a), Con{x, r}, zs0), h)
    case Nil{} Nil{} Con{+z, +p}:
      K.ff(Below(Bool.or(b, a), Nil{}, Con{z, p}), k)
    case Con{+x, +r} Con{+y, +q} Nil{}:
      K.ff(Below(Bool.or(b, a), Con{x, r}, Nil{}), k)

# each part is below b
def Each(xs: Ns(), +b: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, r}:
      K.P2(T.Le(1n+x, b), Each(r, b))

def small.of(xs: Ns(), ys: Ns(), +b: Nat, h: Each(xs, b), l: Long(xs, ys)) -> D.Small(xs, ys, b):
  match xs ys:
    case Nil{} Nil{}:
      Unit{}
    case Con{+x, +r} Con{+y, +q}:
      (a, c) = h
      (a, small.of(r, q, b, c, l))
    case Nil{} Con{+y, +q}:
      K.ff(D.Small(Nil{}, Con{y, q}, b), l)
    case Con{+x, +r} Nil{}:
      K.ff(D.Small(Con{x, r}, Nil{}, b), l)

# FACT: the number falls
def less(xs: Ns(), ys: Ns(), +b: Nat, +p: Nat, h: Below(True{}, xs, ys), e: Each(xs, b)) -> T.Le(1n+D.Num(xs, b, p), D.Num(ys, b, p)):
  match xs ys h:
    case Nil{} Nil{} +z:
      K.ft(T.Le(1n+p, p), z)
    case Con{+x, +r} Con{+y, +q} Inl{u}:
      (l, f) = u
      (_, c) = e
      D.less(r, q, b, Nat.add(x, Nat.mul(p, b)), Nat.add(y, Nat.mul(p, b)), B.le.add2(1n+x, Nat.mul(p, b), y, Nat.mul(p, b), l, K.le.refl(Nat.mul(p, b))), small.of(r, q, b, c, f))
    case Con{+x, +r} Con{+y, +q} Inr{u}:
      (d, f) = u
      (_, c) = e
      (%d : T.Le(1n+D.Num(r, b, Nat.add(x, Nat.mul(p, b))), D.Num(q, b, Nat.add(_, Nat.mul(p, b)))); less(r, q, b, Nat.add(x, Nat.mul(p, b)), f, c))
    case Nil{} Con{+y, +q} +z:
      K.ff(T.Le(1n+p, D.Num(Con{y, q}, b, p)), z)
    case Con{+x, +r} Nil{} +z:
      K.ff(T.Le(1n+D.Num(Con{x, r}, b, p), p), z)

# The parts of a state
# --------------------

# o: the steps that the program has left. w: the weight of the jobs
def Parts(+two: Nat, +a: S.All, +o: Nat, +w: Nat, +r: Nat, +bs: Mm.Buffers) -> Ns():
  On(W.Before(two, a, bs), Con{o, On(W.Place(two, a, bs), Con{w, W.After(two, a, r, bs)})})

def split.up(-a: Nat, -b: Nat, h: Either<&2, &2, T.Le(1n+a, b), {a == b : Nat}>) -> Either<&2, &2, T.Le(2n+a, 1n+b), {1n+a == 1n+b : Nat}>:
  match h:
    case Inl{l}:
      Inl{l}
    case Inr{e}:
      Inr{Equal.cong(Nat, Nat, z => 1n+z, a, b, e)}

def split(a: Nat, b: Nat, h: T.Le(a, b)) -> Either<&2, &2, T.Le(1n+a, b), {a == b : Nat}>:
  match a b:
    case 0n 0n:
      Inr{{==}}
    case 0n 1n+(+q):
      Inl{K.le.of_zero(q)}
    case 1n+(+p) 1n+(+q):
      split.up(p, q, split(p, q, h))
    case 1n+(+p) 0n:
      K.ff(Either<&2, &2, T.Le(2n+p, 0n), {1n+p == 0n : Nat}>, h)

def long.refl(xs: Ns()) -> Long(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{_, +r}:
      long.refl(r)

def below.refl(xs: Ns()) -> Below(False{}, xs, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Inr{({==}, below.refl(r))}

def before.on(xs: Ns(), +m: Bool, +ys: Ns(), +zs: Ns(), h: Below(m, ys, zs)) -> Below(m, On(xs, ys), On(xs, zs)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      Inr{({==}, before.on(r, m, ys, zs, h))}

def before.same(+xs: Ns(), +ys: Ns(), e: {xs == ys : Ns()}, +m: Bool, +us: Ns(), +vs: Ns(), h: Below(m, us, vs)) -> Below(m, On(ys, us), On(xs, vs)):
  %Equal.sym(Ns(), xs, ys, e) : Below(m, On(ys, us), On(_, vs))
  before.on(ys, m, us, vs, h)

def long.on(xs: Ns(), ys: Ns(), +us: Ns(), +vs: Ns(), h: Long(xs, ys), k: Long(us, vs)) -> Long(On(xs, us), On(ys, vs)):
  match xs ys:
    case Nil{} Nil{}:
      k
    case Con{_, +r} Con{_, +q}:
      long.on(r, q, us, vs, h, k)
    case Nil{} Con{+y, +q}:
      K.ff(Long(us, On(Con{y, q}, vs)), h)
    case Con{+x, +r} Nil{}:
      K.ff(Long(On(Con{x, r}, us), vs), h)

# What W.Lex says
# ---------------

def lex.con(+x: Nat, +y: Nat, +r: Ns(), +q: Ns(), -more: Data, +us: Ns(), +vs: Ns(), +l: Long(q, r), +k: Long(us, vs), h: Gc.Alt(Gc.Le(1n+y, x), Gc.And({x == y : Nat}, W.Lex(r, q, more))), ih: W.Lex(r, q, more) -> Below(True{}, On(q, us), On(r, vs))) ->
  Below(True{}, Con{y, On(q, us)}, Con{x, On(r, vs)}):
  match h:
    case Inl{z}:
      Inl{(z, long.on(q, r, us, vs, l, k))}
    case Inr{z}:
      (e, g) = z
      Inr{(Equal.sym(Nat, x, y, e), ih(g))}

# us are the parts after ys, and vs those after xs
def lex.on(xs: Ns(), ys: Ns(), -more: Data, +us: Ns(), +vs: Ns(), +l: Long(ys, xs), +k: Long(us, vs), h: W.Lex(xs, ys, more), f: more -> Below(True{}, us, vs)) -> Below(True{}, On(ys, us), On(xs, vs)):
  match xs ys:
    case Nil{} Nil{}:
      f(h)
    case Con{+x, +r} Con{+y, +q}:
      lex.con(x, y, r, q, more, us, vs, l, k, h, g => lex.on(r, q, more, us, vs, l, k, g, f))
    case Nil{} Con{+y, +q}:
      K.ff(Below(True{}, On(Con{y, q}, us), vs), h)
    case Con{+x, +r} Nil{}:
      K.ff(Below(True{}, us, On(Con{x, r}, vs)), h)

# a first case that does not look at a part
def Cases(+xs: Ns(), +ys: Ns(), -X: Data, -Y: Data) -> Data:
  Either<&2, &2, K.P2({xs == ys : Ns()}, X), W.Lex(xs, ys, Y)>

def cases.up(+x: Nat, +y: Nat, +r: Ns(), +q: Ns(), -X: Data, -Y: Data, +e: {x == y : Nat}, h: Cases(r, q, X, Y)) -> Cases(Con{x, r}, Con{y, q}, X, Y):
  match h:
    case Inl{z}:
      (d, g) = z
      Inl{((%e : {Con{x, r} == Con{_, q} : Ns()}; Equal.cong(Ns(), Ns(), l => Con{x, l}, r, q, d)), g)}
    case Inr{z}:
      Inr{Inr{(e, z)}}

def cases.con(+x: Nat, +y: Nat, +r: Ns(), +q: Ns(), -X: Data, -Y: Data, -M: Data, h: Gc.Alt(Gc.Le(1n+y, x), Gc.And({x == y : Nat}, W.Lex(r, q, M))), ih: W.Lex(r, q, M) -> Cases(r, q, X, Y)) -> Cases(Con{x, r}, Con{y, q}, X, Y):
  match h:
    case Inl{z}:
      Inr{Inl{z}}
    case Inr{z}:
      (e, g) = z
      cases.up(x, y, r, q, X, Y, e, ih(g))

def end.case(-X: Data, -Y: Data, h: Either<&2, &2, X, Y>) -> Cases(Nil{}, Nil{}, X, Y):
  match h:
    case Inl{x}:
      Inl{({==}, x)}
    case Inr{y}:
      Inr{y}

def cases(xs: Ns(), ys: Ns(), -X: Data, -Y: Data, -M: Data, h: W.Lex(xs, ys, M), f: M -> Either<&2, &2, X, Y>) -> Cases(xs, ys, X, Y):
  match xs ys:
    case Nil{} Nil{}:
      end.case(X, Y, f(h))
    case Con{+x, +r} Con{+y, +q}:
      cases.con(x, y, r, q, X, Y, M, h, g => cases(r, q, X, Y, M, g, f))
    case Nil{} Con{+y, +q}:
      K.ff(Cases(Nil{}, Con{y, q}, X, Y), h)
    case Con{+x, +r} Nil{}:
      K.ff(Cases(Con{x, r}, Nil{}, X, Y), h)

def end.con(+x: Nat, +y: Nat, +r: Ns(), +q: Ns(), +l: Long(q, r), h: Gc.Alt(Gc.Le(1n+y, x), Gc.And({x == y : Nat}, W.Lex(r, q, W.No()))), ih: W.Lex(r, q, W.No()) -> Below(True{}, q, r)) -> Below(True{}, Con{y, q}, Con{x, r}):
  match h:
    case Inl{z}:
      Inl{(z, l)}
    case Inr{z}:
      (e, g) = z
      Inr{(Equal.sym(Nat, x, y, e), ih(g))}

def lex.end(xs: Ns(), ys: Ns(), +l: Long(ys, xs), h: W.Lex(xs, ys, W.No())) -> Below(True{}, ys, xs):
  match xs ys:
    case Nil{} Nil{}:
      K.ff(Below(True{}, Nil{}, Nil{}), h)
    case Con{+x, +r} Con{+y, +q}:
      end.con(x, y, r, q, l, h, g => lex.end(r, q, l, g))
    case Nil{} Con{+y, +q}:
      K.ff(Below(True{}, Con{y, q}, Nil{}), h)
    case Con{+x, +r} Nil{}:
      K.ff(Below(True{}, Nil{}, Con{x, r}), h)

# A step
# ------

# after the step: the steps d and the table t2 of b, and its parts come before those of a
def To(+m: Bool, +bl: C.Bs(), +two: Nat, +most: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Nat, d => Sigma<&2, &2, T.Rows(), t2 => K.P2(Fo.Inv(bl, b, d, t2, most), Below(m, Parts(two, b, d, T.Sum(t2), q, u), Parts(two, a, o, T.Sum(t), r, bs)))>>

def Goes(+must: Bool, +n: Nat, +d: Nat, +o: Nat, +w2: Nat, +w: Nat) -> Data:
  Either<&2, &2, T.Le(1n+d, o), K.P2({n == 0n : Nat}, K.P2({d == o : Nat}, T.Le(Nat.add(F.Bit(must), w2), w)))>

# the parts from Own on. A2, A: those after Jobs. P2, P: those before
def tail.long(+w2: Nat, +w: Nat, +p2: Ns(), +p: Ns(), +a2: Ns(), +a: Ns(), +lp: Long(p2, p), +la: Long(a2, a)) -> Long(On(p2, Con{w2, a2}), On(p, Con{w, a})):
  long.on(p2, p, Con{w2, a2}, Con{w, a}, lp, la)

# a job fell
def fell.tail(+n: Nat, +d: Nat, +o: Nat, +w2: Nat, +w: Nat, +p2: Ns(), +p: Ns(), +a2: Ns(), +a: Ns(), +lp: Long(p2, p), +la: Long(a2, a), e: {p == p2 : Ns()}, h: Goes(True{}, n, d, o, w2, w)) -> Below(True{}, Con{d, On(p2, Con{w2, a2})}, Con{o, On(p, Con{w, a})}):
  match h:
    case Inl{l}:
      Inl{(l, tail.long(w2, w, p2, p, a2, a, lp, la))}
    case Inr{x}:
      (_, (f, l)) = x
      Inr{(f, before.same(p, p2, e, True{}, Con{w2, a2}, Con{w, a}, Inl{(l, la)}))}

def less.or(+m: Bool, +w2: Nat, +w: Nat, +a2: Ns(), +a: Ns(), +la: Long(a2, a), h: Either<&2, &2, T.Le(1n+w2, w), {w2 == w : Nat}>, k: Below(m, a2, a)) -> Below(m, Con{w2, a2}, Con{w, a}):
  match h:
    case Inl{l}:
      Inl{(l, la)}
    case Inr{e}:
      Inr{(e, k)}

# something else moved
def Else(+n: Nat, +p2: Ns(), +p: Ns(), +a2: Ns(), +a: Ns()) -> Data:
  Gc.Alt(Gc.Le(1n, n), W.Lex(p, p2, W.Lex(a, a2, W.No())))

def else.tail(+n: Nat, +d: Nat, +o: Nat, +w2: Nat, +w: Nat, +p2: Ns(), +p: Ns(), +a2: Ns(), +a: Ns(), +lp: Long(p2, p), +la: Long(a2, a), x: Else(n, p2, p, a2, a), +z: {n == 0n : Nat}, e: {d == o : Nat}, l: T.Le(w2, w)) -> Below(True{}, Con{d, On(p2, Con{w2, a2})}, Con{o, On(p, Con{w, a})}):
  match x:
    case Inl{y}:
      F.zero.no(Below(True{}, Con{d, On(p2, Con{w2, a2})}, Con{o, On(p, Con{w, a})}), n, y, z)
    case Inr{y}:
      Inr{(e, lex.on(p, p2, W.Lex(a, a2, W.No()), Con{w2, a2}, Con{w, a}, lp, la, y, g => less.or(True{}, w2, w, a2, a, la, split(w2, w, l), lex.end(a, a2, la, g))))}

def moved.tail(+n: Nat, +d: Nat, +o: Nat, +w2: Nat, +w: Nat, +p2: Ns(), +p: Ns(), +a2: Ns(), +a: Ns(), +lp: Long(p2, p), +la: Long(a2, a), h: Goes(False{}, n, d, o, w2, w), x: Else(n, p2, p, a2, a)) -> Below(True{}, Con{d, On(p2, Con{w2, a2})}, Con{o, On(p, Con{w, a})}):
  match h:
    case Inl{l}:
      Inl{(l, tail.long(w2, w, p2, p, a2, a, lp, la))}
    case Inr{y}:
      (z, (e, l)) = y
      else.tail(n, d, o, w2, w, p2, p, a2, a, lp, la, x, z, e, l)

def quiet.tail(+n: Nat, +d: Nat, +o: Nat, +w2: Nat, +w: Nat, +p2: Ns(), +p: Ns(), +a2: Ns(), +a: Ns(), +lp: Long(p2, p), +la: Long(a2, a), ep: {p == p2 : Ns()}, ea: {a == a2 : Ns()}, h: Goes(False{}, n, d, o, w2, w)) -> Below(False{}, Con{d, On(p2, Con{w2, a2})}, Con{o, On(p, Con{w, a})}):
  match h:
    case Inl{l}:
      Inl{(l, tail.long(w2, w, p2, p, a2, a, lp, la))}
    case Inr{y}:
      (_, (e, l)) = y
      Inr{(e, before.same(p, p2, ep, False{}, Con{w2, a2}, Con{w, a}, less.or(False{}, w2, w, a2, a, la, split(w2, w, l), (%ea : Below(False{}, _, a); below.refl(a)))))}

# a job fell, and all parts before the jobs are as they were
def to.fell(+bl: C.Bs(), +two: Nat, +most: Nat, +n: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, eb: {W.Before(two, a, bs) == W.Before(two, b, u) : Ns()}, ep: {W.Place(two, a, bs) == W.Place(two, b, u) : Ns()}, h: Go.Did(True{}, bl, b, o, t, n, most)) ->
  To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  (+d, (+t2, (i, g))) = h
  (d, (t2, (i, before.same(W.Before(two, a, bs), W.Before(two, b, u), eb, True{}, Con{d, On(W.Place(two, b, u), Con{T.Sum(t2), W.After(two, b, q, u)})}, Con{o, On(W.Place(two, a, bs), Con{T.Sum(t), W.After(two, a, r, bs)})},
    fell.tail(n, d, o, T.Sum(t2), T.Sum(t), W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs), Unit{}, Unit{}, ep, g)))))

def to.else(+bl: C.Bs(), +two: Nat, +most: Nat, +n: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, x: W.Lex(W.Before(two, a, bs), W.Before(two, b, u), Else(n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs))),
  h: Go.Did(False{}, bl, b, o, t, n, most)) -> To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  (+d, (+t2, (i, g))) = h
  (d, (t2, (i, lex.on(W.Before(two, a, bs), W.Before(two, b, u), Else(n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs)), Con{d, On(W.Place(two, b, u), Con{T.Sum(t2), W.After(two, b, q, u)})}, Con{o, On(W.Place(two, a, bs), Con{T.Sum(t), W.After(two, a, r, bs)})}, Unit{}, Unit{}, x,
    y => moved.tail(n, d, o, T.Sum(t2), T.Sum(t), W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs), Unit{}, Unit{}, g, y)))))

def to.quiet(+bl: C.Bs(), +two: Nat, +most: Nat, +n: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, x: W.Other.went(two, n, a, r, bs, b, q, u), h: Go.Did(False{}, bl, b, o, t, n, most)) -> To(False{}, bl, two, most, a, o, t, r, bs, b, q, u):
  (_, (eb, (ep, ea))) = x
  (+d, (+t2, (i, g))) = h
  (d, (t2, (i, before.same(W.Before(two, a, bs), W.Before(two, b, u), eb, False{}, Con{d, On(W.Place(two, b, u), Con{T.Sum(t2), W.After(two, b, q, u)})}, Con{o, On(W.Place(two, a, bs), Con{T.Sum(t), W.After(two, a, r, bs)})},
    quiet.tail(n, d, o, T.Sum(t2), T.Sum(t), W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs), Unit{}, Unit{}, ep, ea, g)))))

def place.kind(+n: Nat, +p2: Ns(), +p: Ns(), +a2: Ns(), +a: Ns(), -X: Data, h: Cases(p, p2, X, W.Lex(a, a2, W.No()))) -> Either<&2, &2, K.P2({p == p2 : Ns()}, X), Else(n, p2, p, a2, a)>:
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Inr{Inr{x}}

def own.kind(+n: Nat, +p2: Ns(), +p: Ns(), +a2: Ns(), +a: Ns(), -X: Data, m: Gc.Alt(Gc.Le(1n, n), W.Lex(p, p2, Gc.Alt(X, W.Lex(a, a2, W.No()))))) -> Either<&2, &2, K.P2({p == p2 : Ns()}, X), Else(n, p2, p, a2, a)>:
  match m:
    case Inl{l}:
      Inr{Inl{l}}
    case Inr{x}:
      place.kind(n, p2, p, a2, a, X, cases(p, p2, X, W.Lex(a, a2, W.No()), Gc.Alt(X, W.Lex(a, a2, W.No())), x, y => y))

def first.kind(+b: Ns(), +b2: Ns(), +n: Nat, +p2: Ns(), +p: Ns(), +a2: Ns(), +a: Ns(), -X: Data, h: W.Lex(b, b2, Gc.Alt(Gc.Le(1n, n), W.Lex(p, p2, Gc.Alt(X, W.Lex(a, a2, W.No())))))) -> Cases(b, b2, K.P2({p == p2 : Ns()}, X), Else(n, p2, p, a2, a)):
  cases(b, b2, K.P2({p == p2 : Ns()}, X), Else(n, p2, p, a2, a), Gc.Alt(Gc.Le(1n, n), W.Lex(p, p2, Gc.Alt(X, W.Lex(a, a2, W.No())))), h, m => own.kind(n, p2, p, a2, a, X, m))

def on.kind(+bl: C.Bs(), +two: Nat, +most: Nat, +n: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, i: Fo.Inv(bl, a, o, t, most), w: Go.Went(bl, a, b, n),
  k: Cases(W.Before(two, a, bs), W.Before(two, b, u), K.P2({W.Place(two, a, bs) == W.Place(two, b, u) : Ns()}, W.Jobs.fell(bl, a, b)), Else(n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs)))) -> To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  match k:
    case Inl{x}:
      (eb, (ep, f)) = x
      to.fell(bl, two, most, n, a, o, t, r, bs, b, q, u, eb, ep, Go.fell(bl, a, b, o, t, n, most, i, w, f))
    case Inr{x}:
      to.else(bl, two, most, n, a, o, t, r, bs, b, q, u, x, Go.same(bl, a, b, o, t, n, most, i, w))

def Forth(+bl: C.Bs(), +two: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  Hp.Ex(Nat, n => Gc.And(W.Root.went(N.All.tasks(a), N.All.tasks(b), bl, W.Had(a), W.Had(b), n), Gc.And(Gc.And(S.All.once(b), W.Jobs.went(S.Tasks.rest(N.All.tasks(b)), bl, S.Tasks.rest(N.All.tasks(a)), W.Free(a), W.Had(a), W.Had(b))),
    W.First.went(bl, two, n, a, r, bs, b, q, u))))

def forth(+bl: C.Bs(), +two: Nat, +most: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, i: Fo.Inv(bl, a, o, t, most), h: Forth(bl, two, a, r, bs, b, q, u)) -> To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  (+n, (w, (j, f))) = h
  on.kind(bl, two, most, n, a, o, t, r, bs, b, q, u, i, (w, j), first.kind(W.Before(two, a, bs), W.Before(two, b, u), n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs), W.Jobs.fell(bl, a, b), f))

# The way back
# ------------

def call.live(c: Ss.Call) -> T.Le(W.Point.live(S.Point.call{c}), 1n):
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def One(c: Ss.Call) -> S.All:
  S.All{[S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}], Nil{}, None{}}

def back.parts(+la: Nat, +lb: Nat, +fa: Bool, +fb: Bool, +ra: Ns(), +rb: Ns(), +ll: Long(rb, ra), ea: {la == 1n : Nat}, l: T.Le(lb, 1n), nf: {fa == False{} : Bool}, yf: {fb == True{} : Bool}) ->
  Below(True{}, Con{lb, Con{Bool.pick(Nat, fb, 0n, 1n), rb}}, Con{la, Con{Bool.pick(Nat, fa, 0n, 1n), ra}}):
  %Equal.sym(Nat, la, 1n, ea) : Below(True{}, Con{lb, Con{Bool.pick(Nat, fb, 0n, 1n), rb}}, Con{_, Con{Bool.pick(Nat, fa, 0n, 1n), ra}})
  %Equal.sym(Bool, fa, False{}, nf) : Below(True{}, Con{lb, Con{Bool.pick(Nat, fb, 0n, 1n), rb}}, Con{1n, Con{Bool.pick(Nat, _, 0n, 1n), ra}})
  %Equal.sym(Bool, fb, True{}, yf) : Below(True{}, Con{lb, Con{Bool.pick(Nat, _, 0n, 1n), rb}}, Con{1n, Con{1n, ra}})
  less.or(True{}, lb, 1n, Con{0n, rb}, Con{1n, ra}, ll, split(lb, 1n, l), Inl{({==}, ll)})

def back.inv(+bl: C.Bs(), +s: Fl.Step, +most: Nat, +c: Ss.Call, +k: Nat, e: {Fl.State.run(k, bl, s) == Ss.Call.step(bl, c) : Fl.Step}, h: Fo.Any(bl, Fl.State.run(k, bl, s), most)) -> Sigma<&2, &2, Nat, d => Fo.Inv(bl, One(c), d, Nil{}, most)>:
  (+d, (l, x)) = h
  (d, ((%e : L.Left(bl, Nil{}, _, d); x), (Unit{}, (Unit{}, (%Equal.sym(Nat, Nat.add(T.Weight(d), 0n), T.Weight(d), K.add.zero(T.Weight(d))) : T.Le(_, T.Weight(most)); T.weight.le(d, most, l))))))

def back.to(+bl: C.Bs(), +two: Nat, +most: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +c: Ss.Call, +q: Nat, +u: Mm.Buffers, la: {W.Root(a, p => W.Point.live(p)) == 1n : Nat}, nf: {W.At.is(two, bs, G.At.mode(), G.Mode.off()) == False{} : Bool}, yf: S.Yes(W.At.is(two, u, G.At.mode(), G.Mode.off())),
  i: Sigma<&2, &2, Nat, d => Fo.Inv(bl, One(c), d, Nil{}, most)>) -> To(True{}, bl, two, most, a, o, t, r, bs, One(c), q, u):
  (+d, x) = i
  (d, (Nil{}, (x, back.parts(W.Root(a, p => W.Point.live(p)), W.Point.live(S.Point.call{c}), W.At.is(two, bs, G.At.mode(), G.Mode.off()), W.At.is(two, u, G.At.mode(), G.Mode.off()), Con{W.Room(bs, 1), Con{W.Room(bs, 2), Con{Nat.sub(N.Pages.most(), W.Pages(bs)), Con{Nat.sub(3n, W.At(two, bs, G.At.class())), Con{Nat.sub(6n, W.At(two, bs, G.At.less())), Con{o, On(W.Place(two, a, bs), Con{T.Sum(t), W.After(two, a, r, bs)})}}}}}}, Con{W.Room(u, 1), Con{W.Room(u, 2), Con{Nat.sub(N.Pages.most(), W.Pages(u)), Con{Nat.sub(3n, W.At(two, u, G.At.class())), Con{Nat.sub(6n, W.At(two, u, G.At.less())), Con{d, On(W.Place(two, One(c), u), Con{0n, W.After(two, One(c), q, u)})}}}}}}, Unit{}, la, call.live(c), nf, yf))))

def back(+bl: C.Bs(), +s: Fl.Step, +two: Nat, +most: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +st: L.Left(bl, Nil{}, s, most), h: W.Back.went(bl, s, two, a, bs, b, u)) -> To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  (la, (+c, (+k, (eb, (er, (nf, yf)))))) = h
  %Equal.sym(S.All, b, One(c), eb) : To(True{}, bl, two, most, a, o, t, r, bs, _, q, u)
  back.to(bl, two, most, a, o, t, r, bs, c, q, u, la, nf, yf, back.inv(bl, s, most, c, k, er, Fo.any(k, most, s, bl, st)))

# the program takes most steps from the start of the turn
def Begins(t: N.Turn, +most: Nat) -> Data:
  match t:
    case N.Turn{+g, _, +s, _, _, _}:
      L.Left(N.Prog.blocks(g), Nil{}, s, most)

def Lives(t: N.Turn, +most: Nat, +a: S.All, +o: Nat, +tb: T.Rows()) -> Data:
  match t:
    case N.Turn{+g, _, _, _, _, _}:
      Fo.Inv(N.Prog.blocks(g), a, o, tb, most)

def Toward(+m: Bool, t: N.Turn, +most: Nat, +a: S.All, +o: Nat, +tb: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, _, _, _, _, _}:
      To(m, N.Prog.blocks(g), N.Prog.two(g), most, a, o, tb, r, bs, b, q, u)

# FACT
def step(k: Bool, t0: N.Turn, +most: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, st: Begins(t0, most), i: Lives(t0, most, a, o, t), h: W.Step(k, t0, a, r, bs, b, q, u)) -> Toward(k, t0, most, a, o, t, r, bs, b, q, u):
  match k t0 h:
    case True{} N.Turn{+g, +x, +s, +r0, +e, +w} Inl{y}:
      back(N.Prog.blocks(g), s, N.Prog.two(g), most, a, o, t, r, bs, b, q, u, st, y)
    case True{} N.Turn{+g, +x, +s, +r0, +e, +w} Inr{y}:
      forth(N.Prog.blocks(g), N.Prog.two(g), most, a, o, t, r, bs, b, q, u, i, y)
    case False{} N.Turn{+g, +x, +s, +r0, +e, +w} +y:
      (ro, (j, c)) = y
      to.quiet(N.Prog.blocks(g), N.Prog.two(g), most, 0n, a, o, t, r, bs, b, q, u, c, Go.same(N.Prog.blocks(g), a, b, o, t, 0n, most, i, (ro, j)))
