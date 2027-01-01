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
import ../../../../Compiler/Native/proofs/ends_above.bend as Ea
import ../../../../Compiler/Native/proofs/left.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as Wr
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
  Sigma<&2, &2, Nat, d => Sigma<&2, &2, T.Rows(), t2 => K.P2(Fo.Inv(bl, b, W.Lost(b, u), d, t2, most), Below(m, Parts(two, b, d, T.Sum(t2), q, u), Parts(two, a, o, T.Sum(t), r, bs)))>>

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
def to.fell(+bl: C.Bs(), +two: Nat, +most: Nat, +n: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, eb: {W.Before(two, a, bs) == W.Before(two, b, u) : Ns()}, ep: {W.Place(two, a, bs) == W.Place(two, b, u) : Ns()}, h: Go.Did(True{}, bl, b, W.Lost(b, u), o, t, n, most)) ->
  To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  (+d, (+t2, (i, g))) = h
  (d, (t2, (i, before.same(W.Before(two, a, bs), W.Before(two, b, u), eb, True{}, Con{d, On(W.Place(two, b, u), Con{T.Sum(t2), W.After(two, b, q, u)})}, Con{o, On(W.Place(two, a, bs), Con{T.Sum(t), W.After(two, a, r, bs)})},
    fell.tail(n, d, o, T.Sum(t2), T.Sum(t), W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs), Unit{}, Unit{}, ep, g)))))

def to.else(+bl: C.Bs(), +two: Nat, +most: Nat, +n: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, x: W.Lex(W.Before(two, a, bs), W.Before(two, b, u), Else(n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs))),
  h: Go.Did(False{}, bl, b, W.Lost(b, u), o, t, n, most)) -> To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  (+d, (+t2, (i, g))) = h
  (d, (t2, (i, lex.on(W.Before(two, a, bs), W.Before(two, b, u), Else(n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs)), Con{d, On(W.Place(two, b, u), Con{T.Sum(t2), W.After(two, b, q, u)})}, Con{o, On(W.Place(two, a, bs), Con{T.Sum(t), W.After(two, a, r, bs)})}, Unit{}, Unit{}, x,
    y => moved.tail(n, d, o, T.Sum(t2), T.Sum(t), W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs), Unit{}, Unit{}, g, y)))))

def to.quiet(+bl: C.Bs(), +two: Nat, +most: Nat, +n: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, x: W.Other.went(two, n, a, r, bs, b, q, u), h: Go.Did(False{}, bl, b, W.Lost(b, u), o, t, n, most)) -> To(False{}, bl, two, most, a, o, t, r, bs, b, q, u):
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

def on.kind(+bl: C.Bs(), +two: Nat, +most: Nat, +n: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, i: Fo.Inv(bl, a, W.Lost(a, bs), o, t, most), w: Go.Went(bl, a, W.Lost(a, bs), b, W.Lost(b, u), n),
  k: Cases(W.Before(two, a, bs), W.Before(two, b, u), K.P2({W.Place(two, a, bs) == W.Place(two, b, u) : Ns()}, W.Jobs.fell(bl, a, W.Lost(a, bs), b, W.Lost(b, u))), Else(n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs)))) -> To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  match k:
    case Inl{x}:
      (eb, (ep, f)) = x
      to.fell(bl, two, most, n, a, o, t, r, bs, b, q, u, eb, ep, Go.fell(bl, a, W.Lost(a, bs), b, W.Lost(b, u), o, t, n, most, i, w, f))
    case Inr{x}:
      to.else(bl, two, most, n, a, o, t, r, bs, b, q, u, x, Go.same(bl, a, W.Lost(a, bs), b, W.Lost(b, u), o, t, n, most, i, w))

# A call with fewer passes, and no step of the program
# ---------------------------------------------------

def Cost(+bl: C.Bs(), +a: S.All, +o: Nat) -> Data:
  Sigma<&2, &2, S.Point, p => Sigma<&2, &2, Nat, c => K.P2({W.Root(a, p => W.Point.passes(p)) == W.Point.passes(p) : Nat}, {o == C.Costs(p, c) : Nat})>>

def cost(+bl: C.Bs(), a: S.All, +o: Nat, h: Fo.Root.in(N.All.tasks(a), bl, o)) -> Cost(bl, a, o):
  match a:
    case S.All{Con{S.Task{None{}, _, +p, _}, _}, _, _}:
      (+c, (e, _)) = h
      (p, (c, ({==}, e)))
    case S.All{Con{S.Task{Some{+w}, +hd, +p, +es}, +ts}, +ss, +ck}:
      K.ff(Cost(bl, S.All{Con{S.Task{Some{w}, hd, p, es}, ts}, ss, ck}, o), h)
    case S.All{Nil{}, +ss, +ck}:
      K.ff(Cost(bl, S.All{Nil{}, ss, ck}, o), h)

def total.up(-a: Nat, -b: Nat, h: Either<&2, &2, C.Down(0n, a, b), T.Le(1n+b, a)>) -> Either<&2, &2, C.Down(0n, 1n+a, 1n+b), T.Le(2n+b, 1n+a)>:
  match h:
    case Inl{Inl{Tuple{z, e}}}:
      Inl{Inl{(z, Equal.cong(Nat, Nat, x => 1n+x, a, b, e))}}
    case Inl{Inr{l}}:
      Inl{Inr{l}}
    case Inr{l}:
      Inr{l}

def total(a: Nat, b: Nat) -> Either<&2, &2, C.Down(0n, a, b), T.Le(1n+b, a)>:
  match a b:
    case 0n 0n:
      Inl{Inl{({==}, {==})}}
    case 0n 1n+(+q):
      Inl{Inr{K.le.of_zero(q)}}
    case 1n+(+p) 0n:
      Inr{K.le.of_zero(p)}
    case 1n+(+p) 1n+(+q):
      total.up(p, q, total(p, q))

def less.no(n: Nat, h: T.Le(1n+n, n)) -> Empty:
  match n:
    case 0n:
      K.ff(Empty, h)
    case 1n+(+m):
      less.no(m, h)

def same.no.if(+p: S.Point, +q: S.Point, +c: Nat, +d: Nat, f: T.Le(1n+W.Point.passes(q), W.Point.passes(p)), e: {C.Costs(q, d) == C.Costs(p, c) : Nat}, h: Either<&2, &2, C.Down(0n, d, c), T.Le(1n+c, d)>) -> Empty:
  match h:
    case Inl{m}:
      less.no(C.Costs(p, c), (%e : T.Le(1n+_, C.Costs(p, c)); C.costs.falls(p, q, 0n, d, c, m, Inr{f})))
    case Inr{l}:
      less.no(C.Costs(p, c), (%e : T.Le(1n+C.Costs(p, c), _); C.costs.step(q, p, d, c, l)))

# the passes are 2 or less, and a step is 3: so the number is not the same
def same.no(+bl: C.Bs(), +a: S.All, +b: S.All, +o: Nat, +d: Nat, f: T.Le(1n+W.Root(b, p => W.Point.passes(p)), W.Root(a, p => W.Point.passes(p))), x: Cost(bl, a, o), y: Cost(bl, b, d), e: {d == o : Nat}) -> Empty:
  (+p, (+c, (+pa, oa))) = x
  (+q, (+k, (+pb, ob))) = y
  same.no.if(p, q, c, k, (%pa : T.Le(1n+W.Point.passes(q), _); (%pb : T.Le(1n+_, W.Root(a, p => W.Point.passes(p))); f)), (%oa : {C.Costs(q, k) == _ : Nat}; (%ob : {_ == o : Nat}; e)), total(k, c))

def ran.goes(+bl: C.Bs(), +a: S.All, +b: S.All, +o: Nat, +d: Nat, +w2: Nat, +w: Nat, +n: Nat, f: T.Le(1n+W.Root(b, p => W.Point.passes(p)), W.Root(a, p => W.Point.passes(p))), x: Cost(bl, a, o), y: Cost(bl, b, d), h: Goes(False{}, n, d, o, w2, w)) -> Goes(False{}, 1n, d, o, w2, w):
  match h:
    case Inl{l}:
      Inl{l}
    case Inr{Tuple{_, Tuple{e, _}}}:
      Empty.absurd(Goes(False{}, 1n, d, o, w2, w), same.no(bl, a, b, o, d, f, x, y, e))

def ran.did(+bl: C.Bs(), +a: S.All, +b: S.All, +lb: F.Ids(), +o: Nat, +t: T.Rows(), +n: Nat, +most: Nat, f: T.Le(1n+W.Root(b, p => W.Point.passes(p)), W.Root(a, p => W.Point.passes(p))), x: Fo.Root.in(N.All.tasks(a), bl, o), h: Go.Did(False{}, bl, b, lb, o, t, n, most)) -> Go.Did(False{}, bl, b, lb, o, t, 1n, most):
  (+d, (+t2, (+i, g))) = h
  (+ib, _) = i
  (d, (t2, (i, ran.goes(bl, a, b, o, d, T.Sum(t2), T.Sum(t), n, f, cost(bl, a, o, x), cost(bl, b, d, ib), g))))

# its two cases: fewer passes, or what First.went said before
def Pulled(+b: Ns(), +b2: Ns(), -A: Data, -B: Data, -D: Data) -> Data:
  Either<&2, &2, K.P2(A, W.Lex(b, b2, D)), W.Lex(b, b2, B)>

def pull.in(+x: Nat, +y: Nat, +r: Ns(), +q: Ns(), -A: Data, -B: Data, -D: Data, +e: {x == y : Nat}, h: Pulled(r, q, A, B, D)) -> Pulled(Con{x, r}, Con{y, q}, A, B, D):
  match h:
    case Inl{Tuple{a, l}}:
      Inl{(a, Inr{(e, l)})}
    case Inr{l}:
      Inr{Inr{(e, l)}}

def pull.con(+x: Nat, +y: Nat, +r: Ns(), +q: Ns(), -A: Data, -B: Data, -D: Data, h: W.Lex(Con{x, r}, Con{y, q}, Gc.Alt(A, B)), ih: W.Lex(r, q, Gc.Alt(A, B)) -> Pulled(r, q, A, B, D)) -> Pulled(Con{x, r}, Con{y, q}, A, B, D):
  match h:
    case Inl{l}:
      Inr{Inl{l}}
    case Inr{Tuple{+e, l}}:
      pull.in(x, y, r, q, A, B, D, e, ih(l))

def pull.end(-A: Data, -B: Data, -D: Data, d: D, h: Gc.Alt(A, B)) -> Pulled(Nil{}, Nil{}, A, B, D):
  match h:
    case Inl{a}:
      Inl{(a, d)}
    case Inr{b}:
      Inr{b}

def pull(xs: Ns(), ys: Ns(), -A: Data, -B: Data, -D: Data, d: D, h: W.Lex(xs, ys, Gc.Alt(A, B))) -> Pulled(xs, ys, A, B, D):
  match xs ys:
    case Nil{} Nil{}:
      pull.end(A, B, D, d, h)
    case Con{+x, +r} Con{+y, +q}:
      pull.con(x, y, r, q, A, B, D, h, g => pull(r, q, A, B, D, d, g))
    case Nil{} Con{+y, +q}:
      K.ff(Pulled(Nil{}, Con{y, q}, A, B, D), h)
    case Con{+x, +r} Nil{}:
      K.ff(Pulled(Con{x, r}, Nil{}, A, B, D), h)

def on.ran(+bl: C.Bs(), +two: Nat, +most: Nat, +n: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +i: Fo.Inv(bl, a, W.Lost(a, bs), o, t, most), w: Go.Went(bl, a, W.Lost(a, bs), b, W.Lost(b, u), n),
  f: T.Le(1n+W.Root(b, p => W.Point.passes(p)), W.Root(a, p => W.Point.passes(p))), l: W.Lex(W.Before(two, a, bs), W.Before(two, b, u), Else(1n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs)))) -> To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  (+ia, _) = i
  to.else(bl, two, most, 1n, a, o, t, r, bs, b, q, u, l, ran.did(bl, a, b, W.Lost(b, u), o, t, n, most, f, ia, Go.same(bl, a, W.Lost(a, bs), b, W.Lost(b, u), o, t, n, most, i, w)))

def Steps(+bl: C.Bs(), +two: Nat, +n: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  Gc.Alt(Gc.Le(1n, n), W.Lex(W.Place(two, a, bs), W.Place(two, b, u), Gc.Alt(W.Jobs.fell(bl, a, W.Lost(a, bs), b, W.Lost(b, u)), W.Lex(W.After(two, a, r, bs), W.After(two, b, q, u), W.No()))))

def on.pulled(+bl: C.Bs(), +two: Nat, +most: Nat, +n: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, i: Fo.Inv(bl, a, W.Lost(a, bs), o, t, most), w: Go.Went(bl, a, W.Lost(a, bs), b, W.Lost(b, u), n),
  h: Pulled(W.Before(two, a, bs), W.Before(two, b, u), T.Le(1n+W.Root(b, p => W.Point.passes(p)), W.Root(a, p => W.Point.passes(p))), Steps(bl, two, n, a, r, bs, b, q, u), Else(1n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs)))) -> To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  match h:
    case Inl{Tuple{f, l}}:
      on.ran(bl, two, most, n, a, o, t, r, bs, b, q, u, i, w, f, l)
    case Inr{f}:
      on.kind(bl, two, most, n, a, o, t, r, bs, b, q, u, i, w, first.kind(W.Before(two, a, bs), W.Before(two, b, u), n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs), W.Jobs.fell(bl, a, W.Lost(a, bs), b, W.Lost(b, u)), f))

def swap(-A: Data, -B: Data, -D: Data, h: Gc.Alt(Gc.Alt(A, B), D)) -> Gc.Alt(B, Gc.Alt(A, D)):
  match h:
    case Inl{Inl{a}}:
      Inr{Inl{a}}
    case Inl{Inr{b}}:
      Inl{b}
    case Inr{d}:
      Inr{Inr{d}}

def under.con(+x: Nat, +y: Nat, +r: Ns(), +q: Ns(), -A: Data, -B: Data, h: W.Lex(Con{x, r}, Con{y, q}, A), ih: W.Lex(r, q, A) -> W.Lex(r, q, B)) -> W.Lex(Con{x, r}, Con{y, q}, B):
  match h:
    case Inl{l}:
      Inl{l}
    case Inr{Tuple{e, l}}:
      Inr{(e, ih(l))}

def under(xs: Ns(), ys: Ns(), -A: Data, -B: Data, f: A -> B, h: W.Lex(xs, ys, A)) -> W.Lex(xs, ys, B):
  match xs ys:
    case Nil{} Nil{}:
      f(h)
    case Con{+x, +r} Con{+y, +q}:
      under.con(x, y, r, q, A, B, h, g => under(r, q, A, B, f, g))
    case Nil{} Con{+y, +q}:
      K.ff(W.Lex(Nil{}, Con{y, q}, B), h)
    case Con{+x, +r} Nil{}:
      K.ff(W.Lex(Con{x, r}, Nil{}, B), h)

def Forth(+bl: C.Bs(), +two: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  Hp.Ex(Nat, n => Gc.And(W.Root.went(N.All.tasks(a), N.All.tasks(b), bl, W.Had(a, W.Lost(a, bs)), W.Had(b, W.Lost(b, u)), n), Gc.And(Gc.And(S.All.once(b), W.Jobs.went(S.Tasks.rest(N.All.tasks(b)), bl, S.Tasks.rest(N.All.tasks(a)), W.Free(a, W.Lost(a, bs)), W.Had(a, W.Lost(a, bs)), W.Had(b, W.Lost(b, u)))),
    W.First.went(bl, two, n, a, r, bs, b, q, u))))

def forth(+bl: C.Bs(), +two: Nat, +most: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, i: Fo.Inv(bl, a, W.Lost(a, bs), o, t, most), h: Forth(bl, two, a, r, bs, b, q, u)) -> To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  (+n, (w, (j, f))) = h
  on.pulled(bl, two, most, n, a, o, t, r, bs, b, q, u, i, (w, j), pull(W.Before(two, a, bs), W.Before(two, b, u), T.Le(1n+W.Root(b, p => W.Point.passes(p)), W.Root(a, p => W.Point.passes(p))), Steps(bl, two, n, a, r, bs, b, q, u), Else(1n, W.Place(two, b, u), W.Place(two, a, bs), W.After(two, b, q, u), W.After(two, a, r, bs)), Inl{{==}},
    under(W.Before(two, a, bs), W.Before(two, b, u), Gc.Alt(W.Ran(n, a, b), W.Lex(W.Place(two, a, bs), W.Place(two, b, u), Gc.Alt(W.Jobs.fell(bl, a, W.Lost(a, bs), b, W.Lost(b, u)), W.Lex(W.After(two, a, r, bs), W.After(two, b, q, u), W.No())))), Gc.Alt(T.Le(1n+W.Root(b, p => W.Point.passes(p)), W.Root(a, p => W.Point.passes(p))), Steps(bl, two, n, a, r, bs, b, q, u)),
      k => swap(Gc.Le(1n, n), Gc.Le(1n+W.Root(b, p => W.Point.passes(p)), W.Root(a, p => W.Point.passes(p))), W.Lex(W.Place(two, a, bs), W.Place(two, b, u), Gc.Alt(W.Jobs.fell(bl, a, W.Lost(a, bs), b, W.Lost(b, u)), W.Lex(W.After(two, a, r, bs), W.After(two, b, q, u), W.No()))), k), f)))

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

def One(c: Ss.Call, ck: Maybe<&2, Ss.Call>) -> S.All:
  S.All{[S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}], Nil{}, ck}

def back.again(a: S.All, +c: Ss.Call, +off: Bool, h: {N.All.check(a) == Some{c} : Maybe<&2, Ss.Call>}) -> {W.Again(a, off) == 1n : Nat}:
  match a:
    case S.All{_, _, Some{_}}:
      {==}
    case S.All{+ts, +ss, None{}}:
      K.none.some(Ss.Call, {W.Again(S.All{ts, ss, None{}}, off) == 1n : Nat}, c, h)

def back.parts(+c: Ss.Call, +x: Nat, +off: Bool, +ra: Ns(), +rb: Ns(), +ll: Long(rb, ra), ex: {x == 1n : Nat}, yf: {off == True{} : Bool}) -> Below(True{}, Con{W.Again(One(c, None{}), off), rb}, Con{x, ra}):
  %Equal.sym(Nat, x, 1n, ex) : Below(True{}, Con{W.Again(One(c, None{}), off), rb}, Con{_, ra})
  %Equal.sym(Bool, off, True{}, yf) : Below(True{}, Con{W.Again(One(c, None{}), _), rb}, Con{1n, ra})
  Inl{({==}, ll)}

def back.inv(+bl: C.Bs(), +s: Fl.Step, +most: Nat, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +ls: F.Ids(), +k: Nat, e: {Fl.State.run(k, bl, s) == Ss.Call.step(bl, c) : Fl.Step}, h: Fo.Any(bl, Fl.State.run(k, bl, s), most)) -> Sigma<&2, &2, Nat, d => Fo.Inv(bl, One(c, ck), ls, d, Nil{}, most)>:
  (+d, (l, x)) = h
  +w = C.Costs(S.Point.call{c}, d)
  (w, ((d, ({==}, (%e : L.Left(bl, Nil{}, _, d); x))), (Unit{}, (Unit{}, (%Equal.sym(Nat, Nat.add(T.Weight(w), 0n), T.Weight(w), K.add.zero(T.Weight(w))) : T.Le(_, T.Weight(C.Limit(most))); T.weight.le(w, C.Limit(most), C.costs.limit(S.Point.call{c}, d, most, l)))))))

def any.weak(+bl: C.Bs(), +s: Fl.Step, +a: Nat, +b: Nat, l: T.Le(a, b), h: Fo.Any(bl, s, a)) -> Fo.Any(bl, s, b):
  (+d, (m, x)) = h
  (d, (K.le.trans(d, a, b, m, l), x))

def any.later(+bl: C.Bs(), +s: Fl.Step, +most: Nat, +k: Nat, h: Fo.Any(bl, s, most)) -> Fo.Any(bl, Fl.State.run(k, bl, s), most):
  (+d, (l, x)) = h
  any.weak(bl, Fl.State.run(k, bl, s), d, most, l, Fo.any(k, d, s, bl, x))

def Rests(xs: Ns()) -> Ns():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def Parts.rest(+two: Nat, +a: S.All, +o: Nat, +w: Nat, +r: Nat, +bs: Mm.Buffers) -> Ns():
  Rests(Parts(two, a, o, w, r, bs))

def back.to(+bl: C.Bs(), +two: Nat, +most: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +c: Ss.Call, +q: Nat, +u: Mm.Buffers, ck: {N.All.check(a) == Some{c} : Maybe<&2, Ss.Call>}, yf: S.Yes(W.At.is(two, u, G.At.mode(), G.Mode.off())),
  i: Sigma<&2, &2, Nat, d => Fo.Inv(bl, One(c, None{}), W.Lost(One(c, None{}), u), d, Nil{}, most)>) -> To(True{}, bl, two, most, a, o, t, r, bs, One(c, None{}), q, u):
  (+d, x) = i
  (d, (Nil{}, (x, back.parts(c, W.Again(a, W.At.is(two, bs, G.At.mode(), G.Mode.off())), W.At.is(two, u, G.At.mode(), G.Mode.off()), Parts.rest(two, a, o, T.Sum(t), r, bs), Parts.rest(two, One(c, None{}), d, 0n, q, u), Unit{}, back.again(a, c, W.At.is(two, bs, G.At.mode(), G.Mode.off()), ck), yf))))

def back(+bl: C.Bs(), +s: Fl.Step, +two: Nat, +most: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, st: Fo.Any(bl, s, most), h: W.Back.went(bl, s, two, a, bs, b, u)) -> To(True{}, bl, two, most, a, o, t, r, bs, b, q, u):
  (+c, (ck, (+k, (eb, (er, yf))))) = h
  %Equal.sym(S.All, b, One(c, None{}), eb) : To(True{}, bl, two, most, a, o, t, r, bs, _, q, u)
  back.to(bl, two, most, a, o, t, r, bs, c, q, u, ck, yf, back.inv(bl, s, most, c, None{}, W.Lost(One(c, None{}), u), k, er, any.later(bl, s, most, k, st)))

# the program takes at most so many steps from the start of the turn
def Begins(t: N.Turn, +most: Nat) -> Data:
  match t:
    case N.Turn{+g, _, +s, _, _, _}:
      Fo.Any(N.Prog.blocks(g), s, most)

def Lives(t: N.Turn, +most: Nat, +a: S.All, +bs: Mm.Buffers, +o: Nat, +tb: T.Rows()) -> Data:
  match t:
    case N.Turn{+g, _, _, _, _, _}:
      Fo.Inv(N.Prog.blocks(g), a, W.Lost(a, bs), o, tb, most)

def Toward(+m: Bool, t: N.Turn, +most: Nat, +a: S.All, +o: Nat, +tb: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, _, _, _, _, _}:
      To(m, N.Prog.blocks(g), N.Prog.two(g), most, a, o, tb, r, bs, b, q, u)

# FACT
def step(k: Bool, t0: N.Turn, +most: Nat, +a: S.All, +o: Nat, +t: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, st: Begins(t0, most), i: Lives(t0, most, a, bs, o, t), h: W.Step(k, t0, a, r, bs, b, q, u)) -> Toward(k, t0, most, a, o, t, r, bs, b, q, u):
  match k t0 h:
    case True{} N.Turn{+g, +x, +s, +r0, +e, +w} Inl{y}:
      back(N.Prog.blocks(g), s, N.Prog.two(g), most, a, o, t, r, bs, b, q, u, st, y)
    case True{} N.Turn{+g, +x, +s, +r0, +e, +w} Inr{y}:
      forth(N.Prog.blocks(g), N.Prog.two(g), most, a, o, t, r, bs, b, q, u, i, y)
    case False{} N.Turn{+g, +x, +s, +r0, +e, +w} +y:
      (ro, (j, c)) = y
      to.quiet(N.Prog.blocks(g), N.Prog.two(g), most, 0n, a, o, t, r, bs, b, q, u, c, Go.same(N.Prog.blocks(g), a, W.Lost(a, bs), b, W.Lost(b, u), o, t, 0n, most, i, (ro, j)))

# Some steps
# ----------

def toward.then(+m: Bool, +k: Bool, +bl: C.Bs(), +two: Nat, +most: Nat, +a: S.All, +o: Nat, +ta: T.Rows(), +r: Nat, +bs: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +d: Nat, +tc: T.Rows(),
  x: Below(m, Parts(two, c, d, T.Sum(tc), i, v), Parts(two, a, o, T.Sum(ta), r, bs)), y: To(k, bl, two, most, c, d, tc, i, v, b, q, u)) -> To(Bool.or(m, k), bl, two, most, a, o, ta, r, bs, b, q, u):
  (+f, (+tb, (j, z))) = y
  (f, (tb, (j, below.then(Parts(two, b, f, T.Sum(tb), q, u), Parts(two, c, d, T.Sum(tc), i, v), Parts(two, a, o, T.Sum(ta), r, bs), k, m, z, x))))

def stays.at(t: N.Turn, +most: Nat, +a: S.All, +o: Nat, +ta: T.Rows(), +r: Nat, +bs: Mm.Buffers, i: Lives(t, most, a, bs, o, ta)) -> Toward(False{}, t, most, a, o, ta, r, bs, a, r, bs):
  match t:
    case N.Turn{+g, +x0, +s, +r0, +e, +w}:
      (o, (ta, (i, below.refl(Parts(N.Prog.two(g), a, o, T.Sum(ta), r, bs)))))

def chain.more(t: N.Turn, +m: Bool, +k: Bool, +most: Nat, +a: S.All, +o: Nat, +ta: T.Rows(), +r: Nat, +bs: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, x: Toward(m, t, most, a, o, ta, r, bs, c, i, v),
  ih: @+d: Nat -> @+tc: T.Rows() -> Lives(t, most, c, v, d, tc) -> Toward(k, t, most, c, d, tc, i, v, b, q, u)) -> Toward(Bool.or(m, k), t, most, a, o, ta, r, bs, b, q, u):
  match t:
    case N.Turn{+g, +x0, +s, +r0, +e, +w}:
      (+d, (+tc, (j, y))) = x
      toward.then(m, k, N.Prog.blocks(g), N.Prog.two(g), most, a, o, ta, r, bs, c, i, v, b, q, u, d, tc, y, ih(d)(tc)(j))

def chain(ks: List<&2, Bool>, +t: N.Turn, +most: Nat, +a: S.All, +o: Nat, +ta: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +st: Begins(t, most), i: Lives(t, most, a, bs, o, ta), h: W.Chain(ks, t, a, r, bs, b, q, u)) -> Toward(W.Any(ks), t, most, a, o, ta, r, bs, b, q, u):
  match ks:
    case Nil{}:
      (ea, (er, eb)) = h
      %ea : Toward(False{}, t, most, a, o, ta, r, bs, _, q, u)
      %er : Toward(False{}, t, most, a, o, ta, r, bs, a, _, u)
      %eb : Toward(False{}, t, most, a, o, ta, r, bs, a, r, _)
      stays.at(t, most, a, o, ta, r, bs, i)
    case Con{+k, +rest}:
      (+c, (+j, (+v, (x, y)))) = h
      chain.more(t, k, W.Any(rest), most, a, o, ta, r, bs, c, j, v, b, q, u, step(k, t, most, a, o, ta, r, bs, c, j, v, st, i, x), +d => +tc => l => chain(rest, t, most, c, d, tc, j, v, b, q, u, st, l, y))

# The bound
# ---------

# more than each part that is not of the program or of a call
def Rest() -> Nat:
  Nat.add(Nat.mul(N.Pages.most(), 16384n), Nat.add(N.Pages.most(), 300n))

# more than each part. most: the steps of the program, and Limit of it is more than its cost. turns: those of a call
def Top(+most: Nat, +turns: Nat) -> Nat:
  Nat.add(T.Weight(C.Limit(most)), Nat.add(turns, Rest()))

def Base(+most: Nat, +turns: Nat) -> Nat:
  1n+Top(most, turns)

def by.weight(+x: Nat, +most: Nat, +turns: Nat, h: T.Le(x, T.Weight(C.Limit(most)))) -> T.Le(x, Top(most, turns)):
  K.le.trans(x, T.Weight(C.Limit(most)), Top(most, turns), h, K.le.add(T.Weight(C.Limit(most)), Nat.add(turns, Rest())))

def by.turns(+x: Nat, +most: Nat, +turns: Nat, h: T.Le(x, turns)) -> T.Le(x, Top(most, turns)):
  K.le.trans(x, turns, Top(most, turns), h, K.le.trans(turns, Nat.add(turns, Rest()), Top(most, turns), K.le.add(turns, Rest()), L.le.right(T.Weight(C.Limit(most)), Nat.add(turns, Rest()))))

def by.rest(+x: Nat, +most: Nat, +turns: Nat, h: T.Le(x, Rest())) -> T.Le(x, Top(most, turns)):
  K.le.trans(x, Rest(), Top(most, turns), h, K.le.trans(Rest(), Nat.add(turns, Rest()), Top(most, turns), L.le.right(turns, Rest()), L.le.right(T.Weight(C.Limit(most)), Nat.add(turns, Rest()))))

def by.room(+x: Nat, +most: Nat, +turns: Nat, h: T.Le(x, Nat.mul(N.Pages.most(), 16384n))) -> T.Le(x, Top(most, turns)):
  by.rest(x, most, turns, K.le.trans(x, Nat.mul(N.Pages.most(), 16384n), Rest(), h, K.le.add(Nat.mul(N.Pages.most(), 16384n), Nat.add(N.Pages.most(), 300n))))

def by.pages(+x: Nat, +most: Nat, +turns: Nat, h: T.Le(x, N.Pages.most())) -> T.Le(x, Top(most, turns)):
  by.rest(x, most, turns, K.le.trans(x, N.Pages.most(), Rest(), h, K.le.trans(N.Pages.most(), Nat.add(N.Pages.most(), 300n), Rest(), K.le.add(N.Pages.most(), 300n), L.le.right(Nat.mul(N.Pages.most(), 16384n), Nat.add(N.Pages.most(), 300n)))))

def by.few(+x: Nat, +most: Nat, +turns: Nat, h: T.Le(x, 300n)) -> T.Le(x, Top(most, turns)):
  by.rest(x, most, turns, K.le.trans(x, 300n, Rest(), h, K.le.trans(300n, Nat.add(N.Pages.most(), 300n), Rest(), L.le.right(N.Pages.most(), 300n), L.le.right(Nat.mul(N.Pages.most(), 16384n), Nat.add(N.Pages.most(), 300n)))))

def pick.few(b: Bool, +x: Nat, +y: Nat, +k: Nat, h: T.Le(x, k), g: T.Le(y, k)) -> T.Le(Bool.pick(Nat, b, x, y), k):
  match b:
    case True{}:
      h
    case False{}:
      g

def live.few(p: S.Point) -> T.Le(W.Point.live(p), 300n):
  match p:
    case S.Point.call{+c}:
      K.le.trans(W.Point.live(S.Point.call{c}), 1n, 300n, call.live(c), {==})
    case S.Point.waits{_, _, _, _}:
      {==}

def parked.few(p: S.Point) -> T.Le(W.Point.parked(p), 300n):
  match p:
    case S.Point.call{_}:
      {==}
    case S.Point.waits{_, _, _, _}:
      {==}

def root.few(a: S.All, -f: S.Point -> Nat, h: @+p: S.Point -> T.Le(f(p), 300n)) -> T.Le(W.Root(a, f), 300n):
  match a:
    case S.All{Con{S.Task{_, _, +p, _}, _}, _, _}:
      h(p)
    case S.All{Nil{}, _, _}:
      {==}

def again.few(a: S.All, +off: Bool) -> T.Le(W.Again(a, off), 300n):
  match a:
    case S.All{+ts, +ss, None{}}:
      pick.few(off, 0n, W.Root(S.All{ts, ss, None{}}, p => W.Point.live(p)), 300n, {==}, root.few(S.All{ts, ss, None{}}, p => W.Point.live(p), +p => live.few(p)))
    case S.All{_, _, Some{_}}:
      {==}

def mode.few(+last: Bool, +m: Nat) -> T.Le(W.Mode(last, m), 300n):
  pick.few(W.Has([G.Mode.stop()], m), Bool.pick(Nat, last, 5n, 4n), Bool.pick(Nat, W.Has([G.Mode.none(), G.Mode.asked()], m), 2n, Bool.pick(Nat, W.Has([G.Mode.many(), G.Mode.off()], m), 1n, 3n)), 300n, pick.few(last, 5n, 4n, 300n, {==}, {==}),
    pick.few(W.Has([G.Mode.none(), G.Mode.asked()], m), 2n, Bool.pick(Nat, W.Has([G.Mode.many(), G.Mode.off()], m), 1n, 3n), 300n, {==}, pick.few(W.Has([G.Mode.many(), G.Mode.off()], m), 1n, 3n, 300n, {==}, {==})))

def number.few(h: S.Hand, +new: Bool) -> T.Le(W.Hand.number(h, new), 300n):
  match h:
    case S.Hand.leaves{_}:
      {==}
    case S.Hand.runs{_}:
      pick.few(new, 66n, Nat.mul(4n, 66n), 300n, {==}, {==})
    case S.Hand.parks{}:
      pick.few(new, 66n, Nat.mul(4n, 66n), 300n, {==}, {==})
    case S.Hand.left{}:
      pick.few(new, 66n, Nat.mul(4n, 66n), 300n, {==}, {==})

def hands.few(ts: W.Tasks(), +idle: Nat) -> T.Le(W.Hands(ts, idle), 300n):
  match ts:
    case Nil{}:
      K.le.trans(Nat.add(132n, Nat.sub(65n, idle)), Nat.add(132n, 65n), 300n, K.le.mono(132n, Nat.sub(65n, idle), 65n, K.sub.le(65n, idle)), {==})
    case Con{S.Task{_, +h, +p, _}, +rest}:
      pick.few(W.Is.first(h), W.Hand.number(h, W.Point.is_new(p)), W.Hands(rest, idle), 300n, number.few(h, W.Point.is_new(p)), hands.few(rest, idle))

def hand.few(a: S.All, +idle: Nat) -> T.Le(W.Hand.of(a, idle), 300n):
  match a:
    case S.All{+ts, _, _}:
      hands.few(S.Tasks.rest(ts), idle)

def eval.few(v: Fl.Val) -> T.Le(W.Eval.passes(v), 300n):
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def call.few(c: Ss.Call) -> T.Le(W.Call.passes(c), 300n):
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{v, _}:
      eval.few(v)
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def point.few(p: S.Point) -> T.Le(W.Point.passes(p), 300n):
  match p:
    case S.Point.call{c}:
      call.few(c)
    case S.Point.waits{_, _, _, _}:
      {==}

def passes.few(ts: W.Tasks()) -> T.Le(W.Passes(ts), 300n):
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, h, +p, _}, +rest}:
      pick.few(W.Is.first(h), W.Point.passes(p), W.Passes(rest), 300n, point.few(p), passes.few(rest))

def sub.few(+k: Nat, +x: Nat, h: T.Le(k, 300n)) -> T.Le(Nat.sub(k, x), 300n):
  K.le.trans(Nat.sub(k, x), k, 300n, K.sub.le(k, x), h)

# a number weighs more than itself
def weight.self(d: Nat) -> T.Le(d, T.Weight(d)):
  match d:
    case 0n:
      {==}
    case 1n+(+p):
      B.le.add2(1n, p, T.Weight(p), Nat.add(T.Weight(p), T.Eight(T.Weight(p))), T.weight.one(p), K.le.trans(p, T.Weight(p), Nat.add(T.Weight(p), T.Eight(T.Weight(p))), weight.self(p), K.le.add(T.Weight(p), T.Eight(T.Weight(p)))))

# FACT: each part of a state is below the base
def each(+two: Nat, +a: S.All, +d: Nat, +w: Nat, +r: Nat, +bs: Mm.Buffers, +most: Nat, +turns: Nat, +un: T.Le(Nat.add(T.Weight(d), w), T.Weight(C.Limit(most))), lr: T.Le(r, turns)) -> Each(Parts(two, a, d, w, r, bs), Base(most, turns)):
  +P = Nat.mul(N.Pages.most(), 16384n)
  (by.few(W.Again(a, W.At.is(two, bs, G.At.mode(), G.Mode.off())), most, turns, again.few(a, W.At.is(two, bs, G.At.mode(), G.Mode.off()))), (by.few(W.Root(a, p => W.Point.live(p)), most, turns, root.few(a, p => W.Point.live(p), +p => live.few(p))), (by.few(Bool.pick(Nat, W.At.is(two, bs, G.At.mode(), G.Mode.off()), 0n, 1n), most, turns, pick.few(W.At.is(two, bs, G.At.mode(), G.Mode.off()), 0n, 1n, 300n, {==}, {==})),
    (by.room(W.Room(bs, 1), most, turns, K.sub.le(P, U32.to_nat(Maybe.default(&2, U32, Wr.Size(bs, 1), 0)))), (by.room(W.Room(bs, 2), most, turns, K.sub.le(P, U32.to_nat(Maybe.default(&2, U32, Wr.Size(bs, 2), 0)))), (by.pages(Nat.sub(N.Pages.most(), W.Pages(bs)), most, turns, K.sub.le(N.Pages.most(), W.Pages(bs))),
    (by.few(Nat.sub(3n, W.At(two, bs, G.At.class())), most, turns, sub.few(3n, W.At(two, bs, G.At.class()), {==})), (by.few(Nat.sub(6n, W.At(two, bs, G.At.less())), most, turns, sub.few(6n, W.At(two, bs, G.At.less()), {==})),
    (by.weight(d, most, turns, K.le.trans(d, T.Weight(d), T.Weight(C.Limit(most)), weight.self(d), K.le.trans(T.Weight(d), Nat.add(T.Weight(d), w), T.Weight(C.Limit(most)), K.le.add(T.Weight(d), w), un))),
    (by.few(W.Mode(W.At.is(two, bs, G.At.last(), 2), W.At(two, bs, G.At.mode())), most, turns, mode.few(W.At.is(two, bs, G.At.last(), 2), W.At(two, bs, G.At.mode()))), (by.few(Nat.sub(3n, W.At(two, bs, G.At.short())), most, turns, sub.few(3n, W.At(two, bs, G.At.short()), {==})),
    (by.few(W.Root(a, p => W.Point.parked(p)), most, turns, root.few(a, p => W.Point.parked(p), +p => parked.few(p))), (by.weight(w, most, turns, K.le.trans(w, Nat.add(T.Weight(d), w), T.Weight(C.Limit(most)), L.le.right(T.Weight(d), w), un)),
    (by.few(W.Hand.of(a, W.At(two, bs, G.At.idle())), most, turns, hand.few(a, W.At(two, bs, G.At.idle()))), (by.few(W.Passes(N.All.tasks(a)), most, turns, passes.few(N.All.tasks(a))), (by.turns(r, most, turns, lr), Unit{}))))))))))))))))

# The number
# ----------

def Number(t: N.Turn, +turns: Nat, +a: S.All, +most: Nat, +o: Nat, +w: Nat, +r: Nat, +bs: Mm.Buffers) -> Nat:
  match t:
    case N.Turn{+g, _, _, _, _, _}:
      D.Num(Parts(N.Prog.two(g), a, o, w, r, bs), Base(most, turns), 0n)

# AT MOST n DISPATCHES ARE LEFT until the turn is over. a: what the lanes do. r: the turns that the first lane has left in its call (Left of lanes_went.bend). turns: no call takes more
def Rank(+t: N.Turn, +turns: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +n: Nat) -> Data:
  Hp.Ex(Nat, most => Hp.Ex(Nat, o => Hp.Ex(T.Rows(), ta => Gc.And(Begins(t, most), Gc.And(Lives(t, most, a, bs, o, ta), T.Le(Number(t, turns, a, most, o, T.Sum(ta), r, bs), n))))))

# for a turn that takes b steps of Flow. It knows nothing of the driver but the most turns of a call, which come from the most pages
def Cap(+b: Nat, +turns: Nat) -> Nat:
  D.Most(16n, Base(b, turns))

# at most n in all, and m of them after the first. m < n when moved
def Leads(+moved: Bool, +t: N.Turn, +turns: Nat, +b: S.All, +q: Nat, +u: Mm.Buffers, +n: Nat) -> Data:
  Hp.Ex(Nat, m => Gc.And(T.Le(Nat.add(F.Bit(moved), m), n), Rank(t, turns, b, q, u, m)))

def none.or(m: Bool, +x: Nat, +y: Nat, h: Either<&2, &2, T.Le(1n+x, y), {x == y : Nat}>) -> T.Le(x, y):
  match h:
    case Inl{l}:
      K.le.trans(x, 1n+x, y, K.le.succ(x, x, K.le.refl(x)), l)
    case Inr{e}:
      (%e : T.Le(x, _); K.le.refl(x))

def same.or(xs: Ns(), ys: Ns(), +b: Nat, +p: Nat, h: Below(False{}, xs, ys), e: Each(xs, b)) -> Either<&2, &2, T.Le(1n+D.Num(xs, b, p), D.Num(ys, b, p)), {D.Num(xs, b, p) == D.Num(ys, b, p) : Nat}>:
  match xs ys h:
    case Nil{} Nil{} _:
      Inr{{==}}
    case Con{+x, +r} Con{+y, +q} Inl{u}:
      Inl{less(Con{x, r}, Con{y, q}, b, p, Inl{u}, e)}
    case Con{+x, +r} Con{+y, +q} Inr{u}:
      (d, f) = u
      (_, c) = e
      (%d : Either<&2, &2, T.Le(1n+D.Num(r, b, Nat.add(x, Nat.mul(p, b))), D.Num(q, b, Nat.add(_, Nat.mul(p, b)))), {D.Num(r, b, Nat.add(x, Nat.mul(p, b))) == D.Num(q, b, Nat.add(_, Nat.mul(p, b))) : Nat}>; same.or(r, q, b, Nat.add(x, Nat.mul(p, b)), f, c))
    case Nil{} Con{+y, +q} +z:
      K.ff(Either<&2, &2, T.Le(1n+p, D.Num(Con{y, q}, b, p)), {p == D.Num(Con{y, q}, b, p) : Nat}>, z)
    case Con{+x, +r} Nil{} +z:
      K.ff(Either<&2, &2, T.Le(1n+D.Num(Con{x, r}, b, p), p), {D.Num(Con{x, r}, b, p) == p : Nat}>, z)

def number.le(m: Bool, +xs: Ns(), +ys: Ns(), +b: Nat, h: Below(m, xs, ys), e: Each(xs, b)) -> T.Le(Nat.add(F.Bit(m), D.Num(xs, b, 0n)), D.Num(ys, b, 0n)):
  match m:
    case True{}:
      less(xs, ys, b, 0n, h, e)
    case False{}:
      none.or(False{}, D.Num(xs, b, 0n), D.Num(ys, b, 0n), same.or(xs, ys, b, 0n, h, e))

def under.of(+bl: C.Bs(), +b: S.All, +ls: F.Ids(), +d: Nat, +t2: T.Rows(), +most: Nat, h: Fo.Inv(bl, b, ls, d, t2, most)) -> T.Le(Nat.add(T.Weight(d), T.Sum(t2)), T.Weight(C.Limit(most))):
  (_, (_, (_, u))) = h
  u

def leads(t: N.Turn, +m: Bool, +turns: Nat, +a: S.All, +most: Nat, +o: Nat, +ta: T.Rows(), +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +n: Nat, st: Begins(t, most), l: T.Le(Number(t, turns, a, most, o, T.Sum(ta), r, bs), n), +lq: T.Le(q, turns),
  h: Toward(m, t, most, a, o, ta, r, bs, b, q, u)) -> Leads(m, t, turns, b, q, u, n):
  match t:
    case N.Turn{+g, +x0, +s, +r0, +e, +w}:
      (+d, (+t2, (+i, z))) = h
      +two = {N.Prog.two(g) : Nat}
      +new = {D.Num(Parts(two, b, d, T.Sum(t2), q, u), Base(most, turns), 0n) : Nat}
      (new, (K.le.trans(Nat.add(F.Bit(m), new), D.Num(Parts(two, a, o, T.Sum(ta), r, bs), Base(most, turns), 0n), n,
        number.le(m, Parts(two, b, d, T.Sum(t2), q, u), Parts(two, a, o, T.Sum(ta), r, bs), Base(most, turns), z, each(two, b, d, T.Sum(t2), q, u, most, turns, under.of(N.Prog.blocks(g), b, W.Lost(b, u), d, t2, most, i), lq)), l),
        (most, (d, (t2, (st, (i, K.le.refl(new))))))))

# FACT: what the lane l did in its turn. A dispatch has the first lane in it, so the number falls
def went(+t: N.Turn, +l: Nat, +turns: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +n: Nat, h: Rank(t, turns, a, r, bs, n), w: W.Went(t, l, a, r, bs, b, q, u), lq: T.Le(q, turns)) -> Leads(Nat.is_eq(l, 0n), t, turns, b, q, u, n):
  (+most, (+o, (+ta, (+st, (i, le))))) = h
  (+ks, (e, c)) = w
  %e : Leads(_, t, turns, b, q, u, n)
  leads(t, W.Any(ks), turns, a, most, o, ta, r, bs, b, q, u, n, st, le, lq, chain(ks, t, most, a, o, ta, r, bs, b, q, u, st, i, c))

# The start of a turn
# -------------------

def on.nil(js: C.Fs()) -> {List.append(&2, Fl.Frame, js, Nil{}) == js : C.Fs()}:
  match js:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(C.Fs(), C.Fs(), l => Con{x, l}, List.append(&2, Fl.Frame, r, Nil{}), r, on.nil(r))

def up.nil(t: Fl.State) -> L.Up(t, Nil{}):
  match t:
    case Fl.State{+c, +e, +js}:
      (js, Equal.sym(C.Fs(), List.append(&2, Fl.Frame, js, Nil{}), js, on.nil(js)))

def ended.up(+bl: C.Bs(), +t: Fl.State, +m: Nat, h: Fo.Any(bl, Fl.State.step(bl, t), m)) -> Fo.Any(bl, Fl.Step.next{t}, 1n+m):
  (+d, (l, x)) = h
  (1n+d, (l, (up.nil(t), x)))

# a run that ends takes so many steps at most
def ended(n: Nat, s: Fl.Step, +bl: C.Bs(), +v: Fl.Val, h: {Fl.State.run(n, bl, s) == Fl.Step.done{v} : Fl.Step}) -> Fo.Any(bl, s, n):
  match n s:
    case 1n+(+m) Fl.Step.next{+t}:
      ended.up(bl, t, m, ended(m, Fl.State.step(bl, t), bl, v, h))
    case +n0 Fl.Step.done{+w}:
      (0n, (K.le.of_zero(n0), (w, {==})))
    case 0n Fl.Step.next{+t}:
      Ea.not.done(Fo.Any(bl, Fl.Step.next{t}, 0n), Fl.Step.next{t}, v, {==}, h)
    case +n0 Fl.Step.stuck{}:
      Ea.not.done(Fo.Any(bl, Fl.Step.stuck{}, n0), Fl.State.run(n0, bl, Fl.Step.stuck{}), v, Ea.run.stuck(n0, bl), h)
    case +n0 Fl.Step.wrong{}:
      Ea.not.done(Fo.Any(bl, Fl.Step.wrong{}, n0), Fl.State.run(n0, bl, Fl.Step.wrong{}), v, Ea.run.wrong(n0, bl), h)

def begins.of(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +turns: Nat, +b: Nat, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +r: Nat, +bs: Mm.Buffers, lr: T.Le(r, turns), st: Fo.Any(N.Prog.blocks(g), s, b),
  h: Sigma<&2, &2, Nat, d => Fo.Inv(N.Prog.blocks(g), One(c, ck), W.Lost(One(c, ck), bs), d, Nil{}, b)>) -> Rank(N.Turn{g, x, s, r0, e, w}, turns, One(c, ck), r, bs, Cap(b, turns)):
  (+d, +i) = h
  +ps = {Parts(N.Prog.two(g), One(c, ck), d, 0n, r, bs) : Ns()}
  +nm = {D.Num(ps, Base(b, turns), 0n) : Nat}
  (b, (d, (Nil{}, (st, (i, K.le.trans(nm, 1n+nm, Cap(b, turns), K.le.succ(nm, nm, K.le.refl(nm)), D.most(16n, ps, Base(b, turns), small.of(ps, D.Tops(16n, Base(b, turns)), Base(b, turns), each(N.Prog.two(g), One(c, ck), d, 0n, r, bs, b, turns, under.of(N.Prog.blocks(g), One(c, ck), W.Lost(One(c, ck), bs), d, Nil{}, b, i), lr), Unit{}))))))))

# FACT: the turn ends with v after b steps of Flow, and the program is at its call c, alone, with r turns left in the call
def begins(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +turns: Nat, +b: Nat, +v: Fl.Val, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +k: Nat, +r: Nat, +bs: Mm.Buffers, lr: T.Le(r, turns), +h: {Fl.State.run(b, N.Prog.blocks(g), s) == Fl.Step.done{v} : Fl.Step},
  at: {Fl.State.run(k, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}) -> Rank(N.Turn{g, x, s, r0, e, w}, turns, N.Alone(c, ck), r, bs, Cap(b, turns)):
  begins.of(g, x, s, r0, e, w, turns, b, c, ck, r, bs, lr, ended(b, s, N.Prog.blocks(g), v, h), back.inv(N.Prog.blocks(g), s, b, c, ck, W.Lost(One(c, ck), bs), k, at, any.later(N.Prog.blocks(g), s, b, k, ended(b, s, N.Prog.blocks(g), v, h))))

# FACT: the next dispatch may have another bank, epoch and width
def turned(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +x1: Ss.Fix, +r1: U32, +e1: U32, +w1: Nat, +turns: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +n: Nat, h: Rank(N.Turn{g, x, s, r0, e, w}, turns, a, r, bs, n)) -> Rank(N.Turn{g, x1, s, r1, e1, w1}, turns, a, r, bs, n):
  h

# The host
# --------

# The host answers: the lanes are where they were, and no record is another one. The memory or the arrays have more pages, or nothing that counts is new and the first lane has as many turns left
def Answers(t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +q: Nat, +u: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, _, _, _, _, _}:
      Gc.And({W.Lost(a, bs) == W.Lost(a, u) : F.Ids()}, Gc.Alt(W.Lex(W.Before(N.Prog.two(g), a, bs), W.Before(N.Prog.two(g), a, u), W.No()), Gc.And({W.Before(N.Prog.two(g), a, bs) == W.Before(N.Prog.two(g), a, u) : Ns()}, Gc.And({W.Place(N.Prog.two(g), a, bs) == W.Place(N.Prog.two(g), a, u) : Ns()},
        {W.After(N.Prog.two(g), a, r, bs) == W.After(N.Prog.two(g), a, q, u) : Ns()}))))

def answers.of(+two: Nat, +a: S.All, +o: Nat, +w: Nat, +r: Nat, +bs: Mm.Buffers, +q: Nat, +u: Mm.Buffers, +b: Nat, +e: Each(Parts(two, a, o, w, q, u), b), h: Gc.Alt(W.Lex(W.Before(two, a, bs), W.Before(two, a, u), W.No()), Gc.And({W.Before(two, a, bs) == W.Before(two, a, u) : Ns()}, Gc.And({W.Place(two, a, bs) == W.Place(two, a, u) : Ns()},
  {W.After(two, a, r, bs) == W.After(two, a, q, u) : Ns()})))) -> T.Le(D.Num(Parts(two, a, o, w, q, u), b, 0n), D.Num(Parts(two, a, o, w, r, bs), b, 0n)):
  match h:
    case Inl{x}:
      +new = {D.Num(Parts(two, a, o, w, q, u), b, 0n) : Nat}
      K.le.trans(new, 1n+new, D.Num(Parts(two, a, o, w, r, bs), b, 0n), K.le.succ(new, new, K.le.refl(new)), less(Parts(two, a, o, w, q, u), Parts(two, a, o, w, r, bs), b, 0n,
        lex.on(W.Before(two, a, bs), W.Before(two, a, u), W.No(), Con{o, On(W.Place(two, a, u), Con{w, W.After(two, a, q, u)})}, Con{o, On(W.Place(two, a, bs), Con{w, W.After(two, a, r, bs)})}, Unit{}, Unit{}, x,
          z => K.ff(Below(True{}, Con{o, On(W.Place(two, a, u), Con{w, W.After(two, a, q, u)})}, Con{o, On(W.Place(two, a, bs), Con{w, W.After(two, a, r, bs)})}), z)), e))
    case Inr{x}:
      (eb, (ep, ea)) = x
      number.le(False{}, Parts(two, a, o, w, q, u), Parts(two, a, o, w, r, bs), b, before.same(W.Before(two, a, bs), W.Before(two, a, u), eb, False{}, Con{o, On(W.Place(two, a, u), Con{w, W.After(two, a, q, u)})}, Con{o, On(W.Place(two, a, bs), Con{w, W.After(two, a, r, bs)})},
        quiet.tail(0n, o, o, w, w, W.Place(two, a, u), W.Place(two, a, bs), W.After(two, a, q, u), W.After(two, a, r, bs), Unit{}, Unit{}, ep, ea, Inr{({==}, ({==}, K.le.refl(w)))})), e)

def answered.of(t: N.Turn, +turns: Nat, +a: S.All, +most: Nat, +o: Nat, +ta: T.Rows(), +r: Nat, +bs: Mm.Buffers, +q: Nat, +u: Mm.Buffers, +n: Nat, st: Begins(t, most), +i: Lives(t, most, a, bs, o, ta), l: T.Le(Number(t, turns, a, most, o, T.Sum(ta), r, bs), n), w: Answers(t, a, r, bs, q, u), lq: T.Le(q, turns)) -> Rank(t, turns, a, q, u, n):
  match t:
    case N.Turn{+g, +x0, +s, +r0, +e, +w0}:
      (el, w1) = w
      +i2 = {(%el : Fo.Inv(N.Prog.blocks(g), a, _, o, ta, most); i) : Fo.Inv(N.Prog.blocks(g), a, W.Lost(a, u), o, ta, most)}
      (most, (o, (ta, (st, (i2, K.le.trans(D.Num(Parts(N.Prog.two(g), a, o, T.Sum(ta), q, u), Base(most, turns), 0n), D.Num(Parts(N.Prog.two(g), a, o, T.Sum(ta), r, bs), Base(most, turns), 0n), n,
        answers.of(N.Prog.two(g), a, o, T.Sum(ta), r, bs, q, u, Base(most, turns), each(N.Prog.two(g), a, o, T.Sum(ta), q, u, most, turns, under.of(N.Prog.blocks(g), a, W.Lost(a, u), o, ta, most, i2), lq), w1), l))))))

# FACT
def answered(+t: N.Turn, +turns: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +q: Nat, +u: Mm.Buffers, +n: Nat, h: Rank(t, turns, a, r, bs, n), w: Answers(t, a, r, bs, q, u), lq: T.Le(q, turns)) -> Rank(t, turns, a, q, u, n):
  (+most, (+o, (+ta, (st, (i, l))))) = h
  answered.of(t, turns, a, most, o, ta, r, bs, q, u, n, st, i, l, w, lq)
