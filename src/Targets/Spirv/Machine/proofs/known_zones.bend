# The words that a code touches, with who may write them
# =====================================================
#
# As ./known_touches.bend, but each zone says whether the code may write it, no word of the memory is touched, and of the program only the word 4, which has the size of a slice. For the lanes without work.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Link/proofs/turn_mem.bend as Tm
import ./bulk_slide.bend as Bs
import ./together.bend as T
import ./run.bend as R
import ./known.bend as Kn
import ./known_facts.bend as Kf
import ./known_law.bend as Kl

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# n words from the word lo on, after the sum of ks. w: whether the code may write them
type Zone is Data:
  Zone{w: Bool, ks: List<&2, U32>, lo: U32, n: U32}

def Zones() -> Data:
  List<&2, Zone>

# a write asks for a zone that may be written
def Can(t: Bool, w: Bool) -> Bool:
  match t:
    case True{}:
      w
    case False{}:
      True{}

def Place.in(zs: Zones(), +t: Bool, +ks: Us(), +d: U32) -> Bool:
  match zs:
    case Nil{}:
      False{}
    case Con{Zone{w, js, lo, n}, rest}:
      Bool.or(Bool.and(Can(t, w), Bool.and(Kn.Equals(js, ks), U32.is_lt(U32.sub(d, lo), n))), Place.in(rest, t, ks, d))

def All.in(+zs: Zones(), +t: Bool, +ks: Us(), ds: Us()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+d, rest}:
      Bool.and(Place.in(zs, t, ks, d), All.in(zs, t, ks, rest))

def Fact.in(+zs: Zones(), +t: Bool, f: Kn.Fact) -> Bool:
  match f:
    case Kn.Fact.none{}:
      False{}
    case Kn.Fact.one{+ks, ds}:
      All.in(zs, t, ks, ds)

# the number is 4
def Fact.four(f: Kn.Fact) -> Bool:
  match f:
    case Kn.Fact.one{Nil{}, Con{d, Nil{}}}:
      U32.is_eq(d, 4)
    case _:
      False{}

# whether the touch of the word f of the buffer b may be: a word of control in a zone, or a read of the word 4 of the program
def At.fair(+t: Bool, +b: U32, +f: Kn.Fact, +zs: Zones()) -> Bool:
  Bool.pick(Bool, U32.is_eq(b, 3), Bool.and(Bool.not(t), Fact.four(f)), Bool.and(U32.is_eq(b, 0), Fact.in(zs, t, f)))

def Exp.fair(e: Sh.Exp, +env: Kn.Env, +nz: Kn.Side, +zs: Zones()) -> Bool:
  match e:
    case Sh.Exp.at{+b, +i}:
      Bool.and(Exp.fair(i, env, nz, zs), At.fair(False{}, b, Kn.Exp.known(i, env, nz), zs))
    case Sh.Exp.op{_, x, y}:
      Bool.and(Exp.fair(x, env, nz, zs), Exp.fair(y, env, nz, zs))
    case Sh.Exp.ones{x}:
      Exp.fair(x, env, nz, zs)
    case Sh.Exp.pick{c, x, y}:
      Bool.and(Exp.fair(c, env, nz, zs), Bool.and(Exp.fair(x, env, nz, zs), Exp.fair(y, env, nz, zs)))
    case _:
      True{}

# the one number that it is
def Exact(f: Kn.Fact) -> Maybe<&2, U32>:
  match f:
    case Kn.Fact.one{Nil{}, Con{d, Nil{}}}:
      Some{d}
    case _:
      None{}

def When(-A: Data, m: Maybe<&2, A>, f: A -> Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      f(x)

# the case j of a switch
def Select(cs: Sh.Code, +j: U32, +i: U32) -> Sh.Code:
  match cs:
    case Sh.Code.case{a, rest}:
      Bool.pick(Sh.Code, U32.is_eq(i, j), a, Select(rest, j, U32.inc(i)))
    case c:
      c

def Branch(t: Kn.Test, a: Bool, b: Bool) -> Bool:
  match t:
    case Kn.Test.yes{}:
      a
    case Kn.Test.no{}:
      b
    case Kn.Test.both{}:
      Bool.and(a, b)

def Code.fair(c: Sh.Code, +k: U32, +i: U32, +env: Kn.Env, +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Zones()) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+j, +e, +d}:
      Bool.and(Exp.fair(e, env, nz, zs), Code.fair(d, k, i, Kn.Env.set(env, j, Kn.Exp.known(e, env, nz)), fs, nz, zs))
    case Sh.Code.put{+b, +at, +e, +d}:
      Bool.and(Bool.and(Exp.fair(at, env, nz, zs), Exp.fair(e, env, nz, zs)), Bool.and(Bool.and(Bool.not(U32.is_eq(b, 3)), At.fair(True{}, b, Kn.Exp.known(at, env, nz), zs)), Code.fair(d, k, i, Kn.Env.put(env, fs, b, Kn.Exp.known(at, env, nz), Kn.Exp.known(e, env, nz)), fs, nz, zs)))
    case Sh.Code.if{+t, +a, +b, +d}:
      +q = Kn.Fact.test(Kn.Exp.known(t, env, nz), Kn.Side.nz(nz))
      Bool.and(Bool.and(Exp.fair(t, env, nz, zs), Branch(q, Code.fair(a, k, i, env, fs, nz, zs), Code.fair(b, k, i, env, fs, nz, zs))), When(Kn.Env, Kn.Env.branch(q, Kn.Code.known(a, env, fs, nz), Kn.Code.known(b, env, fs, nz)), +x => Code.fair(d, k, i, x, fs, nz, zs)))
    case Sh.Code.switch{+e, +cs, +d}:
      Bool.and(Exp.fair(e, env, nz, zs), When(U32, Exact(Kn.Exp.known(e, env, nz)), +j => Bool.and(Code.fair(cs, j, 0, env, fs, nz, zs), When(Kn.Env, Kn.Code.known(Select(cs, j, 0), env, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs)))))
    case Sh.Code.case{+a, +rest}:
      Bool.pick(Bool, U32.is_eq(i, k), Code.fair(a, k, i, env, fs, nz, zs), Code.fair(rest, k, U32.inc(i), env, fs, nz, zs))

# What it says of a touch
# -----------------------

def Placed(zs: Zones(), +t: Bool, +ss: Us(), +i: U32) -> Data:
  match zs:
    case Nil{}:
      Empty
    case Con{Zone{+w, +ks, +lo, +n}, rest}:
      Either<&2, &2, K.P2(Yes(Can(t, w)), Sigma<&2, &2, U32, +d => K.P2(Yes(U32.is_lt(U32.sub(d, lo), n)), {i == U32.add(Kn.Sum(ks, ss), d) : U32})>), Placed(rest, t, ss, i)>

def Touch.fair(+zs: Zones(), +ss: Us(), x: T.Touch) -> Data:
  match x:
    case T.Touch{+t, +b, +i}:
      Either<&2, &2, K.P2({t == False{} : Bool}, K.P2({b == 3 : U32}, {i == 4 : U32})), K.P2({b == 0 : U32}, Placed(zs, t, ss, i))>

def All(ts: T.Touches(), +zs: Zones(), +ss: Us()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Touch.fair(zs, ss, t), All(rest, zs, ss))

# Places
# ------

def zone.if(b: Bool, +w: Bool, +t: Bool, +ks: Us(), +js: Us(), +lo: U32, +n: U32, +d: U32, +rest: Zones(), +ss: Us(), +i: U32, +e: {Bool.and(Can(t, w), Bool.and(Kn.Equals(js, ks), U32.is_lt(U32.sub(d, lo), n))) == b : Bool}, +p: {i == U32.add(Kn.Sum(ks, ss), d) : U32}, h: Yes(Bool.or(b, Place.in(rest, t, ks, d))), next: Yes(Place.in(rest, t, ks, d)) -> Placed(rest, t, ss, i)) -> Placed(Con{Zone{w, js, lo, n}, rest}, t, ss, i):
  match b:
    case True{}:
      +e2 = K.and.r(Can(t, w), Bool.and(Kn.Equals(js, ks), U32.is_lt(U32.sub(d, lo), n)), e)
      Inl{(K.and.l(Can(t, w), Bool.and(Kn.Equals(js, ks), U32.is_lt(U32.sub(d, lo), n)), e), (d, (K.and.r(Kn.Equals(js, ks), U32.is_lt(U32.sub(d, lo), n), e2), (%Equal.sym(Us(), js, ks, Kf.equals(js, ks, K.and.l(Kn.Equals(js, ks), U32.is_lt(U32.sub(d, lo), n), e2))) : {i == U32.add(Kn.Sum(_, ss), d) : U32}; p))))}
    case False{}:
      Inr{next(h)}

def place(zs: Zones(), +t: Bool, +ks: Us(), +d: U32, +ss: Us(), +i: U32, +p: {i == U32.add(Kn.Sum(ks, ss), d) : U32}, h: Yes(Place.in(zs, t, ks, d))) -> Placed(zs, t, ss, i):
  match zs:
    case Nil{}:
      K.ff(Placed(Nil{}, t, ss, i), h)
    case Con{Zone{+w, +js, +lo, +n}, +rest}:
      zone.if(Bool.and(Can(t, w), Bool.and(Kn.Equals(js, ks), U32.is_lt(U32.sub(d, lo), n))), w, t, ks, js, lo, n, d, rest, ss, i, {==}, p, h, g => place(rest, t, ks, d, ss, i, p, g))

def places(ds: Us(), +zs: Zones(), +t: Bool, +ks: Us(), +ss: Us(), +i: U32, +h: Yes(All.in(zs, t, ks, ds)), g: Kn.Has(ds, i, Kn.Sum(ks, ss))) -> Placed(zs, t, ss, i):
  match ds g:
    case Nil{} z:
      Empty.absurd(Placed(zs, t, ss, i), z)
    case Con{+d, +rest} Inl{+e}:
      place(zs, t, ks, d, ss, i, e, K.and.l(Place.in(zs, t, ks, d), All.in(zs, t, ks, rest), h))
    case Con{+d, +rest} Inr{z}:
      places(rest, zs, t, ks, ss, i, K.and.r(Place.in(zs, t, ks, d), All.in(zs, t, ks, rest), h), z)

def fact(f: Kn.Fact, +zs: Zones(), +t: Bool, +ss: Us(), +i: U32, h: Yes(Fact.in(zs, t, f)), g: Kn.Is(f, i, ss)) -> Placed(zs, t, ss, i):
  match f:
    case Kn.Fact.none{}:
      K.ff(Placed(zs, t, ss, i), h)
    case Kn.Fact.one{+ks, +ds}:
      places(ds, zs, t, ks, ss, i, h, g)

def four(f: Kn.Fact, +ss: Us(), +i: U32, h: Yes(Fact.four(f)), g: Kn.Is(f, i, ss)) -> {i == 4 : U32}:
  match f h g:
    case Kn.Fact.none{} z _:
      K.ff({i == 4 : U32}, z)
    case Kn.Fact.one{Nil{}, Nil{}} z _:
      K.ff({i == 4 : U32}, z)
    case Kn.Fact.one{Nil{}, Con{+d, Nil{}}} z Inl{+p}:
      Equal.trans(U32, i, U32.add(0, d), 4, p, Equal.trans(U32, U32.add(0, d), d, 4, G.zero.l(d), Q.eq.of(d, 4, z)))
    case Kn.Fact.one{Nil{}, Con{_, Nil{}}} _ Inr{z}:
      Empty.absurd({i == 4 : U32}, z)
    case Kn.Fact.one{Nil{}, Con{_, Con{_, _}}} z _:
      K.ff({i == 4 : U32}, z)
    case Kn.Fact.one{Con{_, _}, _} z _:
      K.ff({i == 4 : U32}, z)

def not.yes(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def at.three(q: Bool, +b: U32, +f: Kn.Fact, +zs: Zones(), +ss: Us(), +w: Bool, +i: U32, +e: {U32.is_eq(b, 3) == q : Bool}, h: Yes(Bool.pick(Bool, q, Bool.and(Bool.not(w), Fact.four(f)), Bool.and(U32.is_eq(b, 0), Fact.in(zs, w, f)))), g: Kn.Is(f, i, ss)) -> Touch.fair(zs, ss, T.Touch{w, b, i}):
  match q:
    case True{}:
      +h2 = h
      Inl{(not.yes(w, K.and.l(Bool.not(w), Fact.four(f), h2)), (Q.eq.of(b, 3, e), four(f, ss, i, K.and.r(Bool.not(w), Fact.four(f), h2), g)))}
    case False{}:
      +h2 = h
      Inr{(Q.eq.of(b, 0, K.and.l(U32.is_eq(b, 0), Fact.in(zs, w, f), h2)), fact(f, zs, w, ss, i, K.and.r(U32.is_eq(b, 0), Fact.in(zs, w, f), h2), g))}

def at.fair(+b: U32, +f: Kn.Fact, +zs: Zones(), +ss: Us(), +w: Bool, +i: U32, h: Yes(At.fair(w, b, f, zs)), g: Kn.Is(f, i, ss)) -> Touch.fair(zs, ss, T.Touch{w, b, i}):
  at.three(U32.is_eq(b, 3), b, f, zs, ss, w, i, {==}, h, g)

# Lists of touches
# ----------------

def both(xs: T.Touches(), +ys: T.Touches(), +zs: Zones(), +ss: Us(), h: All(xs, zs, ss), g: All(ys, zs, ss)) -> All(T.Both(xs, ys), zs, ss):
  match xs h:
    case Nil{} _:
      g
    case Con{_, +rest} Tuple{a, r}:
      (a, both(rest, ys, zs, ss, r, g))

def next(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), +zs: Zones(), +ss: Us(), k: @+x: U32 -> @+e: {m == Some{x} : Maybe<&2, U32>} -> All(f(x), zs, ss)) -> All(T.Next(m, f), zs, ss):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)({==})

def after(m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +zs: Zones(), +ss: Us(), k: @+us: Us() -> @+cs: Mm.Buffers -> @+e: {m == Some{Me.St{us, cs}} : Maybe<&2, Me.St>} -> All(f(us)(cs), zs, ss)) -> All(T.After(m, f), zs, ss):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+us, +cs}}:
      k(us)(cs)({==})

def wrote(m: Maybe<&2, Mm.Buffers>, +vs: Us(), -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +zs: Zones(), +ss: Us(), k: @+cs: Mm.Buffers -> @+e: {m == Some{cs} : Maybe<&2, Mm.Buffers>} -> All(f(vs)(cs), zs, ss)) -> All(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), f), zs, ss):
  match m:
    case None{}:
      Unit{}
    case Some{+cs}:
      k(cs)({==})

def when.some(-A: Data, m: Maybe<&2, A>, -f: A -> Bool, -P: Type, h: Yes(When(A, m, f)), k: @+x: A -> @+e: {m == Some{x} : Maybe<&2, A>} -> @+g: Yes(f(x)) -> P) -> P:
  match m:
    case None{}:
      K.ff(P, h)
    case Some{+x}:
      k(x)({==})(h)

# Expressions
# -----------

def exp(e: Sh.Exp, +v: Kl.Vars(), +c: Kl.Cells(), +nz: Kn.Side, +zs: Zones(), +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +h: Yes(Exp.fair(e, Kn.Env{v, c}, nz, zs)), +hv: Kn.Vars.hold(v, vs, ss), +hc: Kn.Cells.hold(c, m, ss), +z: Kn.Side.holds(nz, m, ss)) -> All(T.Exp.touches(e, n, vs, m), zs, ss):
  match e:
    case Sh.Exp.at{+b, +i}:
      +f = Kn.Exp.known(i, Kn.Env{v, c}, nz)
      both(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), zs, ss, exp(i, v, c, nz, zs, n, vs, m, ss, K.and.l(Exp.fair(i, Kn.Env{v, c}, nz, zs), At.fair(False{}, b, f, zs), h), hv, hc, z),
        next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}], zs, ss, +j => +p => (at.fair(b, f, zs, ss, False{}, j, K.and.r(Exp.fair(i, Kn.Env{v, c}, nz, zs), At.fair(False{}, b, f, zs), h), Kl.exp(i, v, c, nz, n, vs, m, ss, j, p, hv, hc, z)), Unit{})))
    case Sh.Exp.op{_, +x, +y}:
      both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), zs, ss, exp(x, v, c, nz, zs, n, vs, m, ss, K.and.l(Exp.fair(x, Kn.Env{v, c}, nz, zs), Exp.fair(y, Kn.Env{v, c}, nz, zs), h), hv, hc, z), exp(y, v, c, nz, zs, n, vs, m, ss, K.and.r(Exp.fair(x, Kn.Env{v, c}, nz, zs), Exp.fair(y, Kn.Env{v, c}, nz, zs), h), hv, hc, z))
    case Sh.Exp.ones{+x}:
      exp(x, v, c, nz, zs, n, vs, m, ss, h, hv, hc, z)
    case Sh.Exp.pick{+t, +x, +y}:
      +h2 = K.and.r(Exp.fair(t, Kn.Env{v, c}, nz, zs), Bool.and(Exp.fair(x, Kn.Env{v, c}, nz, zs), Exp.fair(y, Kn.Env{v, c}, nz, zs)), h)
      both(T.Exp.touches(t, n, vs, m), T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), zs, ss, exp(t, v, c, nz, zs, n, vs, m, ss, K.and.l(Exp.fair(t, Kn.Env{v, c}, nz, zs), Bool.and(Exp.fair(x, Kn.Env{v, c}, nz, zs), Exp.fair(y, Kn.Env{v, c}, nz, zs)), h), hv, hc, z),
        both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), zs, ss, exp(x, v, c, nz, zs, n, vs, m, ss, K.and.l(Exp.fair(x, Kn.Env{v, c}, nz, zs), Exp.fair(y, Kn.Env{v, c}, nz, zs), h2), hv, hc, z), exp(y, v, c, nz, zs, n, vs, m, ss, K.and.r(Exp.fair(x, Kn.Env{v, c}, nz, zs), Exp.fair(y, Kn.Env{v, c}, nz, zs), h2), hv, hc, z)))
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}

# Switches
# --------

def exact(f: Kn.Fact, +j: U32, +x: U32, +ss: Us(), +e: {Exact(f) == Some{j} : Maybe<&2, U32>}, h: Kn.Is(f, x, ss)) -> {j == x : U32}:
  match f h:
    case Kn.Fact.none{} _:
      K.none.some(U32, {j == x : U32}, j, e)
    case Kn.Fact.one{Nil{}, Nil{}} z:
      Empty.absurd({j == x : U32}, z)
    case Kn.Fact.one{Nil{}, Con{+d, Nil{}}} Inl{+p}:
      Equal.trans(U32, j, d, x, Equal.sym(U32, d, j, K.some.inj(U32, d, j, e)), Equal.trans(U32, d, U32.add(0, d), x, Equal.sym(U32, U32.add(0, d), d, G.zero.l(d)), Equal.sym(U32, x, U32.add(0, d), p)))
    case Kn.Fact.one{Nil{}, Con{_, Nil{}}} Inr{z}:
      Empty.absurd({j == x : U32}, z)
    case Kn.Fact.one{Nil{}, Con{_, Con{_, _}}} _:
      K.none.some(U32, {j == x : U32}, j, e)
    case Kn.Fact.one{Con{_, _}, _} _:
      K.none.some(U32, {j == x : U32}, j, e)

def Runs.at(+c: Sh.Code, +n: U32, +j: U32, +vs: Us(), +m: Mm.Buffers, +s: Me.St) -> Data:
  Sigma<&2, &2, U32, i => {Me.Code.run(c, n, j, i, vs, m) == Some{s} : R.End()}>

def select.if(b: Bool, +a: Sh.Code, +c: Sh.Code, +n: U32, +j: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +s: Me.St, -B: R.End(), h: {Bool.pick(R.End(), b, Me.Code.run(a, n, j, i, vs, m), B) == Some{s} : R.End()}, go: {B == Some{s} : R.End()} -> Runs.at(c, n, j, vs, m, s)) -> Runs.at(Bool.pick(Sh.Code, b, a, c), n, j, vs, m, s):
  match b:
    case True{}:
      (i, h)
    case False{}:
      go(h)

def select(cs: Sh.Code, +n: U32, +j: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +s: Me.St, h: {Me.Code.run(cs, n, j, i, vs, m) == Some{s} : R.End()}) -> Runs.at(Select(cs, j, i), n, j, vs, m, s):
  match cs:
    case Sh.Code.case{+a, +rest}:
      select.if(U32.is_eq(i, j), a, Select(rest, j, U32.inc(i)), n, j, i, vs, m, s, Me.Code.run(rest, n, j, U32.inc(i), vs, m), h, g => select(rest, n, j, U32.inc(i), vs, m, s, g))
    case Sh.Code.end{}:
      (i, h)
    case Sh.Code.set{_, _, _}:
      (i, h)
    case Sh.Code.put{_, _, _, _}:
      (i, h)
    case Sh.Code.if{_, _, _, _}:
      (i, h)
    case Sh.Code.switch{_, _, _}:
      (i, h)

def selected(+c: Sh.Code, +v: Kl.Vars(), +w: Kl.Cells(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +n: U32, +j: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +s: Me.St, +x: Kn.Env, +g: {Kn.Code.known(c, Kn.Env{v, w}, fs, nz) == Some{x} : Maybe<&2, Kn.Env>}, +hv: Kn.Vars.hold(v, vs, ss), +hw: Kn.Cells.hold(w, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss),
  h: Runs.at(c, n, j, vs, m, s)) -> Kl.Ends(x, m, s, ss):
  match h:
    case Tuple{+i, +r}:
      Kl.code(c, v, w, fs, nz, n, j, i, vs, m, ss, s, x, r, g, hv, hw, o, z)

# Codes
# -----

def one.of(b: Bool, +A: T.Touches(), +B: T.Touches(), +zs: Zones(), +ss: Us(), f: All(A, zs, ss), g: All(B, zs, ss)) -> All(Bool.pick(T.Touches(), b, A, B), zs, ss):
  match b:
    case True{}:
      f
    case False{}:
      g

def case.of(b: Bool, +a: Bool, +c: Bool, +A: T.Touches(), +B: T.Touches(), +zs: Zones(), +ss: Us(), h: Yes(Bool.pick(Bool, b, a, c)), f: Yes(a) -> All(A, zs, ss), g: Yes(c) -> All(B, zs, ss)) -> All(Bool.pick(T.Touches(), b, A, B), zs, ss):
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

def branch(t: Kn.Test, +x: U32, +a: Bool, +b: Bool, +A: T.Touches(), +B: T.Touches(), +zs: Zones(), +ss: Us(), +w: Kf.Says(t, x), +h: Yes(Branch(t, a, b)), f: Yes(a) -> All(A, zs, ss), g: Yes(b) -> All(B, zs, ss)) -> All(Bool.pick(T.Touches(), U32.is_ne(x, 0), A, B), zs, ss):
  match t:
    case Kn.Test.yes{}:
      %Equal.sym(Bool, U32.is_ne(x, 0), True{}, w) : All(Bool.pick(T.Touches(), _, A, B), zs, ss)
      f(h)
    case Kn.Test.no{}:
      %Equal.sym(Bool, U32.is_ne(x, 0), False{}, w) : All(Bool.pick(T.Touches(), _, A, B), zs, ss)
      g(h)
    case Kn.Test.both{}:
      one.of(U32.is_ne(x, 0), A, B, zs, ss, f(K.and.l(a, b, h)), g(K.and.r(a, b, h)))

# the code after a part that ended with x
def rest(x: Kn.Env, +d: Sh.Code, +k: U32, +i: U32, +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Zones(), +us: Us(), +cs: Mm.Buffers, +m: Mm.Buffers, +ss: Us(), -A: Data, +z: Kn.Side.holds(nz, m, ss), +g: Yes(Code.fair(d, k, i, x, fs, nz, zs)), h: Kl.Ends(x, m, Me.St{us, cs}, ss),
  go: @+v: Kl.Vars() -> @+w: Kl.Cells() -> @+g: Yes(Code.fair(d, k, i, Kn.Env{v, w}, fs, nz, zs)) -> @+hv: Kn.Vars.hold(v, us, ss) -> @+hw: Kn.Cells.hold(w, cs, ss) -> @+z: Kn.Side.holds(nz, cs, ss) -> A) -> A:
  match x h:
    case Kn.Env{+v, +w} Tuple{Tuple{+a, +b}, +e}:
      go(v)(w)(g)(a)(b)(Kl.side.same(nz, m, cs, ss, e, z))

def not.no(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# LAW
def code(c: Sh.Code, +v: Kl.Vars(), +w: Kl.Cells(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Zones(), +n: U32, +k: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +h: Yes(Code.fair(c, k, i, Kn.Env{v, w}, fs, nz, zs)), +hv: Kn.Vars.hold(v, vs, ss), +hw: Kn.Cells.hold(w, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss)) ->
  All(T.Code.touches(c, n, k, i, vs, m), zs, ss):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+j, +e, +d}:
      +F2 = Code.fair(d, k, i, Kn.Env{Kn.Vars.set(v, j, Kn.Exp.known(e, Kn.Env{v, w}, nz)), w}, fs, nz, zs)
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, j, 0, x), m)), zs, ss, exp(e, v, w, nz, zs, n, vs, m, ss, K.and.l(Exp.fair(e, Kn.Env{v, w}, nz, zs), F2, h), hv, hw, z),
        next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, j, 0, x), m), zs, ss, +x => +p =>
          code(d, Kn.Vars.set(v, j, Kn.Exp.known(e, Kn.Env{v, w}, nz)), w, fs, nz, zs, n, k, i, Me.With(U32, vs, j, 0, x), m, ss, K.and.r(Exp.fair(e, Kn.Env{v, w}, nz, zs), F2, h), Kl.var.set(v, j, Kn.Exp.known(e, Kn.Env{v, w}, nz), vs, ss, x, Kl.exp(e, v, w, nz, n, vs, m, ss, x, p, hv, hw, z), hv), hw, o, z)))
    case Sh.Code.put{+b, +at, +e, +d}:
      +w2 = Bool.pick(Kl.Cells(), U32.is_eq(b, 0), Kn.Cells.put(fs, w, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz)), w)
      +F1 = Bool.and(Exp.fair(at, Kn.Env{v, w}, nz, zs), Exp.fair(e, Kn.Env{v, w}, nz, zs))
      +F2 = Bool.and(Bool.not(U32.is_eq(b, 3)), At.fair(True{}, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), zs))
      +F3 = Code.fair(d, k, i, Kn.Env{v, w2}, fs, nz, zs)
      +h1 = K.and.l(F1, Bool.and(F2, F3), h)
      +h2 = K.and.r(F1, Bool.and(F2, F3), h)
      +h3 = K.and.l(F2, F3, h2)
      +ne = not.no(U32.is_eq(b, 3), K.and.l(Bool.not(U32.is_eq(b, 3)), At.fair(True{}, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), zs), h3))
      both(T.Exp.touches(at, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), zs, ss,
        exp(at, v, w, nz, zs, n, vs, m, ss, K.and.l(Exp.fair(at, Kn.Env{v, w}, nz, zs), Exp.fair(e, Kn.Env{v, w}, nz, zs), h1), hv, hw, z),
        both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}), zs, ss, exp(e, v, w, nz, zs, n, vs, m, ss, K.and.r(Exp.fair(at, Kn.Env{v, w}, nz, zs), Exp.fair(e, Kn.Env{v, w}, nz, zs), h1), hv, hw, z),
          next(Me.Exp.eval(at, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}, zs, ss, +j => +p =>
            (at.fair(b, Kn.Exp.known(at, Kn.Env{v, w}, nz), zs, ss, True{}, j, K.and.r(Bool.not(U32.is_eq(b, 3)), At.fair(True{}, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), zs), h3), Kl.exp(at, v, w, nz, n, vs, m, ss, j, p, hv, hw, z)),
              next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), zs, ss, +x => +p2 =>
                wrote(Me.Write(m, b, j, x), vs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), zs, ss, +y => +p3 =>
                  code(d, v, w2, fs, nz, zs, n, k, i, vs, y, ss, K.and.r(F2, F3, h2), hv,
                    Kl.put.zero(U32.is_eq(b, 0), v, w, fs, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz), vs, m, y, j, x, ss, {==}, p3, o, Kl.exp(e, v, w, nz, n, vs, m, ss, x, p2, hv, hw, z), Kl.exp(at, v, w, nz, n, vs, m, ss, j, p, hv, hw, z), hw), o,
                    Kl.side.same(nz, m, y, ss, Tm.same.write(m, b, j, x, y, 3, Bs.eq.flip(U32.is_eq(3, b), b, 3, {==}, ne), p3), z))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +q = Kn.Fact.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz))
      +A = Code.fair(a, k, i, Kn.Env{v, w}, fs, nz, zs)
      +B = Code.fair(b, k, i, Kn.Env{v, w}, fs, nz, zs)
      +r = Kn.Env.branch(q, Kn.Code.known(a, Kn.Env{v, w}, fs, nz), Kn.Code.known(b, Kn.Env{v, w}, fs, nz))
      +F1 = Bool.and(Exp.fair(t, Kn.Env{v, w}, nz, zs), Branch(q, A, B))
      +F2 = When(Kn.Env, r, +x => Code.fair(d, k, i, x, fs, nz, zs))
      +h1 = K.and.l(F1, F2, h)
      both(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), zs, ss,
        exp(t, v, w, nz, zs, n, vs, m, ss, K.and.l(Exp.fair(t, Kn.Env{v, w}, nz, zs), Branch(q, A, B), h1), hv, hw, z),
        next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), zs, ss, +x => +p =>
          both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), zs, ss,
            branch(q, x, A, B, T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), zs, ss, Kf.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz), x, ss, Kf.side.nz(nz, m, ss, z), Kl.exp(t, v, w, nz, n, vs, m, ss, x, p, hv, hw, z)), K.and.r(Exp.fair(t, Kn.Env{v, w}, nz, zs), Branch(q, A, B), h1),
              +g => code(a, v, w, fs, nz, zs, n, k, i, vs, m, ss, g, hv, hw, o, z), +g => code(b, v, w, fs, nz, zs, n, k, i, vs, m, ss, g, hv, hw, o, z)),
            after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), zs, ss, +us => +cs => +p2 =>
              when.some(Kn.Env, r, +x => Code.fair(d, k, i, x, fs, nz, zs), All(T.Code.touches(d, n, k, i, us, cs), zs, ss), K.and.r(F1, F2, h), +y => +g2 => +g3 =>
                rest(y, d, k, i, fs, nz, zs, us, cs, m, ss, All(T.Code.touches(d, n, k, i, us, cs), zs, ss), z, g3,
                  Kl.branch(q, x, Kn.Code.known(a, Kn.Env{v, w}, fs, nz), Kn.Code.known(b, Kn.Env{v, w}, fs, nz), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), y, m, Me.St{us, cs}, ss, Kf.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz), x, ss, Kf.side.nz(nz, m, ss, z), Kl.exp(t, v, w, nz, n, vs, m, ss, x, p, hv, hw, z)), g2, p2,
                    +e => +p3 => +q3 => Kl.code(a, v, w, fs, nz, n, k, i, vs, m, ss, Me.St{us, cs}, e, q3, p3, hv, hw, o, z), +e => +p3 => +q3 => Kl.code(b, v, w, fs, nz, n, k, i, vs, m, ss, Me.St{us, cs}, e, q3, p3, hv, hw, o, z)),
                  +v1 => +w1 => +g4 => +a1 => +a2 => +z2 => code(d, v1, w1, fs, nz, zs, n, k, i, us, cs, ss, g4, a1, a2, o, z2)))))))
    case Sh.Code.switch{+e, +a, +d}:
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)))), zs, ss, exp(e, v, w, nz, zs, n, vs, m, ss, K.and.l(Exp.fair(e, Kn.Env{v, w}, nz, zs), When(U32, Exact(Kn.Exp.known(e, Kn.Env{v, w}, nz)), +j => Bool.and(Code.fair(a, j, 0, Kn.Env{v, w}, fs, nz, zs), When(Kn.Env, Kn.Code.known(Select(a, j, 0), Kn.Env{v, w}, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs)))), h), hv, hw, z),
        next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), zs, ss, +x => +p =>
          when.some(U32, Exact(Kn.Exp.known(e, Kn.Env{v, w}, nz)), +j => Bool.and(Code.fair(a, j, 0, Kn.Env{v, w}, fs, nz, zs), When(Kn.Env, Kn.Code.known(Select(a, j, 0), Kn.Env{v, w}, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs))), All(T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), zs, ss), K.and.r(Exp.fair(e, Kn.Env{v, w}, nz, zs), When(U32, Exact(Kn.Exp.known(e, Kn.Env{v, w}, nz)), +j => Bool.and(Code.fair(a, j, 0, Kn.Env{v, w}, fs, nz, zs), When(Kn.Env, Kn.Code.known(Select(a, j, 0), Kn.Env{v, w}, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs)))), h), +j => +g => +g2 =>
            (%exact(Kn.Exp.known(e, Kn.Env{v, w}, nz), j, x, ss, g, Kl.exp(e, v, w, nz, n, vs, m, ss, x, p, hv, hw, z)) : All(T.Both(T.Code.touches(a, n, _, 0, vs, m), T.After(Me.Code.run(a, n, _, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), zs, ss);
              both(T.Code.touches(a, n, j, 0, vs, m), T.After(Me.Code.run(a, n, j, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)), zs, ss,
                code(a, v, w, fs, nz, zs, n, j, 0, vs, m, ss, K.and.l(Code.fair(a, j, 0, Kn.Env{v, w}, fs, nz, zs), When(Kn.Env, Kn.Code.known(Select(a, j, 0), Kn.Env{v, w}, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs)), g2), hv, hw, o, z),
                after(Me.Code.run(a, n, j, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds), zs, ss, +us => +cs => +p2 =>
                  when.some(Kn.Env, Kn.Code.known(Select(a, j, 0), Kn.Env{v, w}, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs), All(T.Code.touches(d, n, k, i, us, cs), zs, ss), K.and.r(Code.fair(a, j, 0, Kn.Env{v, w}, fs, nz, zs), When(Kn.Env, Kn.Code.known(Select(a, j, 0), Kn.Env{v, w}, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs)), g2), +y => +g3 => +g4 =>
                    rest(y, d, k, i, fs, nz, zs, us, cs, m, ss, All(T.Code.touches(d, n, k, i, us, cs), zs, ss), z, g4, selected(Select(a, j, 0), v, w, fs, nz, n, j, vs, m, ss, Me.St{us, cs}, y, g3, hv, hw, o, z, select(a, n, j, 0, vs, m, Me.St{us, cs}, p2)),
                      +v1 => +w1 => +g5 => +a1 => +a2 => +z2 => code(d, v1, w1, fs, nz, zs, n, k, i, us, cs, ss, g5, a1, a2, o, z2)))))))))
    case Sh.Code.case{+a, +c2}:
      case.of(U32.is_eq(i, k), Code.fair(a, k, i, Kn.Env{v, w}, fs, nz, zs), Code.fair(c2, k, U32.inc(i), Kn.Env{v, w}, fs, nz, zs), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(c2, n, k, U32.inc(i), vs, m), zs, ss, h,
        g => code(a, v, w, fs, nz, zs, n, k, i, vs, m, ss, g, hv, hw, o, z), g => code(c2, v, w, fs, nz, zs, n, k, U32.inc(i), vs, m, ss, g, hv, hw, o, z))
