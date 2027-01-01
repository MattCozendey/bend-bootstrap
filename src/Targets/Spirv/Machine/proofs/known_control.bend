# The words of control that a code writes
# ======================================
#
# As ./known_mine.bend, but of a read nothing is asked: a code that runs on the view of a lane reads only words of its slice. And behind a test that a variable is below a small number, this variable is known to be one of these.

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
import ./known_mine.bend as Km
import ./lets.bend as Le
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32.bend as U
import ./boots_given.bend as Bv


def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What a test says
# ----------------

# the numbers below n
def Below(n: Nat) -> Us():
  match n:
    case 0n:
      Nil{}
    case 1n+(+p):
      Con{U32.from_nat(p), Below(p)}

# what is not known yet of the variable i is g
def Vars.meet(xs: Kl.Vars(), +i: U32, +g: Kn.Fact) -> Kl.Vars():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Kn.Var{+j, Kn.Fact.none{}}, rest}:
      Con{Kn.Var{j, Bool.pick(Kn.Fact, U32.is_eq(i, j), g, Kn.Fact.none{})}, Vars.meet(rest, i, g)}
    case Con{Kn.Var{+j, Kn.Fact.one{+ks, +ds}}, rest}:
      Con{Kn.Var{j, Kn.Fact.one{ks, ds}}, Vars.meet(rest, i, g)}

def Small.by(y: Sh.Exp, +j: U32, +v: Kl.Vars()) -> Kl.Vars():
  match y:
    case Sh.Exp.k{+n}:
      Bool.pick(Kl.Vars(), U32.is_lt(n, 64), Vars.meet(v, j, Kn.Fact.one{Nil{}, Below(U32.to_nat(n))}), v)
    case Sh.Exp.var{_}:
      v
    case Sh.Exp.at{_, _}:
      v
    case Sh.Exp.op{_, _, _}:
      v
    case Sh.Exp.ones{_}:
      v
    case Sh.Exp.pick{_, _, _}:
      v
    case Sh.Exp.lane{}:
      v

def Small(x: Sh.Exp, +y: Sh.Exp, +v: Kl.Vars()) -> Kl.Vars():
  match x:
    case Sh.Exp.k{_}:
      v
    case Sh.Exp.var{+j}:
      Small.by(y, j, v)
    case Sh.Exp.at{_, _}:
      v
    case Sh.Exp.op{_, _, _}:
      v
    case Sh.Exp.ones{_}:
      v
    case Sh.Exp.pick{_, _, _}:
      v
    case Sh.Exp.lane{}:
      v

def Refine.op(o: Sh.Bin, +A: Kl.Vars(), +B: Kl.Vars(), +v: Kl.Vars()) -> Kl.Vars():
  match o:
    case Sh.Bin.add{}:
      v
    case Sh.Bin.sub{}:
      v
    case Sh.Bin.mul{}:
      v
    case Sh.Bin.div{}:
      v
    case Sh.Bin.mod{}:
      v
    case Sh.Bin.and{}:
      A
    case Sh.Bin.or{}:
      v
    case Sh.Bin.xor{}:
      v
    case Sh.Bin.shl{}:
      v
    case Sh.Bin.shr{}:
      v
    case Sh.Bin.eq{}:
      v
    case Sh.Bin.ne{}:
      v
    case Sh.Bin.lt{}:
      B
    case Sh.Bin.ge{}:
      v

def Refine(t: Sh.Exp, +v: Kl.Vars()) -> Kl.Vars():
  match t:
    case Sh.Exp.k{_}:
      v
    case Sh.Exp.var{_}:
      v
    case Sh.Exp.at{_, _}:
      v
    case Sh.Exp.op{o, +x, +y}:
      Refine.op(o, Refine(x, Refine(y, v)), Small(x, y, v), v)
    case Sh.Exp.ones{_}:
      v
    case Sh.Exp.pick{_, _, _}:
      v
    case Sh.Exp.lane{}:
      v

def below.or(x: Nat, +a: Nat, +p: Nat, h: Either<&2, &2, {a == p : Nat}, Yes(Nat.is_lt(a, p))>, go: Yes(Nat.is_lt(a, p)) -> Kn.Has(Below(p), U32.from_nat(a), 0)) -> Kn.Has(Below(1n+p), U32.from_nat(a), 0):
  match h:
    case Inl{+e}:
      Inl{(%e : {U32.from_nat(a) == U32.add(0, U32.from_nat(_)) : U32}; Equal.sym(U32, U32.add(0, U32.from_nat(a)), U32.from_nat(a), G.zero.l(U32.from_nat(a))))}
    case Inr{l}:
      Inr{go(l)}

def below.nat(n: Nat, +a: Nat, h: Yes(Nat.is_lt(a, n))) -> Kn.Has(Below(n), U32.from_nat(a), 0):
  match n:
    case 0n:
      K.lt.zero(Empty, a, h)
    case 1n++p:
      below.or(0n, a, p, Kl.nat.lt.or(a, p, h), l => below.nat(p, a, l))

def below(+x: U32, +n: U32, h: Yes(U32.is_lt(x, n))) -> Kn.Has(Below(U32.to_nat(n)), x, 0):
  %U.back(x) : Kn.Has(Below(U32.to_nat(n)), _, 0)
  below.nat(U32.to_nat(n), U32.to_nat(x), Q.lt.nat(x, n, h))

def meet.if(z: Bool, +i: U32, +j: U32, +g: Kn.Fact, +vs: Us(), +ss: Us(), +x: U32, +q: {U32.is_eq(i, j) == z : Bool}, +p: {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}, +w: Kn.Is(g, x, ss), h: Kl.Slot(j, Kn.Fact.none{}, vs, ss)) -> Kl.Slot(j, Bool.pick(Kn.Fact, z, g, Kn.Fact.none{}), vs, ss):
  match z:
    case True{}:
      %Q.eq.of(i, j, q) : Kl.Slot(_, g, vs, ss)
      (x, (p, w))
    case False{}:
      h

def meet(xs: Kl.Vars(), +i: U32, +g: Kn.Fact, +vs: Us(), +ss: Us(), +x: U32, +p: {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}, +w: Kn.Is(g, x, ss), h: Kn.Vars.hold(xs, vs, ss)) -> Kn.Vars.hold(Vars.meet(xs, i, g), vs, ss):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Kn.Var{+j, Kn.Fact.none{}}, +rest} Tuple{a, r}:
      (meet.if(U32.is_eq(i, j), i, j, g, vs, ss, x, {==}, p, w, a), meet(rest, i, g, vs, ss, x, p, w, r))
    case Con{Kn.Var{+j, Kn.Fact.one{+ks, +ds}}, +rest} Tuple{a, r}:
      (a, meet(rest, i, g, vs, ss, x, p, w, r))

def bit.ne(b: Bool, h: {U32.is_ne(Me.Bit(b), 0) == True{} : Bool}) -> Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(False{}), h)

def small.if(z: Bool, +v: Kl.Vars(), +j: U32, +n: U32, +vs: Us(), +ss: Us(), +x: U32, +p: {Me.At(U32, vs, j, 0) == Some{x} : Maybe<&2, U32>}, +l: Yes(U32.is_lt(x, n)), h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Bool.pick(Kl.Vars(), z, Vars.meet(v, j, Kn.Fact.one{Nil{}, Below(U32.to_nat(n))}), v), vs, ss):
  match z:
    case True{}:
      meet(v, j, Kn.Fact.one{Nil{}, Below(U32.to_nat(n))}, vs, ss, x, p, below(x, n, l), h)
    case False{}:
      h

def small(m: Maybe<&2, U32>, +v: Kl.Vars(), +j: U32, +n: U32, +vs: Us(), +ss: Us(), +u: U32, +q: {Me.At(U32, vs, j, 0) == m : Maybe<&2, U32>}, +e: {Maybe.bind(&2, U32, U32, m, a => Me.Bin.eval(Sh.Bin.lt{}, a, n)) == Some{u} : Maybe<&2, U32>}, +o: {U32.is_ne(u, 0) == True{} : Bool}, h: Kn.Vars.hold(v, vs, ss)) ->
  Kn.Vars.hold(Bool.pick(Kl.Vars(), U32.is_lt(n, 64), Vars.meet(v, j, Kn.Fact.one{Nil{}, Below(U32.to_nat(n))}), v), vs, ss):
  match m:
    case None{}:
      K.none.some(U32, Kn.Vars.hold(Bool.pick(Kl.Vars(), U32.is_lt(n, 64), Vars.meet(v, j, Kn.Fact.one{Nil{}, Below(U32.to_nat(n))}), v), vs, ss), u, e)
    case Some{+x}:
      small.if(U32.is_lt(n, 64), v, j, n, vs, ss, x, q, bit.ne(U32.is_lt(x, n), (%Equal.sym(U32, Me.Bit(U32.is_lt(x, n)), u, K.some.inj(U32, Me.Bit(U32.is_lt(x, n)), u, e)) : {U32.is_ne(_, 0) == True{} : Bool}; o)), h)

# both sides of an and that is not 0 are not 0
def and.l.if(z: Bool, +x: U32, +y: U32, +q: {U32.is_eq(x, 0) == z : Bool}, +o: {U32.is_ne(U32.and(x, y), 0) == True{} : Bool}) -> {U32.is_ne(x, 0) == True{} : Bool}:
  match z:
    case True{}:
      K.ff({U32.is_ne(x, 0) == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_ne(U32.and(0, y), 0), True{}, Equal.sym(Bool, U32.is_ne(U32.and(0, y), 0), False{}, Bv.zero(y)), (%Q.eq.of(x, 0, q) : {U32.is_ne(U32.and(_, y), 0) == True{} : Bool}; o)))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(x, 0), False{}, q) : {Bool.not(_) == True{} : Bool}
      {==}

def and.r.if(z: Bool, +x: U32, +y: U32, +q: {U32.is_eq(y, 0) == z : Bool}, +o: {U32.is_ne(U32.and(x, y), 0) == True{} : Bool}) -> {U32.is_ne(y, 0) == True{} : Bool}:
  match z:
    case True{}:
      K.ff({U32.is_ne(y, 0) == True{} : Bool}, (%Hf.u32.and.zero(x) : {U32.is_ne(_, 0) == True{} : Bool}; (%Q.eq.of(y, 0, q) : {U32.is_ne(U32.and(x, _), 0) == True{} : Bool}; o)))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(y, 0), False{}, q) : {Bool.not(_) == True{} : Bool}
      {==}

def ne.some(+x: U32, +y: U32, +u: U32, +e: {Some{U32.and(x, y)} == Some{u} : Maybe<&2, U32>}, +o: {U32.is_ne(u, 0) == True{} : Bool}) -> {U32.is_ne(U32.and(x, y), 0) == True{} : Bool}:
  %Equal.sym(U32, U32.and(x, y), u, K.some.inj(U32, U32.and(x, y), u, e)) : {U32.is_ne(_, 0) == True{} : Bool}
  o

def ands(m: Maybe<&2, U32>, k: Maybe<&2, U32>, +u: U32, -P: Data, +e: {Maybe.bind(&2, U32, U32, m, +x => Maybe.bind(&2, U32, U32, k, y => Me.Bin.eval(Sh.Bin.and{}, x, y))) == Some{u} : Maybe<&2, U32>}, +o: {U32.is_ne(u, 0) == True{} : Bool},
  go: @+x: U32 -> @+y: U32 -> @+a: {m == Some{x} : Maybe<&2, U32>} -> @+b: {U32.is_ne(x, 0) == True{} : Bool} -> @+c: {k == Some{y} : Maybe<&2, U32>} -> @+d: {U32.is_ne(y, 0) == True{} : Bool} -> P) -> P:
  match m k:
    case Some{+x} Some{+y}:
      go(x)(y)({==})(and.l.if(U32.is_eq(x, 0), x, y, {==}, ne.some(x, y, u, e, o)))({==})(and.r.if(U32.is_eq(y, 0), x, y, {==}, ne.some(x, y, u, e, o)))
    case Some{_} None{}:
      K.none.some(U32, P, u, e)
    case None{} _:
      K.none.some(U32, P, u, e)

def small.by(y: Sh.Exp, +j: U32, +v: Kl.Vars(), +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +u: U32, +e: {Maybe.bind(&2, U32, U32, Me.At(U32, vs, j, 0), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), b => Me.Bin.eval(Sh.Bin.lt{}, a, b))) == Some{u} : Maybe<&2, U32>}, +o: {U32.is_ne(u, 0) == True{} : Bool}, h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Small.by(y, j, v), vs, ss):
  match y:
    case Sh.Exp.k{+k}:
      small(Me.At(U32, vs, j, 0), v, j, k, vs, ss, u, {==}, e, o, h)
    case Sh.Exp.var{_}:
      h
    case Sh.Exp.at{_, _}:
      h
    case Sh.Exp.op{_, _, _}:
      h
    case Sh.Exp.ones{_}:
      h
    case Sh.Exp.pick{_, _, _}:
      h
    case Sh.Exp.lane{}:
      h

def small.of(x: Sh.Exp, +y: Sh.Exp, +v: Kl.Vars(), +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +u: U32, +e: {Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, m), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), b => Me.Bin.eval(Sh.Bin.lt{}, a, b))) == Some{u} : Maybe<&2, U32>}, +o: {U32.is_ne(u, 0) == True{} : Bool}, h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Small(x, y, v), vs, ss):
  match x:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{+j}:
      small.by(y, j, v, n, vs, m, ss, u, e, o, h)
    case Sh.Exp.at{_, _}:
      h
    case Sh.Exp.op{_, _, _}:
      h
    case Sh.Exp.ones{_}:
      h
    case Sh.Exp.pick{_, _, _}:
      h
    case Sh.Exp.lane{}:
      h

def refine.op(p: Sh.Bin, +A: Kl.Vars(), +B: Kl.Vars(), +v: Kl.Vars(), +a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +vs: Us(), +ss: Us(), +u: U32, +e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(p, x, y))) == Some{u} : Maybe<&2, U32>}, h: Kn.Vars.hold(v, vs, ss),
  f: @+e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(Sh.Bin.and{}, x, y))) == Some{u} : Maybe<&2, U32>} -> Kn.Vars.hold(A, vs, ss), g: @+e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(Sh.Bin.lt{}, x, y))) == Some{u} : Maybe<&2, U32>} -> Kn.Vars.hold(B, vs, ss)) -> Kn.Vars.hold(Refine.op(p, A, B, v), vs, ss):
  match p:
    case Sh.Bin.add{}:
      h
    case Sh.Bin.sub{}:
      h
    case Sh.Bin.mul{}:
      h
    case Sh.Bin.div{}:
      h
    case Sh.Bin.mod{}:
      h
    case Sh.Bin.and{}:
      f(e)
    case Sh.Bin.or{}:
      h
    case Sh.Bin.xor{}:
      h
    case Sh.Bin.shl{}:
      h
    case Sh.Bin.shr{}:
      h
    case Sh.Bin.eq{}:
      h
    case Sh.Bin.ne{}:
      h
    case Sh.Bin.lt{}:
      g(e)
    case Sh.Bin.ge{}:
      h

# LEMMA: what Refine says holds when the test does
def refine(t: Sh.Exp, +v: Kl.Vars(), +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +e: {Me.Exp.eval(t, n, vs, m) == Some{x} : Maybe<&2, U32>}, +o: {U32.is_ne(x, 0) == True{} : Bool}, h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Refine(t, v), vs, ss):
  match t:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{_}:
      h
    case Sh.Exp.at{_, _}:
      h
    case Sh.Exp.op{+p, +a, +b}:
      +h0 = h
      refine.op(p, Refine(a, Refine(b, v)), Small(a, b, v), v, Me.Exp.eval(a, n, vs, m), Me.Exp.eval(b, n, vs, m), vs, ss, x, e, h0,
        +e2 => ands(Me.Exp.eval(a, n, vs, m), Me.Exp.eval(b, n, vs, m), x, Kn.Vars.hold(Refine(a, Refine(b, v)), vs, ss), e2, o, +y => +z => +p1 => +q1 => +p2 => +q2 => refine(a, Refine(b, v), n, vs, m, ss, y, p1, q1, refine(b, v, n, vs, m, ss, z, p2, q2, h0))),
        +e2 => small.of(a, b, v, n, vs, m, ss, x, e2, o, h0))
    case Sh.Exp.ones{_}:
      h
    case Sh.Exp.pick{_, _, _}:
      h
    case Sh.Exp.lane{}:
      h

# The code
# --------

def Env.refine(t: Sh.Exp, env: Kn.Env) -> Kn.Env:
  match env:
    case Kn.Env{+v, c}:
      Kn.Env{Refine(t, v), c}

def Branch(t: Kn.Test, a: Bool, b: Bool) -> Bool:
  match t:
    case Kn.Test.yes{}:
      a
    case Kn.Test.no{}:
      b
    case Kn.Test.both{}:
      Bool.and(a, b)

def Code.fair(c: Sh.Code, +k: U32, +i: U32, +env: Kn.Env, +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Km.Zones()) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+j, +e, +d}:
      Code.fair(d, k, i, Kn.Env.set(env, j, Kn.Exp.known(e, env, nz)), fs, nz, zs)
    case Sh.Code.put{+b, +at, +e, +d}:
      Bool.and(Bool.and(Bool.not(U32.is_eq(b, 3)), Km.At.fair(True{}, b, Kn.Exp.known(at, env, nz), zs)), Code.fair(d, k, i, Kn.Env.put(env, fs, b, Kn.Exp.known(at, env, nz), Kn.Exp.known(e, env, nz)), fs, nz, zs))
    case Sh.Code.if{+t, +a, +b, +d}:
      +q = Kn.Fact.test(Kn.Exp.known(t, env, nz), Kn.Side.nz(nz))
      Bool.and(Branch(q, Code.fair(a, k, i, Env.refine(t, env), fs, nz, zs), Code.fair(b, k, i, env, fs, nz, zs)), Km.When(Kn.Env, Kn.Env.branch(q, Kn.Code.known(a, env, fs, nz), Kn.Code.known(b, env, fs, nz)), +x => Code.fair(d, k, i, x, fs, nz, zs)))
    case Sh.Code.switch{+e, +cs, +d}:
      Km.When(U32, Km.Exact(Kn.Exp.known(e, env, nz)), +j => Bool.and(Code.fair(cs, j, 0, env, fs, nz, zs), Km.When(Kn.Env, Kn.Code.known(Km.Select(cs, j, 0), env, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs))))
    case Sh.Code.case{+a, +rest}:
      Bool.pick(Bool, U32.is_eq(i, k), Code.fair(a, k, i, env, fs, nz, zs), Code.fair(rest, k, U32.inc(i), env, fs, nz, zs))

# What it says of a touch
# -----------------------

def Touch.fair(+zs: Km.Zones(), +ss: Us(), x: T.Touch) -> Data:
  match x:
    case T.Touch{t, +b, +i}:
      Bool.pick(Data, t, Km.Touch.fair(zs, ss, T.Touch{True{}, b, i}), Unit)

def All(ts: T.Touches(), +zs: Km.Zones(), +ss: Us()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Touch.fair(zs, ss, t), All(rest, zs, ss))

# Lists of touches
# ----------------

def both(xs: T.Touches(), +ys: T.Touches(), +zs: Km.Zones(), +ss: Us(), h: All(xs, zs, ss), g: All(ys, zs, ss)) -> All(T.Both(xs, ys), zs, ss):
  match xs h:
    case Nil{} _:
      g
    case Con{_, +rest} Tuple{a, r}:
      (a, both(rest, ys, zs, ss, r, g))

def next(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), +zs: Km.Zones(), +ss: Us(), k: @+x: U32 -> @+e: {m == Some{x} : Maybe<&2, U32>} -> All(f(x), zs, ss)) -> All(T.Next(m, f), zs, ss):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)({==})

def after(m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +zs: Km.Zones(), +ss: Us(), k: @+us: Us() -> @+cs: Mm.Buffers -> @+e: {m == Some{Me.St{us, cs}} : Maybe<&2, Me.St>} -> All(f(us)(cs), zs, ss)) -> All(T.After(m, f), zs, ss):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+us, +cs}}:
      k(us)(cs)({==})

def wrote(m: Maybe<&2, Mm.Buffers>, +vs: Us(), -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +zs: Km.Zones(), +ss: Us(), k: @+cs: Mm.Buffers -> @+e: {m == Some{cs} : Maybe<&2, Mm.Buffers>} -> All(f(vs)(cs), zs, ss)) -> All(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), f), zs, ss):
  match m:
    case None{}:
      Unit{}
    case Some{+cs}:
      k(cs)({==})

def reads(m: Maybe<&2, U32>, +b: U32, +zs: Km.Zones(), +ss: Us()) -> All(T.Next(m, j => [T.Touch{False{}, b, j}]), zs, ss):
  match m:
    case None{}:
      Unit{}
    case Some{_}:
      (Unit{}, Unit{})

# what an expression touches it reads
def exp(e: Sh.Exp, +n: U32, +vs: Us(), +m: Mm.Buffers, +zs: Km.Zones(), +ss: Us()) -> All(T.Exp.touches(e, n, vs, m), zs, ss):
  match e:
    case Sh.Exp.at{+b, +i}:
      both(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), zs, ss, exp(i, n, vs, m, zs, ss), reads(Me.Exp.eval(i, n, vs, m), b, zs, ss))
    case Sh.Exp.op{_, +x, +y}:
      both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), zs, ss, exp(x, n, vs, m, zs, ss), exp(y, n, vs, m, zs, ss))
    case Sh.Exp.ones{+x}:
      exp(x, n, vs, m, zs, ss)
    case Sh.Exp.pick{+t, +x, +y}:
      both(T.Exp.touches(t, n, vs, m), T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), zs, ss, exp(t, n, vs, m, zs, ss), both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), zs, ss, exp(x, n, vs, m, zs, ss), exp(y, n, vs, m, zs, ss)))
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}

# Codes
# -----

def one.of(b: Bool, +a: Bool, +c: Bool, +A: T.Touches(), +B: T.Touches(), +zs: Km.Zones(), +ss: Us(), +h: Yes(Bool.and(a, c)), f: {b == True{} : Bool} -> Yes(a) -> All(A, zs, ss), g: Yes(c) -> All(B, zs, ss)) -> All(Bool.pick(T.Touches(), b, A, B), zs, ss):
  match b:
    case True{}:
      f({==})(K.and.l(a, c, h))
    case False{}:
      g(K.and.r(a, c, h))

def case.of(b: Bool, +a: Bool, +c: Bool, +A: T.Touches(), +B: T.Touches(), +zs: Km.Zones(), +ss: Us(), h: Yes(Bool.pick(Bool, b, a, c)), f: Yes(a) -> All(A, zs, ss), g: Yes(c) -> All(B, zs, ss)) -> All(Bool.pick(T.Touches(), b, A, B), zs, ss):
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

def branch(t: Kn.Test, +x: U32, +a: Bool, +b: Bool, +A: T.Touches(), +B: T.Touches(), +zs: Km.Zones(), +ss: Us(), +w: Kf.Says(t, x), +h: Yes(Branch(t, a, b)), f: {U32.is_ne(x, 0) == True{} : Bool} -> Yes(a) -> All(A, zs, ss), g: Yes(b) -> All(B, zs, ss)) -> All(Bool.pick(T.Touches(), U32.is_ne(x, 0), A, B), zs, ss):
  match t:
    case Kn.Test.yes{}:
      %Equal.sym(Bool, U32.is_ne(x, 0), True{}, w) : All(Bool.pick(T.Touches(), _, A, B), zs, ss)
      f(w)(h)
    case Kn.Test.no{}:
      %Equal.sym(Bool, U32.is_ne(x, 0), False{}, w) : All(Bool.pick(T.Touches(), _, A, B), zs, ss)
      g(h)
    case Kn.Test.both{}:
      one.of(U32.is_ne(x, 0), a, b, A, B, zs, ss, h, f, g)

# the code after a part that ended with x
def rest(x: Kn.Env, +d: Sh.Code, +k: U32, +i: U32, +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Km.Zones(), +us: Us(), +cs: Mm.Buffers, +m: Mm.Buffers, +ss: Us(), -A: Data, +z: Kn.Side.holds(nz, m, ss), +g: Yes(Code.fair(d, k, i, x, fs, nz, zs)), h: Kl.Ends(x, m, Me.St{us, cs}, ss),
  go: @+v: Kl.Vars() -> @+w: Kl.Cells() -> @+g: Yes(Code.fair(d, k, i, Kn.Env{v, w}, fs, nz, zs)) -> @+hv: Kn.Vars.hold(v, us, ss) -> @+hw: Kn.Cells.hold(w, cs, ss) -> @+z: Kn.Side.holds(nz, cs, ss) -> A) -> A:
  match x h:
    case Kn.Env{+v, +w} Tuple{Tuple{+a, +b}, +e}:
      go(v)(w)(g)(a)(b)(Kl.side.same(nz, m, cs, ss, e, z))

# LAW
def code(c: Sh.Code, +v: Kl.Vars(), +w: Kl.Cells(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Km.Zones(), +n: U32, +k: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +h: Yes(Code.fair(c, k, i, Kn.Env{v, w}, fs, nz, zs)), +hv: Kn.Vars.hold(v, vs, ss), +hw: Kn.Cells.hold(w, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss)) ->
  All(T.Code.touches(c, n, k, i, vs, m), zs, ss):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+j, +e, +d}:
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, j, 0, x), m)), zs, ss, exp(e, n, vs, m, zs, ss),
        next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, j, 0, x), m), zs, ss, +x => +p =>
          code(d, Kn.Vars.set(v, j, Kn.Exp.known(e, Kn.Env{v, w}, nz)), w, fs, nz, zs, n, k, i, Me.With(U32, vs, j, 0, x), m, ss, h, Kl.var.set(v, j, Kn.Exp.known(e, Kn.Env{v, w}, nz), vs, ss, x, Kl.exp(e, v, w, nz, n, vs, m, ss, x, p, hv, hw, z), hv), hw, o, z)))
    case Sh.Code.put{+b, +at, +e, +d}:
      +w2 = Bool.pick(Kl.Cells(), U32.is_eq(b, 0), Kn.Cells.put(fs, w, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz)), w)
      +F2 = Bool.and(Bool.not(U32.is_eq(b, 3)), Km.At.fair(True{}, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), zs))
      +F3 = Code.fair(d, k, i, Kn.Env{v, w2}, fs, nz, zs)
      +h3 = K.and.l(F2, F3, h)
      +ne = Km.not.no(U32.is_eq(b, 3), K.and.l(Bool.not(U32.is_eq(b, 3)), Km.At.fair(True{}, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), zs), h3))
      both(T.Exp.touches(at, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), zs, ss,
        exp(at, n, vs, m, zs, ss),
        both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}), zs, ss, exp(e, n, vs, m, zs, ss),
          next(Me.Exp.eval(at, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}, zs, ss, +j => +p =>
            (Km.at.fair(b, Kn.Exp.known(at, Kn.Env{v, w}, nz), zs, ss, True{}, j, K.and.r(Bool.not(U32.is_eq(b, 3)), Km.At.fair(True{}, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), zs), h3), Kl.exp(at, v, w, nz, n, vs, m, ss, j, p, hv, hw, z)),
              next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), zs, ss, +x => +p2 =>
                wrote(Me.Write(m, b, j, x), vs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), zs, ss, +y => +p3 =>
                  code(d, v, w2, fs, nz, zs, n, k, i, vs, y, ss, K.and.r(F2, F3, h), hv,
                    Kl.put.zero(U32.is_eq(b, 0), v, w, fs, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz), vs, m, y, j, x, ss, {==}, p3, o, Kl.exp(e, v, w, nz, n, vs, m, ss, x, p2, hv, hw, z), Kl.exp(at, v, w, nz, n, vs, m, ss, j, p, hv, hw, z), hw), o,
                    Kl.side.same(nz, m, y, ss, Tm.same.write(m, b, j, x, y, 3, Bs.eq.flip(U32.is_eq(3, b), b, 3, {==}, ne), p3), z))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +q = Kn.Fact.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz))
      +A = Code.fair(a, k, i, Kn.Env{Refine(t, v), w}, fs, nz, zs)
      +B = Code.fair(b, k, i, Kn.Env{v, w}, fs, nz, zs)
      +r = Kn.Env.branch(q, Kn.Code.known(a, Kn.Env{v, w}, fs, nz), Kn.Code.known(b, Kn.Env{v, w}, fs, nz))
      +F1 = Branch(q, A, B)
      +F2 = Km.When(Kn.Env, r, +x => Code.fair(d, k, i, x, fs, nz, zs))
      +h1 = K.and.l(F1, F2, h)
      both(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), zs, ss,
        exp(t, n, vs, m, zs, ss),
        next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), zs, ss, +x => +p =>
          both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), zs, ss,
            branch(q, x, A, B, T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), zs, ss, Kf.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz), x, ss, Kf.side.nz(nz, m, ss, z), Kl.exp(t, v, w, nz, n, vs, m, ss, x, p, hv, hw, z)), h1,
              +r1 => +g => code(a, Refine(t, v), w, fs, nz, zs, n, k, i, vs, m, ss, g, refine(t, v, n, vs, m, ss, x, p, r1, hv), hw, o, z), +g => code(b, v, w, fs, nz, zs, n, k, i, vs, m, ss, g, hv, hw, o, z)),
            after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), zs, ss, +us => +cs => +p2 =>
              Km.when.some(Kn.Env, r, +x => Code.fair(d, k, i, x, fs, nz, zs), All(T.Code.touches(d, n, k, i, us, cs), zs, ss), K.and.r(F1, F2, h), +y => +g2 => +g3 =>
                rest(y, d, k, i, fs, nz, zs, us, cs, m, ss, All(T.Code.touches(d, n, k, i, us, cs), zs, ss), z, g3,
                  Kl.branch(q, x, Kn.Code.known(a, Kn.Env{v, w}, fs, nz), Kn.Code.known(b, Kn.Env{v, w}, fs, nz), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), y, m, Me.St{us, cs}, ss, Kf.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz), x, ss, Kf.side.nz(nz, m, ss, z), Kl.exp(t, v, w, nz, n, vs, m, ss, x, p, hv, hw, z)), g2, p2,
                    +e => +p3 => +q3 => Kl.code(a, v, w, fs, nz, n, k, i, vs, m, ss, Me.St{us, cs}, e, q3, p3, hv, hw, o, z), +e => +p3 => +q3 => Kl.code(b, v, w, fs, nz, n, k, i, vs, m, ss, Me.St{us, cs}, e, q3, p3, hv, hw, o, z)),
                  +v1 => +w1 => +g4 => +a1 => +a2 => +z2 => code(d, v1, w1, fs, nz, zs, n, k, i, us, cs, ss, g4, a1, a2, o, z2)))))))
    case Sh.Code.switch{+e, +a, +d}:
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)))), zs, ss, exp(e, n, vs, m, zs, ss),
        next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), zs, ss, +x => +p =>
          Km.when.some(U32, Km.Exact(Kn.Exp.known(e, Kn.Env{v, w}, nz)), +j => Bool.and(Code.fair(a, j, 0, Kn.Env{v, w}, fs, nz, zs), Km.When(Kn.Env, Kn.Code.known(Km.Select(a, j, 0), Kn.Env{v, w}, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs))), All(T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), zs, ss), h, +j => +g => +g2 =>
            (%Km.exact(Kn.Exp.known(e, Kn.Env{v, w}, nz), j, x, ss, g, Kl.exp(e, v, w, nz, n, vs, m, ss, x, p, hv, hw, z)) : All(T.Both(T.Code.touches(a, n, _, 0, vs, m), T.After(Me.Code.run(a, n, _, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), zs, ss);
              both(T.Code.touches(a, n, j, 0, vs, m), T.After(Me.Code.run(a, n, j, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)), zs, ss,
                code(a, v, w, fs, nz, zs, n, j, 0, vs, m, ss, K.and.l(Code.fair(a, j, 0, Kn.Env{v, w}, fs, nz, zs), Km.When(Kn.Env, Kn.Code.known(Km.Select(a, j, 0), Kn.Env{v, w}, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs)), g2), hv, hw, o, z),
                after(Me.Code.run(a, n, j, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds), zs, ss, +us => +cs => +p2 =>
                  Km.when.some(Kn.Env, Kn.Code.known(Km.Select(a, j, 0), Kn.Env{v, w}, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs), All(T.Code.touches(d, n, k, i, us, cs), zs, ss), K.and.r(Code.fair(a, j, 0, Kn.Env{v, w}, fs, nz, zs), Km.When(Kn.Env, Kn.Code.known(Km.Select(a, j, 0), Kn.Env{v, w}, fs, nz), +x => Code.fair(d, k, i, x, fs, nz, zs)), g2), +y => +g3 => +g4 =>
                    rest(y, d, k, i, fs, nz, zs, us, cs, m, ss, All(T.Code.touches(d, n, k, i, us, cs), zs, ss), z, g4, Km.selected(Km.Select(a, j, 0), v, w, fs, nz, n, j, vs, m, ss, Me.St{us, cs}, y, g3, hv, hw, o, z, Km.select(a, n, j, 0, vs, m, Me.St{us, cs}, p2)),
                      +v1 => +w1 => +g5 => +a1 => +a2 => +z2 => code(d, v1, w1, fs, nz, zs, n, k, i, us, cs, ss, g5, a1, a2, o, z2)))))))))
    case Sh.Code.case{+a, +c2}:
      case.of(U32.is_eq(i, k), Code.fair(a, k, i, Kn.Env{v, w}, fs, nz, zs), Code.fair(c2, k, U32.inc(i), Kn.Env{v, w}, fs, nz, zs), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(c2, n, k, U32.inc(i), vs, m), zs, ss, h,
        g => code(a, v, w, fs, nz, zs, n, k, i, vs, m, ss, g, hv, hw, o, z), g => code(c2, v, w, fs, nz, zs, n, k, U32.inc(i), vs, m, ss, g, hv, hw, o, z))
