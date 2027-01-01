# The words of control that a code reads
# =====================================
#
# Of a write nothing is asked here: ./known_control.bend does that. Behind a test that two variables are equal, one is what the other is. And what the code leaves in the variable j when it ends with Stage 0 is g (End): so a place where j gets
# its last value knows it.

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
import ./known_control.bend as Kc
import ../group.bend as Gr2
import ./turn_same.bend as Ts
import ./slice.bend as Sc2

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What a test of two variables says
# --------------------------------

def Same.fact(+a: U32, +b: U32, +v: Kl.Vars()) -> Kl.Vars():
  Kc.Vars.meet(v, a, Kn.Vars.get(v, b))

def Same.by(y: Sh.Exp, +a: U32, +v: Kl.Vars()) -> Kl.Vars():
  match y:
    case Sh.Exp.var{+b}:
      Same.fact(a, b, v)
    case _:
      v

def Same.of(x: Sh.Exp, +y: Sh.Exp, +v: Kl.Vars()) -> Kl.Vars():
  match x:
    case Sh.Exp.var{+a}:
      Same.by(y, a, v)
    case _:
      v

def Same.op(o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +v: Kl.Vars()) -> Kl.Vars():
  match o:
    case Sh.Bin.eq{}:
      Same.of(x, y, v)
    case _:
      v

def Same(t: Sh.Exp, +v: Kl.Vars()) -> Kl.Vars():
  match t:
    case Sh.Exp.op{+o, +x, +y}:
      Same.op(o, x, y, v)
    case _:
      v

def Learnt(+t: Sh.Exp, +v: Kl.Vars()) -> Kl.Vars():
  Same(t, Kc.Refine(t, v))

def Env.learnt(+t: Sh.Exp, env: Kn.Env) -> Kn.Env:
  match env:
    case Kn.Env{+v, c}:
      Kn.Env{Learnt(t, v), c}

# The code
# --------

# the rest sets neither the variable nor the stage
def Last(+last: Bool, +d: Sh.Code, +j: U32) -> Bool:
  Bool.and(last, Bool.and(Ts.Code.keeps(d, j), Ts.Code.keeps(d, Gr2.Stage())))

def Is.zero(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{d}:
      U32.is_eq(d, 0)

def Now(+last: Bool, +d: Sh.Code, +j: U32, +w: U32, +v: Kl.Vars()) -> Bool:
  Bool.and(Bool.and(U32.is_eq(w, j), Bool.not(U32.is_eq(w, Gr2.Stage()))), Bool.and(Last(last, d, j), Is.zero(Km.Exact(Kn.Vars.get(v, Gr2.Stage())))))

def When(m: Maybe<&2, Kn.Env>, f: Kl.Vars() -> Kl.Cells() -> Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Kn.Env{v, w}}:
      f(v)(w)

def Code.fair(c: Sh.Code, +last: Bool, +j: U32, +g: Kn.Fact, +k: U32, +i: U32, +v: Kl.Vars(), +w: Kl.Cells(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Km.Zones()) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+n, +e, +d}:
      Bool.and(Km.Exp.fair(e, Kn.Env{v, w}, nz, zs), Code.fair(d, last, j, g, k, i, Kn.Vars.set(v, n, Bool.pick(Kn.Fact, Now(last, d, j, n, v), g, Kn.Exp.known(e, Kn.Env{v, w}, nz))), w, fs, nz, zs))
    case Sh.Code.put{+b, +at, +e, +d}:
      Bool.and(Bool.and(Km.Exp.fair(at, Kn.Env{v, w}, nz, zs), Km.Exp.fair(e, Kn.Env{v, w}, nz, zs)), Bool.and(Bool.not(U32.is_eq(b, 3)), Code.fair(d, last, j, g, k, i, v, Bool.pick(Kl.Cells(), U32.is_eq(b, 0), Kn.Cells.put(fs, w, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz)), w), fs, nz, zs)))
    case Sh.Code.if{+t, +a, +b, +d}:
      +q = Kn.Fact.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz))
      Bool.and(Bool.and(Km.Exp.fair(t, Kn.Env{v, w}, nz, zs), Km.Branch(q, Code.fair(a, Last(last, d, j), j, g, k, i, Learnt(t, v), w, fs, nz, zs), Code.fair(b, Last(last, d, j), j, g, k, i, v, w, fs, nz, zs))),
        When(Kn.Env.branch(q, Kn.Code.known(a, Kn.Env{v, w}, fs, nz), Kn.Code.known(b, Kn.Env{v, w}, fs, nz)), +v2 => +w2 => Code.fair(d, last, j, g, k, i, v2, w2, fs, nz, zs)))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

# LEMMAS: the tests
# -----------------

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def one.ne(b: Bool, h: {U32.is_ne(Me.Bit(b), 0) == True{} : Bool}) -> Yes(b):
  Kc.bit.ne(b, h)

def same.vals(m: Mu(), +a: U32, +b: U32, +v: Kl.Vars(), +vs: Us(), +ss: Us(), +u: U32, k: Mu(), +q: {Me.At(U32, vs, a, 0) == m : Mu()}, +r: {Me.At(U32, vs, b, 0) == k : Mu()}, +e: {Maybe.bind(&2, U32, U32, m, +x => Maybe.bind(&2, U32, U32, k, y => Me.Bin.eval(Sh.Bin.eq{}, x, y))) == Some{u} : Mu()}, +o: {U32.is_ne(u, 0) == True{} : Bool}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Same.fact(a, b, v), vs, ss):
  match m k:
    case None{} _:
      K.none.some(U32, Kn.Vars.hold(Same.fact(a, b, v), vs, ss), u, e)
    case Some{_} None{}:
      K.none.some(U32, Kn.Vars.hold(Same.fact(a, b, v), vs, ss), u, e)
    case Some{+x} Some{+y}:
      +xy = {Q.eq.of(x, y, one.ne(U32.is_eq(x, y), (%Equal.sym(U32, Me.Bit(U32.is_eq(x, y)), u, K.some.inj(U32, Me.Bit(U32.is_eq(x, y)), u, e)) : {U32.is_ne(_, 0) == True{} : Bool}; o))) : {x == y : U32}}
      Kc.meet(v, a, Kn.Vars.get(v, b), vs, ss, x, q, (%Equal.sym(U32, x, y, xy) : Kn.Is(Kn.Vars.get(v, b), _, ss); Kl.var.get(v, b, vs, ss, y, r, h)), h)

def same.by(y: Sh.Exp, +a: U32, +v: Kl.Vars(), +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +u: U32, +e: {Maybe.bind(&2, U32, U32, Me.At(U32, vs, a, 0), +x => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), y => Me.Bin.eval(Sh.Bin.eq{}, x, y))) == Some{u} : Mu()}, +o: {U32.is_ne(u, 0) == True{} : Bool}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Same.by(y, a, v), vs, ss):
  match y:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{+b}:
      same.vals(Me.At(U32, vs, a, 0), a, b, v, vs, ss, u, Me.At(U32, vs, b, 0), {==}, {==}, e, o, h)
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

def same.of(x: Sh.Exp, +y: Sh.Exp, +v: Kl.Vars(), +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +u: U32, +e: {Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, m), +x => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), y => Me.Bin.eval(Sh.Bin.eq{}, x, y))) == Some{u} : Mu()}, +o: {U32.is_ne(u, 0) == True{} : Bool}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Same.of(x, y, v), vs, ss):
  match x:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{+a}:
      same.by(y, a, v, n, vs, m, ss, u, e, o, h)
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

def same.op(p: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +v: Kl.Vars(), +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +u: U32, +e: {Me.Exp.eval(Sh.Exp.op{p, x, y}, n, vs, m) == Some{u} : Mu()}, +o: {U32.is_ne(u, 0) == True{} : Bool}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Same.op(p, x, y, v), vs, ss):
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
      h
    case Sh.Bin.or{}:
      h
    case Sh.Bin.xor{}:
      h
    case Sh.Bin.shl{}:
      h
    case Sh.Bin.shr{}:
      h
    case Sh.Bin.eq{}:
      same.of(x, y, v, n, vs, m, ss, u, e, o, h)
    case Sh.Bin.ne{}:
      h
    case Sh.Bin.lt{}:
      h
    case Sh.Bin.ge{}:
      h

def same(t: Sh.Exp, +v: Kl.Vars(), +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +u: U32, +e: {Me.Exp.eval(t, n, vs, m) == Some{u} : Mu()}, +o: {U32.is_ne(u, 0) == True{} : Bool}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Same(t, v), vs, ss):
  match t:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{_}:
      h
    case Sh.Exp.at{_, _}:
      h
    case Sh.Exp.op{+p, +x, +y}:
      same.op(p, x, y, v, n, vs, m, ss, u, e, o, h)
    case Sh.Exp.ones{_}:
      h
    case Sh.Exp.pick{_, _, _}:
      h
    case Sh.Exp.lane{}:
      h

def learnt(+t: Sh.Exp, +v: Kl.Vars(), +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +u: U32, +e: {Me.Exp.eval(t, n, vs, m) == Some{u} : Mu()}, +o: {U32.is_ne(u, 0) == True{} : Bool}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Learnt(t, v), vs, ss):
  same(t, Kc.Refine(t, v), n, vs, m, ss, u, e, o, Kc.refine(t, v, n, vs, m, ss, u, e, o, h))

# LEMMAS: the last value
# ----------------------

# the code ends with another stage, or the variable j is g
def Ends(+last: Bool, +j: U32, +g: Kn.Fact, +ws: Us(), +ss: Us()) -> Data:
  Either<&2, &2, {last == False{} : Bool}, Sigma<&2, &2, U32, q => K.P2({Me.At(U32, ws, Gr2.Stage(), 0) == Some{q} : Mu()}, Either<&2, &2, {U32.is_eq(q, 0) == False{} : Bool}, Sigma<&2, &2, U32, x => K.P2({Me.At(U32, ws, j, 0) == Some{x} : Mu()}, Kn.Is(g, x, ss))>>)>>

def with.if(z: Bool, +y: U32, +i: U32, +n: U32, +x: U32, +x2: U32, +rest: Us(), +q: {U32.is_eq(n, i) == z : Bool}, h: {Me.At(U32, Bool.pick(Us(), z, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(n), x)}), i, n) == Some{x2} : Mu()}, go: {Me.At(U32, Me.With(U32, rest, i, U32.inc(n), x), i, U32.inc(n)) == Some{x2} : Mu()} -> {x == x2 : U32}) -> {x == x2 : U32}:
  match z:
    case True{}:
      K.some.inj(U32, x, x2, (%q : {Bool.pick(Mu(), _, Some{x}, Me.At(U32, rest, i, U32.inc(n))) == Some{x2} : Mu()}; h))
    case False{}:
      go((%q : {Bool.pick(Mu(), _, Some{y}, Me.At(U32, Me.With(U32, rest, i, U32.inc(n), x), i, U32.inc(n))) == Some{x2} : Mu()}; h))

def with(vs: Us(), +i: U32, +n: U32, +x: U32, +x2: U32, h: {Me.At(U32, Me.With(U32, vs, i, n, x), i, n) == Some{x2} : Mu()}) -> {x == x2 : U32}:
  match vs:
    case Nil{}:
      K.none.some(U32, {x == x2 : U32}, x2, h)
    case Con{+y, +rest}:
      with.if(U32.is_eq(n, i), y, i, n, x, x2, rest, {==}, h, g => with(rest, i, U32.inc(n), x, x2, g))

def zero.at(m: Mu(), +f: Kn.Fact, +x: U32, +ss: Us(), +e: {Km.Exact(f) == m : Mu()}, +o: Yes(Is.zero(m)), h: Kn.Is(f, x, ss)) -> {x == 0 : U32}:
  match m:
    case None{}:
      K.ff({x == 0 : U32}, o)
    case Some{+d}:
      Equal.trans(U32, x, d, 0, Equal.sym(U32, d, x, Km.exact(f, d, x, ss, e, h)), Q.eq.of(d, 0, o))

def is.zero(+f: Kn.Fact, +x: U32, +ss: Us(), +o: Yes(Is.zero(Km.Exact(f))), h: Kn.Is(f, x, ss)) -> {x == 0 : U32}:
  zero.at(Km.Exact(f), f, x, ss, {==}, o, h)

def now.at(+g: Kn.Fact, +j: U32, +w: U32, +v: Kl.Vars(), +vs: Us(), +ss: Us(), +x: U32, +ws: Us(), +last: Bool, +l: Yes(last), +ej: {w == j : U32}, +ns: {U32.is_eq(w, Gr2.Stage()) == False{} : Bool}, +z: Yes(Is.zero(Km.Exact(Kn.Vars.get(v, Gr2.Stage())))), +hv: Kn.Vars.hold(v, vs, ss),
  +kj: {Me.At(U32, ws, j, 0) == Me.At(U32, Me.With(U32, vs, w, 0, x), j, 0) : Mu()}, +ks: {Me.At(U32, ws, Gr2.Stage(), 0) == Me.At(U32, Me.With(U32, vs, w, 0, x), Gr2.Stage(), 0) : Mu()}, f: Ends(last, j, g, ws, ss)) -> Kn.Is(g, x, ss):
  match f:
    case Inl{+no}:
      K.ft(Kn.Is(g, x, ss), (%l : {_ == False{} : Bool}; no))
    case Inr{Tuple{+q, Tuple{+eq, Inl{+nz}}}}:
      +e0 = {is.zero(Kn.Vars.get(v, Gr2.Stage()), q, ss, z, Kl.var.get(v, Gr2.Stage(), vs, ss, q, Equal.trans(Mu(), Me.At(U32, vs, Gr2.Stage(), 0), Me.At(U32, ws, Gr2.Stage(), 0), Some{q}, Equal.sym(Mu(), Me.At(U32, ws, Gr2.Stage(), 0), Me.At(U32, vs, Gr2.Stage(), 0),
        Equal.trans(Mu(), Me.At(U32, ws, Gr2.Stage(), 0), Me.At(U32, Me.With(U32, vs, w, 0, x), Gr2.Stage(), 0), Me.At(U32, vs, Gr2.Stage(), 0), ks, Sc2.with.other(vs, w, 0, x, Gr2.Stage(), ns))), eq), hv)) : {q == 0 : U32}}
      K.ft(Kn.Is(g, x, ss), (%e0 : {U32.is_eq(_, 0) == False{} : Bool}; nz))
    case Inr{Tuple{+q, Tuple{+eq, Inr{Tuple{+y, Tuple{+ey, +iy}}}}}}:
      %Equal.sym(U32, x, y, with(vs, w, 0, x, y, (%Equal.sym(U32, w, j, ej) : {Me.At(U32, Me.With(U32, vs, w, 0, x), _, 0) == Some{y} : Mu()}; Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, w, 0, x), j, 0), Me.At(U32, ws, j, 0), Some{y}, Equal.sym(Mu(), Me.At(U32, ws, j, 0), Me.At(U32, Me.With(U32, vs, w, 0, x), j, 0), kj), ey)))) : Kn.Is(g, _, ss)
      iy

# j is set here for the last time, and the stage is 0
def now(+last: Bool, +d: Sh.Code, +j: U32, +w: U32, +g: Kn.Fact, +v: Kl.Vars(), +k: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +ws: Us(), +u: Mm.Buffers, +n: Yes(Now(last, d, j, w, v)), +hv: Kn.Vars.hold(v, vs, ss), +run: {Me.Code.run(d, 0, k, i, Me.With(U32, vs, w, 0, x), m) == Some{Me.St{ws, u}} : Mst()}, f: Ends(last, j, g, ws, ss)) -> Kn.Is(g, x, ss):
  +A = Bool.and(U32.is_eq(w, j), Bool.not(U32.is_eq(w, Gr2.Stage())))
  +Z = Is.zero(Km.Exact(Kn.Vars.get(v, Gr2.Stage())))
  +a = K.and.l(A, Bool.and(Last(last, d, j), Z), n)
  +b = K.and.r(A, Bool.and(Last(last, d, j), Z), n)
  +l = K.and.l(Last(last, d, j), Z, b)
  +r = K.and.r(last, Bool.and(Ts.Code.keeps(d, j), Ts.Code.keeps(d, Gr2.Stage())), l)
  now.at(g, j, w, v, vs, ss, x, ws, last, K.and.l(last, Bool.and(Ts.Code.keeps(d, j), Ts.Code.keeps(d, Gr2.Stage())), l), Q.eq.of(w, j, K.and.l(U32.is_eq(w, j), Bool.not(U32.is_eq(w, Gr2.Stage())), a)), Km.not.no(U32.is_eq(w, Gr2.Stage()), K.and.r(U32.is_eq(w, j), Bool.not(U32.is_eq(w, Gr2.Stage())), a)), K.and.r(Last(last, d, j), Z, b), hv,
    Ts.stays(d, k, i, j, Me.With(U32, vs, w, 0, x), m, Me.St{ws, u}, K.and.l(Ts.Code.keeps(d, j), Ts.Code.keeps(d, Gr2.Stage()), r), run), Ts.stays(d, k, i, Gr2.Stage(), Me.With(U32, vs, w, 0, x), m, Me.St{ws, u}, K.and.r(Ts.Code.keeps(d, j), Ts.Code.keeps(d, Gr2.Stage()), r), run), f)

# What it says of the touches
# ---------------------------

def Touch.fair(+zs: Km.Zones(), +ss: Us(), x: T.Touch) -> Data:
  match x:
    case T.Touch{t, +b, +i}:
      Bool.pick(Data, t, Unit, Km.Touch.fair(zs, ss, T.Touch{False{}, b, i}))

def All(ts: T.Touches(), +zs: Km.Zones(), +ss: Us()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Touch.fair(zs, ss, t), All(rest, zs, ss))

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

def weak(ts: T.Touches(), +zs: Km.Zones(), +ss: Us(), h: Km.All(ts, zs, ss)) -> All(ts, zs, ss):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{True{}, _, _}, +rest} Tuple{_, r}:
      (Unit{}, weak(rest, zs, ss, r))
    case Con{T.Touch{False{}, _, _}, +rest} Tuple{a, r}:
      (a, weak(rest, zs, ss, r))

def ex(+e: Sh.Exp, +v: Kl.Vars(), +c: Kl.Cells(), +nz: Kn.Side, +zs: Km.Zones(), +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +h: Yes(Km.Exp.fair(e, Kn.Env{v, c}, nz, zs)), +hv: Kn.Vars.hold(v, vs, ss), +hc: Kn.Cells.hold(c, m, ss), +z: Kn.Side.holds(nz, m, ss)) -> All(T.Exp.touches(e, n, vs, m), zs, ss):
  weak(T.Exp.touches(e, n, vs, m), zs, ss, Km.exp(e, v, c, nz, zs, n, vs, m, ss, h, hv, hc, z))

def one.of(b: Bool, +a: Bool, +c: Bool, +A: T.Touches(), +B: T.Touches(), +zs: Km.Zones(), +ss: Us(), +h: Yes(Bool.and(a, c)), f: {b == True{} : Bool} -> Yes(a) -> All(A, zs, ss), g: {b == False{} : Bool} -> Yes(c) -> All(B, zs, ss)) -> All(Bool.pick(T.Touches(), b, A, B), zs, ss):
  match b:
    case True{}:
      f({==})(K.and.l(a, c, h))
    case False{}:
      g({==})(K.and.r(a, c, h))

def branch(t: Kn.Test, +x: U32, +a: Bool, +b: Bool, +A: T.Touches(), +B: T.Touches(), +zs: Km.Zones(), +ss: Us(), +w: Kf.Says(t, x), +h: Yes(Km.Branch(t, a, b)), f: {U32.is_ne(x, 0) == True{} : Bool} -> Yes(a) -> All(A, zs, ss), g: {U32.is_ne(x, 0) == False{} : Bool} -> Yes(b) -> All(B, zs, ss)) -> All(Bool.pick(T.Touches(), U32.is_ne(x, 0), A, B), zs, ss):
  match t:
    case Kn.Test.yes{}:
      %Equal.sym(Bool, U32.is_ne(x, 0), True{}, w) : All(Bool.pick(T.Touches(), _, A, B), zs, ss)
      f(w)(h)
    case Kn.Test.no{}:
      %Equal.sym(Bool, U32.is_ne(x, 0), False{}, w) : All(Bool.pick(T.Touches(), _, A, B), zs, ss)
      g(w)(h)
    case Kn.Test.both{}:
      one.of(U32.is_ne(x, 0), a, b, A, B, zs, ss, h, f, g)

def when.some(m: Maybe<&2, Kn.Env>, -f: Kl.Vars() -> Kl.Cells() -> Bool, -P: Type, h: Yes(When(m, f)), k: @+v: Kl.Vars() -> @+w: Kl.Cells() -> @+e: {m == Some{Kn.Env{v, w}} : Maybe<&2, Kn.Env>} -> @+g: Yes(f(v)(w)) -> P) -> P:
  match m:
    case None{}:
      K.ff(P, h)
    case Some{Kn.Env{+v, +w}}:
      k(v)(w)({==})(h)

# how the whole run goes on from a part of it
def then.get(m: Mst(), -f: Us() -> Mm.Buffers -> Mst(), +s: Me.St, h: {Me.St.then(m, f) == Some{s} : Mst()}) -> Sigma<&2, &2, Us(), ws => Sigma<&2, &2, Mm.Buffers, u => K.P2({m == Some{Me.St{ws, u}} : Mst()}, {f(ws)(u) == Some{s} : Mst()})>>:
  match m:
    case None{}:
      K.none.some(Me.St, Sigma<&2, &2, Us(), ws => Sigma<&2, &2, Mm.Buffers, u => K.P2({None{} == Some{Me.St{ws, u}} : Mst()}, {f(ws)(u) == Some{s} : Mst()})>>, s, h)
    case Some{Me.St{+ws, +u}}:
      (ws, (u, ({==}, h)))

def set.at(-R: Data, +r: R, -A: Data, go: @+r: R -> A) -> A:
  go(r)

def value(z: Bool, +last: Bool, +d: Sh.Code, +j: U32, +w: U32, +g: Kn.Fact, +g2: Kn.Fact, +v: Kl.Vars(), +k: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +ws: Us(), +u: Mm.Buffers, +q: {Now(last, d, j, w, v) == z : Bool}, +hv: Kn.Vars.hold(v, vs, ss), +run: {Me.Code.run(d, 0, k, i, Me.With(U32, vs, w, 0, x), m) == Some{Me.St{ws, u}} : Mst()}, +f: Ends(last, j, g, ws, ss), +h: Kn.Is(g2, x, ss)) -> Kn.Is(Bool.pick(Kn.Fact, z, g, g2), x, ss):
  match z:
    case True{}:
      now(last, d, j, w, g, v, k, i, vs, m, ss, x, ws, u, q, hv, run, f)
    case False{}:
      h

def put.run(+d: Sh.Code, +b: U32, +at: Sh.Exp, +e: Sh.Exp, +k: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +q: U32, +x: U32, +y: Mm.Buffers, +es: Us(), +eu: Mm.Buffers, +p: {Me.Exp.eval(at, 0, vs, m) == Some{q} : Mu()}, +p2: {Me.Exp.eval(e, 0, vs, m) == Some{x} : Mu()}, +p3: {Me.Write(m, b, q, x) == Some{y} : Maybe<&2, Mm.Buffers>}, +run: {Me.Code.run(Sh.Code.put{b, at, e, d}, 0, k, i, vs, m) == Some{Me.St{es, eu}} : Mst()}) -> {Me.Code.run(d, 0, k, i, vs, y) == Some{Me.St{es, eu}} : Mst()}:
  %p3 : {Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => Me.Code.run(d, 0, k, i, vs, cs)) == Some{Me.St{es, eu}} : Mst()}
  %p2 : {Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, q, x), cs => Me.Code.run(d, 0, k, i, vs, cs))) == Some{Me.St{es, eu}} : Mst()}
  %p : {Maybe.bind(&2, U32, Me.St, _, +q => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, q, x), cs => Me.Code.run(d, 0, k, i, vs, cs)))) == Some{Me.St{es, eu}} : Mst()}
  run

def if.at(+m: Mst(), -f: Us() -> Mm.Buffers -> Mst(), +s: Me.St, h: Sigma<&2, &2, Us(), ws => Sigma<&2, &2, Mm.Buffers, u => K.P2({m == Some{Me.St{ws, u}} : Mst()}, {f(ws)(u) == Some{s} : Mst()})>>, -A: Data, go: @+ws: Us() -> @+u: Mm.Buffers -> @+p: {m == Some{Me.St{ws, u}} : Mst()} -> @+q: {f(ws)(u) == Some{s} : Mst()} -> A) -> A:
  match h:
    case Tuple{+ws, Tuple{+u, Tuple{+p, +q}}}:
      go(ws)(u)(p)(q)

def rest.at(+v: Kl.Vars(), +w: Kl.Cells(), +m: Mm.Buffers, +us: Us(), +cs: Mm.Buffers, +nz: Kn.Side, +ss: Us(), -A: Data, +z: Kn.Side.holds(nz, m, ss), h: Kl.Ends(Kn.Env{v, w}, m, Me.St{us, cs}, ss), go: @+hv: Kn.Vars.hold(v, us, ss) -> @+hw: Kn.Cells.hold(w, cs, ss) -> @+z: Kn.Side.holds(nz, cs, ss) -> A) -> A:
  match h:
    case Tuple{Tuple{+a, +b}, +e}:
      go(a)(b)(Kl.side.same(nz, m, cs, ss, e, z))

def ends.var(+y: U32, +j: U32, +g: Kn.Fact, +ws: Us(), +us: Us(), +ss: Us(), +kj: {Me.At(U32, ws, j, 0) == Me.At(U32, us, j, 0) : Mu()}, r: Either<&2, &2, {U32.is_eq(y, 0) == False{} : Bool}, Sigma<&2, &2, U32, x => K.P2({Me.At(U32, ws, j, 0) == Some{x} : Mu()}, Kn.Is(g, x, ss))>>) -> Either<&2, &2, {U32.is_eq(y, 0) == False{} : Bool}, Sigma<&2, &2, U32, x => K.P2({Me.At(U32, us, j, 0) == Some{x} : Mu()}, Kn.Is(g, x, ss))>>:
  match r:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{+x, Tuple{+e, +q}}}:
      Inr{(x, (Equal.trans(Mu(), Me.At(U32, us, j, 0), Me.At(U32, ws, j, 0), Some{x}, Equal.sym(Mu(), Me.At(U32, ws, j, 0), Me.At(U32, us, j, 0), kj), e), q))}

def ends.if(z: Bool, +last: Bool, +d: Sh.Code, +j: U32, +g: Kn.Fact, +k: U32, +i: U32, +ws: Us(), +u: Mm.Buffers, +us: Us(), +w: Mm.Buffers, +ss: Us(), +q: {Last(last, d, j) == z : Bool}, +run: {Me.Code.run(d, 0, k, i, us, w) == Some{Me.St{ws, u}} : Mst()}, f: Ends(last, j, g, ws, ss)) -> Ends(z, j, g, us, ss):
  match z f:
    case False{} _:
      Inl{{==}}
    case True{} Inl{+no}:
      K.ft(Ends(True{}, j, g, us, ss), (%K.and.l(last, Bool.and(Ts.Code.keeps(d, j), Ts.Code.keeps(d, Gr2.Stage())), q) : {_ == False{} : Bool}; no))
    case True{} Inr{Tuple{+y, Tuple{+ey, r}}}:
      +r0 = K.and.r(last, Bool.and(Ts.Code.keeps(d, j), Ts.Code.keeps(d, Gr2.Stage())), q)
      +ks = Ts.stays(d, k, i, Gr2.Stage(), us, w, Me.St{ws, u}, K.and.r(Ts.Code.keeps(d, j), Ts.Code.keeps(d, Gr2.Stage()), r0), run)
      +kj = Ts.stays(d, k, i, j, us, w, Me.St{ws, u}, K.and.l(Ts.Code.keeps(d, j), Ts.Code.keeps(d, Gr2.Stage()), r0), run)
      Inr{(y, (Equal.trans(Mu(), Me.At(U32, us, Gr2.Stage(), 0), Me.At(U32, ws, Gr2.Stage(), 0), Some{y}, Equal.sym(Mu(), Me.At(U32, ws, Gr2.Stage(), 0), Me.At(U32, us, Gr2.Stage(), 0), ks), ey), ends.var(y, j, g, ws, us, ss, kj, r)))}

# the end of an arm has what the whole end has
def ends.arm(+last: Bool, +d: Sh.Code, +j: U32, +g: Kn.Fact, +k: U32, +i: U32, +ws: Us(), +u: Mm.Buffers, +us: Us(), +w: Mm.Buffers, +ss: Us(), +run: {Me.Code.run(d, 0, k, i, us, w) == Some{Me.St{ws, u}} : Mst()}, f: Ends(last, j, g, ws, ss)) -> Ends(Last(last, d, j), j, g, us, ss):
  ends.if(Last(last, d, j), last, d, j, g, k, i, ws, u, us, w, ss, {==}, run, f)

# LAW
def code(c: Sh.Code, +last: Bool, +j: U32, +g: Kn.Fact, +v: Kl.Vars(), +w: Kl.Cells(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Km.Zones(), +k: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +es: Us(), +eu: Mm.Buffers, +h: Yes(Code.fair(c, last, j, g, k, i, v, w, fs, nz, zs)), +hv: Kn.Vars.hold(v, vs, ss), +hw: Kn.Cells.hold(w, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss),
  +run: {Me.Code.run(c, 0, k, i, vs, m) == Some{Me.St{es, eu}} : Mst()}, +f: Ends(last, j, g, es, ss)) -> All(T.Code.touches(c, 0, k, i, vs, m), zs, ss):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+n, +e, +d}:
      +G = Bool.pick(Kn.Fact, Now(last, d, j, n, v), g, Kn.Exp.known(e, Kn.Env{v, w}, nz))
      +F1 = Km.Exp.fair(e, Kn.Env{v, w}, nz, zs)
      +F2 = Code.fair(d, last, j, g, k, i, Kn.Vars.set(v, n, G), w, fs, nz, zs)
      both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, n, 0, x), m)), zs, ss, ex(e, v, w, nz, zs, 0, vs, m, ss, K.and.l(F1, F2, h), hv, hw, z),
        next(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, n, 0, x), m), zs, ss, +x => +p =>
          set.at({Me.Code.run(d, 0, k, i, Me.With(U32, vs, n, 0, x), m) == Some{Me.St{es, eu}} : Mst()}, (%p : {Maybe.bind(&2, U32, Me.St, _, x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, n, 0, x), m)) == Some{Me.St{es, eu}} : Mst()}; run), All(T.Code.touches(d, 0, k, i, Me.With(U32, vs, n, 0, x), m), zs, ss), +r =>
            code(d, last, j, g, Kn.Vars.set(v, n, G), w, fs, nz, zs, k, i, Me.With(U32, vs, n, 0, x), m, ss, es, eu, K.and.r(F1, F2, h),
              Kl.var.set(v, n, G, vs, ss, x, value(Now(last, d, j, n, v), last, d, j, n, g, Kn.Exp.known(e, Kn.Env{v, w}, nz), v, k, i, vs, m, ss, x, es, eu, {==}, hv, r, f, Kl.exp(e, v, w, nz, 0, vs, m, ss, x, p, hv, hw, z)), hv), hw, o, z, r, f))))
    case Sh.Code.put{+b, +at, +e, +d}:
      +w2 = Bool.pick(Kl.Cells(), U32.is_eq(b, 0), Kn.Cells.put(fs, w, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz)), w)
      +Ea = Km.Exp.fair(at, Kn.Env{v, w}, nz, zs)
      +Ee = Km.Exp.fair(e, Kn.Env{v, w}, nz, zs)
      +F3 = Code.fair(d, last, j, g, k, i, v, w2, fs, nz, zs)
      +h1 = K.and.l(Bool.and(Ea, Ee), Bool.and(Bool.not(U32.is_eq(b, 3)), F3), h)
      +h2 = K.and.r(Bool.and(Ea, Ee), Bool.and(Bool.not(U32.is_eq(b, 3)), F3), h)
      +ne = Km.not.no(U32.is_eq(b, 3), K.and.l(Bool.not(U32.is_eq(b, 3)), F3, h2))
      both(T.Exp.touches(at, 0, vs, m), T.Both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(at, 0, vs, m), +q => Con{T.Touch{True{}, b, q}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, q, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))})), zs, ss,
        ex(at, v, w, nz, zs, 0, vs, m, ss, K.and.l(Ea, Ee, h1), hv, hw, z),
        both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(at, 0, vs, m), +q => Con{T.Touch{True{}, b, q}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, q, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}), zs, ss, ex(e, v, w, nz, zs, 0, vs, m, ss, K.and.r(Ea, Ee, h1), hv, hw, z),
          next(Me.Exp.eval(at, 0, vs, m), +q => Con{T.Touch{True{}, b, q}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, q, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}, zs, ss, +q => +p =>
            (Unit{},
              next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, q, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), zs, ss, +x => +p2 =>
                wrote(Me.Write(m, b, q, x), vs, ws => cs => T.Code.touches(d, 0, k, i, ws, cs), zs, ss, +y => +p3 =>
                  code(d, last, j, g, v, w2, fs, nz, zs, k, i, vs, y, ss, es, eu, K.and.r(Bool.not(U32.is_eq(b, 3)), F3, h2), hv,
                    Kl.put.zero(U32.is_eq(b, 0), v, w, fs, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz), vs, m, y, q, x, ss, {==}, p3, o, Kl.exp(e, v, w, nz, 0, vs, m, ss, x, p2, hv, hw, z), Kl.exp(at, v, w, nz, 0, vs, m, ss, q, p, hv, hw, z), hw), o,
                    Kl.side.same(nz, m, y, ss, Tm.same.write(m, b, q, x, y, 3, Bs.eq.flip(U32.is_eq(3, b), b, 3, {==}, ne), p3), z), put.run(d, b, at, e, k, i, vs, m, q, x, y, es, eu, p, p2, p3, run), f)))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +q = Kn.Fact.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz))
      +A = Code.fair(a, Last(last, d, j), j, g, k, i, Learnt(t, v), w, fs, nz, zs)
      +B = Code.fair(b, Last(last, d, j), j, g, k, i, v, w, fs, nz, zs)
      +r = Kn.Env.branch(q, Kn.Code.known(a, Kn.Env{v, w}, fs, nz), Kn.Code.known(b, Kn.Env{v, w}, fs, nz))
      +F1 = Bool.and(Km.Exp.fair(t, Kn.Env{v, w}, nz, zs), Km.Branch(q, A, B))
      +F2 = When(r, +v2 => +w2 => Code.fair(d, last, j, g, k, i, v2, w2, fs, nz, zs))
      +h1 = K.and.l(F1, F2, h)
      both(T.Exp.touches(t, 0, vs, m), T.Next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)), T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), zs, ss,
        ex(t, v, w, nz, zs, 0, vs, m, ss, K.and.l(Km.Exp.fair(t, Kn.Env{v, w}, nz, zs), Km.Branch(q, A, B), h1), hv, hw, z),
        next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)), T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), zs, ss, +x => +p =>
          if.at(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => Me.Code.run(d, 0, k, i, ws, cs), Me.St{es, eu}, then.get(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => Me.Code.run(d, 0, k, i, ws, cs), Me.St{es, eu}, (%p : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => Me.Code.run(d, 0, k, i, ws, cs))) == Some{Me.St{es, eu}} : Mst()}; run)),
            All(T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)), T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), zs, ss), +us2 => +cs2 => +ra => +rd =>
            both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)), T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), zs, ss,
              branch(q, x, A, B, T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m), zs, ss, Kf.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz), x, ss, Kf.side.nz(nz, m, ss, z), Kl.exp(t, v, w, nz, 0, vs, m, ss, x, p, hv, hw, z)), K.and.r(Km.Exp.fair(t, Kn.Env{v, w}, nz, zs), Km.Branch(q, A, B), h1),
                +r1 => +g1 => code(a, Last(last, d, j), j, g, Learnt(t, v), w, fs, nz, zs, k, i, vs, m, ss, us2, cs2, g1, learnt(t, v, 0, vs, m, ss, x, p, r1, hv), hw, o, z, (%r1 : {Bool.pick(Mst(), _, Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)) == Some{Me.St{us2, cs2}} : Mst()}; ra), ends.arm(last, d, j, g, k, i, es, eu, us2, cs2, ss, rd, f)),
                +r1 => +g1 => code(b, Last(last, d, j), j, g, v, w, fs, nz, zs, k, i, vs, m, ss, us2, cs2, g1, hv, hw, o, z, (%r1 : {Bool.pick(Mst(), _, Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)) == Some{Me.St{us2, cs2}} : Mst()}; ra), ends.arm(last, d, j, g, k, i, es, eu, us2, cs2, ss, rd, f))),
              (%Equal.sym(Mst(), Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), Some{Me.St{us2, cs2}}, ra) : All(T.After(_, ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), zs, ss);
                when.some(r, +v2 => +w2 => Code.fair(d, last, j, g, k, i, v2, w2, fs, nz, zs), All(T.Code.touches(d, 0, k, i, us2, cs2), zs, ss), K.and.r(F1, F2, h), +v2 => +w2 => +g2 => +g3 =>
                  rest.at(v2, w2, m, us2, cs2, nz, ss, All(T.Code.touches(d, 0, k, i, us2, cs2), zs, ss), z,
                    Kl.branch(q, x, Kn.Code.known(a, Kn.Env{v, w}, fs, nz), Kn.Code.known(b, Kn.Env{v, w}, fs, nz), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m), Kn.Env{v2, w2}, m, Me.St{us2, cs2}, ss, Kf.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz), x, ss, Kf.side.nz(nz, m, ss, z), Kl.exp(t, v, w, nz, 0, vs, m, ss, x, p, hv, hw, z)), g2, ra,
                      +e => +p3 => +q3 => Kl.code(a, v, w, fs, nz, 0, k, i, vs, m, ss, Me.St{us2, cs2}, e, q3, p3, hv, hw, o, z), +e => +p3 => +q3 => Kl.code(b, v, w, fs, nz, 0, k, i, vs, m, ss, Me.St{us2, cs2}, e, q3, p3, hv, hw, o, z)),
                    +a1 => +a2 => +z2 => code(d, last, j, g, v2, w2, fs, nz, zs, k, i, us2, cs2, ss, es, eu, g3, a1, a2, o, z2, rd, f))))))))
    case Sh.Code.switch{_, _, _}:
      K.ff(All(T.Code.touches(c, 0, k, i, vs, m), zs, ss), h)
    case Sh.Code.case{_, _}:
      K.ff(All(T.Code.touches(c, 0, k, i, vs, m), zs, ss), h)
