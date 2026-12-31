# What is known of a run, path by path
# ====================================
#
# known.bend says one thing of all runs of a code. Here a test may leave more than one: a list of what may hold at the end, of which one does. Two ends become one when they say the same of the words of control and of the
# variables js. So a list says "the machine stays here, or this word is 0". A switch must have one known number. LAW code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Link/proofs/turn_mem.bend as Tm
import ./bulk_slide.bend as Bs
import ./touched.bend as To
import ./run.bend as R
import ./known.bend as Kn
import ./known_facts.bend as Kf
import ./known_law.bend as Kl
import ./known_touches.bend as Kt

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Envs() -> Data:
  List<&2, Kn.Env>

def Ends() -> Data:
  Maybe<&2, Envs()>

def Fact.same(f: Kn.Fact, g: Kn.Fact) -> Bool:
  match f g:
    case Kn.Fact.none{} Kn.Fact.none{}:
      True{}
    case Kn.Fact.one{ks, xs} Kn.Fact.one{js, ys}:
      Bool.and(Kn.Equals(ks, js), Kn.Equals(xs, ys))
    case _ _:
      False{}

def Cells.same(xs: List<&2, Kn.Cell>, ys: List<&2, Kn.Cell>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{Kn.Cell{ks, d, f}, a} Con{Kn.Cell{js, e, g}, b}:
      Bool.and(Bool.and(Kn.Equals(ks, js), U32.is_eq(d, e)), Bool.and(Fact.same(f, g), Cells.same(a, b)))
    case _ _:
      False{}

def fact.same(f: Kn.Fact, g: Kn.Fact, h: Yes(Fact.same(f, g))) -> {f == g : Kn.Fact}:
  match f g:
    case Kn.Fact.none{} Kn.Fact.none{}:
      {==}
    case Kn.Fact.none{} Kn.Fact.one{+js, +ys}:
      K.ff({Kn.Fact.none{} == Kn.Fact.one{js, ys} : Kn.Fact}, h)
    case Kn.Fact.one{+ks, +xs} Kn.Fact.none{}:
      K.ff({Kn.Fact.one{ks, xs} == Kn.Fact.none{} : Kn.Fact}, h)
    case Kn.Fact.one{+ks, +xs} Kn.Fact.one{+js, +ys}:
      +h2 = h
      %Kf.equals(ks, js, K.and.l(Kn.Equals(ks, js), Kn.Equals(xs, ys), h2)) : {Kn.Fact.one{ks, xs} == Kn.Fact.one{_, ys} : Kn.Fact}
      %Kf.equals(xs, ys, K.and.r(Kn.Equals(ks, js), Kn.Equals(xs, ys), h2)) : {Kn.Fact.one{ks, xs} == Kn.Fact.one{ks, _} : Kn.Fact}
      {==}

def match.nil(x: Kn.Cell, +a: List<&2, Kn.Cell>, h: Yes(Cells.same(Con{x, a}, Nil{}))) -> {False{} == True{} : Bool}:
  match x:
    case Kn.Cell{_, _, _}:
      h

def cells.same(xs: List<&2, Kn.Cell>, ys: List<&2, Kn.Cell>, h: Yes(Cells.same(xs, ys))) -> {xs == ys : List<&2, Kn.Cell>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +b}:
      K.ff({Nil{} == Con{y, b} : List<&2, Kn.Cell>}, h)
    case Con{+x, +a} Nil{}:
      K.ff({Con{x, a} == Nil{} : List<&2, Kn.Cell>}, (match.nil(x, a, h)))
    case Con{Kn.Cell{+ks, +d, +f}, +a} Con{Kn.Cell{+js, +e, +g}, +b}:
      +P = Bool.and(Kn.Equals(ks, js), U32.is_eq(d, e))
      +T = Bool.and(Fact.same(f, g), Cells.same(a, b))
      +h2 = h
      %Kf.equals(ks, js, K.and.l(Kn.Equals(ks, js), U32.is_eq(d, e), K.and.l(P, T, h2))) : {Con{Kn.Cell{ks, d, f}, a} == Con{Kn.Cell{_, e, g}, b} : List<&2, Kn.Cell>}
      %Q.eq.of(d, e, K.and.r(Kn.Equals(ks, js), U32.is_eq(d, e), K.and.l(P, T, h2))) : {Con{Kn.Cell{ks, d, f}, a} == Con{Kn.Cell{ks, _, g}, b} : List<&2, Kn.Cell>}
      %fact.same(f, g, K.and.l(Fact.same(f, g), Cells.same(a, b), K.and.r(P, T, h2))) : {Con{Kn.Cell{ks, d, f}, a} == Con{Kn.Cell{ks, d, _}, b} : List<&2, Kn.Cell>}
      %cells.same(a, b, K.and.r(Fact.same(f, g), Cells.same(a, b), K.and.r(P, T, h2))) : {Con{Kn.Cell{ks, d, f}, a} == Con{Kn.Cell{ks, d, f}, _} : List<&2, Kn.Cell>}
      {==}

def Vars.same(js: Us(), +v: List<&2, Kn.Var>, +w: List<&2, Kn.Var>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{+j, rest}:
      Bool.and(Fact.same(Kn.Vars.get(v, j), Kn.Vars.get(w, j)), Vars.same(rest, v, w))

def Env.same(+js: Us(), a: Kn.Env, b: Kn.Env) -> Bool:
  match a b:
    case Kn.Env{+v, c} Kn.Env{+w, d}:
      Bool.and(Cells.same(c, d), Vars.same(js, v, w))

def Add(+js: Us(), +e: Kn.Env, ps: Envs()) -> Envs():
  match ps:
    case Nil{}:
      [e]
    case Con{+p, +rest}:
      Bool.pick(Envs(), Env.same(js, e, p), Con{Kn.Env.or(e, p), rest}, Con{p, Add(js, e, rest)})

def Merge(+js: Us(), xs: Envs(), +ys: Envs()) -> Envs():
  match xs:
    case Nil{}:
      ys
    case Con{+x, rest}:
      Add(js, x, Merge(js, rest, ys))

def Sets(ps: Envs(), +i: U32, +e: Sh.Exp, +nz: Kn.Side) -> Envs():
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Con{Kn.Env.set(p, i, Kn.Exp.known(e, p, nz)), Sets(rest, i, e, nz)}

def Puts(ps: Envs(), +b: U32, +at: Sh.Exp, +e: Sh.Exp, +fs: List<&2, Kn.Far>, +nz: Kn.Side) -> Envs():
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Con{Kn.Env.put(p, fs, b, Kn.Exp.known(at, p, nz), Kn.Exp.known(e, p, nz)), Puts(rest, b, at, e, fs, nz)}

def Test.may(t: Kn.Test, yes: Bool) -> Bool:
  match t yes:
    case Kn.Test.yes{} b:
      b
    case Kn.Test.no{} b:
      Bool.not(b)
    case Kn.Test.both{} _:
      True{}

# the ones in which the test t may say yes, or no
def Where(ps: Envs(), +t: Sh.Exp, +yes: Bool, +nz: Kn.Side) -> Envs():
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      +r = Where(rest, t, yes, nz)
      Bool.pick(Envs(), Test.may(Kn.Fact.test(Kn.Exp.known(t, p, nz), Kn.Side.nz(nz)), yes), Con{p, r}, r)

def Is.nil(ps: Envs()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# e is the number j in each of them
def All.exact(ps: Envs(), +e: Sh.Exp, +j: U32, +nz: Kn.Side) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+p, rest}:
      Bool.and(Maybe.default(&2, Bool, Maybe.map(&2, U32, Bool, x => U32.is_eq(x, j), Kt.Exact(Kn.Exp.known(e, p, nz))), False{}), All.exact(rest, e, j, nz))

# j: the number of the one switch that c may have
def Code.paths(c: Sh.Code, +k: U32, +i: U32, +ps: Envs(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +js: Us(), +j: U32) -> Ends():
  match c:
    case Sh.Code.end{}:
      Some{ps}
    case Sh.Code.set{+v, +e, +d}:
      Code.paths(d, k, i, Sets(ps, v, e, nz), fs, nz, js, j)
    case Sh.Code.put{+b, +at, +e, +d}:
      Bool.pick(Ends(), U32.is_eq(b, 3), None{}, Code.paths(d, k, i, Puts(ps, b, at, e, fs, nz), fs, nz, js, j))
    case Sh.Code.if{+t, +a, +b, +d}:
      +as = Where(ps, t, True{}, nz)
      +bs = Where(ps, t, False{}, nz)
      Maybe.bind(&2, Envs(), Envs(), Bool.pick(Ends(), Is.nil(as), Some{Nil{}}, Code.paths(a, k, i, as, fs, nz, js, j)), +xs =>
        Maybe.bind(&2, Envs(), Envs(), Bool.pick(Ends(), Is.nil(bs), Some{Nil{}}, Code.paths(b, k, i, bs, fs, nz, js, j)), ys => Code.paths(d, k, i, Merge(js, xs, ys), fs, nz, js, j)))
    case Sh.Code.switch{+e, +cs, +d}:
      Bool.pick(Ends(), All.exact(ps, e, j, nz), Maybe.bind(&2, Envs(), Envs(), Code.paths(cs, j, 0, ps, fs, nz, js, j), xs => Code.paths(d, k, i, xs, fs, nz, js, j)), None{})
    case Sh.Code.case{+a, +rest}:
      Bool.pick(Ends(), U32.is_eq(i, k), Code.paths(a, k, i, ps, fs, nz, js, j), Code.paths(rest, k, U32.inc(i), ps, fs, nz, js, j))

# One of them holds
# -----------------

def Any(ps: Envs(), +vs: Us(), +m: Mm.Buffers, +ss: Us()) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{+p, rest}:
      Either<&2, &2, Kn.Env.holds(p, vs, m, ss), Any(rest, vs, m, ss)>

def any.add.if(b: Bool, +e: Kn.Env, +p: Kn.Env, +rest: Envs(), +more: Envs(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), h: Either<&2, &2, Kn.Env.holds(e, vs, m, ss), Any(Con{p, rest}, vs, m, ss)>,
  next: Either<&2, &2, Kn.Env.holds(e, vs, m, ss), Any(rest, vs, m, ss)> -> Any(more, vs, m, ss)) -> Any(Bool.pick(Envs(), b, Con{Kn.Env.or(e, p), rest}, Con{p, more}), vs, m, ss):
  match b h:
    case True{} Inl{a}:
      Inl{Kl.env.l(e, p, vs, m, ss, a)}
    case True{} Inr{Inl{a}}:
      Inl{Kl.env.r(e, p, vs, m, ss, a)}
    case True{} Inr{Inr{a}}:
      Inr{a}
    case False{} Inl{a}:
      Inr{next(Inl{a})}
    case False{} Inr{Inl{a}}:
      Inl{a}
    case False{} Inr{Inr{a}}:
      Inr{next(Inr{a})}

def any.add(ps: Envs(), +js: Us(), +e: Kn.Env, +vs: Us(), +m: Mm.Buffers, +ss: Us(), h: Either<&2, &2, Kn.Env.holds(e, vs, m, ss), Any(ps, vs, m, ss)>) -> Any(Add(js, e, ps), vs, m, ss):
  match ps:
    case Nil{}:
      h
    case Con{+p, +rest}:
      any.add.if(Env.same(js, e, p), e, p, rest, Add(js, e, rest), vs, m, ss, h, g => any.add(rest, js, e, vs, m, ss, g))

def any.merge.r(xs: Envs(), +ys: Envs(), +js: Us(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), h: Any(ys, vs, m, ss)) -> Any(Merge(js, xs, ys), vs, m, ss):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      any.add(Merge(js, rest, ys), js, x, vs, m, ss, Inr{any.merge.r(rest, ys, js, vs, m, ss, h)})

def any.merge.l(xs: Envs(), +ys: Envs(), +js: Us(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), h: Any(xs, vs, m, ss)) -> Any(Merge(js, xs, ys), vs, m, ss):
  match xs h:
    case Nil{} z:
      Empty.absurd(Any(ys, vs, m, ss), z)
    case Con{+x, +rest} Inl{a}:
      any.add(Merge(js, rest, ys), js, x, vs, m, ss, Inl{a})
    case Con{+x, +rest} Inr{a}:
      any.add(Merge(js, rest, ys), js, x, vs, m, ss, Inr{any.merge.l(rest, ys, js, vs, m, ss, a)})

def env.exp(p: Kn.Env, +e: Sh.Exp, +nz: Kn.Side, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Exp.eval(e, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +z: Kn.Side.holds(nz, m, ss), h: Kn.Env.holds(p, vs, m, ss)) -> Kn.Is(Kn.Exp.known(e, p, nz), x, ss):
  match p h:
    case Kn.Env{+v, +c} Tuple{+a, +b}:
      Kl.exp(e, v, c, nz, 0, vs, m, ss, x, g, a, b, z)

def env.set(p: Kn.Env, +i: U32, +f: Kn.Fact, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +w: Kn.Is(f, x, ss), h: Kn.Env.holds(p, vs, m, ss)) -> Kn.Env.holds(Kn.Env.set(p, i, f), Me.With(U32, vs, i, 0, x), m, ss):
  match p h:
    case Kn.Env{+v, +c} Tuple{a, b}:
      (Kl.var.set(v, i, f, vs, ss, x, w, a), b)

def any.set(ps: Envs(), +i: U32, +e: Sh.Exp, +nz: Kn.Side, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Exp.eval(e, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +z: Kn.Side.holds(nz, m, ss), h: Any(ps, vs, m, ss)) -> Any(Sets(ps, i, e, nz), Me.With(U32, vs, i, 0, x), m, ss):
  match ps h:
    case Nil{} a:
      a
    case Con{+p, +rest} Inl{+a}:
      Inl{env.set(p, i, Kn.Exp.known(e, p, nz), vs, m, ss, x, env.exp(p, e, nz, vs, m, ss, x, g, z, a), a)}
    case Con{+p, +rest} Inr{a}:
      Inr{any.set(rest, i, e, nz, vs, m, ss, x, g, z, a)}

def env.put(p: Kn.Env, +b: U32, +fa: Kn.Fact, +fe: Kn.Fact, +fs: List<&2, Kn.Far>, +vs: Us(), +m: Mm.Buffers, +m2: Mm.Buffers, +ss: Us(), +j: U32, +x: U32, +w: Tm.Wr(m, b, j, x, m2), +o: Kn.Fars.hold(fs, ss), +ha: Kn.Is(fa, j, ss), +he: Kn.Is(fe, x, ss), h: Kn.Env.holds(p, vs, m, ss)) ->
  Kn.Env.holds(Kn.Env.put(p, fs, b, fa, fe), vs, m2, ss):
  match p h:
    case Kn.Env{+v, +c} Tuple{a, d}:
      (a, Kl.put.zero(U32.is_eq(b, 0), v, c, fs, b, fa, fe, vs, m, m2, j, x, ss, {==}, w, o, he, ha, d))

def any.put(ps: Envs(), +b: U32, +at: Sh.Exp, +e: Sh.Exp, +fs: List<&2, Kn.Far>, +nz: Kn.Side, +vs: Us(), +m: Mm.Buffers, +m2: Mm.Buffers, +ss: Us(), +j: U32, +x: U32, +ga: {Me.Exp.eval(at, 0, vs, m) == Some{j} : Maybe<&2, U32>}, +ge: {Me.Exp.eval(e, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +w: Tm.Wr(m, b, j, x, m2), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss),
  h: Any(ps, vs, m, ss)) -> Any(Puts(ps, b, at, e, fs, nz), vs, m2, ss):
  match ps h:
    case Nil{} a:
      a
    case Con{+p, +rest} Inl{+a}:
      Inl{env.put(p, b, Kn.Exp.known(at, p, nz), Kn.Exp.known(e, p, nz), fs, vs, m, m2, ss, j, x, w, o, env.exp(p, at, nz, vs, m, ss, j, ga, z, a), env.exp(p, e, nz, vs, m, ss, x, ge, z, a), a)}
    case Con{+p, +rest} Inr{a}:
      Inr{any.put(rest, b, at, e, fs, nz, vs, m, m2, ss, j, x, ga, ge, w, o, z, a)}

def may(t: Kn.Test, yes: Bool, +x: U32, +q: {U32.is_ne(x, 0) == yes : Bool}, w: Kf.Says(t, x)) -> Yes(Test.may(t, yes)):
  match t yes:
    case Kn.Test.yes{} True{}:
      {==}
    case Kn.Test.yes{} False{}:
      Equal.trans(Bool, False{}, U32.is_ne(x, 0), True{}, Equal.sym(Bool, U32.is_ne(x, 0), False{}, q), w)
    case Kn.Test.no{} True{}:
      Equal.trans(Bool, False{}, U32.is_ne(x, 0), True{}, Equal.sym(Bool, U32.is_ne(x, 0), False{}, w), q)
    case Kn.Test.no{} False{}:
      {==}
    case Kn.Test.both{} _:
      {==}

def where.if(b: Bool, +p: Kn.Env, +r: Envs(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), h: Any(r, vs, m, ss)) -> Any(Bool.pick(Envs(), b, Con{p, r}, r), vs, m, ss):
  match b:
    case True{}:
      Inr{h}
    case False{}:
      h

def any.where(ps: Envs(), +t: Sh.Exp, +yes: Bool, +nz: Kn.Side, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Exp.eval(t, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +q: {U32.is_ne(x, 0) == yes : Bool}, +z: Kn.Side.holds(nz, m, ss), h: Any(ps, vs, m, ss)) -> Any(Where(ps, t, yes, nz), vs, m, ss):
  match ps h:
    case Nil{} a:
      a
    case Con{+p, +rest} Inl{+a}:
      %Equal.sym(Bool, Test.may(Kn.Fact.test(Kn.Exp.known(t, p, nz), Kn.Side.nz(nz)), yes), True{}, may(Kn.Fact.test(Kn.Exp.known(t, p, nz), Kn.Side.nz(nz)), yes, x, q, Kf.test(Kn.Exp.known(t, p, nz), Kn.Side.nz(nz), x, ss, Kf.side.nz(nz, m, ss, z), env.exp(p, t, nz, vs, m, ss, x, g, z, a)))) :
        Any(Bool.pick(Envs(), _, Con{p, Where(rest, t, yes, nz)}, Where(rest, t, yes, nz)), vs, m, ss)
      Inl{a}
    case Con{+p, +rest} Inr{a}:
      where.if(Test.may(Kn.Fact.test(Kn.Exp.known(t, p, nz), Kn.Side.nz(nz)), yes), p, Where(rest, t, yes, nz), vs, m, ss, any.where(rest, t, yes, nz, vs, m, ss, x, g, q, z, a))

def exact.of(m: Maybe<&2, U32>, +j: U32, h: Yes(Maybe.default(&2, Bool, Maybe.map(&2, U32, Bool, x => U32.is_eq(x, j), m), False{}))) -> {m == Some{j} : Maybe<&2, U32>}:
  match m:
    case None{}:
      K.ff({None{} == Some{j} : Maybe<&2, U32>}, h)
    case Some{+x}:
      Equal.cong(U32, Maybe<&2, U32>, y => Some{y}, x, j, Q.eq.of(x, j, h))

def any.exact(ps: Envs(), +e: Sh.Exp, +j: U32, +nz: Kn.Side, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Exp.eval(e, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +z: Kn.Side.holds(nz, m, ss), +q: Yes(All.exact(ps, e, j, nz)), h: Any(ps, vs, m, ss)) -> {j == x : U32}:
  match ps h:
    case Nil{} a:
      Empty.absurd({j == x : U32}, a)
    case Con{+p, +rest} Inl{a}:
      +f = Kn.Exp.known(e, p, nz)
      Kt.exact(f, j, x, ss, exact.of(Kt.Exact(f), j, K.and.l(Maybe.default(&2, Bool, Maybe.map(&2, U32, Bool, x => U32.is_eq(x, j), Kt.Exact(f)), False{}), All.exact(rest, e, j, nz), q)), env.exp(p, e, nz, vs, m, ss, x, g, z, a))
    case Con{+p, +rest} Inr{a}:
      any.exact(rest, e, j, nz, vs, m, ss, x, g, z, K.and.r(Maybe.default(&2, Bool, Maybe.map(&2, U32, Bool, x => U32.is_eq(x, j), Kt.Exact(Kn.Exp.known(e, p, nz))), False{}), All.exact(rest, e, j, nz), q), a)

# Runs
# ----

# at the end s of a run from m
def After(+ps: Envs(), +m: Mm.Buffers, s: Me.St, +ss: Us()) -> Data:
  match s:
    case Me.St{+vs, +bs}:
      K.P2(Any(ps, vs, bs, ss), Tm.Same(m, bs, 3))

def after.then(s: Me.St, +ps: Envs(), +m: Mm.Buffers, +m1: Mm.Buffers, +ss: Us(), +e: Tm.Same(m, m1, 3), h: After(ps, m1, s, ss)) -> After(ps, m, s, ss):
  match s h:
    case Me.St{+vs, +bs} Tuple{a, b}:
      (a, Tm.same.then(m, m1, bs, 3, e, b))

def after.l(s: Me.St, +xs: Envs(), +ys: Envs(), +js: Us(), +m: Mm.Buffers, +ss: Us(), h: After(xs, m, s, ss)) -> After(Merge(js, xs, ys), m, s, ss):
  match s h:
    case Me.St{+vs, +bs} Tuple{a, b}:
      (any.merge.l(xs, ys, js, vs, bs, ss, a), b)

def after.r(s: Me.St, +xs: Envs(), +ys: Envs(), +js: Us(), +m: Mm.Buffers, +ss: Us(), h: After(ys, m, s, ss)) -> After(Merge(js, xs, ys), m, s, ss):
  match s h:
    case Me.St{+vs, +bs} Tuple{a, b}:
      (any.merge.r(xs, ys, js, vs, bs, ss, a), b)

# when no environment is left, the way is not taken
def arm(as: Envs(), +ka: Ends(), +xs: Envs(), -P: Data, +vs: Us(), +m: Mm.Buffers, +ss: Us(), h: Any(as, vs, m, ss), g: {Bool.pick(Ends(), Is.nil(as), Some{Nil{}}, ka) == Some{xs} : Ends()}, go: Any(as, vs, m, ss) -> {ka == Some{xs} : Ends()} -> P) -> P:
  match as:
    case Nil{}:
      Empty.absurd(P, h)
    case Con{_, _}:
      go(h)(g)

def branch(b: Bool, +x: U32, +ra: R.End(), +rb: R.End(), +s: Me.St, -P: Data, +e: {U32.is_ne(x, 0) == b : Bool}, h: {Bool.pick(R.End(), b, ra, rb) == Some{s} : R.End()}, f: @+q: {U32.is_ne(x, 0) == True{} : Bool} -> @+r: {ra == Some{s} : R.End()} -> P, g: @+q: {U32.is_ne(x, 0) == False{} : Bool} -> @+r: {rb == Some{s} : R.End()} -> P) -> P:
  match b:
    case True{}:
      f(e)(h)
    case False{}:
      g(e)(h)

def next(+d: Sh.Code, +us: Us(), +cs: Mm.Buffers, +m: Mm.Buffers, +ss: Us(), +s: Me.St, +nz: Kn.Side, +qs: Envs(), +ps: Envs(), +z: Kn.Side.holds(nz, m, ss), h: After(ps, m, Me.St{us, cs}, ss), go: @+a: Any(ps, us, cs, ss) -> @+z: Kn.Side.holds(nz, cs, ss) -> After(qs, cs, s, ss)) -> After(qs, m, s, ss):
  match h:
    case Tuple{+a, +e}:
      after.then(s, qs, m, cs, ss, e, go(a)(Kl.side.same(nz, m, cs, ss, e, z)))

def case.of(b: Bool, +ra: R.End(), +rb: R.End(), +ka: Ends(), +kb: Ends(), +s: Me.St, +qs: Envs(), -P: Data, h: {Bool.pick(R.End(), b, ra, rb) == Some{s} : R.End()}, g: {Bool.pick(Ends(), b, ka, kb) == Some{qs} : Ends()}, f: {ra == Some{s} : R.End()} -> {ka == Some{qs} : Ends()} -> P, k: {rb == Some{s} : R.End()} -> {kb == Some{qs} : Ends()} -> P) -> P:
  match b:
    case True{}:
      f(h)(g)
    case False{}:
      k(h)(g)

def when(b: Bool, +r: Ends(), +qs: Envs(), -P: Data, g: {Bool.pick(Ends(), b, r, None{}) == Some{qs} : Ends()}, go: Yes(b) -> {r == Some{qs} : Ends()} -> P) -> P:
  match b:
    case True{}:
      go({==})(g)
    case False{}:
      K.none.some(Envs(), P, qs, g)

def put.if(b: Bool, +c: U32, +r: Ends(), +qs: Envs(), -P: Data, +e: {U32.is_eq(c, 3) == b : Bool}, g: {Bool.pick(Ends(), b, None{}, r) == Some{qs} : Ends()}, go: @+q: {U32.is_eq(c, 3) == False{} : Bool} -> @+g: {r == Some{qs} : Ends()} -> P) -> P:
  match b:
    case True{}:
      K.none.some(Envs(), P, qs, g)
    case False{}:
      go(e)(g)

# LAW: when the run of c ends, one of the ends that Code.paths says holds
def code(c: Sh.Code, +k: U32, +i: U32, +ps: Envs(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +js: Us(), +sw: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +s: Me.St, +qs: Envs(), +h: {Me.Code.run(c, 0, k, i, vs, m) == Some{s} : R.End()}, +g: {Code.paths(c, k, i, ps, fs, nz, js, sw) == Some{qs} : Ends()},
  +a: Any(ps, vs, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss)) -> After(qs, m, s, ss):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, m}, s, h) : After(qs, m, _, ss)
      ((%K.some.inj(Envs(), ps, qs, g) : Any(_, vs, m, ss); a), Tm.same.id(m, 3))
    case Sh.Code.set{+j, +e, +d}:
      X.given(U32, Me.St, After(qs, m, s, ss), Me.Exp.eval(e, 0, vs, m), x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, j, 0, x), m), s, h,
        +x => +p => +q => code(d, k, i, Sets(ps, j, e, nz), fs, nz, js, sw, Me.With(U32, vs, j, 0, x), m, ss, s, qs, q, g, any.set(ps, j, e, nz, vs, m, ss, x, p, z, a), o, z))
    case Sh.Code.put{+b, +at, +e, +d}:
      X.given(U32, Me.St, After(qs, m, s, ss), Me.Exp.eval(at, 0, vs, m), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), y => Me.Code.run(d, 0, k, i, vs, y))), s, h,
        +j => +p => +q => X.given(U32, Me.St, After(qs, m, s, ss), Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), y => Me.Code.run(d, 0, k, i, vs, y)), s, q,
          +x => +p2 => +q2 => X.given(Mm.Buffers, Me.St, After(qs, m, s, ss), Me.Write(m, b, j, x), y => Me.Code.run(d, 0, k, i, vs, y), s, q2,
            +y => +p3 => +q3 => put.if(U32.is_eq(b, 3), b, Code.paths(d, k, i, Puts(ps, b, at, e, fs, nz), fs, nz, js, sw), qs, After(qs, m, s, ss), {==}, g,
              +ne => +g2 => (+e3 = Tm.same.write(m, b, j, x, y, 3, Bs.eq.flip(U32.is_eq(3, b), b, 3, {==}, ne), p3);
                after.then(s, qs, m, y, ss, e3, code(d, k, i, Puts(ps, b, at, e, fs, nz), fs, nz, js, sw, vs, y, ss, s, qs, q3, g2, any.put(ps, b, at, e, fs, nz, vs, m, y, ss, j, x, p, p2, p3, o, z, a), o, Kl.side.same(nz, m, y, ss, e3, z))))))))
    case Sh.Code.if{+t, +c1, +c2, +d}:
      X.given(U32, Me.St, After(qs, m, s, ss), Me.Exp.eval(t, 0, vs, m), x => Me.St.then(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(c1, 0, k, i, vs, m), Me.Code.run(c2, 0, k, i, vs, m)), us => cs => Me.Code.run(d, 0, k, i, us, cs)), s, h,
        +x => +p => +q => C.ran(After(qs, m, s, ss), Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(c1, 0, k, i, vs, m), Me.Code.run(c2, 0, k, i, vs, m)), us => cs => Me.Code.run(d, 0, k, i, us, cs), s, q,
          +us => +cs => +p2 => +q2 => X.given(Envs(), Envs(), After(qs, m, s, ss), Bool.pick(Ends(), Is.nil(Where(ps, t, True{}, nz)), Some{Nil{}}, Code.paths(c1, k, i, Where(ps, t, True{}, nz), fs, nz, js, sw)), +xs => Maybe.bind(&2, Envs(), Envs(), Bool.pick(Ends(), Is.nil(Where(ps, t, False{}, nz)), Some{Nil{}}, Code.paths(c2, k, i, Where(ps, t, False{}, nz), fs, nz, js, sw)), ys => Code.paths(d, k, i, Merge(js, xs, ys), fs, nz, js, sw)), qs, g,
            +xs => +g1 => +g2 => X.given(Envs(), Envs(), After(qs, m, s, ss), Bool.pick(Ends(), Is.nil(Where(ps, t, False{}, nz)), Some{Nil{}}, Code.paths(c2, k, i, Where(ps, t, False{}, nz), fs, nz, js, sw)), ys => Code.paths(d, k, i, Merge(js, xs, ys), fs, nz, js, sw), qs, g2,
              +ys => +g3 => +g4 => next(d, us, cs, m, ss, s, nz, qs, Merge(js, xs, ys), z,
                branch(U32.is_ne(x, 0), x, Me.Code.run(c1, 0, k, i, vs, m), Me.Code.run(c2, 0, k, i, vs, m), Me.St{us, cs}, After(Merge(js, xs, ys), m, Me.St{us, cs}, ss), {==}, p2,
                  +e => +r => after.l(Me.St{us, cs}, xs, ys, js, m, ss, arm(Where(ps, t, True{}, nz), Code.paths(c1, k, i, Where(ps, t, True{}, nz), fs, nz, js, sw), xs, After(xs, m, Me.St{us, cs}, ss), vs, m, ss, any.where(ps, t, True{}, nz, vs, m, ss, x, p, e, z, a), g1, +a1 => +g5 => code(c1, k, i, Where(ps, t, True{}, nz), fs, nz, js, sw, vs, m, ss, Me.St{us, cs}, xs, r, g5, a1, o, z))),
                  +e => +r => after.r(Me.St{us, cs}, xs, ys, js, m, ss, arm(Where(ps, t, False{}, nz), Code.paths(c2, k, i, Where(ps, t, False{}, nz), fs, nz, js, sw), ys, After(ys, m, Me.St{us, cs}, ss), vs, m, ss, any.where(ps, t, False{}, nz, vs, m, ss, x, p, e, z, a), g3, +a1 => +g5 => code(c2, k, i, Where(ps, t, False{}, nz), fs, nz, js, sw, vs, m, ss, Me.St{us, cs}, ys, r, g5, a1, o, z)))),
                +a2 => +z2 => code(d, k, i, Merge(js, xs, ys), fs, nz, js, sw, us, cs, ss, s, qs, q2, g4, a2, o, z2))))))
    case Sh.Code.switch{+e, +c1, +d}:
      when(All.exact(ps, e, sw, nz), Maybe.bind(&2, Envs(), Envs(), Code.paths(c1, sw, 0, ps, fs, nz, js, sw), xs => Code.paths(d, k, i, xs, fs, nz, js, sw)), qs, After(qs, m, s, ss), g, +ex => +g1 =>
        X.given(U32, Me.St, After(qs, m, s, ss), Me.Exp.eval(e, 0, vs, m), x => Me.St.then(Me.Code.run(c1, 0, x, 0, vs, m), us => cs => Me.Code.run(d, 0, k, i, us, cs)), s, h,
          +x => +p => +q => C.ran(After(qs, m, s, ss), Me.Code.run(c1, 0, x, 0, vs, m), us => cs => Me.Code.run(d, 0, k, i, us, cs), s, q,
            +us => +cs => +p2 => +q2 => X.given(Envs(), Envs(), After(qs, m, s, ss), Code.paths(c1, sw, 0, ps, fs, nz, js, sw), xs => Code.paths(d, k, i, xs, fs, nz, js, sw), qs, g1,
              +xs => +g2 => +g3 => next(d, us, cs, m, ss, s, nz, qs, xs, z,
                code(c1, sw, 0, ps, fs, nz, js, sw, vs, m, ss, Me.St{us, cs}, xs, (%Equal.sym(U32, sw, x, any.exact(ps, e, sw, nz, vs, m, ss, x, p, z, ex, a)) : {Me.Code.run(c1, 0, _, 0, vs, m) == Some{Me.St{us, cs}} : R.End()}; p2), g2, a, o, z),
                +a2 => +z2 => code(d, k, i, xs, fs, nz, js, sw, us, cs, ss, s, qs, q2, g3, a2, o, z2))))))
    case Sh.Code.case{+c1, +rest}:
      case.of(U32.is_eq(i, k), Me.Code.run(c1, 0, k, i, vs, m), Me.Code.run(rest, 0, k, U32.inc(i), vs, m), Code.paths(c1, k, i, ps, fs, nz, js, sw), Code.paths(rest, k, U32.inc(i), ps, fs, nz, js, sw), s, qs, After(qs, m, s, ss), h, g,
        +h1 => +g1 => code(c1, k, i, ps, fs, nz, js, sw, vs, m, ss, s, qs, h1, g1, a, o, z), +h1 => +g1 => code(rest, k, U32.inc(i), ps, fs, nz, js, sw, vs, m, ss, s, qs, h1, g1, a, o, z))
