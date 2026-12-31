# Which words a code writes, from what is known of its places
# ===========================================================
#
# known.bend says what is known after a code. Code.known here is the same, but each word that the code writes has to be at one of the places zs: there is nothing to say when a place is not known, or is none of these. Of what
# the code reads it asks nothing. LAW code: the run ends so, and the buffers at its end are those before it with a list of words written, each at one of the places zs.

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
import ./writes.bend as W
import ./known.bend as Kn
import ./known_facts.bend as Kf
import ./known_law.bend as Kl

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the words ds after the sum of the symbols ks, in the buffer b
type Place is Data:
  Place{b: U32, ks: List<&2, U32>, ds: List<&2, U32>}

def Places() -> Data:
  List<&2, Place>

def All.among(xs: Us(), +ys: Us()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, rest}:
      Bool.and(Kn.Among(ys, x), All.among(rest, ys))

def Places.have(zs: Places(), +b: U32, +ks: Us(), +ds: Us()) -> Bool:
  match zs:
    case Nil{}:
      False{}
    case Con{Place{c, js, es}, rest}:
      Bool.or(Bool.and(Bool.and(U32.is_eq(b, c), Kn.Equals(js, ks)), All.among(ds, es)), Places.have(rest, b, ks, ds))

def May(+zs: Places(), +b: U32, f: Kn.Fact) -> Bool:
  match f:
    case Kn.Fact.none{}:
      False{}
    case Kn.Fact.one{+ks, +ds}:
      Bool.and(Bool.not(U32.is_eq(b, 3)), Places.have(zs, b, ks, ds))

def Code.known(c: Sh.Code, +env: Kn.Env, +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Places()) -> Maybe<&2, Kn.Env>:
  match c:
    case Sh.Code.end{}:
      Some{env}
    case Sh.Code.set{+i, +e, +d}:
      Code.known(d, Kn.Env.set(env, i, Kn.Exp.known(e, env, nz)), fs, nz, zs)
    case Sh.Code.put{+b, +at, +e, +d}:
      Bool.pick(Maybe<&2, Kn.Env>, May(zs, b, Kn.Exp.known(at, env, nz)), Code.known(d, Kn.Env.put(env, fs, b, Kn.Exp.known(at, env, nz), Kn.Exp.known(e, env, nz)), fs, nz, zs), None{})
    case Sh.Code.if{+t, +a, +b, +d}:
      Maybe.bind(&2, Kn.Env, Kn.Env, Kn.Env.branch(Kn.Fact.test(Kn.Exp.known(t, env, nz), Kn.Side.nz(nz)), Code.known(a, env, fs, nz, zs), Code.known(b, env, fs, nz, zs)), +x => Code.known(d, x, fs, nz, zs))
    case _:
      None{}

# What it says
# ------------

type Put is Data:
  Put{b: U32, i: U32, x: U32}

def Puts(ps: List<&2, Put>, +m: Mm.Buffers) -> Maybe<&2, Mm.Buffers>:
  match ps:
    case Nil{}:
      Some{m}
    case Con{Put{+b, +i, +x}, +rest}:
      Maybe.bind(&2, Mm.Buffers, Mm.Buffers, Me.Write(m, b, i, x), u => Puts(rest, u))

# the word i of the buffer b is one of zs
def At(zs: Places(), +b: U32, +i: U32, +ss: Us()) -> Data:
  match zs:
    case Nil{}:
      Empty
    case Con{Place{+c, +ks, +ds}, rest}:
      Either<&2, &2, K.P2({b == c : U32}, Kn.Has(ds, i, Kn.Sum(ks, ss))), At(rest, b, i, ss)>

def Puts.in(ps: List<&2, Put>, +zs: Places(), +ss: Us()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Put{+b, +i, _}, rest}:
      K.P2(At(zs, b, i, ss), Puts.in(rest, zs, ss))

# u is m with some words written, each at one of the places
def Wrote(+zs: Places(), +ss: Us(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, List<&2, Put>, ps => K.P2({Puts(ps, m) == Some{u} : Maybe<&2, Mm.Buffers>}, Puts.in(ps, zs, ss))>

def Ends(+env: Kn.Env, +zs: Places(), +m: Mm.Buffers, +s: Me.St, +ss: Us()) -> Data:
  K.P2(Kl.Ends(env, m, s, ss), Wrote(zs, ss, m, C.St.bs(s)))

# Places
# ------

def among.has(xs: Us(), +ys: Us(), +i: U32, +s: U32, +h: Yes(All.among(xs, ys)), g: Kn.Has(xs, i, s)) -> Kn.Has(ys, i, s):
  match xs g:
    case Nil{} n:
      Empty.absurd(Kn.Has(ys, i, s), n)
    case Con{+d, +rest} Inl{+e}:
      Kf.among(ys, d, i, s, K.and.l(Kn.Among(ys, d), All.among(rest, ys), h), e)
    case Con{+d, +rest} Inr{g1}:
      among.has(rest, ys, i, s, K.and.r(Kn.Among(ys, d), All.among(rest, ys), h), g1)

def one.of(+c: U32, +js: Us(), +es: Us(), +rest: Places(), +b: U32, +ks: Us(), +ds: Us(), +i: U32, +ss: Us(), o: Either<&2, &2, Yes(Bool.and(Bool.and(U32.is_eq(b, c), Kn.Equals(js, ks)), All.among(ds, es))), Yes(Places.have(rest, b, ks, ds))>, h: Kn.Has(ds, i, Kn.Sum(ks, ss)),
  next: Yes(Places.have(rest, b, ks, ds)) -> Kn.Has(ds, i, Kn.Sum(ks, ss)) -> At(rest, b, i, ss)) -> At(Con{Place{c, js, es}, rest}, b, i, ss):
  match o:
    case Inl{+a}:
      +a1 = K.and.l(Bool.and(U32.is_eq(b, c), Kn.Equals(js, ks)), All.among(ds, es), a)
      Inl{(Q.eq.of(b, c, K.and.l(U32.is_eq(b, c), Kn.Equals(js, ks), a1)), (%Equal.sym(Us(), js, ks, Kf.equals(js, ks, K.and.r(U32.is_eq(b, c), Kn.Equals(js, ks), a1))) : Kn.Has(es, i, Kn.Sum(_, ss)); among.has(ds, es, i, Kn.Sum(ks, ss), K.and.r(Bool.and(U32.is_eq(b, c), Kn.Equals(js, ks)), All.among(ds, es), a), h)))}
    case Inr{a}:
      Inr{next(a)(h)}

def have.at(zs: Places(), +b: U32, +ks: Us(), +ds: Us(), +i: U32, +ss: Us(), +h: Yes(Places.have(zs, b, ks, ds)), g: Kn.Has(ds, i, Kn.Sum(ks, ss))) -> At(zs, b, i, ss):
  match zs:
    case Nil{}:
      K.ff(At(Nil{}, b, i, ss), h)
    case Con{Place{+c, +js, +es}, +rest}:
      one.of(c, js, es, rest, b, ks, ds, i, ss, Kf.or.of(Bool.and(Bool.and(U32.is_eq(b, c), Kn.Equals(js, ks)), All.among(ds, es)), Places.have(rest, b, ks, ds), h), g, a => q => have.at(rest, b, ks, ds, i, ss, a, q))

def not.is(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff(({True{} == False{} : Bool}), h)
    case False{}:
      {==}

def may.at(f: Kn.Fact, +zs: Places(), +b: U32, +i: U32, +ss: Us(), +h: Yes(May(zs, b, f)), g: Kn.Is(f, i, ss)) -> K.P2({U32.is_eq(b, 3) == False{} : Bool}, At(zs, b, i, ss)):
  match f:
    case Kn.Fact.none{}:
      K.ff(K.P2({U32.is_eq(b, 3) == False{} : Bool}, At(zs, b, i, ss)), h)
    case Kn.Fact.one{+ks, +ds}:
      (not.is(U32.is_eq(b, 3), K.and.l(Bool.not(U32.is_eq(b, 3)), Places.have(zs, b, ks, ds), h)), have.at(zs, b, ks, ds, i, ss, K.and.r(Bool.not(U32.is_eq(b, 3)), Places.have(zs, b, ks, ds), h), g))

# Lists of words
# --------------

def wrote.none(+zs: Places(), +ss: Us(), +m: Mm.Buffers) -> Wrote(zs, ss, m, m):
  (Nil{}, ({==}, Unit{}))

def wrote.put(+zs: Places(), +ss: Us(), +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: Mm.Buffers, +u: Mm.Buffers, +w: {Me.Write(m, b, i, x) == Some{k} : Maybe<&2, Mm.Buffers>}, a: At(zs, b, i, ss), h: Wrote(zs, ss, k, u)) -> Wrote(zs, ss, m, u):
  match h:
    case (+ps, (e, p)):
      (Con{Put{b, i, x}, ps}, ((%Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, b, i, x), Some{k}, w) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, u => Puts(ps, u)) == Some{u} : Maybe<&2, Mm.Buffers>}; e), (a, p)))

def puts.app.of(k: Maybe<&2, Mm.Buffers>, +rest: List<&2, Put>, +qs: List<&2, Put>, +u: Mm.Buffers, +w: Mm.Buffers, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, k, z => Puts(rest, z)) == Some{u} : Maybe<&2, Mm.Buffers>}, next: @+z: Mm.Buffers -> {Puts(rest, z) == Some{u} : Maybe<&2, Mm.Buffers>} -> {Puts(List.append(&2, Put, rest, qs), z) == Some{w} : Maybe<&2, Mm.Buffers>}) ->
  {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, k, z => Puts(List.append(&2, Put, rest, qs), z)) == Some{w} : Maybe<&2, Mm.Buffers>}:
  match k:
    case None{}:
      K.none.some(Mm.Buffers, ({None{} == Some{w} : Maybe<&2, Mm.Buffers>}), u, h)
    case Some{+z}:
      next(z)(h)

def puts.app(ps: List<&2, Put>, +qs: List<&2, Put>, +m: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, h: {Puts(ps, m) == Some{u} : Maybe<&2, Mm.Buffers>}, +g: {Puts(qs, u) == Some{w} : Maybe<&2, Mm.Buffers>}) -> {Puts(List.append(&2, Put, ps, qs), m) == Some{w} : Maybe<&2, Mm.Buffers>}:
  match ps:
    case Nil{}:
      %Equal.sym(Mm.Buffers, m, u, K.some.inj(Mm.Buffers, m, u, h)) : {Puts(qs, _) == Some{w} : Maybe<&2, Mm.Buffers>}
      g
    case Con{Put{+b, +i, +x}, +rest}:
      puts.app.of(Me.Write(m, b, i, x), rest, qs, u, w, h, +z => e => puts.app(rest, qs, z, u, w, e, g))

def in.app(ps: List<&2, Put>, +qs: List<&2, Put>, +zs: Places(), +ss: Us(), h: Puts.in(ps, zs, ss), g: Puts.in(qs, zs, ss)) -> Puts.in(List.append(&2, Put, ps, qs), zs, ss):
  match ps h:
    case Nil{} _:
      g
    case Con{Put{_, _, _}, +rest} Tuple{a, r}:
      (a, in.app(rest, qs, zs, ss, r, g))

# LEMMA: one after the other
def wrote.then(+zs: Places(), +ss: Us(), +m: Mm.Buffers, +k: Mm.Buffers, +u: Mm.Buffers, h: Wrote(zs, ss, m, k), g: Wrote(zs, ss, k, u)) -> Wrote(zs, ss, m, u):
  match h g:
    case Tuple{+ps, Tuple{a, b}} Tuple{+qs, Tuple{+c, d}}:
      (List.append(&2, Put, ps, qs), (puts.app(ps, qs, m, k, u, a, c), in.app(ps, qs, zs, ss, b, d)))

def size.of(n: Maybe<&2, Mm.Buffers>, +b: U32, +i: U32, +x: U32, +rest: List<&2, Put>, +m: Mm.Buffers, +u: Mm.Buffers, +c: U32, +w: {Me.Write(m, b, i, x) == n : Maybe<&2, Mm.Buffers>}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => Puts(rest, z)) == Some{u} : Maybe<&2, Mm.Buffers>},
    next: @+z: Mm.Buffers -> {Puts(rest, z) == Some{u} : Maybe<&2, Mm.Buffers>} -> {W.Size(u, c) == W.Size(z, c) : Maybe<&2, U32>}) -> {W.Size(u, c) == W.Size(m, c) : Maybe<&2, U32>}:
  match n:
    case None{}:
      K.none.some(Mm.Buffers, ({W.Size(u, c) == W.Size(m, c) : Maybe<&2, U32>}), u, h)
    case Some{+z}:
      Equal.trans(Maybe<&2, U32>, W.Size(u, c), W.Size(z, c), W.Size(m, c), next(z)(h), W.size(m, b, i, x, z, c, w))

# LEMMA. No buffer gets longer or shorter
def puts.size(ps: List<&2, Put>, +m: Mm.Buffers, +u: Mm.Buffers, +c: U32, h: {Puts(ps, m) == Some{u} : Maybe<&2, Mm.Buffers>}) -> {W.Size(u, c) == W.Size(m, c) : Maybe<&2, U32>}:
  match ps:
    case Nil{}:
      %K.some.inj(Mm.Buffers, m, u, h) : {W.Size(_, c) == W.Size(m, c) : Maybe<&2, U32>}
      {==}
    case Con{Put{+b, +i, +x}, +rest}:
      size.of(Me.Write(m, b, i, x), b, i, x, rest, m, u, c, {==}, h, +z => e => puts.size(rest, z, u, c, e))

def wrote.size(+zs: Places(), +ss: Us(), +m: Mm.Buffers, +u: Mm.Buffers, +c: U32, h: Wrote(zs, ss, m, u)) -> {W.Size(u, c) == W.Size(m, c) : Maybe<&2, U32>}:
  match h:
    case (+ps, (e, _)):
      puts.size(ps, m, u, c, e)

# More places
# -----------

def at.left(xs: Places(), +ys: Places(), +b: U32, +i: U32, +ss: Us(), h: At(xs, b, i, ss)) -> At(List.append(&2, Place, xs, ys), b, i, ss):
  match xs h:
    case Nil{} n:
      Empty.absurd(At(ys, b, i, ss), n)
    case Con{Place{_, _, _}, _} Inl{e}:
      Inl{e}
    case Con{Place{_, _, _}, +rest} Inr{g}:
      Inr{at.left(rest, ys, b, i, ss, g)}

def at.right(xs: Places(), +ys: Places(), +b: U32, +i: U32, +ss: Us(), h: At(ys, b, i, ss)) -> At(List.append(&2, Place, xs, ys), b, i, ss):
  match xs:
    case Nil{}:
      h
    case Con{Place{_, _, _}, +rest}:
      Inr{at.right(rest, ys, b, i, ss, h)}

def in.left(ps: List<&2, Put>, +xs: Places(), +ys: Places(), +ss: Us(), h: Puts.in(ps, xs, ss)) -> Puts.in(ps, List.append(&2, Place, xs, ys), ss):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Put{+b, +i, _}, +rest} Tuple{a, r}:
      (at.left(xs, ys, b, i, ss, a), in.left(rest, xs, ys, ss, r))

def in.right(ps: List<&2, Put>, +xs: Places(), +ys: Places(), +ss: Us(), h: Puts.in(ps, ys, ss)) -> Puts.in(ps, List.append(&2, Place, xs, ys), ss):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Put{+b, +i, _}, +rest} Tuple{a, r}:
      (at.right(xs, ys, b, i, ss, a), in.right(rest, xs, ys, ss, r))

# LEMMA
def wrote.left(+xs: Places(), +ys: Places(), +ss: Us(), +m: Mm.Buffers, +u: Mm.Buffers, h: Wrote(xs, ss, m, u)) -> Wrote(List.append(&2, Place, xs, ys), ss, m, u):
  match h:
    case (+ps, (e, i)):
      (ps, (e, in.left(ps, xs, ys, ss, i)))

def wrote.right(+xs: Places(), +ys: Places(), +ss: Us(), +m: Mm.Buffers, +u: Mm.Buffers, h: Wrote(ys, ss, m, u)) -> Wrote(List.append(&2, Place, xs, ys), ss, m, u):
  match h:
    case (+ps, (e, i)):
      (ps, (e, in.right(ps, xs, ys, ss, i)))

# Codes
# -----

def put.if(z: Bool, +r: Maybe<&2, Kn.Env>, +env2: Kn.Env, -G: Data, +q: Bool, +e: {q == z : Bool}, +g: {Bool.pick(Maybe<&2, Kn.Env>, z, r, None{}) == Some{env2} : Maybe<&2, Kn.Env>}, go: @+e: Yes(q) -> @+g: {r == Some{env2} : Maybe<&2, Kn.Env>} -> G) -> G:
  match z:
    case True{}:
      go(e)(g)
    case False{}:
      Kl.none.no(G, env2, g)

def ends.l(+s: Me.St, +a: Kn.Env, +b: Kn.Env, +zs: Places(), +m: Mm.Buffers, +ss: Us(), h: Ends(a, zs, m, s, ss)) -> Ends(Kn.Env.or(a, b), zs, m, s, ss):
  match h:
    case (x, y):
      (Kl.ends.l(s, a, b, m, ss, x), y)

def ends.r(+s: Me.St, +a: Kn.Env, +b: Kn.Env, +zs: Places(), +m: Mm.Buffers, +ss: Us(), h: Ends(b, zs, m, s, ss)) -> Ends(Kn.Env.or(a, b), zs, m, s, ss):
  match h:
    case (x, y):
      (Kl.ends.r(s, a, b, m, ss, x), y)

def both.map(kb: Maybe<&2, Kn.Env>, +y: Kn.Env, +x: Kn.Env, +zs: Places(), +m: Mm.Buffers, +s: Me.St, +ss: Us(), +q: {Maybe.map(&2, Kn.Env, Kn.Env, z => Kn.Env.or(y, z), kb) == Some{x} : Maybe<&2, Kn.Env>}, +u: U32, +ra: R.End(), +rb: R.End(), +h: {Bool.pick(R.End(), U32.is_ne(u, 0), ra, rb) == Some{s} : R.End()},
  ia: @+q: {ra == Some{s} : R.End()} -> Ends(y, zs, m, s, ss), ib: @+e: Kn.Env -> @+p: {kb == Some{e} : Maybe<&2, Kn.Env>} -> @+q: {rb == Some{s} : R.End()} -> Ends(e, zs, m, s, ss)) -> Ends(x, zs, m, s, ss):
  match kb:
    case None{}:
      Kl.none.no(Ends(x, zs, m, s, ss), x, q)
    case Some{+z}:
      %Kl.env.inj(Kn.Env.or(y, z), x, q) : Ends(_, zs, m, s, ss)
      To.pick.runs(U32.is_ne(u, 0), ra, rb, Ends(Kn.Env.or(y, z), zs, m, s, ss), s, h, +p => ends.l(s, y, z, zs, m, ss, ia(p)), +p => ends.r(s, y, z, zs, m, ss, ib(z)({==})(p)))

# one of two codes ran
def branch(t: Kn.Test, +u: U32, +ka: Maybe<&2, Kn.Env>, +kb: Maybe<&2, Kn.Env>, +ra: R.End(), +rb: R.End(), +x: Kn.Env, +zs: Places(), +m: Mm.Buffers, +s: Me.St, +ss: Us(), +w: Kf.Says(t, u), +g: {Kn.Env.branch(t, ka, kb) == Some{x} : Maybe<&2, Kn.Env>}, +h: {Bool.pick(R.End(), U32.is_ne(u, 0), ra, rb) == Some{s} : R.End()},
  ia: @+e: Kn.Env -> @+p: {ka == Some{e} : Maybe<&2, Kn.Env>} -> @+q: {ra == Some{s} : R.End()} -> Ends(e, zs, m, s, ss), ib: @+e: Kn.Env -> @+p: {kb == Some{e} : Maybe<&2, Kn.Env>} -> @+q: {rb == Some{s} : R.End()} -> Ends(e, zs, m, s, ss)) -> Ends(x, zs, m, s, ss):
  match t:
    case Kn.Test.yes{}:
      ia(x)(g)((%w : {Bool.pick(R.End(), _, ra, rb) == Some{s} : R.End()}; h))
    case Kn.Test.no{}:
      ib(x)(g)((%w : {Bool.pick(R.End(), _, ra, rb) == Some{s} : R.End()}; h))
    case Kn.Test.both{}:
      X.given(Kn.Env, Kn.Env, Ends(x, zs, m, s, ss), ka, +y => Maybe.map(&2, Kn.Env, Kn.Env, z => Kn.Env.or(y, z), kb), x, g,
        +y => +p => +q => both.map(kb, y, x, zs, m, s, ss, q, u, ra, rb, h, +p3 => ia(y)(p)(p3), ib))

# a part from m to cs, and then one from cs on
def after(+env2: Kn.Env, +zs: Places(), +m: Mm.Buffers, +cs: Mm.Buffers, +s: Me.St, +ss: Us(), e: Tm.Same(m, cs, 3), w: Wrote(zs, ss, m, cs), h: Ends(env2, zs, cs, s, ss)) -> Ends(env2, zs, m, s, ss):
  match h:
    case (a, b):
      (Kl.ends.then(s, env2, m, cs, ss, e, a), wrote.then(zs, ss, m, cs, C.St.bs(s), w, b))

def next(x: Kn.Env, +d: Sh.Code, +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Places(), +us: Us(), +cs: Mm.Buffers, +m: Mm.Buffers, +ss: Us(), +s: Me.St, +env2: Kn.Env, +g: {Code.known(d, x, fs, nz, zs) == Some{env2} : Maybe<&2, Kn.Env>}, +z: Kn.Side.holds(nz, m, ss), h: Ends(x, zs, m, Me.St{us, cs}, ss),
  go: @+v: Kl.Vars() -> @+w: Kl.Cells() -> @+g: {Code.known(d, Kn.Env{v, w}, fs, nz, zs) == Some{env2} : Maybe<&2, Kn.Env>} -> @+hv: Kn.Vars.hold(v, us, ss) -> @+hw: Kn.Cells.hold(w, cs, ss) -> @+z: Kn.Side.holds(nz, cs, ss) -> Ends(env2, zs, cs, s, ss)) -> Ends(env2, zs, m, s, ss):
  match x h:
    case Kn.Env{+v, +w} Tuple{Tuple{Tuple{+a, +b}, +e}, wr}:
      after(env2, zs, m, cs, s, ss, e, wr, go(v)(w)(g)(a)(b)(Kl.side.same(nz, m, cs, ss, e, z)))

# the state after a word is written
def put.next(+v: Kl.Vars(), +w: Kl.Cells(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Places(), +b: U32, +fa: Kn.Fact, +fx: Kn.Fact, +vs: Us(), +m: Mm.Buffers, +y: Mm.Buffers, +j: U32, +x: U32, +ss: Us(), +s: Me.St, +env2: Kn.Env, +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss), +hw: Kn.Cells.hold(w, m, ss), +ij: Kn.Is(fa, j, ss), +ix: Kn.Is(fx, x, ss),
  +wr: {Me.Write(m, b, j, x) == Some{y} : Maybe<&2, Mm.Buffers>}, p: K.P2({U32.is_eq(b, 3) == False{} : Bool}, At(zs, b, j, ss)),
  go: @+hw: Kn.Cells.hold(Bool.pick(Kl.Cells(), U32.is_eq(b, 0), Kn.Cells.put(fs, w, fa, fx), w), y, ss) -> @+z: Kn.Side.holds(nz, y, ss) -> Ends(env2, zs, y, s, ss)) -> Ends(env2, zs, m, s, ss):
  match p:
    case (+ne, a):
      +sm = {Tm.same.write(m, b, j, x, y, 3, Bs.eq.flip(U32.is_eq(3, b), b, 3, {==}, ne), wr) : Tm.Same(m, y, 3)}
      after(env2, zs, m, y, s, ss, sm, wrote.put(zs, ss, m, b, j, x, y, y, wr, a, wrote.none(zs, ss, y)), go(Kl.put.zero(U32.is_eq(b, 0), v, w, fs, b, fa, fx, vs, m, y, j, x, ss, {==}, wr, o, ix, ij, hw))(Kl.side.same(nz, m, y, ss, sm, z)))

# LAW: when the run of c ends, it ends as Code.known says, and it wrote only at the places zs. ss: the words that the symbols stand for
def code(c: Sh.Code, +v: Kl.Vars(), +w: Kl.Cells(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +zs: Places(), +n: U32, +k: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +s: Me.St, +env2: Kn.Env, +h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : R.End()}, +g: {Code.known(c, Kn.Env{v, w}, fs, nz, zs) == Some{env2} : Maybe<&2, Kn.Env>},
  +hv: Kn.Vars.hold(v, vs, ss), +hw: Kn.Cells.hold(w, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss)) -> Ends(env2, zs, m, s, ss):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, m}, s, h) : Ends(env2, zs, m, _, ss)
      (((%Kl.env.inj(Kn.Env{v, w}, env2, g) : Kn.Env.holds(_, vs, m, ss); (hv, hw)), Tm.same.id(m, 3)), wrote.none(zs, ss, m))
    case Sh.Code.switch{+e, +a, +d}:
      Kl.none.no(Ends(env2, zs, m, s, ss), env2, g)
    case Sh.Code.case{+a, +b}:
      Kl.none.no(Ends(env2, zs, m, s, ss), env2, g)
    case Sh.Code.set{+j, +e, +d}:
      X.given(U32, Me.St, Ends(env2, zs, m, s, ss), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, j, 0, x), m), s, h,
        +x => +p => +q => code(d, Kn.Vars.set(v, j, Kn.Exp.known(e, Kn.Env{v, w}, nz)), w, fs, nz, zs, n, k, i, Me.With(U32, vs, j, 0, x), m, ss, s, env2, q, g, Kl.var.set(v, j, Kn.Exp.known(e, Kn.Env{v, w}, nz), vs, ss, x, Kl.exp(e, v, w, nz, n, vs, m, ss, x, p, hv, hw, z), hv), hw, o, z))
    case Sh.Code.put{+b, +at, +e, +d}:
      X.given(U32, Me.St, Ends(env2, zs, m, s, ss), Me.Exp.eval(at, n, vs, m), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), y => Me.Code.run(d, n, k, i, vs, y))), s, h,
        +j => +p => +q => X.given(U32, Me.St, Ends(env2, zs, m, s, ss), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), y => Me.Code.run(d, n, k, i, vs, y)), s, q,
          +x => +p2 => +q2 => X.given(Mm.Buffers, Me.St, Ends(env2, zs, m, s, ss), Me.Write(m, b, j, x), y => Me.Code.run(d, n, k, i, vs, y), s, q2,
            +y => +p3 => +q3 => put.if(May(zs, b, Kn.Exp.known(at, Kn.Env{v, w}, nz)), Code.known(d, Kn.Env.put(Kn.Env{v, w}, fs, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz)), fs, nz, zs), env2, Ends(env2, zs, m, s, ss), May(zs, b, Kn.Exp.known(at, Kn.Env{v, w}, nz)), {==}, g,
              +my => +g2 => put.next(v, w, fs, nz, zs, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz), vs, m, y, j, x, ss, s, env2, o, z, hw, Kl.exp(at, v, w, nz, n, vs, m, ss, j, p, hv, hw, z), Kl.exp(e, v, w, nz, n, vs, m, ss, x, p2, hv, hw, z), p3,
                may.at(Kn.Exp.known(at, Kn.Env{v, w}, nz), zs, b, j, ss, my, Kl.exp(at, v, w, nz, n, vs, m, ss, j, p, hv, hw, z)),
                +hw2 => +z2 => code(d, v, Bool.pick(Kl.Cells(), U32.is_eq(b, 0), Kn.Cells.put(fs, w, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz)), w), fs, nz, zs, n, k, i, vs, y, ss, s, env2, q3, g2, hv, hw2, o, z2))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, Ends(env2, zs, m, s, ss), Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        +u => +p => +q => C.ran(Ends(env2, zs, m, s, ss), Bool.pick(R.End(), U32.is_ne(u, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          +us => +cs => +p2 => +q2 => X.given(Kn.Env, Kn.Env, Ends(env2, zs, m, s, ss), Kn.Env.branch(Kn.Fact.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz)), Code.known(a, Kn.Env{v, w}, fs, nz, zs), Code.known(b, Kn.Env{v, w}, fs, nz, zs)), +x => Code.known(d, x, fs, nz, zs), env2, g,
            +x => +g2 => +g3 => next(x, d, fs, nz, zs, us, cs, m, ss, s, env2, g3, z,
              branch(Kn.Fact.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz)), u, Code.known(a, Kn.Env{v, w}, fs, nz, zs), Code.known(b, Kn.Env{v, w}, fs, nz, zs), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), x, zs, m, Me.St{us, cs}, ss, Kf.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz), u, ss, Kf.side.nz(nz, m, ss, z), Kl.exp(t, v, w, nz, n, vs, m, ss, u, p, hv, hw, z)), g2, p2,
                +e => +p3 => +q3 => code(a, v, w, fs, nz, zs, n, k, i, vs, m, ss, Me.St{us, cs}, e, q3, p3, hv, hw, o, z), +e => +p3 => +q3 => code(b, v, w, fs, nz, zs, n, k, i, vs, m, ss, Me.St{us, cs}, e, q3, p3, hv, hw, o, z)),
              +v1 => +w1 => +g4 => +h1 => +h2 => +z2 => code(d, v1, w1, fs, nz, zs, n, k, i, us, cs, ss, s, env2, q2, g4, h1, h2, o, z2)))))
