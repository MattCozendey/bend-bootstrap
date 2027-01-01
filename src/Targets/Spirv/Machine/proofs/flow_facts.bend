import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/exp.bend as X
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./touched.bend as To

# What a code knows of its variables
# ==================================
#
# A fact is a variable with its value. Along a code, a set adds a fact when the value follows from the facts before it, and takes away what it overwrites; after a branch those facts
# stay that no branch sets. A variable that is not there breaks no fact: the code stops where it reads it.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

type Fact is Data:
  Fact{u: U32, x: U32}

def Facts() -> Data:
  List<&2, Fact>

def Look(fs: Facts(), +u: U32) -> Maybe<&2, U32>:
  match fs:
    case Nil{}:
      None{}
    case Con{Fact{v, x}, rest}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(v, u), Some{x}, Look(rest, u))

# the value of an expression that has only constants and known variables
def Off(e: Sh.Exp, +fs: Facts()) -> Maybe<&2, U32>:
  match e:
    case Sh.Exp.k{x}:
      Some{x}
    case Sh.Exp.var{u}:
      Look(fs, u)
    case Sh.Exp.op{+o, x, +y}:
      Maybe.bind(&2, U32, U32, Off(x, fs), +a => Maybe.bind(&2, U32, U32, Off(y, fs), c => Me.Bin.eval(o, a, c)))
    case _:
      None{}

def Facts.drop(fs: Facts(), +u: U32) -> Facts():
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fact{+v, +x}, +rest}:
      Bool.pick(Facts(), U32.is_eq(u, v), Facts.drop(rest, u), Con{Fact{v, x}, Facts.drop(rest, u)})

def Learn(m: Maybe<&2, U32>, u: U32, fs: Facts()) -> Facts():
  match m:
    case None{}:
      fs
    case Some{x}:
      Con{Fact{u, x}, fs}

# after u is e
def Facts.set(+fs: Facts(), +u: U32, e: Sh.Exp) -> Facts():
  Learn(Off(e, fs), u, Facts.drop(fs, u))

# after the code c: what it does not set
def Facts.after(fs: Facts(), +c: Sh.Code) -> Facts():
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fact{+v, +x}, +rest}:
      Bool.pick(Facts(), To.Code.leaves(c, [v]), Con{Fact{v, x}, Facts.after(rest, c)}, Facts.after(rest, c))

# m has the value x, when it has one
def Is(m: Maybe<&2, U32>, +x: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{y}:
      {y == x : U32}

def Holds(fs: Facts(), +ws: List<&2, U32>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Fact{u, x}, rest}:
      K.P2(Is(Me.At(U32, ws, u, 0), x), Holds(rest, ws))

def is.some(m: Maybe<&2, U32>, +x: U32, +y: U32, h: Is(m, x), e: {m == Some{y} : Maybe<&2, U32>}) -> {y == x : U32}:
  match m:
    case None{}:
      K.none.some(U32, {y == x : U32}, y, e)
    case Some{+z}:
      Equal.trans(U32, y, z, x, Equal.sym(U32, z, y, K.some.inj(U32, z, y, e)), h)

def look.if(b: Bool, +v: U32, +u: U32, +x: U32, +c: U32, +j: U32, +m: Maybe<&2, U32>, +ws: List<&2, U32>, eb: {U32.is_eq(v, u) == b : Bool}, h: Is(Me.At(U32, ws, v, 0), x), +e: {Me.At(U32, ws, u, 0) == Some{j} : Maybe<&2, U32>},
  l: {Bool.pick(Maybe<&2, U32>, b, Some{x}, m) == Some{c} : Maybe<&2, U32>}, go: @g: {m == Some{c} : Maybe<&2, U32>} -> {j == c : U32}) -> {j == c : U32}:
  match b:
    case True{}:
      Equal.trans(U32, j, x, c, is.some(Me.At(U32, ws, v, 0), x, j, h, (%Equal.sym(U32, v, u, Np.eq.of(v, u, eb)) : {Me.At(U32, ws, _, 0) == Some{j} : Maybe<&2, U32>}; e)), K.some.inj(U32, x, c, l))
    case False{}:
      go(l)

def look(fs: Facts(), +u: U32, +c: U32, +j: U32, +ws: List<&2, U32>, h: Holds(fs, ws), +e: {Me.At(U32, ws, u, 0) == Some{j} : Maybe<&2, U32>}, l: {Look(fs, u) == Some{c} : Maybe<&2, U32>}) -> {j == c : U32}:
  match fs h:
    case Nil{} _:
      K.none.some(U32, {j == c : U32}, c, l)
    case Con{Fact{+v, +x}, +rest} Tuple{h1, +h2}:
      look.if(U32.is_eq(v, u), v, u, x, c, j, Look(rest, u), ws, {==}, h1, e, l, g => look(rest, u, c, j, ws, h2, e, g))

# WHAT FOLLOWS FROM THE FACTS is the value, when there is one
def off(e: Sh.Exp, +fs: Facts(), +c: U32, +j: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +h: Holds(fs, ws), v: {Me.Exp.eval(e, n, ws, ds) == Some{j} : Maybe<&2, U32>}, l: {Off(e, fs) == Some{c} : Maybe<&2, U32>}) -> {j == c : U32}:
  match e:
    case Sh.Exp.k{+x}:
      Equal.trans(U32, j, x, c, Equal.sym(U32, x, j, K.some.inj(U32, x, j, v)), K.some.inj(U32, x, c, l))
    case Sh.Exp.var{+u}:
      look(fs, u, c, j, ws, h, v, l)
    case Sh.Exp.op{+o, +x, +y}:
      X.given(U32, U32, {j == c : U32}, Me.Exp.eval(x, n, ws, ds), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, ws, ds), d => Me.Bin.eval(o, a, d)), j, v, a => p => q =>
        X.given(U32, U32, {j == c : U32}, Me.Exp.eval(y, n, ws, ds), d => Me.Bin.eval(o, a, d), j, q, d => p2 => q2 =>
          X.given(U32, U32, {j == c : U32}, Off(x, fs), +a2 => Maybe.bind(&2, U32, U32, Off(y, fs), d2 => Me.Bin.eval(o, a2, d2)), c, l, a2 => r => s =>
            X.given(U32, U32, {j == c : U32}, Off(y, fs), d2 => Me.Bin.eval(o, a2, d2), c, s, d2 => r2 => s2 =>
              K.some.inj(U32, j, c, Equal.trans(Maybe<&2, U32>, Some{j}, Me.Bin.eval(o, a, d), Some{c}, Equal.sym(Maybe<&2, U32>, Me.Bin.eval(o, a, d), Some{j}, q2),
                (%Equal.sym(U32, a, a2, off(x, fs, a2, a, n, ws, ds, h, p, r)) : {Me.Bin.eval(o, _, d) == Some{c} : Maybe<&2, U32>}; (%Equal.sym(U32, d, d2, off(y, fs, d2, d, n, ws, ds, h, p2, r2)) : {Me.Bin.eval(o, a2, _) == Some{c} : Maybe<&2, U32>}; s2))))))))
    case Sh.Exp.at{+b, +i}:
      K.none.some(U32, {j == c : U32}, c, l)
    case Sh.Exp.ones{+x}:
      K.none.some(U32, {j == c : U32}, c, l)
    case Sh.Exp.pick{+t, +x, +y}:
      K.none.some(U32, {j == c : U32}, c, l)
    case Sh.Exp.lane{}:
      K.none.some(U32, {j == c : U32}, c, l)

# A set
# -----

def same.if(b: Bool, +rest: List<&2, U32>, +u: U32, +j: U32, +x: U32, +y: U32, e: {U32.is_eq(j, u) == b : Bool}, h: Is(Me.At(U32, Me.With(U32, rest, u, U32.inc(j), x), u, U32.inc(j)), x)) ->
  Is(Me.At(U32, Bool.pick(List<&2, U32>, b, Con{x, rest}, Con{y, Me.With(U32, rest, u, U32.inc(j), x)}), u, j), x):
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, u), True{}, e) : Is(Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.At(U32, rest, u, U32.inc(j))), x)
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, u), False{}, e) : Is(Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, Me.With(U32, rest, u, U32.inc(j), x), u, U32.inc(j))), x)
      h

# the variable itself, after it is set
def with.same(xs: List<&2, U32>, +u: U32, +j: U32, +x: U32) -> Is(Me.At(U32, Me.With(U32, xs, u, j, x), u, j), x):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      same.if(U32.is_eq(j, u), rest, u, j, x, y, {==}, with.same(rest, u, U32.inc(j), x))

def drop.if(b: Bool, +u: U32, +v: U32, +y: U32, +rest: Facts(), +ws: List<&2, U32>, +x: U32, e: {U32.is_eq(u, v) == b : Bool}, h: Is(Me.At(U32, ws, v, 0), y), g: Holds(rest, Me.With(U32, ws, u, 0, x))) ->
  Holds(Bool.pick(Facts(), b, rest, Con{Fact{v, y}, rest}), Me.With(U32, ws, u, 0, x)):
  match b:
    case True{}:
      g
    case False{}:
      ((%Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, ws, u, 0, x), v, 0), Me.At(U32, ws, v, 0), To.with.other(ws, u, v, 0, x, e)) : Is(_, y); h), g)

def dropped(fs: Facts(), +u: U32, +ws: List<&2, U32>, +x: U32, h: Holds(fs, ws)) -> Holds(Facts.drop(fs, u), Me.With(U32, ws, u, 0, x)):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Fact{+v, +y}, +rest} Tuple{h1, h2}:
      drop.if(U32.is_eq(u, v), u, v, y, Facts.drop(rest, u), ws, x, {==}, h1, dropped(rest, u, ws, x, h2))

def learned(m: Maybe<&2, U32>, +u: U32, +fs: Facts(), +ws: List<&2, U32>, +x: U32, e: @c: U32 -> @g: {m == Some{c} : Maybe<&2, U32>} -> {x == c : U32}, h: Holds(fs, Me.With(U32, ws, u, 0, x))) -> Holds(Learn(m, u, fs), Me.With(U32, ws, u, 0, x)):
  match m:
    case None{}:
      h
    case Some{+c}:
      ((%e(c)({==}) : Is(Me.At(U32, Me.With(U32, ws, u, 0, x), u, 0), _); with.same(ws, u, 0, x)), h)

# THE FACTS HOLD AFTER A SET
def set(+fs: Facts(), +u: U32, +e: Sh.Exp, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +x: U32, +h: Holds(fs, ws), +v: {Me.Exp.eval(e, n, ws, ds) == Some{x} : Maybe<&2, U32>}) -> Holds(Facts.set(fs, u, e), Me.With(U32, ws, u, 0, x)):
  learned(Off(e, fs), u, Facts.drop(fs, u), ws, x, c => g => off(e, fs, c, x, n, ws, ds, h, v, g), dropped(fs, u, ws, x, h))

# After a code
# ------------

def less.if(b: Bool, +v: U32, +x: U32, +rest: Facts(), +ws: List<&2, U32>, h: Is(Me.At(U32, ws, v, 0), x), g: Holds(rest, ws)) -> Holds(Bool.pick(Facts(), b, Con{Fact{v, x}, rest}, rest), ws):
  match b:
    case True{}:
      (h, g)
    case False{}:
      g

def less(fs: Facts(), +c: Sh.Code, +ws: List<&2, U32>, h: Holds(fs, ws)) -> Holds(Facts.after(fs, c), ws):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Fact{+v, +x}, +rest} Tuple{h1, h2}:
      less.if(To.Code.leaves(c, [v]), v, x, Facts.after(rest, c), ws, h1, less(rest, c, ws, h2))

def ran.if(b: Bool, +c: Sh.Code, +v: U32, +x: U32, +rest: Facts(), +n: U32, +k: U32, +i: U32, +ws: List<&2, U32>, +m: Mm.Buffers, +us: List<&2, U32>, +cs: Mm.Buffers, eb: {To.Code.leaves(c, [v]) == b : Bool}, r: {Me.Code.run(c, n, k, i, ws, m) == Some{Me.St{us, cs}} : Maybe<&2, Me.St>},
  h: Is(Me.At(U32, ws, v, 0), x), g: Holds(rest, us)) -> Holds(Bool.pick(Facts(), b, Con{Fact{v, x}, rest}, rest), us):
  match b:
    case True{}:
      ((%K.p2.fst({Me.At(U32, ws, v, 0) == Me.At(U32, us, v, 0) : Maybe<&2, U32>}, Unit, To.kept(c, n, k, i, [v], ws, ws, m, Me.St{us, cs}, r, eb, To.kept.all([v], ws))) : Is(_, x); h), g)
    case False{}:
      g

# THE FACTS THAT A CODE DOES NOT SET HOLD AFTER IT
def ran(fs: Facts(), +c: Sh.Code, +n: U32, +k: U32, +i: U32, +ws: List<&2, U32>, +m: Mm.Buffers, +us: List<&2, U32>, +cs: Mm.Buffers, +r: {Me.Code.run(c, n, k, i, ws, m) == Some{Me.St{us, cs}} : Maybe<&2, Me.St>}, h: Holds(fs, ws)) -> Holds(Facts.after(fs, c), us):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Fact{+v, +x}, +rest} Tuple{h1, h2}:
      ran.if(To.Code.leaves(c, [v]), c, v, x, Facts.after(rest, c), n, k, i, ws, m, us, cs, {==}, r, h1, ran(rest, c, n, k, i, ws, m, us, cs, r, h2))
