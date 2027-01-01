import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/sums.bend as Su
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ./ks.bend as Ks
import ./run.bend as R
import ./slice.bend as Sc
import ./group_turn.bend as Gt

# What a turn reads of the variables
# ==================================
#
# A dispatch begins with fresh variables, but for those that the machine keeps in control. So the turns after it start from other variables than those that
# the turns before it ended with. Here a function on the code says which variables have the same value in two runs, when some have it at their start.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# for each variable, whether it has the same value in both runs. After the end of the list: no
def Mask() -> Data:
  List<&2, Bool>

def Mask.head(m: Mask()) -> Bool:
  match m:
    case Nil{}:
      False{}
    case Con{b, _}:
      b

def Mask.tail(m: Mask()) -> Mask():
  match m:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# vs with 0 for each variable that is not in m
def Only(vs: Gt.Vars(), +m: Mask()) -> Gt.Vars():
  match vs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Bool.pick(U32, Mask.head(m), x, 0), Only(rest, Mask.tail(m))}

def Mask.with(m: Mask(), +i: U32, +j: U32, +b: Bool) -> Mask():
  match m:
    case Nil{}:
      Nil{}
    case Con{+c, +rest}:
      Bool.pick(Mask(), U32.is_eq(j, i), Con{b, rest}, Con{c, Mask.with(rest, i, U32.inc(j), b)})

def Mask.has(m: Mask(), +i: U32, +j: U32) -> Bool:
  match m:
    case Nil{}:
      False{}
    case Con{c, rest}:
      Bool.pick(Bool, U32.is_eq(j, i), c, Mask.has(rest, i, U32.inc(j)))

def Mask.meet(a: Mask(), b: Mask()) -> Mask():
  match a b:
    case Con{x, xs} Con{y, ys}:
      Con{x && y, Mask.meet(xs, ys)}
    case _ _:
      Nil{}

# whether e reads only the variables in m
def Exp.reads(e: Sh.Exp, +m: Mask()) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{i}:
      Mask.has(m, i, 0)
    case Sh.Exp.at{_, i}:
      Exp.reads(i, m)
    case Sh.Exp.op{_, x, y}:
      Exp.reads(x, m) && Exp.reads(y, m)
    case Sh.Exp.ones{x}:
      Exp.reads(x, m)
    case Sh.Exp.pick{c, x, y}:
      Exp.reads(c, m) && (Exp.reads(x, m) && Exp.reads(y, m))
    case Sh.Exp.lane{}:
      True{}

def Bin.total(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      True{}
    case Sh.Bin.sub{}:
      True{}
    case _:
      False{}

# whether e always has a value
def Exp.total(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{i}:
      Gt.Has(Gt.First(), i, 0)
    case Sh.Exp.op{o, x, y}:
      Bin.total(o) && (Exp.total(x) && Exp.total(y))
    case _:
      False{}

def Masks() -> Data:
  Maybe<&2, Mask()>

def When(b: Bool, m: Masks()) -> Masks():
  Bool.pick(Masks(), b, m, None{})

# c only sets variables. Those are not in the mask any more
def Code.sets(c: Sh.Code, +m: Mask()) -> Masks():
  match c:
    case Sh.Code.end{}:
      Some{m}
    case Sh.Code.set{v, +e, d}:
      When(Exp.total(e), Code.sets(d, Mask.with(m, v, 0, False{})))
    case _:
      None{}

# the mask after c. None: the two runs may differ in more than variables. A test may read a variable that differs, when its branches only set variables
def Code.flow(c: Sh.Code, +m: Mask()) -> Masks():
  match c:
    case Sh.Code.end{}:
      Some{m}
    case Sh.Code.set{v, +e, d}:
      When(Exp.reads(e, m), Code.flow(d, Mask.with(m, v, 0, True{})))
    case Sh.Code.put{_, at, e, d}:
      When(Exp.reads(at, m) && Exp.reads(e, m), Code.flow(d, m))
    case Sh.Code.if{+t, +a, +b, +d}:
      Bool.pick(Masks(), Exp.reads(t, m), Maybe.bind(&2, Mask(), Mask(), Code.flow(a, m), +x => Maybe.bind(&2, Mask(), Mask(), Code.flow(b, m), y => Code.flow(d, Mask.meet(x, y)))),
        When(Exp.total(t), Maybe.bind(&2, Mask(), Mask(), Code.sets(a, m), x => Maybe.bind(&2, Mask(), Mask(), Code.sets(b, x), y => Code.flow(d, y)))))
    case Sh.Code.switch{+e, +cs, +d}:
      When(Exp.reads(e, m), Maybe.bind(&2, Mask(), Mask(), Code.flow(cs, m), x => Code.flow(d, x)))
    case Sh.Code.case{+a, +rest}:
      Maybe.bind(&2, Mask(), Mask(), Code.flow(a, m), +x => Maybe.bind(&2, Mask(), Mask(), Code.flow(rest, m), y => Some{Mask.meet(x, y)}))

# Two runs
# --------
#
# n: the mask at the end. r: how the other run ends, when this one ends with s. They differ in no buffer, and in no variable of the mask

def Same(+n: Mask(), +r: R.End(), s: Me.St) -> Data:
  match s:
    case Me.St{+ws, +u}:
      Sigma<&2, &2, Gt.Vars(), xs => K.P2({r == Some{Me.St{xs, u}} : R.End()}, K.P2({Only(ws, n) == Only(xs, n) : Gt.Vars()}, K.P2(Gt.Full(ws), Gt.Full(xs))))>

# Masks
# -----

def con(+x: U32, +y: U32, +xs: Gt.Vars(), +ys: Gt.Vars(), e: {x == y : U32}, f: {xs == ys : Gt.Vars()}) -> {Con{x, xs} == Con{y, ys} : Gt.Vars()}:
  %e : {Con{x, xs} == Con{_, ys} : Gt.Vars()}
  %f : {Con{x, xs} == Con{x, _} : Gt.Vars()}
  {==}

def pick.twice(b: Bool, +x: U32) -> {Bool.pick(U32, b, x, 0) == Bool.pick(U32, b, Bool.pick(U32, b, x, 0), 0) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.l(a: Bool, b: Bool, +x: U32) -> {Bool.pick(U32, a && b, x, 0) == Bool.pick(U32, a && b, Bool.pick(U32, a, x, 0), 0) : U32}:
  match a b:
    case True{} _:
      {==}
    case False{} _:
      {==}

def pick.r(a: Bool, b: Bool, +x: U32) -> {Bool.pick(U32, a && b, x, 0) == Bool.pick(U32, a && b, Bool.pick(U32, b, x, 0), 0) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

# what m2 says can be read after m
def Thru(+m2: Mask(), +m: Mask(), +vs: Gt.Vars()) -> Data:
  {Only(vs, m2) == Only(Only(vs, m), m2) : Gt.Vars()}

def thru(vs: Gt.Vars(), +m: Mask()) -> Thru(m, m, vs):
  match vs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      con(Bool.pick(U32, Mask.head(m), x, 0), Bool.pick(U32, Mask.head(m), Bool.pick(U32, Mask.head(m), x, 0), 0), Only(rest, Mask.tail(m)), Only(Only(rest, Mask.tail(m)), Mask.tail(m)), pick.twice(Mask.head(m), x), thru(rest, Mask.tail(m)))

def thru.nil(vs: Gt.Vars(), +m: Mask()) -> Thru(Nil{}, m, vs):
  match vs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      con(0, 0, Only(rest, Nil{}), Only(Only(rest, Mask.tail(m)), Nil{}), {==}, thru.nil(rest, Mask.tail(m)))

def meet.l(vs: Gt.Vars(), a: Mask(), b: Mask()) -> Thru(Mask.meet(a, b), a, vs):
  match vs a b:
    case Nil{} _ _:
      {==}
    case Con{+x, +rest} Nil{} _:
      thru.nil(Con{x, rest}, Nil{})
    case Con{+x, +rest} Con{+p, +ps} Nil{}:
      thru.nil(Con{x, rest}, Con{p, ps})
    case Con{+x, +rest} Con{+p, +ps} Con{+q, +qs}:
      con(Bool.pick(U32, p && q, x, 0), Bool.pick(U32, p && q, Bool.pick(U32, p, x, 0), 0), Only(rest, Mask.meet(ps, qs)), Only(Only(rest, ps), Mask.meet(ps, qs)), pick.l(p, q, x), meet.l(rest, ps, qs))

def meet.r(vs: Gt.Vars(), a: Mask(), b: Mask()) -> Thru(Mask.meet(a, b), b, vs):
  match vs a b:
    case Nil{} _ _:
      {==}
    case Con{+x, +rest} Nil{} +b:
      thru.nil(Con{x, rest}, b)
    case Con{+x, +rest} Con{+p, +ps} Nil{}:
      thru.nil(Con{x, rest}, Nil{})
    case Con{+x, +rest} Con{+p, +ps} Con{+q, +qs}:
      con(Bool.pick(U32, p && q, x, 0), Bool.pick(U32, p && q, Bool.pick(U32, q, x, 0), 0), Only(rest, Mask.meet(ps, qs)), Only(Only(rest, qs), Mask.meet(ps, qs)), pick.r(p, q, x), meet.r(rest, ps, qs))

def move(+m2: Mask(), +m: Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), e: {Only(vs, m) == Only(us, m) : Gt.Vars()}, a: Thru(m2, m, vs), b: Thru(m2, m, us)) -> {Only(vs, m2) == Only(us, m2) : Gt.Vars()}:
  K.trans3(Gt.Vars(), Only(vs, m2), Only(Only(vs, m), m2), Only(Only(us, m), m2), Only(us, m2), a, Equal.cong(Gt.Vars(), Gt.Vars(), z => Only(z, m2), Only(vs, m), Only(us, m), e), Equal.sym(Gt.Vars(), Only(us, m2), Only(Only(us, m), m2), b))

def with.nil.if(b: Bool, +y: U32, +z: U32, +x: U32, +ys: Gt.Vars(), +zs: Gt.Vars(), +A: Gt.Vars(), +B: Gt.Vars(), e: {Only(ys, Nil{}) == Only(zs, Nil{}) : Gt.Vars()}, f: {Only(A, Nil{}) == Only(B, Nil{}) : Gt.Vars()}) ->
  {Only(Bool.pick(Gt.Vars(), b, Con{x, ys}, Con{y, A}), Nil{}) == Only(Bool.pick(Gt.Vars(), b, Con{x, zs}, Con{z, B}), Nil{}) : Gt.Vars()}:
  match b:
    case True{}:
      con(0, 0, Only(ys, Nil{}), Only(zs, Nil{}), {==}, e)
    case False{}:
      con(0, 0, Only(A, Nil{}), Only(B, Nil{}), {==}, f)

def with.if(b: Bool, +c: Bool, +p: Bool, +y: U32, +x: U32, +ys: Gt.Vars(), +ms: Mask(), +M: Mask(), +A: Gt.Vars(), +B: Gt.Vars(), f: {Only(A, M) == Only(B, M) : Gt.Vars()}) ->
  {Only(Bool.pick(Gt.Vars(), b, Con{x, ys}, Con{y, A}), Bool.pick(Mask(), b, Con{p, ms}, Con{c, M})) == Only(Bool.pick(Gt.Vars(), b, Con{x, Only(ys, ms)}, Con{Bool.pick(U32, c, y, 0), B}), Bool.pick(Mask(), b, Con{p, ms}, Con{c, M})) : Gt.Vars()}:
  match b:
    case True{}:
      con(Bool.pick(U32, p, x, 0), Bool.pick(U32, p, x, 0), Only(ys, ms), Only(Only(ys, ms), ms), {==}, thru(ys, ms))
    case False{}:
      con(Bool.pick(U32, c, y, 0), Bool.pick(U32, c, Bool.pick(U32, c, y, 0), 0), Only(A, M), Only(B, M), pick.twice(c, y), f)

# the variable i has the same value x in both
def with(vs: Gt.Vars(), m: Mask(), +i: U32, +j: U32, +b: Bool, +x: U32) -> {Only(Me.With(U32, vs, i, j, x), Mask.with(m, i, j, b)) == Only(Me.With(U32, Only(vs, m), i, j, x), Mask.with(m, i, j, b)) : Gt.Vars()}:
  match vs m:
    case Nil{} _:
      {==}
    case Con{+y, +ys} Nil{}:
      with.nil.if(U32.is_eq(j, i), y, 0, x, ys, Only(ys, Nil{}), Me.With(U32, ys, i, U32.inc(j), x), Me.With(U32, Only(ys, Nil{}), i, U32.inc(j), x), thru(ys, Nil{}), with(ys, Nil{}, i, U32.inc(j), b, x))
    case Con{+y, +ys} Con{+c, +ms}:
      with.if(U32.is_eq(j, i), c, b, y, x, ys, ms, Mask.with(ms, i, U32.inc(j), b), Me.With(U32, ys, i, U32.inc(j), x), Me.With(U32, Only(ys, ms), i, U32.inc(j), x), with(ys, ms, i, U32.inc(j), b, x))

def clear.nil.if(b: Bool, +y: U32, +x: U32, +ys: Gt.Vars(), +A: Gt.Vars(), f: {Only(A, Nil{}) == Only(ys, Nil{}) : Gt.Vars()}) -> {Only(Bool.pick(Gt.Vars(), b, Con{x, ys}, Con{y, A}), Nil{}) == Only(Con{y, ys}, Nil{}) : Gt.Vars()}:
  match b:
    case True{}:
      {==}
    case False{}:
      con(0, 0, Only(A, Nil{}), Only(ys, Nil{}), {==}, f)

def clear.if(b: Bool, +c: Bool, +y: U32, +x: U32, +ys: Gt.Vars(), +ms: Mask(), +M: Mask(), +A: Gt.Vars(), f: {Only(A, M) == Only(ys, M) : Gt.Vars()}) ->
  {Only(Bool.pick(Gt.Vars(), b, Con{x, ys}, Con{y, A}), Bool.pick(Mask(), b, Con{False{}, ms}, Con{c, M})) == Only(Con{y, ys}, Bool.pick(Mask(), b, Con{False{}, ms}, Con{c, M})) : Gt.Vars()}:
  match b:
    case True{}:
      {==}
    case False{}:
      con(Bool.pick(U32, c, y, 0), Bool.pick(U32, c, y, 0), Only(A, M), Only(ys, M), {==}, f)

# the variable i is not in the mask any more, so any value will do
def clear(vs: Gt.Vars(), m: Mask(), +i: U32, +j: U32, +x: U32) -> {Only(Me.With(U32, vs, i, j, x), Mask.with(m, i, j, False{})) == Only(vs, Mask.with(m, i, j, False{})) : Gt.Vars()}:
  match vs m:
    case Nil{} _:
      {==}
    case Con{+y, +ys} Nil{}:
      clear.nil.if(U32.is_eq(j, i), y, x, ys, Me.With(U32, ys, i, U32.inc(j), x), clear(ys, Nil{}, i, U32.inc(j), x))
    case Con{+y, +ys} Con{+c, +ms}:
      clear.if(U32.is_eq(j, i), c, y, x, ys, ms, Mask.with(ms, i, U32.inc(j), False{}), Me.With(U32, ys, i, U32.inc(j), x), clear(ys, ms, i, U32.inc(j), x))

def clear.thru.if(b: Bool, +c: Bool, +y: U32, +ys: Gt.Vars(), +ms: Mask(), +M: Mask(), f: Thru(M, ms, ys)) -> Thru(Bool.pick(Mask(), b, Con{False{}, ms}, Con{c, M}), Con{c, ms}, Con{y, ys}):
  match b:
    case True{}:
      con(0, 0, Only(ys, ms), Only(Only(ys, ms), ms), {==}, thru(ys, ms))
    case False{}:
      con(Bool.pick(U32, c, y, 0), Bool.pick(U32, c, Bool.pick(U32, c, y, 0), 0), Only(ys, M), Only(Only(ys, ms), M), pick.twice(c, y), f)

def clear.thru(vs: Gt.Vars(), m: Mask(), +i: U32, +j: U32) -> Thru(Mask.with(m, i, j, False{}), m, vs):
  match vs m:
    case Nil{} _:
      {==}
    case Con{+y, +ys} Nil{}:
      thru.nil(Con{y, ys}, Nil{})
    case Con{+y, +ys} Con{+c, +ms}:
      clear.thru.if(U32.is_eq(j, i), c, y, ys, ms, Mask.with(ms, i, U32.inc(j), False{}), clear.thru(ys, ms, i, U32.inc(j)))

# Expressions
# -----------

def at.if(b: Bool, +c: Bool, +y: U32, +ms: Bool, +A: Maybe<&2, U32>, +B: Maybe<&2, U32>, h: Yes(Bool.pick(Bool, b, c, ms)), r: Yes(ms) -> {A == B : Maybe<&2, U32>}) ->
  {Bool.pick(Maybe<&2, U32>, b, Some{Bool.pick(U32, c, y, 0)}, A) == Bool.pick(Maybe<&2, U32>, b, Some{y}, B) : Maybe<&2, U32>}:
  match b:
    case True{}:
      %Equal.sym(Bool, c, True{}, h) : {Some{Bool.pick(U32, _, y, 0)} == Some{y} : Maybe<&2, U32>}
      {==}
    case False{}:
      r(h)

def at(vs: Gt.Vars(), m: Mask(), +i: U32, +j: U32, h: Yes(Mask.has(m, i, j))) -> {Me.At(U32, Only(vs, m), i, j) == Me.At(U32, vs, i, j) : Maybe<&2, U32>}:
  match vs m:
    case Nil{} _:
      {==}
    case Con{+y, +ys} Nil{}:
      K.ff({Me.At(U32, Only(Con{y, ys}, Nil{}), i, j) == Me.At(U32, Con{y, ys}, i, j) : Maybe<&2, U32>}, h)
    case Con{+y, +ys} Con{+c, +ms}:
      at.if(U32.is_eq(j, i), c, y, Mask.has(ms, i, U32.inc(j)), Me.At(U32, Only(ys, ms), i, U32.inc(j)), Me.At(U32, ys, i, U32.inc(j)), h, g => at(ys, ms, i, U32.inc(j), g))

def Evals(+e: Sh.Exp, +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers) -> Data:
  {Me.Exp.eval(e, 0, vs, v) == Me.Exp.eval(e, 0, us, v) : Maybe<&2, U32>}

def two(+A: Maybe<&2, U32>, +B: Maybe<&2, U32>, +C: Maybe<&2, U32>, +D: Maybe<&2, U32>, -f: Maybe<&2, U32> -> Maybe<&2, U32> -> Maybe<&2, U32>, p: {A == B : Maybe<&2, U32>}, q: {C == D : Maybe<&2, U32>}) -> {f(A)(C) == f(B)(D) : Maybe<&2, U32>}:
  %p : {f(A)(C) == f(_)(D) : Maybe<&2, U32>}
  %q : {f(A)(C) == f(A)(_) : Maybe<&2, U32>}
  {==}

# LEMMA: what an expression reads gives its value
def exp(e: Sh.Exp, +m: Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +ok: Yes(Exp.reads(e, m)), +q: {Only(vs, m) == Only(us, m) : Gt.Vars()}) -> Evals(e, vs, us, v):
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{+i}:
      K.trans3(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Me.At(U32, Only(vs, m), i, 0), Me.At(U32, Only(us, m), i, 0), Me.At(U32, us, i, 0),
        Equal.sym(Maybe<&2, U32>, Me.At(U32, Only(vs, m), i, 0), Me.At(U32, vs, i, 0), at(vs, m, i, 0, ok)), Equal.cong(Gt.Vars(), Maybe<&2, U32>, z => Me.At(U32, z, i, 0), Only(vs, m), Only(us, m), q), at(us, m, i, 0, ok))
    case Sh.Exp.at{+b, +i}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Maybe.bind(&2, U32, U32, z, j => Me.Read(v, b, j)), Me.Exp.eval(i, 0, vs, v), Me.Exp.eval(i, 0, us, v), exp(i, m, vs, us, v, ok, q))
    case Sh.Exp.op{+o, +x, +y}:
      two(Me.Exp.eval(x, 0, vs, v), Me.Exp.eval(x, 0, us, v), Me.Exp.eval(y, 0, vs, v), Me.Exp.eval(y, 0, us, v), g => h => Maybe.bind(&2, U32, U32, g, +a => Maybe.bind(&2, U32, U32, h, b => Me.Bin.eval(o, a, b))),
        exp(x, m, vs, us, v, K.and.l(Exp.reads(x, m), Exp.reads(y, m), ok), q), exp(y, m, vs, us, v, K.and.r(Exp.reads(x, m), Exp.reads(y, m), ok), q))
    case Sh.Exp.ones{+x}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Maybe.bind(&2, U32, U32, z, a => Some{Me.Ones(a)}), Me.Exp.eval(x, 0, vs, v), Me.Exp.eval(x, 0, us, v), exp(x, m, vs, us, v, ok, q))
    case Sh.Exp.pick{+c, +x, +y}:
      +ok2 = K.and.r(Exp.reads(c, m), Exp.reads(x, m) && Exp.reads(y, m), ok)
      +ec = exp(c, m, vs, us, v, K.and.l(Exp.reads(c, m), Exp.reads(x, m) && Exp.reads(y, m), ok), q)
      %ec : {Me.Exp.eval(Sh.Exp.pick{c, x, y}, 0, vs, v) == Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, us, v), +b => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, us, v), d => Some{Me.Pick(a, b, d)}))) : Maybe<&2, U32>}
      two(Me.Exp.eval(x, 0, vs, v), Me.Exp.eval(x, 0, us, v), Me.Exp.eval(y, 0, vs, v), Me.Exp.eval(y, 0, us, v),
        g => h => Maybe.bind(&2, U32, U32, Me.Exp.eval(c, 0, vs, v), +a => Maybe.bind(&2, U32, U32, g, +b => Maybe.bind(&2, U32, U32, h, d => Some{Me.Pick(a, b, d)}))),
        exp(x, m, vs, us, v, K.and.l(Exp.reads(x, m), Exp.reads(y, m), ok2), q), exp(y, m, vs, us, v, K.and.r(Exp.reads(x, m), Exp.reads(y, m), ok2), q))
    case Sh.Exp.lane{}:
      {==}

# the value x in this run is the one in the other run
def value(+e: Sh.Exp, +m: Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +x: U32, +ok: Yes(Exp.reads(e, m)), +q: {Only(vs, m) == Only(us, m) : Gt.Vars()}, h: R.Is(e, vs, v, x)) -> R.Is(e, us, v, x):
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(e, 0, us, v), Me.Exp.eval(e, 0, vs, v), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), exp(e, m, vs, us, v, ok, q)), h)

def some.if(b: Bool, +y: U32, +z: Maybe<&2, U32>, +A: Maybe<&2, U32>, h: Yes(Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, b, Some{0}, z))), r: Yes(Maybe.is_some(&2, U32, z)) -> Sigma<&2, &2, U32, x => {A == Some{x} : Maybe<&2, U32>}>) ->
  Sigma<&2, &2, U32, x => {Bool.pick(Maybe<&2, U32>, b, Some{y}, A) == Some{x} : Maybe<&2, U32>}>:
  match b:
    case True{}:
      (y, {==})
    case False{}:
      r(h)

def some(vs: Gt.Vars(), +i: U32, +j: U32, h: Yes(Gt.Has(Gt.Shape(vs), i, j))) -> Sigma<&2, &2, U32, x => {Me.At(U32, vs, i, j) == Some{x} : Maybe<&2, U32>}>:
  match vs:
    case Nil{}:
      K.ff(Sigma<&2, &2, U32, x => {Me.At(U32, Nil{}, i, j) == Some{x} : Maybe<&2, U32>}>, h)
    case Con{+y, +rest}:
      some.if(U32.is_eq(j, i), y, Me.At(U32, Gt.Shape(rest), i, U32.inc(j)), Me.At(U32, rest, i, U32.inc(j)), h, g => some(rest, i, U32.inc(j), g))

def total.bin(o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +vs: Gt.Vars(), +v: Mm.Buffers, +a: U32, +b: U32, ok: Yes(Bin.total(o)), p: R.Is(x, vs, v, a), q: R.Is(y, vs, v, b)) -> Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{o, x, y}, vs, v, z)>:
  match o:
    case Sh.Bin.add{}:
      (U32.add(a, b), R.bin(Sh.Bin.add{}, x, y, vs, v, a, b, U32.add(a, b), p, q, {==}))
    case Sh.Bin.sub{}:
      (U32.sub(a, b), R.bin(Sh.Bin.sub{}, x, y, vs, v, a, b, U32.sub(a, b), p, q, {==}))
    case Sh.Bin.mul{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.mul{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.div{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.div{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.mod{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.mod{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.and{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.and{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.or{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.or{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.xor{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.xor{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.shl{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.shl{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.shr{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.shr{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.eq{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.eq{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.ne{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.ne{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.lt{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.lt{}, x, y}, vs, v, z)>, ok)
    case Sh.Bin.ge{}:
      K.ff(Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{Sh.Bin.ge{}, x, y}, vs, v, z)>, ok)

def total.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +vs: Gt.Vars(), +v: Mm.Buffers, +ok: Yes(Bin.total(o)), p: Sigma<&2, &2, U32, a => R.Is(x, vs, v, a)>, q: Sigma<&2, &2, U32, b => R.Is(y, vs, v, b)>) -> Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{o, x, y}, vs, v, z)>:
  match p q:
    case Tuple{+a, +ha} Tuple{+b, +hb}:
      total.bin(o, x, y, vs, v, a, b, ok, ha, hb)

# LEMMA: such an expression has a value
def total(e: Sh.Exp, +vs: Gt.Vars(), +v: Mm.Buffers, +ok: Yes(Exp.total(e)), +full: Gt.Full(vs)) -> Sigma<&2, &2, U32, x => R.Is(e, vs, v, x)>:
  match e:
    case Sh.Exp.k{+x}:
      (x, {==})
    case Sh.Exp.var{+i}:
      some(vs, i, 0, (%Equal.sym(Gt.Vars(), Gt.Shape(vs), Gt.First(), full) : Yes(Gt.Has(_, i, 0)); ok))
    case Sh.Exp.op{+o, +x, +y}:
      +ok2 = K.and.r(Bin.total(o), Exp.total(x) && Exp.total(y), ok)
      total.op(o, x, y, vs, v, K.and.l(Bin.total(o), Exp.total(x) && Exp.total(y), ok), total(x, vs, v, K.and.l(Exp.total(x), Exp.total(y), ok2), full), total(y, vs, v, K.and.r(Exp.total(x), Exp.total(y), ok2), full))
    case Sh.Exp.at{+b, +i}:
      K.ff(Sigma<&2, &2, U32, x => R.Is(Sh.Exp.at{b, i}, vs, v, x)>, ok)
    case Sh.Exp.ones{+y}:
      K.ff(Sigma<&2, &2, U32, x => R.Is(Sh.Exp.ones{y}, vs, v, x)>, ok)
    case Sh.Exp.pick{+c, +y, +z}:
      K.ff(Sigma<&2, &2, U32, x => R.Is(Sh.Exp.pick{c, y, z}, vs, v, x)>, ok)
    case Sh.Exp.lane{}:
      K.ff(Sigma<&2, &2, U32, x => R.Is(Sh.Exp.lane{}, vs, v, x)>, ok)

# Code that only sets variables
# -----------------------------

def when(b: Bool, +m: Masks(), +n: Mask(), h: {When(b, m) == Some{n} : Masks()}) -> K.P2(Yes(b), {m == Some{n} : Masks()}):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      K.none.some(Mask(), K.P2(Yes(False{}), {m == Some{n} : Masks()}), n, h)

def when.l(+b: Bool, +m: Masks(), +n: Mask(), h: {When(b, m) == Some{n} : Masks()}) -> Yes(b):
  K.p2.fst(Yes(b), {m == Some{n} : Masks()}, when(b, m, n, h))

def when.r(+b: Bool, +m: Masks(), +n: Mask(), h: {When(b, m) == Some{n} : Masks()}) -> {m == Some{n} : Masks()}:
  K.p2.snd(Yes(b), {m == Some{n} : Masks()}, when(b, m, n, h))

def sets.thru(c: Sh.Code, +m: Mask(), +n: Mask(), +vs: Gt.Vars(), +h: {Code.sets(c, m) == Some{n} : Masks()}) -> Thru(n, m, vs):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Mask(), m, n, h) : Thru(_, m, vs)
      thru(vs, m)
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Mask.with(m, w, 0, False{})
      +f = when.r(Exp.total(e), Code.sets(d, m1), n, h)
      K.trans3(Gt.Vars(), Only(vs, n), Only(Only(vs, m1), n), Only(Only(Only(vs, m), m1), n), Only(Only(vs, m), n), sets.thru(d, m1, n, vs, f),
        Equal.cong(Gt.Vars(), Gt.Vars(), z => Only(z, n), Only(vs, m1), Only(Only(vs, m), m1), clear.thru(vs, m, w, 0)), Equal.sym(Gt.Vars(), Only(Only(vs, m), n), Only(Only(Only(vs, m), m1), n), sets.thru(d, m1, n, Only(vs, m), f)))
    case Sh.Code.put{+b, +x, +y, +d}:
      K.none.some(Mask(), Thru(n, m, vs), n, h)
    case Sh.Code.if{+t, +a, +b, +d}:
      K.none.some(Mask(), Thru(n, m, vs), n, h)
    case Sh.Code.switch{+e, +cs, +d}:
      K.none.some(Mask(), Thru(n, m, vs), n, h)
    case Sh.Code.case{+a, +rest}:
      K.none.some(Mask(), Thru(n, m, vs), n, h)

def full.with(+vs: Gt.Vars(), +w: U32, +x: U32, full: Gt.Full(vs)) -> Gt.Full(Me.With(U32, vs, w, 0, x)):
  Equal.trans(Gt.Vars(), Gt.Shape(Me.With(U32, vs, w, 0, x)), Gt.Shape(vs), Gt.First(), Gt.shape.with(vs, w, 0, x), full)

# such code ends, with the same buffers
def Quiet(+c: Sh.Code, +k: U32, +i: U32, +n: Mask(), +vs: Gt.Vars(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Gt.Vars(), ws => K.P2(Gt.Runs(c, k, i, vs, v, ws, v), K.P2({Only(vs, n) == Only(ws, n) : Gt.Vars()}, Gt.Full(ws)))>

def sets.set(+w: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +m: Mask(), +n: Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +x: U32, +p: R.Is(e, vs, v, x), +f: {Code.sets(d, Mask.with(m, w, 0, False{})) == Some{n} : Masks()}, h: Quiet(d, k, i, n, Me.With(U32, vs, w, 0, x), v)) ->
  Quiet(Sh.Code.set{w, e, d}, k, i, n, vs, v):
  match h:
    case Tuple{+ws, Tuple{+r, Tuple{+q, +g}}}:
      +m1 = Mask.with(m, w, 0, False{})
      +us = Me.With(U32, vs, w, 0, x)
      (ws, (R.set(q => {q == Some{Me.St{ws, v}} : R.End()}, w, e, d, k, i, vs, v, x, p, r),
        (Equal.trans(Gt.Vars(), Only(vs, n), Only(us, n), Only(ws, n), move(n, m1, vs, us, Equal.sym(Gt.Vars(), Only(us, m1), Only(vs, m1), clear(vs, m, w, 0, x)), sets.thru(d, m1, n, vs, f), sets.thru(d, m1, n, us, f)), q), g)))

def sets.of(+w: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +m: Mask(), +n: Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +f: {Code.sets(d, Mask.with(m, w, 0, False{})) == Some{n} : Masks()}, p: Sigma<&2, &2, U32, x => R.Is(e, vs, v, x)>,
  h: @+x: U32 -> Quiet(d, k, i, n, Me.With(U32, vs, w, 0, x), v)) -> Quiet(Sh.Code.set{w, e, d}, k, i, n, vs, v):
  match p:
    case Tuple{+x, +hx}:
      sets.set(w, e, d, k, i, m, n, vs, v, x, hx, f, h(x))

def sets(c: Sh.Code, +k: U32, +i: U32, +m: Mask(), +n: Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +h: {Code.sets(c, m) == Some{n} : Masks()}, +full: Gt.Full(vs)) -> Quiet(c, k, i, n, vs, v):
  match c:
    case Sh.Code.end{}:
      (vs, ({==}, ({==}, full)))
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Mask.with(m, w, 0, False{})
      +f = when.r(Exp.total(e), Code.sets(d, m1), n, h)
      sets.of(w, e, d, k, i, m, n, vs, v, f, total(e, vs, v, when.l(Exp.total(e), Code.sets(d, m1), n, h), full), x => sets(d, k, i, m1, n, Me.With(U32, vs, w, 0, x), v, f, full.with(vs, w, x, full)))
    case Sh.Code.put{+b, +x, +y, +d}:
      K.none.some(Mask(), Quiet(Sh.Code.put{b, x, y, d}, k, i, n, vs, v), n, h)
    case Sh.Code.if{+t, +a, +b, +d}:
      K.none.some(Mask(), Quiet(Sh.Code.if{t, a, b, d}, k, i, n, vs, v), n, h)
    case Sh.Code.switch{+e, +cs, +d}:
      K.none.some(Mask(), Quiet(Sh.Code.switch{e, cs, d}, k, i, n, vs, v), n, h)
    case Sh.Code.case{+a, +rest}:
      K.none.some(Mask(), Quiet(Sh.Code.case{a, rest}, k, i, n, vs, v), n, h)

# a test whose branches are such code: d comes next in any case
def Skips(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +n: Mask(), +vs: Gt.Vars(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Gt.Vars(), ws => K.P2({R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v) == R.Run(d, k, i, ws, v) : R.End()}, K.P2({Only(vs, n) == Only(ws, n) : Gt.Vars()}, Gt.Full(ws)))>

def skips.if(y: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +x: Mask(), +n: Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +z: U32, +p: R.Is(t, vs, v, z), +e: {U32.is_ne(z, 0) == y : Bool}, +fb: {Code.sets(b, x) == Some{n} : Masks()},
  ha: Quiet(a, k, i, x, vs, v), hb: Quiet(b, k, i, n, vs, v)) -> Skips(t, a, b, d, k, i, n, vs, v):
  match y ha hb:
    case True{} Tuple{+ws, Tuple{+r, Tuple{+q, +g}}} _:
      (ws, (R.if.yes(o => {o == R.Run(d, k, i, ws, v) : R.End()}, t, a, b, d, k, i, vs, v, z, p, e, R.then(o => {o == R.Run(d, k, i, ws, v) : R.End()}, R.Run(a, k, i, vs, v), d, k, i, ws, v, r, {==})),
        (move(n, x, vs, ws, q, sets.thru(b, x, n, vs, fb), sets.thru(b, x, n, ws, fb)), g)))
    case False{} _ Tuple{+ws, Tuple{+r, Tuple{+q, +g}}}:
      (ws, (R.if.no(o => {o == R.Run(d, k, i, ws, v) : R.End()}, t, a, b, d, k, i, vs, v, z, p, e, R.then(o => {o == R.Run(d, k, i, ws, v) : R.End()}, R.Run(b, k, i, vs, v), d, k, i, ws, v, r, {==})), (q, g)))

def skips.of(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +x: Mask(), +n: Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +fb: {Code.sets(b, x) == Some{n} : Masks()}, p: Sigma<&2, &2, U32, z => R.Is(t, vs, v, z)>,
  ha: Quiet(a, k, i, x, vs, v), hb: Quiet(b, k, i, n, vs, v)) -> Skips(t, a, b, d, k, i, n, vs, v):
  match p:
    case Tuple{+z, +h}:
      skips.if(U32.is_ne(z, 0), t, a, b, d, k, i, x, n, vs, v, z, h, {==}, fb, ha, hb)

def skips(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +m: Mask(), +x: Mask(), +n: Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +ok: Yes(Exp.total(t)), +fa: {Code.sets(a, m) == Some{x} : Masks()}, +fb: {Code.sets(b, x) == Some{n} : Masks()}, +full: Gt.Full(vs)) ->
  Skips(t, a, b, d, k, i, n, vs, v):
  skips.of(t, a, b, d, k, i, x, n, vs, v, fb, total(t, vs, v, ok, full), sets(a, k, i, m, x, vs, v, fa, full), sets(b, k, i, x, n, vs, v, fb, full))

# Code
# ----

# after a part that ends the same way, d
def then(+n2: Mask(), +n: Mask(), +d: Sh.Code, +k: U32, +i: U32, +r: R.End(), +ws: Gt.Vars(), +u: Mm.Buffers, +s: Me.St, h: Same(n2, r, Me.St{ws, u}),
  g: @+xs: Gt.Vars() -> @+q: {Only(ws, n2) == Only(xs, n2) : Gt.Vars()} -> @+a: Gt.Full(ws) -> @+b: Gt.Full(xs) -> Same(n, R.Run(d, k, i, xs, u), s)) -> Same(n, R.Then(r, d, k, i), s):
  match h:
    case Tuple{+xs, Tuple{+e, Tuple{+q, Tuple{+a, +b}}}}:
      R.then(o => Same(n, o, s), r, d, k, i, xs, u, e, g(xs)(q)(a)(b))

# a smaller mask
def less(+n2: Mask(), +n: Mask(), +r: R.End(), s: Me.St, h: Same(n, r, s), t: @+vs: Gt.Vars() -> Thru(n2, n, vs), t2: @+vs: Gt.Vars() -> Thru(n2, n, vs)) -> Same(n2, r, s):
  match s h:
    case Me.St{+ws, +u} Tuple{+xs, Tuple{+e, Tuple{+q, +f}}}:
      (xs, (e, (move(n2, n, ws, xs, q, t(ws), t2(xs)), f)))

def fork(b: Bool, +x: Mask(), +y: Mask(), +A: R.End(), +B: R.End(), +C: R.End(), +D: R.End(), +s: Me.St, run: {Bool.pick(R.End(), b, A, B) == Some{s} : R.End()}, f: {A == Some{s} : R.End()} -> Same(x, C, s), g: {B == Some{s} : R.End()} -> Same(y, D, s)) ->
  Same(Mask.meet(x, y), Bool.pick(R.End(), b, C, D), s):
  match b:
    case True{}:
      less(Mask.meet(x, y), x, C, s, f(run), vs => meet.l(vs, x, y), vs => meet.l(vs, x, y))
    case False{}:
      less(Mask.meet(x, y), y, D, s, g(run), vs => meet.r(vs, x, y), vs => meet.r(vs, x, y))

# which of the two ways the flow of a test goes
def way(b: Bool, -G: Data, +A: Masks(), +B: Masks(), +n: Mask(), h: {Bool.pick(Masks(), b, A, B) == Some{n} : Masks()}, f: @+p: Yes(b) -> @+q: {A == Some{n} : Masks()} -> G, g: @+q: {B == Some{n} : Masks()} -> G) -> G:
  match b:
    case True{}:
      f({==})(h)
    case False{}:
      g(h)

def skipped(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +y: Mask(), +n: Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Only(vs, y) == Only(us, y) : Gt.Vars()}, +run: {R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v) == Some{s} : R.End()},
  h1: Skips(t, a, b, d, k, i, y, vs, v), h2: Skips(t, a, b, d, k, i, y, us, v),
  g: @+ws: Gt.Vars() -> @+xs: Gt.Vars() -> @+e: {Only(ws, y) == Only(xs, y) : Gt.Vars()} -> @+f1: Gt.Full(ws) -> @+f2: Gt.Full(xs) -> @+r: {R.Run(d, k, i, ws, v) == Some{s} : R.End()} -> Same(n, R.Run(d, k, i, xs, v), s)) -> Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s):
  match h1 h2:
    case Tuple{+ws, Tuple{+e1, Tuple{+q1, +f1}}} Tuple{+xs, Tuple{+e2, Tuple{+q2, +f2}}}:
      %Equal.sym(R.End(), R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), R.Run(d, k, i, xs, v), e2) : Same(n, _, s)
      g(ws)(xs)(K.trans3(Gt.Vars(), Only(ws, y), Only(vs, y), Only(us, y), Only(xs, y), Equal.sym(Gt.Vars(), Only(vs, y), Only(ws, y), q1), q, q2))(f1)(f2)(
        Equal.trans(R.End(), R.Run(d, k, i, ws, v), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v), R.Run(d, k, i, ws, v), e1), run))

# LEMMA: two runs of c that begin with the same values in the variables of m, and the same buffers, end with the same buffers and the same values in those of n
def same(c: Sh.Code, +k: U32, +i: U32, +m: Mask(), +n: Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +f: {Code.flow(c, m) == Some{n} : Masks()}, +q: {Only(vs, m) == Only(us, m) : Gt.Vars()}, +fv: Gt.Full(vs), +fu: Gt.Full(us),
  +run: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}) -> Same(n, R.Run(c, k, i, us, v), s):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, v}, s, run) : Same(n, Some{Me.St{us, v}}, _)
      %K.some.inj(Mask(), m, n, f) : Same(_, Some{Me.St{us, v}}, Me.St{vs, v})
      (us, ({==}, (q, (fv, fu))))
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Mask.with(m, w, 0, True{})
      +ok = when.l(Exp.reads(e, m), Code.flow(d, m1), n, f)
      X.given(U32, Me.St, Same(n, R.Run(Sh.Code.set{w, e, d}, k, i, us, v), s), Me.Exp.eval(e, 0, vs, v), x => R.Run(d, k, i, Me.With(U32, vs, w, 0, x), v), s, run, x => p => r =>
        R.set(o => Same(n, o, s), w, e, d, k, i, us, v, x, value(e, m, vs, us, v, x, ok, q, p),
          same(d, k, i, m1, n, Me.With(U32, vs, w, 0, x), Me.With(U32, us, w, 0, x), v, s, when.r(Exp.reads(e, m), Code.flow(d, m1), n, f),
            K.trans3(Gt.Vars(), Only(Me.With(U32, vs, w, 0, x), m1), Only(Me.With(U32, Only(vs, m), w, 0, x), m1), Only(Me.With(U32, Only(us, m), w, 0, x), m1), Only(Me.With(U32, us, w, 0, x), m1),
              with(vs, m, w, 0, True{}, x), Equal.cong(Gt.Vars(), Gt.Vars(), z => Only(Me.With(U32, z, w, 0, x), m1), Only(vs, m), Only(us, m), q),
              Equal.sym(Gt.Vars(), Only(Me.With(U32, us, w, 0, x), m1), Only(Me.With(U32, Only(us, m), w, 0, x), m1), with(us, m, w, 0, True{}, x))),
            full.with(vs, w, x, fv), full.with(us, w, x, fu), r)))
    case Sh.Code.put{+b, +a, +e, +d}:
      +ok = when.l(Exp.reads(a, m) && Exp.reads(e, m), Code.flow(d, m), n, f)
      X.given(U32, Me.St, Same(n, R.Run(Sh.Code.put{b, a, e, d}, k, i, us, v), s), Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs))), s, run, j => p => r =>
        X.given(U32, Me.St, Same(n, R.Run(Sh.Code.put{b, a, e, d}, k, i, us, v), s), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs)), s, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Same(n, R.Run(Sh.Code.put{b, a, e, d}, k, i, us, v), s), Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs), s, r2, cs => w => r3 =>
            R.put(o => Same(n, o, s), b, a, e, d, k, i, us, v, j, x, cs, value(a, m, vs, us, v, j, K.and.l(Exp.reads(a, m), Exp.reads(e, m), ok), q, p), value(e, m, vs, us, v, x, K.and.r(Exp.reads(a, m), Exp.reads(e, m), ok), q, p2), w,
              same(d, k, i, m, n, vs, us, cs, s, when.r(Exp.reads(a, m) && Exp.reads(e, m), Code.flow(d, m), n, f), q, fv, fu, r3)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      way(Exp.reads(t, m), Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Maybe.bind(&2, Mask(), Mask(), Code.flow(a, m), +x => Maybe.bind(&2, Mask(), Mask(), Code.flow(b, m), y => Code.flow(d, Mask.meet(x, y)))),
        When(Exp.total(t), Maybe.bind(&2, Mask(), Mask(), Code.sets(a, m), x => Maybe.bind(&2, Mask(), Mask(), Code.sets(b, x), y => Code.flow(d, y)))), n, f,
        ok => g => X.given(Mask(), Mask(), Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Code.flow(a, m), +x => Maybe.bind(&2, Mask(), Mask(), Code.flow(b, m), y => Code.flow(d, Mask.meet(x, y))), n, g, x => fa => g2 =>
          X.given(Mask(), Mask(), Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Code.flow(b, m), y => Code.flow(d, Mask.meet(x, y)), n, g2, y => fb => fd =>
            X.given(U32, Me.St, Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Me.Exp.eval(t, 0, vs, v), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i), s, run, z => p => r =>
              (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, us, v), Some{z}, value(t, m, vs, us, v, z, ok, q, p)) :
                Same(n, Maybe.bind(&2, U32, Me.St, _, z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), d, k, i)), s);
                C.ran(Same(n, R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), d, k, i), s), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
                  then(Mask.meet(x, y), n, d, k, i, Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws, u, s,
                    fork(U32.is_ne(z, 0), x, y, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v), Me.St{ws, u}, h,
                      ha => same(a, k, i, m, x, vs, us, v, Me.St{ws, u}, fa, q, fv, fu, ha), hb => same(b, k, i, m, y, vs, us, v, Me.St{ws, u}, fb, q, fv, fu, hb)),
                    xs => q2 => fw => fx => same(d, k, i, Mask.meet(x, y), n, ws, xs, u, s, fd, q2, fw, fx, r2))))))),
        g => X.given(Mask(), Mask(), Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Code.sets(a, m), x => Maybe.bind(&2, Mask(), Mask(), Code.sets(b, x), y => Code.flow(d, y)), n,
          when.r(Exp.total(t), Maybe.bind(&2, Mask(), Mask(), Code.sets(a, m), x => Maybe.bind(&2, Mask(), Mask(), Code.sets(b, x), y => Code.flow(d, y))), n, g), x => fa => g2 =>
          X.given(Mask(), Mask(), Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Code.sets(b, x), y => Code.flow(d, y), n, g2, y => fb => fd =>
            (+tt = when.l(Exp.total(t), Maybe.bind(&2, Mask(), Mask(), Code.sets(a, m), x => Maybe.bind(&2, Mask(), Mask(), Code.sets(b, x), y => Code.flow(d, y))), n, g);
              +q1 = move(x, m, vs, us, q, sets.thru(a, m, x, vs, fa), sets.thru(a, m, x, us, fa));
              skipped(t, a, b, d, k, i, y, n, vs, us, v, s, move(y, x, vs, us, q1, sets.thru(b, x, y, vs, fb), sets.thru(b, x, y, us, fb)), run,
                skips(t, a, b, d, k, i, m, x, y, vs, v, tt, fa, fb, fv), skips(t, a, b, d, k, i, m, x, y, us, v, tt, fa, fb, fu),
                ws => xs => e => f1 => f2 => r => same(d, k, i, y, n, ws, xs, v, s, fd, e, f1, f2, r))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +ok = when.l(Exp.reads(e, m), Maybe.bind(&2, Mask(), Mask(), Code.flow(cs, m), x => Code.flow(d, x)), n, f)
      X.given(Mask(), Mask(), Same(n, R.Run(Sh.Code.switch{e, cs, d}, k, i, us, v), s), Code.flow(cs, m), x => Code.flow(d, x), n, when.r(Exp.reads(e, m), Maybe.bind(&2, Mask(), Mask(), Code.flow(cs, m), x => Code.flow(d, x)), n, f), x => fc => fd =>
        X.given(U32, Me.St, Same(n, R.Run(Sh.Code.switch{e, cs, d}, k, i, us, v), s), Me.Exp.eval(e, 0, vs, v), z => R.Then(R.Run(cs, z, 0, vs, v), d, k, i), s, run, z => p => r =>
          R.switch(o => Same(n, o, s), e, cs, d, k, i, us, v, z, value(e, m, vs, us, v, z, ok, q, p),
            C.ran(Same(n, R.Then(R.Run(cs, z, 0, us, v), d, k, i), s), R.Run(cs, z, 0, vs, v), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
              then(x, n, d, k, i, R.Run(cs, z, 0, us, v), ws, u, s, same(cs, z, 0, m, x, vs, us, v, Me.St{ws, u}, fc, q, fv, fu, h), xs => q2 => fw => fx => same(d, k, i, x, n, ws, xs, u, s, fd, q2, fw, fx, r2))))))
    case Sh.Code.case{+a, +rest}:
      X.given(Mask(), Mask(), Same(n, R.Run(Sh.Code.case{a, rest}, k, i, us, v), s), Code.flow(a, m), +x => Maybe.bind(&2, Mask(), Mask(), Code.flow(rest, m), y => Some{Mask.meet(x, y)}), n, f, x => fa => g =>
        X.given(Mask(), Mask(), Same(n, R.Run(Sh.Code.case{a, rest}, k, i, us, v), s), Code.flow(rest, m), y => Some{Mask.meet(x, y)}, n, g, y => fb => e =>
          (%K.some.inj(Mask(), Mask.meet(x, y), n, e) : Same(_, R.Run(Sh.Code.case{a, rest}, k, i, us, v), s);
            fork(U32.is_eq(i, k), x, y, R.Run(a, k, i, vs, v), R.Run(rest, k, U32.inc(i), vs, v), R.Run(a, k, i, us, v), R.Run(rest, k, U32.inc(i), us, v), s, run,
              ha => same(a, k, i, m, x, vs, us, v, s, fa, q, fv, fu, ha), hb => same(rest, k, U32.inc(i), m, y, vs, us, v, s, fb, q, fv, fu, hb)))))

# A variable that the code does not set
# -------------------------------------

def Code.keeps(c: Sh.Code, +w: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{x, _, d}:
      Bool.not(U32.is_eq(x, w)) && Code.keeps(d, w)
    case Sh.Code.put{_, _, _, d}:
      Code.keeps(d, w)
    case Sh.Code.if{_, a, b, d}:
      Code.keeps(a, w) && (Code.keeps(b, w) && Code.keeps(d, w))
    case Sh.Code.switch{_, cs, d}:
      Code.keeps(cs, w) && Code.keeps(d, w)
    case Sh.Code.case{a, rest}:
      Code.keeps(a, w) && Code.keeps(rest, w)

def St.vs(s: Me.St) -> Gt.Vars():
  match s:
    case Me.St{vs, _}:
      vs

def Stays(+w: U32, +vs: Gt.Vars(), +s: Me.St) -> Data:
  {Me.At(U32, St.vs(s), w, 0) == Me.At(U32, vs, w, 0) : Maybe<&2, U32>}

def not.no(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def stays.fork(b: Bool, +w: U32, +vs: Gt.Vars(), +A: R.End(), +B: R.End(), +s: Me.St, run: {Bool.pick(R.End(), b, A, B) == Some{s} : R.End()}, f: {A == Some{s} : R.End()} -> Stays(w, vs, s), g: {B == Some{s} : R.End()} -> Stays(w, vs, s)) -> Stays(w, vs, s):
  match b:
    case True{}:
      f(run)
    case False{}:
      g(run)

def stays(c: Sh.Code, +k: U32, +i: U32, +w: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +ok: Yes(Code.keeps(c, w)), +run: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}) -> Stays(w, vs, s):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, v}, s, run) : Stays(w, vs, _)
      {==}
    case Sh.Code.set{+x, +e, +d}:
      X.given(U32, Me.St, Stays(w, vs, s), Me.Exp.eval(e, 0, vs, v), y => R.Run(d, k, i, Me.With(U32, vs, x, 0, y), v), s, run, y => p => r =>
        Equal.trans(Maybe<&2, U32>, Me.At(U32, St.vs(s), w, 0), Me.At(U32, Me.With(U32, vs, x, 0, y), w, 0), Me.At(U32, vs, w, 0),
          stays(d, k, i, w, Me.With(U32, vs, x, 0, y), v, s, K.and.r(Bool.not(U32.is_eq(x, w)), Code.keeps(d, w), ok), r), Sc.with.other(vs, x, 0, y, w, not.no(U32.is_eq(x, w), K.and.l(Bool.not(U32.is_eq(x, w)), Code.keeps(d, w), ok)))))
    case Sh.Code.put{+b, +a, +e, +d}:
      X.given(U32, Me.St, Stays(w, vs, s), Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs))), s, run, j => p => r =>
        X.given(U32, Me.St, Stays(w, vs, s), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs)), s, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Stays(w, vs, s), Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs), s, r2, cs => h => r3 => stays(d, k, i, w, vs, cs, s, ok, r3))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +ok2 = K.and.r(Code.keeps(a, w), Code.keeps(b, w) && Code.keeps(d, w), ok)
      X.given(U32, Me.St, Stays(w, vs, s), Me.Exp.eval(t, 0, vs, v), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i), s, run, z => p => r =>
        C.ran(Stays(w, vs, s), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
          Equal.trans(Maybe<&2, U32>, Me.At(U32, St.vs(s), w, 0), Me.At(U32, ws, w, 0), Me.At(U32, vs, w, 0), stays(d, k, i, w, ws, u, s, K.and.r(Code.keeps(b, w), Code.keeps(d, w), ok2), r2),
            stays.fork(U32.is_ne(z, 0), w, vs, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), Me.St{ws, u}, h, ha => stays(a, k, i, w, vs, v, Me.St{ws, u}, K.and.l(Code.keeps(a, w), Code.keeps(b, w) && Code.keeps(d, w), ok), ha),
              hb => stays(b, k, i, w, vs, v, Me.St{ws, u}, K.and.l(Code.keeps(b, w), Code.keeps(d, w), ok2), hb)))))
    case Sh.Code.switch{+e, +cs, +d}:
      X.given(U32, Me.St, Stays(w, vs, s), Me.Exp.eval(e, 0, vs, v), z => R.Then(R.Run(cs, z, 0, vs, v), d, k, i), s, run, z => p => r =>
        C.ran(Stays(w, vs, s), R.Run(cs, z, 0, vs, v), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
          Equal.trans(Maybe<&2, U32>, Me.At(U32, St.vs(s), w, 0), Me.At(U32, ws, w, 0), Me.At(U32, vs, w, 0), stays(d, k, i, w, ws, u, s, K.and.r(Code.keeps(cs, w), Code.keeps(d, w), ok), r2),
            stays(cs, z, 0, w, vs, v, Me.St{ws, u}, K.and.l(Code.keeps(cs, w), Code.keeps(d, w), ok), h))))
    case Sh.Code.case{+a, +rest}:
      stays.fork(U32.is_eq(i, k), w, vs, R.Run(a, k, i, vs, v), R.Run(rest, k, U32.inc(i), vs, v), s, run, ha => stays(a, k, i, w, vs, v, s, K.and.l(Code.keeps(a, w), Code.keeps(rest, w), ok), ha),
        hb => stays(rest, k, U32.inc(i), w, vs, v, s, K.and.r(Code.keeps(a, w), Code.keeps(rest, w), ok), hb))

# The machine
# -----------
#
# The operations before the number 6 are tests: they set Ok, which only the end of their turn reads.

# Pc, Fp, Alt, Sp and Acc, which control keeps, and Two, which comes from the program
def Kept() -> Mask():
  [False{}, False{}, True{}, False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]

# after the head of a turn, and after an operation; and after a test
def Seen() -> Mask():
  [False{}, False{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, False{}, True{}, True{}, False{}, False{}, False{}]

def Seen.test() -> Mask():
  [False{}, False{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}]

def Ends(m: Masks()) -> Mask():
  match m:
    case None{}:
      Nil{}
    case Some{x}:
      x

def flow.head() -> {Code.flow(Ks.Turn.head(), Kept()) == Some{Seen()} : Masks()}:
  {==}

def flow.ops() -> {Code.flow(Ma.Ops.cases(Ma.Ops.all()), Seen()) == Some{Seen()} : Masks()}:
  {==}

# the end of a turn that is no test
def No() -> Sh.Code:
  Sh.Code.if{Ma.K(0), Ma.End(), Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, Ks.Turn.tail()}

def flow.no() -> {Code.flow(No(), Seen()) == Some{Ends(Code.flow(No(), Seen()))} : Masks()}:
  {==}

def flow.test() -> {Code.flow(Ma.Tested(Ks.Turn.tail()), Seen.test()) == Some{Ends(Code.flow(Ma.Tested(Ks.Turn.tail()), Seen.test()))} : Masks()}:
  {==}

def kept.no() -> {Mask.meet(Kept(), Ends(Code.flow(No(), Seen()))) == Kept() : Mask()}:
  {==}

def kept.test() -> {Mask.meet(Kept(), Ends(Code.flow(Ma.Tested(Ks.Turn.tail()), Seen.test()))) == Kept() : Mask()}:
  {==}

def kept(+n: Mask(), +r: R.End(), +s: Me.St, e: {Mask.meet(Kept(), n) == Kept() : Mask()}, h: Same(n, r, s)) -> Same(Kept(), r, s):
  %e : Same(_, r, s)
  less(Mask.meet(Kept(), n), n, r, s, h, vs => meet.r(vs, Kept(), n), vs => meet.r(vs, Kept(), n))

def tested.no(+zs: Gt.Vars(), +v: Mm.Buffers, +k: U32, +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), zs, v, k), +l: {U32.is_lt(k, 6) == False{} : Bool}) -> {R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, v) == R.Run(No(), 0, 0, zs, v) : R.End()}:
  R.if.no(o => {o == R.Run(No(), 0, 0, zs, v) : R.End()}, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6)), Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}, Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, Ks.Turn.tail(), 0, 0, zs, v, 0,
    R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6), zs, v, k, 6, 0, a, {==}, (%Equal.sym(Bool, U32.is_lt(k, 6), False{}, l) : {Some{Me.Bit(_)} == Some{0} : Maybe<&2, U32>}; {==})), {==}, {==})

# the operation k is one of the tests
def Test.of(+k: U32, +xs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St) -> Data:
  Same(Seen.test(), R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, us, v), s)

def test.at(+k: U32, +j: U32, +xs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +e: {j == k : U32}, +run: {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, v) == Some{s} : R.End()}, f: {R.Run(Ma.Ops.cases(Ma.Ops.all()), j, 0, xs, v) == Some{s} : R.End()} -> Test.of(j, xs, us, v, s)) -> Test.of(k, xs, us, v, s):
  %e : Test.of(_, xs, us, v, s)
  f((%Equal.sym(U32, j, k, e) : {R.Run(Ma.Ops.cases(Ma.Ops.all()), _, 0, xs, v) == Some{s} : R.End()}; run))

def past(p: Nat) -> {Cmp.is_lt(Nat.cmp(6n+p, 6n)) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

def low.no(+p: Nat, +k: U32, +e: {U32.from_nat(6n+p) == k : U32}, +fit: {N.fits(32n, 6n+p) == True{} : Bool}, l: {U32.is_lt(k, 6) == True{} : Bool}) -> {True{} == False{} : Bool}:
  Equal.trans(Bool, True{}, U32.is_lt(U32.from_nat(6n+p), 6), False{}, Equal.sym(Bool, U32.is_lt(U32.from_nat(6n+p), 6), True{}, (%Equal.sym(U32, U32.from_nat(6n+p), k, e) : {U32.is_lt(_, 6) == True{} : Bool}; l)),
    Equal.trans(Bool, U32.is_lt(U32.from_nat(6n+p), 6), Cmp.is_lt(Nat.cmp(6n+p, 6n)), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(U32.from_nat(6n+p), U32.from_nat(6n)), Nat.cmp(6n+p, 6n), Su.cmp(6n+p, 6n, fit, {==})), past(p)))

def test(n: Nat, +k: U32, +xs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +e: {U32.from_nat(n) == k : U32}, +fit: {N.fits(32n, n) == True{} : Bool}, +l: {U32.is_lt(k, 6) == True{} : Bool},
  +q: {Only(xs, Seen()) == Only(us, Seen()) : Gt.Vars()}, +fx: Gt.Full(xs), +fu: Gt.Full(us), +run: {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, v) == Some{s} : R.End()}) -> Test.of(k, xs, us, v, s):
  match n:
    case 0n:
      test.at(k, 0, xs, us, v, s, e, run, r => same(Ma.Op.code(Ma.Op.eq{}), 0, 0, Seen(), Seen.test(), xs, us, v, s, {==}, q, fx, fu, r))
    case 1n:
      test.at(k, 1, xs, us, v, s, e, run, r => same(Ma.Op.code(Ma.Op.lt{}), 1, 1, Seen(), Seen.test(), xs, us, v, s, {==}, q, fx, fu, r))
    case 2n:
      test.at(k, 2, xs, us, v, s, e, run, r => same(Ma.Op.code(Ma.Op.kind{}), 2, 2, Seen(), Seen.test(), xs, us, v, s, {==}, q, fx, fu, r))
    case 3n:
      test.at(k, 3, xs, us, v, s, e, run, r => same(Ma.Op.code(Ma.Op.high{}), 3, 3, Seen(), Seen.test(), xs, us, v, s, {==}, q, fx, fu, r))
    case 4n:
      test.at(k, 4, xs, us, v, s, e, run, r => same(Ma.Op.code(Ma.Op.low{}), 4, 4, Seen(), Seen.test(), xs, us, v, s, {==}, q, fx, fu, r))
    case 5n:
      test.at(k, 5, xs, us, v, s, e, run, r => same(Ma.Op.code(Ma.Op.near{}), 5, 5, Seen(), Seen.test(), xs, us, v, s, {==}, q, fx, fu, r))
    case 6n++p:
      K.ft(Test.of(k, xs, us, v, s), low.no(p, k, e, fit, l))

# after the operation comes the end of the turn
def after.if(b: Bool, +k: U32, +xs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +s: Me.St, +l: {U32.is_lt(k, 6) == b : Bool}, +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v, k), +q: {Only(xs, Seen()) == Only(us, Seen()) : Gt.Vars()}, +fx: Gt.Full(xs), +fu: Gt.Full(us),
  +run: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, v, ws, u), +last: {R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ws, u) == Some{s} : R.End()}) -> Same(Kept(), R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, us, v), Ma.Tested(Ks.Turn.tail()), 0, 0), s):
  match b:
    case True{}:
      then(Seen.test(), Kept(), Ma.Tested(Ks.Turn.tail()), 0, 0, R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, us, v), ws, u, s, test(U32.to_nat(k), k, xs, us, v, Me.St{ws, u}, U321.back(k), Nt.to.fits(k), l, q, fx, fu, run), zs => q2 => fw => fz =>
        kept(Ends(Code.flow(Ma.Tested(Ks.Turn.tail()), Seen.test())), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, u), s, kept.test(), same(Ma.Tested(Ks.Turn.tail()), 0, 0, Seen.test(), Ends(Code.flow(Ma.Tested(Ks.Turn.tail()), Seen.test())), ws, zs, u, s, flow.test(), q2, fw, fz, last)))
    case False{}:
      then(Seen(), Kept(), Ma.Tested(Ks.Turn.tail()), 0, 0, R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, us, v), ws, u, s, same(Ma.Ops.cases(Ma.Ops.all()), k, 0, Seen(), Seen(), xs, us, v, Me.St{ws, u}, flow.ops(), q, fx, fu, run), zs => q2 => fw => fz =>
        (+a1 = Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, ws, u), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, v), Some{k},
            Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Maybe.bind(&2, U32, U32, z, x => Some{U32.and(x, 127)}), Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), stays(Ma.Ops.cases(Ma.Ops.all()), k, 0, Ma.Code(), xs, v, Me.St{ws, u}, {==}, run)), a);
          %Equal.sym(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, u), R.Run(No(), 0, 0, zs, u), tested.no(zs, u, k, value(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Seen(), ws, zs, u, k, {==}, q2, a1), l)) : Same(Kept(), _, s);
          kept(Ends(Code.flow(No(), Seen())), R.Run(No(), 0, 0, zs, u), s, kept.no(), same(No(), 0, 0, Seen(), Ends(Code.flow(No(), Seen())), ws, zs, u, s, flow.no(), q2, fw, fz,
            Equal.trans(R.End(), R.Run(No(), 0, 0, ws, u), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ws, u), Some{s}, Equal.sym(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ws, u), R.Run(No(), 0, 0, ws, u), tested.no(ws, u, k, a1, l)), last)))))

def turn.split(+vs: Gt.Vars(), +v: Mm.Buffers) -> {R.Run(Ma.Turn(), 0, 0, vs, v) == R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0) : R.End()}:
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {R.Run(_, 0, 0, vs, v) == R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0) : R.End()}
  Gt.seq(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, vs, v, {==})

# LEMMA: a turn reads no variable but Pc, Fp, Alt, Sp, Acc and Two: from others that have the same values in these, it ends with the same buffers, and again the same values in these.
# So how many turns are left, and what the last turns left in the other variables, changes nothing
def turn(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Only(vs, Kept()) == Only(us, Kept()) : Gt.Vars()}, +fv: Gt.Full(vs), +fu: Gt.Full(us), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> Same(Kept(), R.Run(Ma.Turn(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, us, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, us, v), Ks.Turn.sw(), 0, 0), turn.split(us, v)) : Same(Kept(), _, s)
  C.ran(Same(Kept(), R.Then(R.Run(Ks.Turn.head(), 0, 0, us, v), Ks.Turn.sw(), 0, 0), s), R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => ds => R.Run(Ks.Turn.sw(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), turn.split(vs, v)), run),
    xs => y => h => r => then(Seen(), Kept(), Ks.Turn.sw(), 0, 0, R.Run(Ks.Turn.head(), 0, 0, us, v), xs, y, s, same(Ks.Turn.head(), 0, 0, Kept(), Seen(), vs, us, v, Me.St{xs, y}, flow.head(), q, fv, fu, h), zs => q2 => fx => fz =>
      X.given(U32, Me.St, Same(Kept(), R.Run(Ks.Turn.sw(), 0, 0, zs, y), s), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, y), k => R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0), s, r, k => a => r2 =>
        R.switch(o => Same(Kept(), o, s), Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail()), 0, 0, zs, y, k, value(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Seen(), xs, zs, y, k, {==}, q2, a),
          C.ran(Same(Kept(), R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, zs, y), Ma.Tested(Ks.Turn.tail()), 0, 0), s), R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), ws => ds => R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ws, ds), s, r2, ws => u => c => r3 =>
            after.if(U32.is_lt(k, 6), k, xs, zs, y, ws, u, s, {==}, a, q2, fx, fz, c, r3))))))
