import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./board_text.bend as Bt

# Code on variables of which some have a name
# ===========================================
#
# The variables are a list vs that nobody knows, and over it the values that are known, the last one first. So a run of code is a
# computation, and what it did not set is as it was.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

type Known is Data:
  Known{i: U32, x: U32}

def Sets() -> Data:
  List<&2, Known>

def Puts(us: Sets(), vs: List<&2, U32>) -> List<&2, U32>:
  match us:
    case Nil{}:
      vs
    case Con{Known{i, x}, rest}:
      Me.With(U32, Puts(rest, vs), i, 0, x)

def Look(us: Sets(), +vs: List<&2, U32>, +i: U32) -> Maybe<&2, U32>:
  match us:
    case Nil{}:
      Me.At(U32, vs, i, 0)
    case Con{Known{j, x}, rest}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(j, i), Some{x}, Look(rest, vs, i))

# whether i is one of the n numbers from j on
def In(n: Nat, +j: U32, +i: U32) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      Bool.or(U32.is_eq(j, i), In(p, U32.inc(j), i))

def Ok(+i: U32) -> Bool:
  In(U32.to_nat(G.Vars()), 0, i)

def Sets.ok(us: Sets()) -> Bool:
  match us:
    case Nil{}:
      True{}
    case Con{Known{i, _}, rest}:
      Bool.and(Ok(i), Sets.ok(rest))

def There(+vs: List<&2, U32>, +i: U32) -> Data:
  Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, i, 0)))

def Room(+vs: List<&2, U32>) -> Data:
  Yes(Bt.Vars.there(U32.to_nat(G.Vars()), 0, vs))

# One variable
# ------------

def with.same.if(b: Bool, +y: U32, +rest: List<&2, U32>, +i: U32, +j: U32, +x: U32, e: {U32.is_eq(j, i) == b : Bool}, h: Yes(Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, b, Some{y}, Me.At(U32, rest, i, U32.inc(j))))),
    next: Yes(Maybe.is_some(&2, U32, Me.At(U32, rest, i, U32.inc(j)))) -> {Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j)) == Some{x} : Maybe<&2, U32>}) ->
    {Me.At(U32, Bool.pick(List<&2, U32>, b, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), i, j) == Some{x} : Maybe<&2, U32>}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, i), True{}, e) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.At(U32, rest, i, U32.inc(j))) == Some{x} : Maybe<&2, U32>}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : {Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j))) == Some{x} : Maybe<&2, U32>}
      next(h)

def with.same(vs: List<&2, U32>, +i: U32, +j: U32, +x: U32, h: Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, i, j)))) -> {Me.At(U32, Me.With(U32, vs, i, j, x), i, j) == Some{x} : Maybe<&2, U32>}:
  match vs:
    case Nil{}:
      K.ff({None{} == Some{x} : Maybe<&2, U32>}, h)
    case Con{+y, +rest}:
      with.same.if(U32.is_eq(j, i), y, rest, i, j, x, {==}, h, g => with.same(rest, i, U32.inc(j), x, g))

def with.other.if(b: Bool, +y: U32, +rest: List<&2, U32>, +i: U32, +k: U32, +j: U32, +x: U32, +e: {U32.is_eq(j, i) == b : Bool}, +ne: {U32.is_eq(i, k) == False{} : Bool},
    next: {Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j)) == Me.At(U32, rest, k, U32.inc(j)) : Maybe<&2, U32>}) ->
    {Me.At(U32, Bool.pick(List<&2, U32>, b, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), k, j) == Me.At(U32, Con{y, rest}, k, j) : Maybe<&2, U32>}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, k), False{}, (%Equal.sym(U32, j, i, No.eq.of(j, i, e)) : {U32.is_eq(_, k) == False{} : Bool}; ne)) :
        {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.At(U32, rest, k, U32.inc(j))) == Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, rest, k, U32.inc(j))) : Maybe<&2, U32>}
      {==}
    case False{}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Bool.pick(Maybe<&2, U32>, U32.is_eq(j, k), Some{y}, m), Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j)), Me.At(U32, rest, k, U32.inc(j)), next)

def with.other(vs: List<&2, U32>, +i: U32, +k: U32, +j: U32, +x: U32, +ne: {U32.is_eq(i, k) == False{} : Bool}) -> {Me.At(U32, Me.With(U32, vs, i, j, x), k, j) == Me.At(U32, vs, k, j) : Maybe<&2, U32>}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      with.other.if(U32.is_eq(j, i), y, rest, i, k, j, x, {==}, ne, with.other(rest, i, k, U32.inc(j), x, ne))

def with.self.if(b: Bool, +y: U32, +rest: List<&2, U32>, +i: U32, +j: U32, +x: U32, h: {Bool.pick(Maybe<&2, U32>, b, Some{y}, Me.At(U32, rest, i, U32.inc(j))) == Some{x} : Maybe<&2, U32>},
    next: {Me.At(U32, rest, i, U32.inc(j)) == Some{x} : Maybe<&2, U32>} -> {Me.With(U32, rest, i, U32.inc(j), x) == rest : List<&2, U32>}) ->
    {Bool.pick(List<&2, U32>, b, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}) == Con{y, rest} : List<&2, U32>}:
  match b:
    case True{}:
      %Equal.sym(U32, y, x, K.some.inj(U32, y, x, h)) : {Con{x, rest} == Con{_, rest} : List<&2, U32>}
      {==}
    case False{}:
      Equal.cong(List<&2, U32>, List<&2, U32>, r => Con{y, r}, Me.With(U32, rest, i, U32.inc(j), x), rest, next(h))

def with.self(vs: List<&2, U32>, +i: U32, +j: U32, +x: U32, h: {Me.At(U32, vs, i, j) == Some{x} : Maybe<&2, U32>}) -> {Me.With(U32, vs, i, j, x) == vs : List<&2, U32>}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      with.self.if(U32.is_eq(j, i), y, rest, i, j, x, h, g => with.self(rest, i, U32.inc(j), x, g))

# All that are there
# ------------------

def there.if(b: Bool, +p: Nat, +j: U32, +vs: List<&2, U32>, +i: U32, e: {U32.is_eq(j, i) == b : Bool}, h: Yes(Bool.and(Maybe.is_some(&2, U32, Me.At(U32, vs, j, 0)), Bt.Vars.there(p, U32.inc(j), vs))), g: Yes(Bool.or(b, In(p, U32.inc(j), i))),
    next: Yes(Bt.Vars.there(p, U32.inc(j), vs)) -> Yes(In(p, U32.inc(j), i)) -> There(vs, i)) -> There(vs, i):
  match b:
    case True{}:
      %No.eq.of(j, i, e) : There(vs, _)
      K.and.l(Maybe.is_some(&2, U32, Me.At(U32, vs, j, 0)), Bt.Vars.there(p, U32.inc(j), vs), h)
    case False{}:
      next(K.and.r(Maybe.is_some(&2, U32, Me.At(U32, vs, j, 0)), Bt.Vars.there(p, U32.inc(j), vs), h))(g)

def there.in(n: Nat, +j: U32, +vs: List<&2, U32>, +i: U32, h: Yes(Bt.Vars.there(n, j, vs)), g: Yes(In(n, j, i))) -> There(vs, i):
  match n:
    case 0n:
      K.ff(There(vs, i), g)
    case 1n+(+p):
      there.if(U32.is_eq(j, i), p, j, vs, i, {==}, h, g, a => b => there.in(p, U32.inc(j), vs, i, a, b))

def there(+vs: List<&2, U32>, +i: U32, h: Room(vs), g: Yes(Ok(i))) -> There(vs, i):
  there.in(U32.to_nat(G.Vars()), 0, vs, i, h, g)

def there.with.if(b: Bool, +vs: List<&2, U32>, +i: U32, +x: U32, +k: U32, +e: {U32.is_eq(i, k) == b : Bool}, h: There(vs, k)) -> There(Me.With(U32, vs, i, 0, x), k):
  match b:
    case True{}:
      %No.eq.of(i, k, e) : There(Me.With(U32, vs, i, 0, x), _)
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, i, 0, x), i, 0), Some{x}, with.same(vs, i, 0, x, (%Equal.sym(U32, i, k, No.eq.of(i, k, e)) : There(vs, _); h))) : Yes(Maybe.is_some(&2, U32, _))
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, i, 0, x), k, 0), Me.At(U32, vs, k, 0), with.other(vs, i, k, 0, x, e)) : Yes(Maybe.is_some(&2, U32, _))
      h

def there.with(+vs: List<&2, U32>, +i: U32, +x: U32, +k: U32, h: There(vs, k)) -> There(Me.With(U32, vs, i, 0, x), k):
  there.with.if(U32.is_eq(i, k), vs, i, x, k, {==}, h)

def there.puts(us: Sets(), +vs: List<&2, U32>, +k: U32, h: There(vs, k)) -> There(Puts(us, vs), k):
  match us:
    case Nil{}:
      h
    case Con{Known{+i, +x}, +rest}:
      there.with(Puts(rest, vs), i, x, k, there.puts(rest, vs, k, h))

def room.puts.in(n: Nat, +j: U32, +us: Sets(), +vs: List<&2, U32>, +h: Yes(Bt.Vars.there(n, j, vs))) -> Yes(Bt.Vars.there(n, j, Puts(us, vs))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.and.i(Maybe.is_some(&2, U32, Me.At(U32, Puts(us, vs), j, 0)), Bt.Vars.there(p, U32.inc(j), Puts(us, vs)),
        there.puts(us, vs, j, K.and.l(Maybe.is_some(&2, U32, Me.At(U32, vs, j, 0)), Bt.Vars.there(p, U32.inc(j), vs), h)),
        room.puts.in(p, U32.inc(j), us, vs, K.and.r(Maybe.is_some(&2, U32, Me.At(U32, vs, j, 0)), Bt.Vars.there(p, U32.inc(j), vs), h)))

def room.puts(+us: Sets(), +vs: List<&2, U32>, h: Room(vs)) -> Room(Puts(us, vs)):
  room.puts.in(U32.to_nat(G.Vars()), 0, us, vs, h)

# What the known values say
# -------------------------

def look.if(b: Bool, +us: Sets(), +vs: List<&2, U32>, +j: U32, +x: U32, +i: U32, +e: {U32.is_eq(j, i) == b : Bool}, t: There(Puts(us, vs), j), next: {Me.At(U32, Puts(us, vs), i, 0) == Look(us, vs, i) : Maybe<&2, U32>}) ->
    {Me.At(U32, Me.With(U32, Puts(us, vs), j, 0, x), i, 0) == Bool.pick(Maybe<&2, U32>, b, Some{x}, Look(us, vs, i)) : Maybe<&2, U32>}:
  match b:
    case True{}:
      %No.eq.of(j, i, e) : {Me.At(U32, Me.With(U32, Puts(us, vs), j, 0, x), _, 0) == Some{x} : Maybe<&2, U32>}
      with.same(Puts(us, vs), j, 0, x, t)
    case False{}:
      Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, Puts(us, vs), j, 0, x), i, 0), Me.At(U32, Puts(us, vs), i, 0), Look(us, vs, i), with.other(Puts(us, vs), j, i, 0, x, e), next)

def look(us: Sets(), +vs: List<&2, U32>, +i: U32, +r: Room(vs), +h: Yes(Sets.ok(us))) -> {Me.At(U32, Puts(us, vs), i, 0) == Look(us, vs, i) : Maybe<&2, U32>}:
  match us:
    case Nil{}:
      {==}
    case Con{Known{+j, +x}, +rest}:
      look.if(U32.is_eq(j, i), rest, vs, j, x, i, {==}, there.puts(rest, vs, j, there(vs, j, r, K.and.l(Ok(j), Sets.ok(rest), h))), look(rest, vs, i, r, K.and.r(Ok(j), Sets.ok(rest), h)))

# values that the list has already
def Has.all(us: Sets(), +vs: List<&2, U32>) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Known{+i, +x}, rest}:
      K.P2(Bt.Vars.has(vs, i, x), Has.all(rest, vs))

def selfs(us: Sets(), +vs: List<&2, U32>, h: Has.all(us, vs)) -> {Puts(us, vs) == vs : List<&2, U32>}:
  match us h:
    case Nil{} _:
      {==}
    case Con{Known{+i, +x}, +rest} Tuple{+a, b}:
      %Equal.sym(List<&2, U32>, Puts(rest, vs), vs, selfs(rest, vs, b)) : {Me.With(U32, _, i, 0, x) == vs : List<&2, U32>}
      with.self(vs, i, 0, x, a)

# Runs
# ----

def Ev(e: Sh.Exp, +n: U32, +us: Sets(), +vs: List<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, U32>:
  match e:
    case Sh.Exp.k{x}:
      Some{x}
    case Sh.Exp.var{+i}:
      Look(us, vs, i)
    case Sh.Exp.at{+b, i}:
      Maybe.bind(&2, U32, U32, Ev(i, n, us, vs, bs), j => Me.Read(bs, b, j))
    case Sh.Exp.op{+o, x, +y}:
      Maybe.bind(&2, U32, U32, Ev(x, n, us, vs, bs), +a => Maybe.bind(&2, U32, U32, Ev(y, n, us, vs, bs), b => Me.Bin.eval(o, a, b)))
    case Sh.Exp.ones{x}:
      Maybe.bind(&2, U32, U32, Ev(x, n, us, vs, bs), a => Some{Me.Ones(a)})
    case Sh.Exp.pick{c, +x, +y}:
      Maybe.bind(&2, U32, U32, Ev(c, n, us, vs, bs), +a => Maybe.bind(&2, U32, U32, Ev(x, n, us, vs, bs), +b => Maybe.bind(&2, U32, U32, Ev(y, n, us, vs, bs), d => Some{Me.Pick(a, b, d)})))
    case Sh.Exp.lane{}:
      Some{n}

def ev(e: Sh.Exp, +n: U32, +us: Sets(), +vs: List<&2, U32>, +bs: Mm.Buffers, +r: Room(vs), +h: Yes(Sets.ok(us))) -> {Me.Exp.eval(e, n, Puts(us, vs), bs) == Ev(e, n, us, vs, bs) : Maybe<&2, U32>}:
  match e:
    case Sh.Exp.k{+x}:
      {==}
    case Sh.Exp.var{+i}:
      look(us, vs, i, r, h)
    case Sh.Exp.at{+b, +i}:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(i, n, Puts(us, vs), bs), Ev(i, n, us, vs, bs), ev(i, n, us, vs, bs, r, h)) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, b, j)) == Ev(Sh.Exp.at{b, i}, n, us, vs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.op{+o, +x, +y}:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(x, n, Puts(us, vs), bs), Ev(x, n, us, vs, bs), ev(x, n, us, vs, bs, r, h)) :
        {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, Puts(us, vs), bs), b => Me.Bin.eval(o, a, b))) == Ev(Sh.Exp.op{o, x, y}, n, us, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, Puts(us, vs), bs), Ev(y, n, us, vs, bs), ev(y, n, us, vs, bs, r, h)) :
        {Maybe.bind(&2, U32, U32, Ev(x, n, us, vs, bs), +a => Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(o, a, b))) == Ev(Sh.Exp.op{o, x, y}, n, us, vs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.ones{+x}:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(x, n, Puts(us, vs), bs), Ev(x, n, us, vs, bs), ev(x, n, us, vs, bs, r, h)) : {Maybe.bind(&2, U32, U32, _, a => Some{Me.Ones(a)}) == Ev(Sh.Exp.ones{x}, n, us, vs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.pick{+c, +x, +y}:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(c, n, Puts(us, vs), bs), Ev(c, n, us, vs, bs), ev(c, n, us, vs, bs, r, h)) :
        {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, Puts(us, vs), bs), +b => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, Puts(us, vs), bs), d => Some{Me.Pick(a, b, d)}))) == Ev(Sh.Exp.pick{c, x, y}, n, us, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(x, n, Puts(us, vs), bs), Ev(x, n, us, vs, bs), ev(x, n, us, vs, bs, r, h)) :
        {Maybe.bind(&2, U32, U32, Ev(c, n, us, vs, bs), +a => Maybe.bind(&2, U32, U32, _, +b => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, Puts(us, vs), bs), d => Some{Me.Pick(a, b, d)}))) == Ev(Sh.Exp.pick{c, x, y}, n, us, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, Puts(us, vs), bs), Ev(y, n, us, vs, bs), ev(y, n, us, vs, bs, r, h)) :
        {Maybe.bind(&2, U32, U32, Ev(c, n, us, vs, bs), +a => Maybe.bind(&2, U32, U32, Ev(x, n, us, vs, bs), +b => Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(a, b, d)}))) == Ev(Sh.Exp.pick{c, x, y}, n, us, vs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.lane{}:
      {==}

# a row of sets that ends in Code.end: what is known after it
def Row(c: Sh.Code, +n: U32, +us: Sets(), +vs: List<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, Sets()>:
  match c:
    case Sh.Code.end{}:
      Some{us}
    case Sh.Code.set{+i, e, +d}:
      Maybe.bind(&2, U32, Sets(), Ev(e, n, us, vs, bs), x => Row(d, n, Con{Known{i, x}, us}, vs, bs))
    case _:
      None{}

def Row.ok(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{i, _, d}:
      Bool.and(Ok(i), Row.ok(d))
    case _:
      False{}

def row.set(m: Maybe<&2, U32>, +i: U32, +d: Sh.Code, +n: U32, +us: Sets(), +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: Sets(), h: {Maybe.bind(&2, U32, Sets(), m, x => Row(d, n, Con{Known{i, x}, us}, vs, bs)) == Some{ws} : Maybe<&2, Sets()>},
    next: @+x: U32 -> {Row(d, n, Con{Known{i, x}, us}, vs, bs) == Some{ws} : Maybe<&2, Sets()>} -> {Me.Code.run(d, n, 0, 0, Puts(Con{Known{i, x}, us}, vs), bs) == Some{Me.St{Puts(ws, vs), bs}} : Maybe<&2, Me.St>}) ->
    {Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(d, n, 0, 0, Me.With(U32, Puts(us, vs), i, 0, x), bs)) == Some{Me.St{Puts(ws, vs), bs}} : Maybe<&2, Me.St>}:
  match m:
    case None{}:
      K.none.some(Sets(), {None{} == Some{Me.St{Puts(ws, vs), bs}} : Maybe<&2, Me.St>}, ws, h)
    case Some{+x}:
      next(x)(h)

def row(c: Sh.Code, +n: U32, +us: Sets(), +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: Sets(), +r: Room(vs), +g: Yes(Sets.ok(us)), +o: Yes(Row.ok(c)), h: {Row(c, n, us, vs, bs) == Some{ws} : Maybe<&2, Sets()>}) ->
    {Me.Code.run(c, n, 0, 0, Puts(us, vs), bs) == Some{Me.St{Puts(ws, vs), bs}} : Maybe<&2, Me.St>}:
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Sets(), us, ws, h) : {Some{Me.St{Puts(us, vs), bs}} == Some{Me.St{Puts(_, vs), bs}} : Maybe<&2, Me.St>}
      {==}
    case Sh.Code.set{+i, +e, +d}:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, Puts(us, vs), bs), Ev(e, n, us, vs, bs), ev(e, n, us, vs, bs, r, g)) :
        {Maybe.bind(&2, U32, Me.St, _, x => Me.Code.run(d, n, 0, 0, Me.With(U32, Puts(us, vs), i, 0, x), bs)) == Some{Me.St{Puts(ws, vs), bs}} : Maybe<&2, Me.St>}
      row.set(Ev(e, n, us, vs, bs), i, d, n, us, vs, bs, ws, h, +x => a => row(d, n, Con{Known{i, x}, us}, vs, bs, ws, r, K.and.i(Ok(i), Sets.ok(us), K.and.l(Ok(i), Row.ok(d), o), g), K.and.r(Ok(i), Row.ok(d), o), a))
    case Sh.Code.put{+a, +b, +e, +d}:
      K.ff({Me.Code.run(Sh.Code.put{a, b, e, d}, n, 0, 0, Puts(us, vs), bs) == Some{Me.St{Puts(ws, vs), bs}} : Maybe<&2, Me.St>}, o)
    case Sh.Code.if{+a, +b, +e, +d}:
      K.ff({Me.Code.run(Sh.Code.if{a, b, e, d}, n, 0, 0, Puts(us, vs), bs) == Some{Me.St{Puts(ws, vs), bs}} : Maybe<&2, Me.St>}, o)
    case Sh.Code.switch{+a, +b, +d}:
      K.ff({Me.Code.run(Sh.Code.switch{a, b, d}, n, 0, 0, Puts(us, vs), bs) == Some{Me.St{Puts(ws, vs), bs}} : Maybe<&2, Me.St>}, o)
    case Sh.Code.case{+a, +d}:
      K.ff({Me.Code.run(Sh.Code.case{a, d}, n, 0, 0, Puts(us, vs), bs) == Some{Me.St{Puts(ws, vs), bs}} : Maybe<&2, Me.St>}, o)

# What is as it was
# -----------------

def Sets.of(us: Sets(), +ks: List<&2, U32>) -> Bool:
  match us:
    case Nil{}:
      True{}
    case Con{Known{i, _}, rest}:
      Bool.and(Bt.Numbers.has(ks, i), Sets.of(rest, ks))

def other.if(b: Bool, +j: U32, +i: U32, +ks: List<&2, U32>, +e: {U32.is_eq(j, i) == b : Bool}, a: Yes(Bt.Numbers.has(ks, j)), h: {Bt.Numbers.has(ks, i) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Bt.Numbers.has(ks, i), False{}, Equal.sym(Bool, Bt.Numbers.has(ks, i), True{}, (%No.eq.of(j, i, e) : Yes(Bt.Numbers.has(ks, _)); a)), h))

def look.but(us: Sets(), +ks: List<&2, U32>, +vs: List<&2, U32>, +i: U32, +a: Yes(Sets.of(us, ks)), +h: {Bt.Numbers.has(ks, i) == False{} : Bool}) -> {Look(us, vs, i) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}:
  match us:
    case Nil{}:
      {==}
    case Con{Known{+j, +x}, +rest}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, other.if(U32.is_eq(j, i), j, i, ks, {==}, K.and.l(Bt.Numbers.has(ks, j), Sets.of(rest, ks), a), h)) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Look(rest, vs, i)) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}
      look.but(rest, ks, vs, i, K.and.r(Bt.Numbers.has(ks, j), Sets.of(rest, ks), a), h)

def but(+us: Sets(), +ks: List<&2, U32>, +vs: List<&2, U32>, +r: Room(vs), +g: Yes(Sets.ok(us)), +a: Yes(Sets.of(us, ks))) -> Bt.Vars.but(ks, vs, Puts(us, vs)):
  +i => +h => Equal.trans(Maybe<&2, U32>, Me.At(U32, Puts(us, vs), i, 0), Look(us, vs, i), Me.At(U32, vs, i, 0), look(us, vs, i, r, g), look.but(us, ks, vs, i, a, h))

def but.trans(+ks: List<&2, U32>, +us: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>, a: Bt.Vars.but(ks, us, vs), b: Bt.Vars.but(ks, vs, ws)) -> Bt.Vars.but(ks, us, ws):
  +i => +h => Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Me.At(U32, us, i, 0), b(i)(h), a(i)(h))

def but.same(+ks: List<&2, U32>, +vs: List<&2, U32>) -> Bt.Vars.but(ks, vs, vs):
  +i => h => {==}

# a value after a run
def knows(+us: Sets(), +vs: List<&2, U32>, +i: U32, +x: U32, +r: Room(vs), +g: Yes(Sets.ok(us)), e: {Look(us, vs, i) == Some{x} : Maybe<&2, U32>}) -> Bt.Vars.has(Puts(us, vs), i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Puts(us, vs), i, 0), Look(us, vs, i), Some{x}, look(us, vs, i, r, g), e)

# One step at a time
# ------------------

def End(m: Maybe<&2, Me.St>) -> Maybe<&2, Me.St>:
  Me.St.then(m, ws => cs => Some{Me.St{ws, cs}})

def end(m: Maybe<&2, Me.St>) -> {End(m) == m : Maybe<&2, Me.St>}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

def set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: Sets(), +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, +r: Room(vs), +g: Yes(Sets.ok(us)), h: {Ev(e, n, us, vs, bs) == Some{x} : Maybe<&2, U32>}) ->
    {Me.Code.run(Sh.Code.set{i, e, d}, n, 0, 0, Puts(us, vs), bs) == Me.Code.run(d, n, 0, 0, Puts(Con{Known{i, x}, us}, vs), bs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, Puts(us, vs), bs), Some{x}, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(e, n, Puts(us, vs), bs), Ev(e, n, us, vs, bs), Some{x}, ev(e, n, us, vs, bs, r, g), h)) :
    {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, 0, 0, Me.With(U32, Puts(us, vs), i, 0, y), bs)) == Me.Code.run(d, n, 0, 0, Puts(Con{Known{i, x}, us}, vs), bs) : Maybe<&2, Me.St>}
  {==}

def Branch(b: Bool, +a: Sh.Code, +d: Sh.Code, +n: U32, +ws: List<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  match b:
    case True{}:
      Me.Code.run(a, n, 0, 0, ws, bs)
    case False{}:
      Me.Code.run(d, n, 0, 0, ws, bs)

# a when x is not 0, else d
def if.nat(b: Bool, +a: Sh.Code, +d: Sh.Code, +n: U32, +ws: List<&2, U32>, +bs: Mm.Buffers) ->
    {End(Bool.pick(Maybe<&2, Me.St>, b, Me.Code.run(a, n, 0, 0, ws, bs), Me.Code.run(d, n, 0, 0, ws, bs))) == Branch(b, a, d, n, ws, bs) : Maybe<&2, Me.St>}:
  match b:
    case True{}:
      end(Me.Code.run(a, n, 0, 0, ws, bs))
    case False{}:
      end(Me.Code.run(d, n, 0, 0, ws, bs))

def if(+t: Sh.Exp, +a: Sh.Code, +d: Sh.Code, +n: U32, +us: Sets(), +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, +b: Bool, +r: Room(vs), +g: Yes(Sets.ok(us)), h: {Ev(t, n, us, vs, bs) == Some{x} : Maybe<&2, U32>}, +e: {U32.is_ne(x, 0) == b : Bool}) ->
    {Me.Code.run(Sh.Code.if{t, a, d, Sh.Code.end{}}, n, 0, 0, Puts(us, vs), bs) == Branch(b, a, d, n, Puts(us, vs), bs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, Puts(us, vs), bs), Some{x}, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(t, n, Puts(us, vs), bs), Ev(t, n, us, vs, bs), Some{x}, ev(t, n, us, vs, bs, r, g), h)) :
    {Maybe.bind(&2, U32, Me.St, _, y => End(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a, n, 0, 0, Puts(us, vs), bs), Me.Code.run(d, n, 0, 0, Puts(us, vs), bs)))) == Branch(b, a, d, n, Puts(us, vs), bs) : Maybe<&2, Me.St>}
  %Equal.sym(Bool, U32.is_ne(x, 0), b, e) : {End(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, Puts(us, vs), bs), Me.Code.run(d, n, 0, 0, Puts(us, vs), bs))) == Branch(b, a, d, n, Puts(us, vs), bs) : Maybe<&2, Me.St>}
  if.nat(b, a, d, n, Puts(us, vs), bs)

def bit.ne(b: Bool) -> {U32.is_ne(Me.Bit(b), 0) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a, and then d
def seq(+a: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, h: {Me.Code.run(a, n, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) ->
    {Me.Code.run(Sh.Code.if{Sh.Exp.k{1}, a, Sh.Code.end{}, d}, n, 0, 0, vs, bs) == Me.Code.run(d, n, 0, 0, ws, cs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{ws, cs}}, h) : {Me.St.then(_, us => ds => Me.Code.run(d, n, 0, 0, us, ds)) == Me.Code.run(d, n, 0, 0, ws, cs) : Maybe<&2, Me.St>}
  {==}

# a write to a buffer
def put(+b: U32, +at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: Sets(), +vs: List<&2, U32>, +bs: Mm.Buffers, +j: U32, +x: U32, +cs: Mm.Buffers, +r: Room(vs), +g: Yes(Sets.ok(us)),
    h: {Ev(at, n, us, vs, bs) == Some{j} : Maybe<&2, U32>}, k: {Ev(e, n, us, vs, bs) == Some{x} : Maybe<&2, U32>}, w: {Me.Write(bs, b, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    {Me.Code.run(Sh.Code.put{b, at, e, d}, n, 0, 0, Puts(us, vs), bs) == Me.Code.run(d, n, 0, 0, Puts(us, vs), cs) : Maybe<&2, Me.St>}:
  +vz = Puts(us, vs)
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(at, n, vz, bs), Some{j}, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(at, n, vz, bs), Ev(at, n, us, vs, bs), Some{j}, ev(at, n, us, vs, bs, r, g), h)) :
    {Maybe.bind(&2, U32, Me.St, _, +i => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vz, bs), y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, y), ds => Me.Code.run(d, n, 0, 0, vz, ds)))) == Me.Code.run(d, n, 0, 0, vz, cs) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vz, bs), Some{x}, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(e, n, vz, bs), Ev(e, n, us, vs, bs), Some{x}, ev(e, n, us, vs, bs, r, g), k)) :
    {Maybe.bind(&2, U32, Me.St, _, y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, y), ds => Me.Code.run(d, n, 0, 0, vz, ds))) == Me.Code.run(d, n, 0, 0, vz, cs) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(bs, b, j, x), Some{cs}, w) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, ds => Me.Code.run(d, n, 0, 0, vz, ds)) == Me.Code.run(d, n, 0, 0, vz, cs) : Maybe<&2, Me.St>}
  {==}

# values that were only read are as they were
def but.known(+us: Sets(), +kn: Sets(), +ks: List<&2, U32>, +vs: List<&2, U32>, +r: Room(vs), +h: Has.all(kn, vs), +g: Yes(Sets.ok(us)), +a: Yes(Sets.of(us, ks))) -> Bt.Vars.but(ks, vs, Puts(us, Puts(kn, vs))):
  %Equal.sym(List<&2, U32>, Puts(kn, vs), vs, selfs(kn, vs, h)) : Bt.Vars.but(ks, vs, Puts(us, _))
  but(us, ks, vs, r, g, a)

# Known values in one list
# ------------------------

def And.more(us: Sets(), ws: Sets()) -> Sets():
  match us:
    case Nil{}:
      ws
    case Con{x, rest}:
      Con{x, And.more(rest, ws)}

def has.more(us: Sets(), +ws: Sets(), +vs: List<&2, U32>, h: Has.all(us, vs), g: Has.all(ws, vs)) -> Has.all(And.more(us, ws), vs):
  match us h:
    case Nil{} _:
      g
    case Con{Known{+i, +x}, +rest} Tuple{a, b}:
      (a, has.more(rest, ws, vs, b, g))

# none of the names of us is in ks
def Sets.not(us: Sets(), +ks: List<&2, U32>) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Known{i, _}, rest}:
      K.P2({Bt.Numbers.has(ks, i) == False{} : Bool}, Sets.not(rest, ks))

# what a run did not set is still known
def keep.one(+ks: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>, +i: U32, +x: U32, b: Bt.Vars.but(ks, vs, ws), h: Bt.Vars.has(vs, i, x), n: {Bt.Numbers.has(ks, i) == False{} : Bool}) -> Bt.Vars.has(ws, i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Some{x}, b(i)(n), h)

# what the list us says of the new variables
def Looks(want: Sets(), +us: Sets(), +vs: List<&2, U32>) -> Data:
  match want:
    case Nil{}:
      Unit
    case Con{Known{+i, +x}, rest}:
      K.P2({Look(us, vs, i) == Some{x} : Maybe<&2, U32>}, Looks(rest, us, vs))

def looks(want: Sets(), +us: Sets(), +vs: List<&2, U32>, +r: Room(vs), +g: Yes(Sets.ok(us)), h: Looks(want, us, vs)) -> Has.all(want, Puts(us, vs)):
  match want h:
    case Nil{} _:
      Unit{}
    case Con{Known{+i, +x}, +rest} Tuple{a, b}:
      (knows(us, vs, i, x, r, g, a), looks(rest, us, vs, r, g, b))

# known values that a run did not set, none of its names is one of kp
def keep(kp: Sets(), +us: Sets(), +ks: List<&2, U32>, +vs: List<&2, U32>, +r: Room(vs), +g: Yes(Sets.ok(us)), +a: Yes(Sets.of(us, ks)), h: Has.all(kp, vs), n: Sets.not(kp, ks)) -> Has.all(kp, Puts(us, vs)):
  match kp h n:
    case Nil{} _ _:
      Unit{}
    case Con{Known{+i, +x}, +rest} Tuple{b, c} Tuple{+m, o}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, Puts(us, vs), i, 0), Me.At(U32, vs, i, 0), Some{x}, Equal.trans(Maybe<&2, U32>, Me.At(U32, Puts(us, vs), i, 0), Look(us, vs, i), Me.At(U32, vs, i, 0), look(us, vs, i, r, g), look.but(us, ks, vs, i, a, m)), b),
        keep(rest, us, ks, vs, r, g, a, c, o))

def keep.known(+kp: Sets(), +us: Sets(), +kn: Sets(), +ks: List<&2, U32>, +vs: List<&2, U32>, +r: Room(vs), +k: Has.all(kn, vs), +g: Yes(Sets.ok(us)), +a: Yes(Sets.of(us, ks)), +h: Has.all(kp, vs), +n: Sets.not(kp, ks)) -> Has.all(kp, Puts(us, Puts(kn, vs))):
  %Equal.sym(List<&2, U32>, Puts(kn, vs), vs, selfs(kn, vs, k)) : Has.all(kp, Puts(us, _))
  keep(kp, us, ks, vs, r, g, a, h, n)

# fewer names than ks are changed
def Among(ks: List<&2, U32>, +js: List<&2, U32>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Bt.Numbers.has(js, k), Among(rest, js))

def among(ks: List<&2, U32>, +js: List<&2, U32>, +i: U32, +a: Yes(Among(ks, js)), +h: {Bt.Numbers.has(js, i) == False{} : Bool}) -> {Bt.Numbers.has(ks, i) == False{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Bool, U32.is_eq(k, i), False{}, other.if(U32.is_eq(k, i), k, i, js, {==}, K.and.l(Bt.Numbers.has(js, k), Among(rest, js), a), h)) : {Bool.or(_, Bt.Numbers.has(rest, i)) == False{} : Bool}
      among(rest, js, i, K.and.r(Bt.Numbers.has(js, k), Among(rest, js), a), h)

def but.wide(+ks: List<&2, U32>, +js: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>, +a: Yes(Among(ks, js)), b: Bt.Vars.but(ks, vs, ws)) -> Bt.Vars.but(js, vs, ws):
  +i => +h => b(i)(among(ks, js, i, a, h))

# one of the known values
def got(+us: Sets(), +vs: List<&2, U32>, +i: U32, +x: U32, +r: Room(vs), +g: Yes(Sets.ok(us)), +h: Has.all(us, vs), e: {Look(us, vs, i) == Some{x} : Maybe<&2, U32>}) -> Bt.Vars.has(vs, i, x):
  %selfs(us, vs, h) : Bt.Vars.has(_, i, x)
  knows(us, vs, i, x, r, g, e)
