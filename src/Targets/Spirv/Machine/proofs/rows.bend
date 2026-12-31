import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./writes.bend as W
import ./lets.bend as L
import ./stores.bend as St

# A run of a code that sets variables and writes to the buffers
# =============================================================
#
# The variables are those of ./lets.bend: the known ones us over a list vs. The buffers are those of ./stores.bend: the known words cs over bs. So a code with
# no question that is open is a computation: Row.

type Env is Data:
  Env{us: L.Sets(), cs: St.Stores()}

def Env.us(e: Env) -> L.Sets():
  match e:
    case Env{us, _}:
      us

def Env.cs(e: Env) -> St.Stores():
  match e:
    case Env{_, cs}:
      cs

def State(e: Env, vs: List<&2, U32>, bs: Mm.Buffers) -> Me.St:
  match e:
    case Env{us, cs}:
      Me.St{L.Puts(us, vs), St.After(cs, bs)}

def Ev(e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers) -> Maybe<&2, U32>:
  match e:
    case Sh.Exp.k{x}:
      Some{x}
    case Sh.Exp.var{+i}:
      L.Look(us, vs, i)
    case Sh.Exp.at{+b, i}:
      Maybe.bind(&2, U32, U32, Ev(i, n, us, vs, cs, bs), j => St.Get(cs, bs, b, j))
    case Sh.Exp.op{+o, x, +y}:
      Maybe.bind(&2, U32, U32, Ev(x, n, us, vs, cs, bs), +a => Maybe.bind(&2, U32, U32, Ev(y, n, us, vs, cs, bs), b => Me.Bin.eval(o, a, b)))
    case Sh.Exp.ones{x}:
      Maybe.bind(&2, U32, U32, Ev(x, n, us, vs, cs, bs), a => Some{Me.Ones(a)})
    case Sh.Exp.pick{c, +x, +y}:
      Maybe.bind(&2, U32, U32, Ev(c, n, us, vs, cs, bs), +a => Maybe.bind(&2, U32, U32, Ev(x, n, us, vs, cs, bs), +b => Maybe.bind(&2, U32, U32, Ev(y, n, us, vs, cs, bs), d => Some{Me.Pick(a, b, d)})))
    case Sh.Exp.lane{}:
      Some{n}

def read.bind(m: Maybe<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +b: U32, +t: St.There(cs, bs)) ->
    {Maybe.bind(&2, U32, U32, m, j => Me.Read(St.After(cs, bs), b, j)) == Maybe.bind(&2, U32, U32, m, j => St.Get(cs, bs, b, j)) : Maybe<&2, U32>}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      St.get(cs, bs, b, j, t)

# the words of the buffers, when the variables are known
def ev.of(e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +t: St.There(cs, bs)) -> {L.Ev(e, n, us, vs, St.After(cs, bs)) == Ev(e, n, us, vs, cs, bs) : Maybe<&2, U32>}:
  match e:
    case Sh.Exp.k{+x}:
      {==}
    case Sh.Exp.var{+i}:
      {==}
    case Sh.Exp.at{+b, +i}:
      %Equal.sym(Maybe<&2, U32>, L.Ev(i, n, us, vs, St.After(cs, bs)), Ev(i, n, us, vs, cs, bs), ev.of(i, n, us, vs, cs, bs, t)) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(St.After(cs, bs), b, j)) == Ev(Sh.Exp.at{b, i}, n, us, vs, cs, bs) : Maybe<&2, U32>}
      read.bind(Ev(i, n, us, vs, cs, bs), cs, bs, b, t)
    case Sh.Exp.op{+o, +x, +y}:
      %Equal.sym(Maybe<&2, U32>, L.Ev(x, n, us, vs, St.After(cs, bs)), Ev(x, n, us, vs, cs, bs), ev.of(x, n, us, vs, cs, bs, t)) :
        {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, L.Ev(y, n, us, vs, St.After(cs, bs)), b => Me.Bin.eval(o, a, b))) == Ev(Sh.Exp.op{o, x, y}, n, us, vs, cs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, L.Ev(y, n, us, vs, St.After(cs, bs)), Ev(y, n, us, vs, cs, bs), ev.of(y, n, us, vs, cs, bs, t)) :
        {Maybe.bind(&2, U32, U32, Ev(x, n, us, vs, cs, bs), +a => Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(o, a, b))) == Ev(Sh.Exp.op{o, x, y}, n, us, vs, cs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.ones{+x}:
      %Equal.sym(Maybe<&2, U32>, L.Ev(x, n, us, vs, St.After(cs, bs)), Ev(x, n, us, vs, cs, bs), ev.of(x, n, us, vs, cs, bs, t)) : {Maybe.bind(&2, U32, U32, _, a => Some{Me.Ones(a)}) == Ev(Sh.Exp.ones{x}, n, us, vs, cs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.pick{+c, +x, +y}:
      %Equal.sym(Maybe<&2, U32>, L.Ev(c, n, us, vs, St.After(cs, bs)), Ev(c, n, us, vs, cs, bs), ev.of(c, n, us, vs, cs, bs, t)) :
        {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, L.Ev(x, n, us, vs, St.After(cs, bs)), +b => Maybe.bind(&2, U32, U32, L.Ev(y, n, us, vs, St.After(cs, bs)), d => Some{Me.Pick(a, b, d)}))) == Ev(Sh.Exp.pick{c, x, y}, n, us, vs, cs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, L.Ev(x, n, us, vs, St.After(cs, bs)), Ev(x, n, us, vs, cs, bs), ev.of(x, n, us, vs, cs, bs, t)) :
        {Maybe.bind(&2, U32, U32, Ev(c, n, us, vs, cs, bs), +a => Maybe.bind(&2, U32, U32, _, +b => Maybe.bind(&2, U32, U32, L.Ev(y, n, us, vs, St.After(cs, bs)), d => Some{Me.Pick(a, b, d)}))) == Ev(Sh.Exp.pick{c, x, y}, n, us, vs, cs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, L.Ev(y, n, us, vs, St.After(cs, bs)), Ev(y, n, us, vs, cs, bs), ev.of(y, n, us, vs, cs, bs, t)) :
        {Maybe.bind(&2, U32, U32, Ev(c, n, us, vs, cs, bs), +a => Maybe.bind(&2, U32, U32, Ev(x, n, us, vs, cs, bs), +b => Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(a, b, d)}))) == Ev(Sh.Exp.pick{c, x, y}, n, us, vs, cs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.lane{}:
      {==}

def ev(+e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs)) ->
    {Me.Exp.eval(e, n, L.Puts(us, vs), St.After(cs, bs)) == Ev(e, n, us, vs, cs, bs) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(e, n, L.Puts(us, vs), St.After(cs, bs)), L.Ev(e, n, us, vs, St.After(cs, bs)), Ev(e, n, us, vs, cs, bs), L.ev(e, n, us, vs, St.After(cs, bs), r, g), ev.of(e, n, us, vs, cs, bs, t))

# Steps
# -----

# one value is set
def set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs), h: {Ev(e, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}) ->
    {Me.Code.run(Sh.Code.set{i, e, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Me.Code.run(d, n, 0, 0, L.Puts(Con{L.Known{i, x}, us}, vs), St.After(cs, bs)) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, L.Puts(us, vs), St.After(cs, bs)), Some{x}, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(e, n, L.Puts(us, vs), St.After(cs, bs)), Ev(e, n, us, vs, cs, bs), Some{x}, ev(e, n, us, vs, cs, bs, r, g, t), h)) :
    {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, 0, 0, Me.With(U32, L.Puts(us, vs), i, 0, y), St.After(cs, bs))) == Me.Code.run(d, n, 0, 0, L.Puts(Con{L.Known{i, x}, us}, vs), St.After(cs, bs)) : Maybe<&2, Me.St>}
  {==}

# one word is written
def put(+b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +j: U32, +x: U32, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs),
    k: {Ev(a, n, us, vs, cs, bs) == Some{j} : Maybe<&2, U32>}, h: {Ev(e, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}, i: W.In(bs, b, j)) ->
    {Me.Code.run(Sh.Code.put{b, a, e, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Me.Code.run(d, n, 0, 0, L.Puts(us, vs), St.After(Con{St.Store{b, j, x}, cs}, bs)) : Maybe<&2, Me.St>}:
  +vz = L.Puts(us, vs)
  +bz = St.After(cs, bs)
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(a, n, vz, bz), Some{j}, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(a, n, vz, bz), Ev(a, n, us, vs, cs, bs), Some{j}, ev(a, n, us, vs, cs, bs, r, g, t), k)) :
    {Maybe.bind(&2, U32, Me.St, _, +w => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vz, bz), y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bz, b, w, y), ds => Me.Code.run(d, n, 0, 0, vz, ds)))) == Me.Code.run(d, n, 0, 0, vz, St.After(Con{St.Store{b, j, x}, cs}, bs)) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vz, bz), Some{x}, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(e, n, vz, bz), Ev(e, n, us, vs, cs, bs), Some{x}, ev(e, n, us, vs, cs, bs, r, g, t), h)) :
    {Maybe.bind(&2, U32, Me.St, _, y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bz, b, j, y), ds => Me.Code.run(d, n, 0, 0, vz, ds))) == Me.Code.run(d, n, 0, 0, vz, St.After(Con{St.Store{b, j, x}, cs}, bs)) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(bz, b, j, x), Some{St.After(Con{St.Store{b, j, x}, cs}, bs)}, St.write(cs, bs, b, j, x, t, i)) :
    {Maybe.bind(&2, Mm.Buffers, Me.St, _, ds => Me.Code.run(d, n, 0, 0, vz, ds)) == Me.Code.run(d, n, 0, 0, vz, St.After(Con{St.Store{b, j, x}, cs}, bs)) : Maybe<&2, Me.St>}
  {==}

# Codes with no open question
# ---------------------------
#
# A code of sets and writes, and of one after another (Sh.Code.if with a constant in front), each of whose places is known, is run by computing it.

def Then(m: Maybe<&2, Env>, f: L.Sets() -> St.Stores() -> Maybe<&2, Env>) -> Maybe<&2, Env>:
  match m:
    case None{}:
      None{}
    case Some{Env{us, cs}}:
      f(us)(cs)

def Row(c: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers) -> Maybe<&2, Env>:
  match c:
    case Sh.Code.end{}:
      Some{Env{us, cs}}
    case Sh.Code.set{+i, e, +d}:
      Maybe.bind(&2, U32, Env, Ev(e, n, us, vs, cs, bs), x => Row(d, n, Con{L.Known{i, x}, us}, vs, cs, bs))
    case Sh.Code.put{+b, a, +e, +d}:
      Maybe.bind(&2, U32, Env, Ev(a, n, us, vs, cs, bs), +j => Maybe.bind(&2, U32, Env, Ev(e, n, us, vs, cs, bs), x => Row(d, n, us, vs, Con{St.Store{b, j, x}, cs}, bs)))
    case Sh.Code.if{Sh.Exp.k{+x}, a, _, +d}:
      Then(Bool.pick(Maybe<&2, Env>, U32.is_ne(x, 0), Row(a, n, us, vs, cs, bs), None{}), +ws => +ds => Row(d, n, ws, vs, ds, bs))
    case _:
      None{}

# each variable that c sets is one, and a question in it is a constant
def Row.ok(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{i, _, d}:
      Bool.and(L.Ok(i), Row.ok(d))
    case Sh.Code.put{_, _, _, d}:
      Row.ok(d)
    case Sh.Code.if{_, a, _, d}:
      Bool.and(Row.ok(a), Row.ok(d))
    case _:
      False{}

# what comes out of a computation that has a value
def bind.out(-G: Type, m: Maybe<&2, U32>, -f: U32 -> Maybe<&2, Env>, -e: Env, h: {Maybe.bind(&2, U32, Env, m, f) == Some{e} : Maybe<&2, Env>}, next: @+x: U32 -> {m == Some{x} : Maybe<&2, U32>} -> {f(x) == Some{e} : Maybe<&2, Env>} -> G) -> G:
  match m:
    case None{}:
      K.none.some(Env, G, e, h)
    case Some{+x}:
      next(x)({==})(h)

def then.out(-G: Type, m: Maybe<&2, Env>, -f: L.Sets() -> St.Stores() -> Maybe<&2, Env>, -e: Env, h: {Then(m, f) == Some{e} : Maybe<&2, Env>},
    next: @+us: L.Sets() -> @+cs: St.Stores() -> {m == Some{Env{us, cs}} : Maybe<&2, Env>} -> {f(us)(cs) == Some{e} : Maybe<&2, Env>} -> G) -> G:
  match m:
    case None{}:
      K.none.some(Env, G, e, h)
    case Some{Env{+us, +cs}}:
      next(us)(cs)({==})(h)

# The writes of a run stay on top of those before it, and its variables are ones
def Fine(+e: Env, +bs: Mm.Buffers) -> Data:
  K.P2(L.Yes(L.Sets.ok(Env.us(e))), St.There(Env.cs(e), bs))

def none(-G: Type, -e: Env, h: {None{} == Some{e} : Maybe<&2, Env>}) -> G:
  K.none.some(Env, G, e, h)

def pick.out(-G: Type, b: Bool, -m: Maybe<&2, Env>, -e: Env, h: {Bool.pick(Maybe<&2, Env>, b, m, None{}) == Some{e} : Maybe<&2, Env>}, next: {b == True{} : Bool} -> {m == Some{e} : Maybe<&2, Env>} -> G) -> G:
  match b:
    case True{}:
      next({==})(h)
    case False{}:
      K.none.some(Env, G, e, h)

# the variables that are known after it are ones
def row.ok(c: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +e: Env, +o: L.Yes(Row.ok(c)), +g: L.Yes(L.Sets.ok(us)), h: {Row(c, n, us, vs, cs, bs) == Some{e} : Maybe<&2, Env>}) ->
    L.Yes(L.Sets.ok(Env.us(e))):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Env, Env{us, cs}, e, h) : L.Yes(L.Sets.ok(Env.us(_)))
      g
    case Sh.Code.set{+i, +x, +d}:
      bind.out(L.Yes(L.Sets.ok(Env.us(e))), Ev(x, n, us, vs, cs, bs), y => Row(d, n, Con{L.Known{i, y}, us}, vs, cs, bs), e, h, +y => _ => k => row.ok(d, n, Con{L.Known{i, y}, us}, vs, cs, bs, e, K.and.r(L.Ok(i), Row.ok(d), o), K.and.i(L.Ok(i), L.Sets.ok(us), K.and.l(L.Ok(i), Row.ok(d), o), g), k))
    case Sh.Code.put{+b, +a, +x, +d}:
      bind.out(L.Yes(L.Sets.ok(Env.us(e))), Ev(a, n, us, vs, cs, bs), +j => Maybe.bind(&2, U32, Env, Ev(x, n, us, vs, cs, bs), y => Row(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs)), e, h, +j => _ => k => bind.out(L.Yes(L.Sets.ok(Env.us(e))), Ev(x, n, us, vs, cs, bs), y => Row(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs), e, k, +y => _ => l => row.ok(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs, e, o, g, l)))
    case Sh.Code.if{Sh.Exp.k{+x}, +a, +b, +d}:
      then.out(L.Yes(L.Sets.ok(Env.us(e))), Bool.pick(Maybe<&2, Env>, U32.is_ne(x, 0), Row(a, n, us, vs, cs, bs), None{}), +ws => +ds => Row(d, n, ws, vs, ds, bs), e, h, +ws => +ds => k => l => pick.out(L.Yes(L.Sets.ok(Env.us(e))), U32.is_ne(x, 0), Row(a, n, us, vs, cs, bs), Env{ws, ds}, k, _ => k1 =>
        row.ok(d, n, ws, vs, ds, bs, e, K.and.r(Row.ok(a), Row.ok(d), o), row.ok(a, n, us, vs, cs, bs, Env{ws, ds}, K.and.l(Row.ok(a), Row.ok(d), o), g, k1), l)))
    case Sh.Code.if{Sh.Exp.var{+x}, +a, +b, +d}:
      none(L.Yes(L.Sets.ok(Env.us(e))), e, h)
    case Sh.Code.if{Sh.Exp.at{+x, +y}, +a, +b, +d}:
      none(L.Yes(L.Sets.ok(Env.us(e))), e, h)
    case Sh.Code.if{Sh.Exp.op{+x, +y, +z}, +a, +b, +d}:
      none(L.Yes(L.Sets.ok(Env.us(e))), e, h)
    case Sh.Code.if{Sh.Exp.ones{+x}, +a, +b, +d}:
      none(L.Yes(L.Sets.ok(Env.us(e))), e, h)
    case Sh.Code.if{Sh.Exp.pick{+x, +y, +z}, +a, +b, +d}:
      none(L.Yes(L.Sets.ok(Env.us(e))), e, h)
    case Sh.Code.if{Sh.Exp.lane{}, +a, +b, +d}:
      none(L.Yes(L.Sets.ok(Env.us(e))), e, h)
    case Sh.Code.switch{+x, +a, +d}:
      none(L.Yes(L.Sets.ok(Env.us(e))), e, h)
    case Sh.Code.case{+a, +d}:
      none(L.Yes(L.Sets.ok(Env.us(e))), e, h)

def there.rest(+b: U32, +j: U32, +y: U32, +cs: St.Stores(), +bs: Mm.Buffers, h: St.There(Con{St.Store{b, j, y}, cs}, bs)) -> St.There(cs, bs):
  (_, t) = h
  t

def there.first(+b: U32, +j: U32, +y: U32, +cs: St.Stores(), +bs: Mm.Buffers, h: St.There(Con{St.Store{b, j, y}, cs}, bs)) -> W.In(bs, b, j):
  (t, _) = h
  t

# when all places that are written after it are there, those before it are
def row.there(c: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +e: Env, +t: St.There(Env.cs(e), bs), h: {Row(c, n, us, vs, cs, bs) == Some{e} : Maybe<&2, Env>}) ->
    St.There(cs, bs):
  match c:
    case Sh.Code.end{}:
      %Equal.sym(Env, Env{us, cs}, e, K.some.inj(Env, Env{us, cs}, e, h)) : St.There(Env.cs(_), bs)
      t
    case Sh.Code.set{+i, +x, +d}:
      bind.out(St.There(cs, bs), Ev(x, n, us, vs, cs, bs), y => Row(d, n, Con{L.Known{i, y}, us}, vs, cs, bs), e, h, +y => _ => k => row.there(d, n, Con{L.Known{i, y}, us}, vs, cs, bs, e, t, k))
    case Sh.Code.put{+b, +a, +x, +d}:
      bind.out(St.There(cs, bs), Ev(a, n, us, vs, cs, bs), +j => Maybe.bind(&2, U32, Env, Ev(x, n, us, vs, cs, bs), y => Row(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs)), e, h, +j => _ => k => bind.out(St.There(cs, bs), Ev(x, n, us, vs, cs, bs), y => Row(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs), e, k, +y => _ => l => there.rest(b, j, y, cs, bs, row.there(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs, e, t, l))))
    case Sh.Code.if{Sh.Exp.k{+x}, +a, +b, +d}:
      then.out(St.There(cs, bs), Bool.pick(Maybe<&2, Env>, U32.is_ne(x, 0), Row(a, n, us, vs, cs, bs), None{}), +ws => +ds => Row(d, n, ws, vs, ds, bs), e, h, +ws => +ds => k => l => pick.out(St.There(cs, bs), U32.is_ne(x, 0), Row(a, n, us, vs, cs, bs), Env{ws, ds}, k, _ => k1 => row.there(a, n, us, vs, cs, bs, Env{ws, ds}, row.there(d, n, ws, vs, ds, bs, e, t, l), k1)))
    case Sh.Code.if{Sh.Exp.var{+x}, +a, +b, +d}:
      none(St.There(cs, bs), e, h)
    case Sh.Code.if{Sh.Exp.at{+x, +y}, +a, +b, +d}:
      none(St.There(cs, bs), e, h)
    case Sh.Code.if{Sh.Exp.op{+x, +y, +z}, +a, +b, +d}:
      none(St.There(cs, bs), e, h)
    case Sh.Code.if{Sh.Exp.ones{+x}, +a, +b, +d}:
      none(St.There(cs, bs), e, h)
    case Sh.Code.if{Sh.Exp.pick{+x, +y, +z}, +a, +b, +d}:
      none(St.There(cs, bs), e, h)
    case Sh.Code.if{Sh.Exp.lane{}, +a, +b, +d}:
      none(St.There(cs, bs), e, h)
    case Sh.Code.switch{+x, +a, +d}:
      none(St.There(cs, bs), e, h)
    case Sh.Code.case{+a, +d}:
      none(St.There(cs, bs), e, h)

# a, and then d
def seq(+x: U32, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, z: {U32.is_ne(x, 0) == True{} : Bool}, h: {Me.Code.run(a, n, 0, 0, vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) ->
    {Me.Code.run(Sh.Code.if{Sh.Exp.k{x}, a, b, d}, n, 0, 0, vs, bs) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>}:
  %Equal.sym(Bool, U32.is_ne(x, 0), True{}, z) :
    {Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(b, n, 0, 0, vs, bs)), us => cs => Me.Code.run(d, n, 0, 0, us, cs)) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{ws, ds}}, h) : {Me.St.then(_, us => cs => Me.Code.run(d, n, 0, 0, us, cs)) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>}
  {==}

# LAW: the run of such a code is its computation, when the places that it writes are there
def row(c: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +e: Env, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +o: L.Yes(Row.ok(c)), +t: St.There(Env.cs(e), bs), h: {Row(c, n, us, vs, cs, bs) == Some{e} : Maybe<&2, Env>}) ->
    {Me.Code.run(c, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}:
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Env, Env{us, cs}, e, h) : {Some{Me.St{L.Puts(us, vs), St.After(cs, bs)}} == Some{State(_, vs, bs)} : Maybe<&2, Me.St>}
      {==}
    case Sh.Code.set{+i, +x, +d}:
      bind.out({Me.Code.run(Sh.Code.set{i, x, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, Ev(x, n, us, vs, cs, bs), y => Row(d, n, Con{L.Known{i, y}, us}, vs, cs, bs), e, h, +y => v => +k =>
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sh.Code.set{i, x, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)), Me.Code.run(d, n, 0, 0, L.Puts(Con{L.Known{i, y}, us}, vs), St.After(cs, bs)), Some{State(e, vs, bs)},
          set(i, x, d, n, us, vs, cs, bs, y, r, g, row.there(d, n, Con{L.Known{i, y}, us}, vs, cs, bs, e, t, k), v),
          row(d, n, Con{L.Known{i, y}, us}, vs, cs, bs, e, r, K.and.i(L.Ok(i), L.Sets.ok(us), K.and.l(L.Ok(i), Row.ok(d), o), g), K.and.r(L.Ok(i), Row.ok(d), o), t, k)))
    case Sh.Code.put{+b, +a, +x, +d}:
      bind.out({Me.Code.run(Sh.Code.put{b, a, x, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, Ev(a, n, us, vs, cs, bs), +j => Maybe.bind(&2, U32, Env, Ev(x, n, us, vs, cs, bs), y => Row(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs)), e, h, +j => v => k => bind.out({Me.Code.run(Sh.Code.put{b, a, x, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, Ev(x, n, us, vs, cs, bs), y => Row(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs), e, k, +y => w => +l =>
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sh.Code.put{b, a, x, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)), Me.Code.run(d, n, 0, 0, L.Puts(us, vs), St.After(Con{St.Store{b, j, y}, cs}, bs)), Some{State(e, vs, bs)},
          put(b, a, x, d, n, us, vs, cs, bs, j, y, r, g, there.rest(b, j, y, cs, bs, row.there(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs, e, t, l)), v, w, there.first(b, j, y, cs, bs, row.there(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs, e, t, l))),
          row(d, n, us, vs, Con{St.Store{b, j, y}, cs}, bs, e, r, g, o, t, l))))
    case Sh.Code.if{Sh.Exp.k{+x}, +a, +b, +d}:
      then.out({Me.Code.run(Sh.Code.if{Sh.Exp.k{x}, a, b, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, Bool.pick(Maybe<&2, Env>, U32.is_ne(x, 0), Row(a, n, us, vs, cs, bs), None{}), +ws => +ds => Row(d, n, ws, vs, ds, bs), e, h, +ws => +ds => k => +l => pick.out({Me.Code.run(Sh.Code.if{Sh.Exp.k{x}, a, b, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, U32.is_ne(x, 0), Row(a, n, us, vs, cs, bs), Env{ws, ds}, k, z => +k1 =>
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sh.Code.if{Sh.Exp.k{x}, a, b, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)), Me.Code.run(d, n, 0, 0, L.Puts(ws, vs), St.After(ds, bs)), Some{State(e, vs, bs)},
          seq(x, a, b, d, n, L.Puts(us, vs), St.After(cs, bs), L.Puts(ws, vs), St.After(ds, bs), z, row(a, n, us, vs, cs, bs, Env{ws, ds}, r, g, K.and.l(Row.ok(a), Row.ok(d), o), row.there(d, n, ws, vs, ds, bs, e, t, l), k1)),
          row(d, n, ws, vs, ds, bs, e, r, row.ok(a, n, us, vs, cs, bs, Env{ws, ds}, K.and.l(Row.ok(a), Row.ok(d), o), g, k1), K.and.r(Row.ok(a), Row.ok(d), o), t, l))))
    case Sh.Code.if{Sh.Exp.var{+x}, +a, +b, +d}:
      none({Me.Code.run(Sh.Code.if{Sh.Exp.var{x}, a, b, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, e, h)
    case Sh.Code.if{Sh.Exp.at{+x, +y}, +a, +b, +d}:
      none({Me.Code.run(Sh.Code.if{Sh.Exp.at{x, y}, a, b, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, e, h)
    case Sh.Code.if{Sh.Exp.op{+x, +y, +z}, +a, +b, +d}:
      none({Me.Code.run(Sh.Code.if{Sh.Exp.op{x, y, z}, a, b, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, e, h)
    case Sh.Code.if{Sh.Exp.ones{+x}, +a, +b, +d}:
      none({Me.Code.run(Sh.Code.if{Sh.Exp.ones{x}, a, b, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, e, h)
    case Sh.Code.if{Sh.Exp.pick{+x, +y, +z}, +a, +b, +d}:
      none({Me.Code.run(Sh.Code.if{Sh.Exp.pick{x, y, z}, a, b, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, e, h)
    case Sh.Code.if{Sh.Exp.lane{}, +a, +b, +d}:
      none({Me.Code.run(Sh.Code.if{Sh.Exp.lane{}, a, b, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, e, h)
    case Sh.Code.switch{+x, +a, +d}:
      none({Me.Code.run(Sh.Code.switch{x, a, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, e, h)
    case Sh.Code.case{+a, +d}:
      none({Me.Code.run(Sh.Code.case{a, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{State(e, vs, bs)} : Maybe<&2, Me.St>}, e, h)


# A question
# ----------

def then.end(m: Maybe<&2, Me.St>) -> {Me.St.then(m, ws => ds => Some{Me.St{ws, ds}}) == m : Maybe<&2, Me.St>}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

# whether the answer x to the question t is yes: then a runs, else b, and d comes after it
def ask(q: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +k: St.There(cs, bs), h: {Ev(t, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}, e: {U32.is_ne(x, 0) == q : Bool}) ->
    {Me.Code.run(Sh.Code.if{t, a, b, d}, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) ==
      Me.St.then(Bool.pick(Maybe<&2, Me.St>, q, Me.Code.run(a, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)), Me.Code.run(b, n, 0, 0, L.Puts(us, vs), St.After(cs, bs))), ws => ds => Me.Code.run(d, n, 0, 0, ws, ds)) : Maybe<&2, Me.St>}:
  +vz = L.Puts(us, vs)
  +bz = St.After(cs, bs)
  %e : {Me.Code.run(Sh.Code.if{t, a, b, d}, n, 0, 0, vz, bz) == Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vz, bz), Me.Code.run(b, n, 0, 0, vz, bz)), ws => ds => Me.Code.run(d, n, 0, 0, ws, ds)) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vz, bz), Some{x}, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(t, n, vz, bz), Ev(t, n, us, vs, cs, bs), Some{x}, ev(t, n, us, vs, cs, bs, r, g, k), h)) :
    {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a, n, 0, 0, vz, bz), Me.Code.run(b, n, 0, 0, vz, bz)), ws => ds => Me.Code.run(d, n, 0, 0, ws, ds))) ==
      Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, vz, bz), Me.Code.run(b, n, 0, 0, vz, bz)), ws => ds => Me.Code.run(d, n, 0, 0, ws, ds)) : Maybe<&2, Me.St>}
  {==}

# after a run of a that ends in e
def step(+a: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, h: {Me.Code.run(a, n, 0, 0, vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) ->
    {Me.St.then(Me.Code.run(a, n, 0, 0, vs, bs), us => cs => Me.Code.run(d, n, 0, 0, us, cs)) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(a, n, 0, 0, vs, bs), Some{Me.St{ws, ds}}, h) : {Me.St.then(_, us => cs => Me.Code.run(d, n, 0, 0, us, cs)) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>}
  {==}
