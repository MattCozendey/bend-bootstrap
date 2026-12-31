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
