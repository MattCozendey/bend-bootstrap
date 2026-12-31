import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./lets.bend as L
import ./stores.bend as St
import ./rows.bend as Ro
import ./writes.bend as W
import ./together.bend as T
import ./zones.bend as Zo
import ./width_touched.bend as Wi

# What a run by rows touches
# ==========================
#
# ./rows.bend runs a code from the known variables us and the writes cs so far. Here is a rule for each of its steps that says which words the step touches: the reads of an expression are
# listed from the expression, with the values that the run has (Reads), so where the run computes, this list does too. zs: the zones of the lane. A proof of a run becomes one of its
# touches with the same steps: In.set, In.put, In.yes, In.no, In.seq, In.end.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Xs() -> Data:
  List<&2, U32>

# what an expression reads, as T.Exp.touches, with the values of Ro.Ev
def Reads(e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers) -> T.Touches():
  match e:
    case Sh.Exp.at{+b, +i}:
      T.Both(Reads(i, n, us, vs, cs, bs), T.Next(Ro.Ev(i, n, us, vs, cs, bs), j => [T.Touch{False{}, b, j}]))
    case Sh.Exp.op{_, x, y}:
      T.Both(Reads(x, n, us, vs, cs, bs), Reads(y, n, us, vs, cs, bs))
    case Sh.Exp.ones{x}:
      Reads(x, n, us, vs, cs, bs)
    case Sh.Exp.pick{c, x, y}:
      T.Both(Reads(c, n, us, vs, cs, bs), T.Both(Reads(x, n, us, vs, cs, bs), Reads(y, n, us, vs, cs, bs)))
    case _:
      Nil{}

def two(+a: T.Touches(), +b: T.Touches(), +c: T.Touches(), +d: T.Touches(), h: {a == c : T.Touches()}, g: {b == d : T.Touches()}) -> {T.Both(a, b) == T.Both(c, d) : T.Touches()}:
  K.cong2(T.Touches(), T.Touches(), T.Touches(), x => y => T.Both(x, y), a, c, b, d, h, g)

# what an expression touches is what it reads by the rows
def reads(e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs)) -> {T.Exp.touches(e, n, L.Puts(us, vs), St.After(cs, bs)) == Reads(e, n, us, vs, cs, bs) : T.Touches()}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.lane{}:
      {==}
    case Sh.Exp.at{+b, +i}:
      two(T.Exp.touches(i, n, L.Puts(us, vs), St.After(cs, bs)), T.Next(Me.Exp.eval(i, n, L.Puts(us, vs), St.After(cs, bs)), j => [T.Touch{False{}, b, j}]), Reads(i, n, us, vs, cs, bs), T.Next(Ro.Ev(i, n, us, vs, cs, bs), j => [T.Touch{False{}, b, j}]),
        reads(i, n, us, vs, cs, bs, r, g, t), Equal.cong(Maybe<&2, U32>, T.Touches(), m => T.Next(m, j => [T.Touch{False{}, b, j}]), Me.Exp.eval(i, n, L.Puts(us, vs), St.After(cs, bs)), Ro.Ev(i, n, us, vs, cs, bs), Ro.ev(i, n, us, vs, cs, bs, r, g, t)))
    case Sh.Exp.op{_, +x, +y}:
      two(T.Exp.touches(x, n, L.Puts(us, vs), St.After(cs, bs)), T.Exp.touches(y, n, L.Puts(us, vs), St.After(cs, bs)), Reads(x, n, us, vs, cs, bs), Reads(y, n, us, vs, cs, bs), reads(x, n, us, vs, cs, bs, r, g, t), reads(y, n, us, vs, cs, bs, r, g, t))
    case Sh.Exp.ones{+x}:
      reads(x, n, us, vs, cs, bs, r, g, t)
    case Sh.Exp.pick{+c, +x, +y}:
      two(T.Exp.touches(c, n, L.Puts(us, vs), St.After(cs, bs)), T.Both(T.Exp.touches(x, n, L.Puts(us, vs), St.After(cs, bs)), T.Exp.touches(y, n, L.Puts(us, vs), St.After(cs, bs))), Reads(c, n, us, vs, cs, bs), T.Both(Reads(x, n, us, vs, cs, bs), Reads(y, n, us, vs, cs, bs)),
        reads(c, n, us, vs, cs, bs, r, g, t), two(T.Exp.touches(x, n, L.Puts(us, vs), St.After(cs, bs)), T.Exp.touches(y, n, L.Puts(us, vs), St.After(cs, bs)), Reads(x, n, us, vs, cs, bs), Reads(y, n, us, vs, cs, bs), reads(x, n, us, vs, cs, bs, r, g, t), reads(y, n, us, vs, cs, bs, r, g, t)))

# WHAT THE CODE c TOUCHES IS IN THE ZONES zs, from the known variables us and after the writes cs
def In(+c: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +zs: Zo.Zones()) -> Data:
  Zo.Inside(T.Code.touches(c, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)), zs)

# what the expression e reads is in them
def Seen(+e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +zs: Zo.Zones()) -> Data:
  Zo.Inside(Reads(e, n, us, vs, cs, bs), zs)

def Has(+zs: Zo.Zones(), +w: Bool, +b: U32, +i: U32) -> Data:
  Yes(Zo.Zones.have(zs, T.Touch{w, b, i}))

def seen(+e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +zs: Zo.Zones(), +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs), s: Seen(e, n, us, vs, cs, bs, zs)) -> Zo.Inside(T.Exp.touches(e, n, L.Puts(us, vs), St.After(cs, bs)), zs):
  %Equal.sym(T.Touches(), T.Exp.touches(e, n, L.Puts(us, vs), St.After(cs, bs)), Reads(e, n, us, vs, cs, bs), reads(e, n, us, vs, cs, bs, r, g, t)) : Zo.Inside(_, zs)
  s

def eval(+e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs), h: {Ro.Ev(e, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}) -> {Me.Exp.eval(e, n, L.Puts(us, vs), St.After(cs, bs)) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(e, n, L.Puts(us, vs), St.After(cs, bs)), Ro.Ev(e, n, us, vs, cs, bs), Some{x}, Ro.ev(e, n, us, vs, cs, bs, r, g, t), h)

# The rules
# ---------

def in.end(+n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +zs: Zo.Zones()) -> In(Ma.End(), n, us, vs, cs, bs, zs):
  Unit{}

# as Ro.set. s: what e reads is in the zones; for an e without a read it is Unit{}
def in.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, +zs: Zo.Zones(), +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs), h: {Ro.Ev(e, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}, s: Seen(e, n, us, vs, cs, bs, zs),
  next: In(d, n, Con{L.Known{i, x}, us}, vs, cs, bs, zs)) -> In(Sh.Code.set{i, e, d}, n, us, vs, cs, bs, zs):
  Wi.set(i, e, d, n, L.Puts(us, vs), St.After(cs, bs), x, zs, eval(e, n, us, vs, cs, bs, x, r, g, t, h), seen(e, n, us, vs, cs, bs, zs, r, g, t, s), next)

# as Ro.put. o: the word that it writes is in a zone that the lane may write
def in.put(+b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +j: U32, +x: U32, +zs: Zo.Zones(), +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs), k: {Ro.Ev(a, n, us, vs, cs, bs) == Some{j} : Maybe<&2, U32>},
  h: {Ro.Ev(e, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}, i: W.In(bs, b, j), sa: Seen(a, n, us, vs, cs, bs, zs), se: Seen(e, n, us, vs, cs, bs, zs), o: Has(zs, True{}, b, j), next: In(d, n, us, vs, Con{St.Store{b, j, x}, cs}, bs, zs)) -> In(Sh.Code.put{b, a, e, d}, n, us, vs, cs, bs, zs):
  +vz = L.Puts(us, vs)
  +bz = St.After(cs, bs)
  +ta = T.Exp.touches(a, n, vz, bz)
  +te = T.Exp.touches(e, n, vz, bz)
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(a, n, vz, bz), Some{j}, eval(a, n, us, vs, cs, bs, j, r, g, t, k)) :
    Zo.Inside(T.Both(ta, T.Both(te, T.Next(_, +q => Con{T.Touch{True{}, b, q}, T.Next(Me.Exp.eval(e, n, vz, bz), y => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ms => Me.St{vz, ms}, Me.Write(bz, b, q, y)), ws => ms => T.Code.touches(d, n, 0, 0, ws, ms)))}))), zs)
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vz, bz), Some{x}, eval(e, n, us, vs, cs, bs, x, r, g, t, h)) :
    Zo.Inside(T.Both(ta, T.Both(te, Con{T.Touch{True{}, b, j}, T.Next(_, y => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ms => Me.St{vz, ms}, Me.Write(bz, b, j, y)), ws => ms => T.Code.touches(d, n, 0, 0, ws, ms)))})), zs)
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(bz, b, j, x), Some{St.After(Con{St.Store{b, j, x}, cs}, bs)}, St.write(cs, bs, b, j, x, t, i)) :
    Zo.Inside(T.Both(ta, T.Both(te, Con{T.Touch{True{}, b, j}, T.After(Maybe.map(&2, Mm.Buffers, Me.St, ms => Me.St{vz, ms}, _), ws => ms => T.Code.touches(d, n, 0, 0, ws, ms))})), zs)
  +more = T.Code.touches(d, n, 0, 0, vz, St.After(Con{St.Store{b, j, x}, cs}, bs))
  Wi.both(ta, T.Both(te, Con{T.Touch{True{}, b, j}, more}), zs, seen(a, n, us, vs, cs, bs, zs, r, g, t, sa), Wi.both(te, Con{T.Touch{True{}, b, j}, more}, zs, seen(e, n, us, vs, cs, bs, zs, r, g, t, se), (o, next)))

# a branch, with what comes after it. y: whether the first one runs. ws, ds: how the branch that runs ends
def if.of(+y: Bool, +q: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vz: Xs(), +bz: Mm.Buffers, +x: U32, +zs: Zo.Zones(), +ws: Xs(), +ds: Mm.Buffers, e: {Me.Exp.eval(q, n, vz, bz) == Some{x} : Maybe<&2, U32>}, ey: {U32.is_ne(x, 0) == y : Bool}, s: Zo.Inside(T.Exp.touches(q, n, vz, bz), zs),
  h: Zo.Inside(Bool.pick(T.Touches(), y, T.Code.touches(a, n, 0, 0, vz, bz), T.Code.touches(b, n, 0, 0, vz, bz)), zs), u: {Bool.pick(Maybe<&2, Me.St>, y, Me.Code.run(a, n, 0, 0, vz, bz), Me.Code.run(b, n, 0, 0, vz, bz)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>},
  next: Zo.Inside(T.Code.touches(d, n, 0, 0, ws, ds), zs)) -> Zo.Inside(T.Code.touches(Sh.Code.if{q, a, b, d}, n, 0, 0, vz, bz), zs):
  +ta = T.Code.touches(a, n, 0, 0, vz, bz)
  +tb = T.Code.touches(b, n, 0, 0, vz, bz)
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(q, n, vz, bz), Some{x}, e) :
    Zo.Inside(T.Both(T.Exp.touches(q, n, vz, bz), T.Next(_, +z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), ta, tb), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(z, 0), Me.Code.run(a, n, 0, 0, vz, bz), Me.Code.run(b, n, 0, 0, vz, bz)), us => ms => T.Code.touches(d, n, 0, 0, us, ms))))), zs)
  %Equal.sym(Bool, U32.is_ne(x, 0), y, ey) :
    Zo.Inside(T.Both(T.Exp.touches(q, n, vz, bz), T.Both(Bool.pick(T.Touches(), _, ta, tb), T.After(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vz, bz), Me.Code.run(b, n, 0, 0, vz, bz)), us => ms => T.Code.touches(d, n, 0, 0, us, ms)))), zs)
  %Equal.sym(Maybe<&2, Me.St>, Bool.pick(Maybe<&2, Me.St>, y, Me.Code.run(a, n, 0, 0, vz, bz), Me.Code.run(b, n, 0, 0, vz, bz)), Some{Me.St{ws, ds}}, u) :
    Zo.Inside(T.Both(T.Exp.touches(q, n, vz, bz), T.Both(Bool.pick(T.Touches(), y, ta, tb), T.After(_, us => ms => T.Code.touches(d, n, 0, 0, us, ms)))), zs)
  Wi.both(T.Exp.touches(q, n, vz, bz), T.Both(Bool.pick(T.Touches(), y, ta, tb), T.Code.touches(d, n, 0, 0, ws, ds)), zs, s, Wi.both(Bool.pick(T.Touches(), y, ta, tb), T.Code.touches(d, n, 0, 0, ws, ds), zs, h, next))

# the first branch runs, then d
def in.if.yes(+q: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, +zs: Zo.Zones(), +ws: Xs(), +ds: Mm.Buffers, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs),
  h: {Ro.Ev(q, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}, y: {U32.is_ne(x, 0) == True{} : Bool}, s: Seen(q, n, us, vs, cs, bs, zs), i: In(a, n, us, vs, cs, bs, zs), u: {Me.Code.run(a, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>},
  next: Zo.Inside(T.Code.touches(d, n, 0, 0, ws, ds), zs)) -> In(Sh.Code.if{q, a, b, d}, n, us, vs, cs, bs, zs):
  if.of(True{}, q, a, b, d, n, L.Puts(us, vs), St.After(cs, bs), x, zs, ws, ds, eval(q, n, us, vs, cs, bs, x, r, g, t, h), y, seen(q, n, us, vs, cs, bs, zs, r, g, t, s), i, u, next)

# the second one runs, then d
def in.if.no(+q: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, +zs: Zo.Zones(), +ws: Xs(), +ds: Mm.Buffers, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs),
  h: {Ro.Ev(q, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}, y: {U32.is_ne(x, 0) == False{} : Bool}, s: Seen(q, n, us, vs, cs, bs, zs), i: In(b, n, us, vs, cs, bs, zs), u: {Me.Code.run(b, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>},
  next: Zo.Inside(T.Code.touches(d, n, 0, 0, ws, ds), zs)) -> In(Sh.Code.if{q, a, b, d}, n, us, vs, cs, bs, zs):
  if.of(False{}, q, a, b, d, n, L.Puts(us, vs), St.After(cs, bs), x, zs, ws, ds, eval(q, n, us, vs, cs, bs, x, r, g, t, h), y, seen(q, n, us, vs, cs, bs, zs, r, g, t, s), i, u, next)

# as go.yes: G.When(q, a) when the answer is yes. The run of a needs no end here
def in.yes(+q: Sh.Exp, +a: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, +zs: Zo.Zones(), +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs),
  h: {Ro.Ev(q, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}, y: {U32.is_ne(x, 0) == True{} : Bool}, s: Seen(q, n, us, vs, cs, bs, zs), next: In(a, n, us, vs, cs, bs, zs)) -> In(Sh.Code.if{q, a, Ma.End(), Ma.End()}, n, us, vs, cs, bs, zs):
  +vz = L.Puts(us, vs)
  +bz = St.After(cs, bs)
  +ta = T.Code.touches(a, n, 0, 0, vz, bz)
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(q, n, vz, bz), Some{x}, eval(q, n, us, vs, cs, bs, x, r, g, t, h)) :
    Zo.Inside(T.Both(T.Exp.touches(q, n, vz, bz), T.Next(_, +z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), ta, Nil{}), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(z, 0), Me.Code.run(a, n, 0, 0, vz, bz), Some{Me.St{vz, bz}}), ws => ms => Nil{})))), zs)
  %Equal.sym(Bool, U32.is_ne(x, 0), True{}, y) :
    Zo.Inside(T.Both(T.Exp.touches(q, n, vz, bz), T.Both(Bool.pick(T.Touches(), _, ta, Nil{}), T.After(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vz, bz), Some{Me.St{vz, bz}}), ws => ms => Nil{}))), zs)
  %Equal.sym(T.Touches(), T.After(Me.Code.run(a, n, 0, 0, vz, bz), ws => ms => Nil{}), Nil{}, Wi.nothing(Me.Code.run(a, n, 0, 0, vz, bz))) : Zo.Inside(T.Both(T.Exp.touches(q, n, vz, bz), T.Both(ta, _)), zs)
  Wi.both(T.Exp.touches(q, n, vz, bz), T.Both(ta, Nil{}), zs, seen(q, n, us, vs, cs, bs, zs, r, g, t, s), Wi.both(ta, Nil{}, zs, next, Unit{}))

# as go.no
def in.no(+q: Sh.Exp, +a: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +x: U32, +zs: Zo.Zones(), +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +t: St.There(cs, bs),
  h: {Ro.Ev(q, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}, y: {U32.is_ne(x, 0) == False{} : Bool}, s: Seen(q, n, us, vs, cs, bs, zs)) -> In(Sh.Code.if{q, a, Ma.End(), Ma.End()}, n, us, vs, cs, bs, zs):
  in.if.no(q, a, Ma.End(), Ma.End(), n, us, vs, cs, bs, x, zs, L.Puts(us, vs), St.After(cs, bs), r, g, t, h, y, s, Unit{}, {==}, Unit{})

# as Le.seq: G.Seq(a, d). u is the run of a, so ws and ds are L.Puts(us2, vs) and St.After(cs2, bs) when a runs by the rows, and next is In(d, ..) then
def in.seq(+a: Sh.Code, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +cs: St.Stores(), +bs: Mm.Buffers, +zs: Zo.Zones(), +ws: Xs(), +ds: Mm.Buffers, i: In(a, n, us, vs, cs, bs, zs), u: {Me.Code.run(a, n, 0, 0, L.Puts(us, vs), St.After(cs, bs)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>},
  next: Zo.Inside(T.Code.touches(d, n, 0, 0, ws, ds), zs)) -> In(Sh.Code.if{Ma.K(1), a, Ma.End(), d}, n, us, vs, cs, bs, zs):
  if.of(True{}, Ma.K(1), a, Ma.End(), d, n, L.Puts(us, vs), St.After(cs, bs), 1, zs, ws, ds, {==}, {==}, Unit{}, i, u, next)

# a code that starts with no known variable and no write, as a jump does
def in.start(+c: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +zs: Zo.Zones(), h: In(c, n, Nil{}, vs, Nil{}, bs, zs)) -> Zo.Inside(T.Code.touches(c, n, 0, 0, vs, bs), zs):
  h
