import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./together.bend as T
import ./zones.bend as Zo
import ./lets.bend as L
import ./places.bend as P
import ./search.bend as S
import ./banks_text.bend as Bt
import ./banks_peers.bend as Pe
import ./width_touched.bend as Wi

# What a lane that takes part touches before the code of its slice begins
# =======================================================================
#
# The size of a slice, the clock of its peers, which is a link of its own, and the word 2 of control, which has the turns and which nobody writes.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Xs() -> Data:
  List<&2, U32>

# Sets that read nothing
# ----------------------

def Dry(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{_, x, y}:
      Dry(x) && Dry(y)
    case Sh.Exp.ones{x}:
      Dry(x)
    case Sh.Exp.pick{c, x, y}:
      Dry(c) && (Dry(x) && Dry(y))
    case _:
      True{}

def dry(e: Sh.Exp, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +zs: Zo.Zones(), +h: Yes(Dry(e))) -> Zo.Inside(T.Exp.touches(e, n, vs, bs), zs):
  match e:
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}
    case Sh.Exp.at{_, _}:
      K.ff(Zo.Inside(T.Exp.touches(e, n, vs, bs), zs), h)
    case Sh.Exp.op{_, +x, +y}:
      Wi.both(T.Exp.touches(x, n, vs, bs), T.Exp.touches(y, n, vs, bs), zs, dry(x, n, vs, bs, zs, K.and.l(Dry(x), Dry(y), h)), dry(y, n, vs, bs, zs, K.and.r(Dry(x), Dry(y), h)))
    case Sh.Exp.ones{+x}:
      dry(x, n, vs, bs, zs, h)
    case Sh.Exp.pick{+c, +x, +y}:
      +h2 = K.and.r(Dry(c), Dry(x) && Dry(y), h)
      Wi.both(T.Exp.touches(c, n, vs, bs), T.Both(T.Exp.touches(x, n, vs, bs), T.Exp.touches(y, n, vs, bs)), zs, dry(c, n, vs, bs, zs, K.and.l(Dry(c), Dry(x) && Dry(y), h)),
        Wi.both(T.Exp.touches(x, n, vs, bs), T.Exp.touches(y, n, vs, bs), zs, dry(x, n, vs, bs, zs, K.and.l(Dry(x), Dry(y), h2)), dry(y, n, vs, bs, zs, K.and.r(Dry(x), Dry(y), h2))))

# the code after its first sets that read nothing
def Peel(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.set{+u, +e, +d}:
      Bool.pick(Sh.Code, Dry(e), Peel(d), Sh.Code.set{u, e, d})
    case x:
      x

def next(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), +zs: Zo.Zones(), h: @+x: U32 -> Zo.Inside(f(x), zs)) -> Zo.Inside(T.Next(m, f), zs):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      h(x)

def After(+c: Sh.Code, +n: U32, +bs: Mm.Buffers, +zs: Zo.Zones()) -> Type:
  @+ws: Xs() -> Zo.Inside(T.Code.touches(c, n, 0, 0, ws, bs), zs)

def peel.if(b: Bool, +u: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +zs: Zo.Zones(), +eb: {Dry(e) == b : Bool}, h: After(Bool.pick(Sh.Code, b, Peel(d), Sh.Code.set{u, e, d}), n, bs, zs), go: @+ws: Xs() -> After(Peel(d), n, bs, zs) -> Zo.Inside(T.Code.touches(d, n, 0, 0, ws, bs), zs)) ->
  Zo.Inside(T.Code.touches(Sh.Code.set{u, e, d}, n, 0, 0, vs, bs), zs):
  match b:
    case True{}:
      Wi.both(T.Exp.touches(e, n, vs, bs), T.Next(Me.Exp.eval(e, n, vs, bs), x => T.Code.touches(d, n, 0, 0, Me.With(U32, vs, u, 0, x), bs)), zs, dry(e, n, vs, bs, zs, eb),
        next(Me.Exp.eval(e, n, vs, bs), x => T.Code.touches(d, n, 0, 0, Me.With(U32, vs, u, 0, x), bs), zs, x => go(Me.With(U32, vs, u, 0, x))(h)))
    case False{}:
      h(vs)

def peel(c: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +zs: Zo.Zones(), h: After(Peel(c), n, bs, zs)) -> Zo.Inside(T.Code.touches(c, n, 0, 0, vs, bs), zs):
  match c:
    case Sh.Code.set{+u, +e, +d}:
      peel.if(Dry(e), u, e, d, n, vs, bs, zs, {==}, h, ws => k => peel(d, n, ws, bs, zs, k))
    case Sh.Code.end{}:
      h(vs)
    case Sh.Code.put{+b, +i, +e, +d}:
      h(vs)
    case Sh.Code.if{+t, +a, +b, +d}:
      h(vs)
    case Sh.Code.switch{+e, +a, +d}:
      h(vs)
    case Sh.Code.case{+a, +d}:
      h(vs)

# The clock
# ---------

def clock(+l: Nat, +two: Nat, +ws: Xs(), +bs: Mm.Buffers, +sl: S.Small(l), +got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {Me.Exp.eval(Bt.Clock(), Gr.U(l), ws, bs) == Some{P.At(l, two, 23n)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Bt.Clock(), Gr.U(l), ws, bs), Pe.Clock.of(Me.Read(bs, 3, 4), Gr.U(l)), Some{P.At(l, two, 23n)}, {==},
    Equal.trans(Maybe<&2, U32>, Pe.Clock.of(Me.Read(bs, 3, 4), Gr.U(l)), L.Ev(Bt.Clock(), Gr.U(l), Nil{}, ws, bs), Some{P.At(l, two, 23n)}, {==}, Pe.clock(l, two, Nil{}, ws, bs, sl, got)))

def Clocked(+zs: Zo.Zones(), +l: Nat, +two: Nat, +w: Bool) -> Data:
  Yes(Zo.Zones.have(zs, T.Touch{w, 0, P.At(l, two, 23n)}))

def at.word(m: Maybe<&2, U32>, +w: Bool, +a: U32, +zs: Zo.Zones(), e: {m == Some{a} : Maybe<&2, U32>}, +h: Yes(Zo.Zones.have(zs, T.Touch{w, 0, a}))) -> Zo.Inside(T.Next(m, j => [T.Touch{w, 0, j}]), zs):
  %Equal.sym(Maybe<&2, U32>, m, Some{a}, e) : Zo.Inside(T.Next(_, j => [T.Touch{w, 0, j}]), zs)
  (h, Unit{})

def wrote(m: Maybe<&2, Mm.Buffers>, +ws: Xs()) -> {T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, m), us => cs => Nil{}) == Nil{} : T.Touches()}:
  match m:
    case None{}:
      {==}
    case Some{cs}:
      {==}

def put.of(m: Maybe<&2, U32>, +a: U32, +e: Sh.Exp, +n: U32, +ws: Xs(), +bs: Mm.Buffers, +zs: Zo.Zones(), q: {m == Some{a} : Maybe<&2, U32>}, +h: Yes(Zo.Zones.have(zs, T.Touch{True{}, 0, a}))) ->
  Zo.Inside(T.Next(m, +j => Con{T.Touch{True{}, 0, j}, T.Next(Me.Exp.eval(e, n, ws, bs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(bs, 0, j, x)), us => cs => Nil{}))}), zs):
  %Equal.sym(Maybe<&2, U32>, m, Some{a}, q) : Zo.Inside(T.Next(_, +j => Con{T.Touch{True{}, 0, j}, T.Next(Me.Exp.eval(e, n, ws, bs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(bs, 0, j, x)), us => cs => Nil{}))}), zs)
  (h, next(Me.Exp.eval(e, n, ws, bs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(bs, 0, a, x)), us => cs => Nil{}), zs,
    x => (%Equal.sym(T.Touches(), T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(bs, 0, a, x)), us => cs => Nil{}), Nil{}, wrote(Me.Write(bs, 0, a, x), ws)) : Zo.Inside(_, zs); Unit{})))

def clock.put(+l: Nat, +two: Nat, +ws: Xs(), +bs: Mm.Buffers, +zs: Zo.Zones(), +e: Sh.Exp, +he: Yes(Dry(e)), +sl: S.Small(l), +got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +z: Wi.Has(zs), +w: Clocked(zs, l, two, True{})) ->
  Zo.Inside(T.Code.touches(Ma.Put(0, Bt.Clock(), e, Ma.End()), Gr.U(l), 0, 0, ws, bs), zs):
  +n = Gr.U(l)
  (z, (z, Wi.both(T.Exp.touches(e, n, ws, bs), T.Next(Me.Exp.eval(Bt.Clock(), n, ws, bs), +j => Con{T.Touch{True{}, 0, j}, T.Next(Me.Exp.eval(e, n, ws, bs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(bs, 0, j, x)), us => cs => Nil{}))}), zs,
    dry(e, n, ws, bs, zs, he), put.of(Me.Exp.eval(Bt.Clock(), n, ws, bs), P.At(l, two, 23n), e, n, ws, bs, zs, clock(l, two, ws, bs, sl, got), w))))

# the clock is read, and then written
def clock.code(+l: Nat, +two: Nat, +ws: Xs(), +bs: Mm.Buffers, +zs: Zo.Zones(), +e: Sh.Exp, +he: Yes(Dry(e)), +sl: S.Small(l), +got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +z: Wi.Has(zs), +r: Clocked(zs, l, two, False{}), +w: Clocked(zs, l, two, True{})) ->
  Zo.Inside(T.Code.touches(Ma.Let(30, Sh.Exp.at{0, Bt.Clock()}, Ma.Put(0, Bt.Clock(), e, Ma.End())), Gr.U(l), 0, 0, ws, bs), zs):
  +n = Gr.U(l)
  +c = Bt.Clock()
  Wi.both(T.Exp.touches(Sh.Exp.at{0, c}, n, ws, bs), T.Next(Me.Exp.eval(Sh.Exp.at{0, c}, n, ws, bs), x => T.Code.touches(Ma.Put(0, c, e, Ma.End()), n, 0, 0, Me.With(U32, ws, 30, 0, x), bs)), zs,
    (z, (z, at.word(Me.Exp.eval(c, n, ws, bs), False{}, P.At(l, two, 23n), zs, clock(l, two, ws, bs, sl, got), r))),
    next(Me.Exp.eval(Sh.Exp.at{0, c}, n, ws, bs), x => T.Code.touches(Ma.Put(0, c, e, Ma.End()), n, 0, 0, Me.With(U32, ws, 30, 0, x), bs), zs, x =>
      clock.put(l, two, Me.With(U32, ws, 30, 0, x), bs, zs, e, he, sl, got, z, w)))

# LAW: the peers of a lane take only the word of its own clock
def peers(+l: Nat, +two: Nat, +vs: Xs(), +bs: Mm.Buffers, +zs: Zo.Zones(), +sl: S.Small(l), +got: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +z: Wi.Has(zs), +r: Clocked(zs, l, two, False{}), +w: Clocked(zs, l, two, True{})) ->
  Zo.Inside(T.Code.touches(Pr.Peer.begin(G.Width(), Bt.Clock(), Ma.End()), Gr.U(l), 0, 0, vs, bs), zs):
  peel(Pr.Peer.begin(G.Width(), Bt.Clock(), Ma.End()), Gr.U(l), vs, bs, zs, +ws => clock.code(l, two, ws, bs, zs, Pe.Advance(), {==}, sl, got, z, r, w))
