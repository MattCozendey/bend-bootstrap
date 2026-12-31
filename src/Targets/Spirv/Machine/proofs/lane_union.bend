import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../impl.bend as Ma
import ../group.bend as G
import ./together.bend as T
import ./zones.bend as Zo

# What a whole lane touches, from its parts
# =========================================
#
# A lane is the first code, the passes of its loop and the last code. When the first and the last one stay in the zones zs, and each pass does from where the one before it ended, then the lane does. A pass is Touches of
# ./turn_touches.bend. The premise of Stay.law of ../../Build/proofs/lanes_main_stay.bend for one lane, with zs the zones that the deal gives it.

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# D, when it is so
def If(b: Bool, d: Data) -> Data:
  match b:
    case True{}:
      d
    case False{}:
      Unit

def On(x: Maybe<&2, U32>, d: Data) -> Data:
  match x:
    case Some{+y}:
      If(U32.is_ne(y, 0), d)
    case None{}:
      Unit

# D of the state that the run leaves, when it ends
def Then(m: Mst(), P: Vs() -> Mm.Buffers -> Data) -> Data:
  match m:
    case Some{Me.St{+ws, +bs}}:
      P(ws)(bs)
    case None{}:
      Unit

def both(ts: T.Touches(), +us: T.Touches(), +zs: Zo.Zones(), h: Zo.Inside(ts, zs), g: Zo.Inside(us, zs)) -> Zo.Inside(T.Both(ts, us), zs):
  match ts h:
    case Nil{} _:
      g
    case Con{+t, +rest} Tuple{a, r}:
      (a, both(rest, us, zs, r, g))

def after(m: Mst(), -f: Vs() -> Mm.Buffers -> T.Touches(), -P: Vs() -> Mm.Buffers -> Data, +zs: Zo.Zones(), h: Then(m, P), go: @+ws: Vs() -> @+bs: Mm.Buffers -> P(ws)(bs) -> Zo.Inside(f(ws)(bs), zs)) -> Zo.Inside(T.After(m, f), zs):
  match m h:
    case Some{Me.St{+ws, +bs}} x:
      go(ws)(bs)(x)
    case None{} _:
      Unit{}

# The passes
# ----------

# each of at most k passes of b, from the variables vs and the buffers m on, as long as the lane runs
def Each(k: Nat, +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones()) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      On(Me.At(U32, vs, Ma.Run(), 0), K.P2(Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs), Then(Me.Code.run(b, n, 0, 0, vs, m), ws => bs => Each(p, b, n, ws, bs, zs))))

def pick(b: Bool, +ts: T.Touches(), -d: Data, +zs: Zo.Zones(), h: If(b, d), go: d -> Zo.Inside(ts, zs)) -> Zo.Inside(Bool.pick(T.Touches(), b, ts, Nil{}), zs):
  match b h:
    case True{} x:
      go(x)
    case False{} _:
      Unit{}

def next(x: Maybe<&2, U32>, +ts: T.Touches(), -d: Data, +zs: Zo.Zones(), h: On(x, d), go: d -> Zo.Inside(ts, zs)) -> Zo.Inside(T.Next(x, y => Bool.pick(T.Touches(), U32.is_ne(y, 0), ts, Nil{})), zs):
  match x h:
    case Some{+y} g:
      pick(U32.is_ne(y, 0), ts, d, zs, g, go)
    case None{} _:
      Unit{}

def pass(+p: Nat, +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones(), h: K.P2(Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs), Then(Me.Code.run(b, n, 0, 0, vs, m), ws => bs => Each(p, b, n, ws, bs, zs))),
  go: @+ws: Vs() -> @+bs: Mm.Buffers -> Each(p, b, n, ws, bs, zs) -> Zo.Inside(T.Loop.touches(p, Ma.V(Ma.Run()), b, n, ws, bs), zs)) -> Zo.Inside(T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => bs => T.Loop.touches(p, Ma.V(Ma.Run()), b, n, ws, bs))), zs):
  (a, c) = h
  both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => bs => T.Loop.touches(p, Ma.V(Ma.Run()), b, n, ws, bs)), zs, a,
    after(Me.Code.run(b, n, 0, 0, vs, m), ws => bs => T.Loop.touches(p, Ma.V(Ma.Run()), b, n, ws, bs), ws => bs => Each(p, b, n, ws, bs, zs), zs, c, go))

# LEMMA: then so does the loop
def loop(k: Nat, +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones(), h: Each(k, b, n, vs, m, zs)) -> Zo.Inside(T.Loop.touches(k, Ma.V(Ma.Run()), b, n, vs, m), zs):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p g:
      next(Me.At(U32, vs, Ma.Run(), 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => bs => T.Loop.touches(p, Ma.V(Ma.Run()), b, n, ws, bs))),
        K.P2(Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs), Then(Me.Code.run(b, n, 0, 0, vs, m), ws => bs => Each(p, b, n, ws, bs, zs))), zs, g, x => pass(p, b, n, vs, m, zs, x, +ws => +bs => y => loop(p, b, n, ws, bs, zs, y)))

# The lane
# --------

# a: the first code, b: a pass, c: the last code
def Parts(+a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +vs: Vs(), +k: Nat, +n: U32, +m: Mm.Buffers, +zs: Zo.Zones()) -> Data:
  +x = Me.Code.run(a, n, 0, 0, vs, m)
  K.P2(Zo.Inside(T.Code.touches(a, n, 0, 0, vs, m), zs), K.P2(Then(x, ws => bs => Each(k, b, n, ws, bs, zs)), Then(Me.St.then(x, ws => bs => Lo.Loop.run(k, Ma.V(Ma.Run()), b, n, ws, bs)), ws => bs => Zo.Inside(T.Code.touches(c, n, 0, 0, ws, bs), zs))))

def whole(+w: U32, +a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +vs: Vs(), +k: Nat, +n: U32, +m: Mm.Buffers, +zs: Zo.Zones(), h: Parts(a, b, c, vs, k, n, m, zs)) -> Zo.Inside(T.Touched(Sh.Shader{w, a, Ma.V(Ma.Run()), b, c}, vs, k, n, m), zs):
  (f, (g, e)) = h
  +x = Me.Code.run(a, n, 0, 0, vs, m)
  +l = Me.St.then(x, ws => bs => Lo.Loop.run(k, Ma.V(Ma.Run()), b, n, ws, bs))
  both(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(x, ws => bs => T.Loop.touches(k, Ma.V(Ma.Run()), b, n, ws, bs)), T.After(l, ws => bs => T.Code.touches(c, n, 0, 0, ws, bs))), zs, f,
    both(T.After(x, ws => bs => T.Loop.touches(k, Ma.V(Ma.Run()), b, n, ws, bs)), T.After(l, ws => bs => T.Code.touches(c, n, 0, 0, ws, bs)), zs,
      after(x, ws => bs => T.Loop.touches(k, Ma.V(Ma.Run()), b, n, ws, bs), ws => bs => Each(k, b, n, ws, bs, zs), zs, g, +ws => +bs => y => loop(k, b, n, ws, bs, zs, y)),
      after(l, ws => bs => T.Code.touches(c, n, 0, 0, ws, bs), ws => bs => Zo.Inside(T.Code.touches(c, n, 0, 0, ws, bs), zs), zs, e, +ws => +bs => y => y)))

# LEMMA: a lane of the group shader stays in zs, when its first code, each of its passes, and its last code do
def Begin() -> Sh.Code:
  G.Group.wide(Ma.Let(G.Me(), Sh.Exp.lane{}, Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Ma.Let(G.Turns(), Sh.Exp.at{0, G.K(2)}, G.Group.slice(G.Group.start())))))

def End() -> Sh.Code:
  G.When(Ma.Lt(Sh.Exp.lane{}, G.Width()), G.Group.slice(G.Group.end()))

def lane(+vs: Vs(), +k: Nat, +n: U32, +m: Mm.Buffers, +zs: Zo.Zones(), h: Parts(Begin(), G.Group.slice(G.Group.pass()), End(), vs, k, n, m, zs)) -> Zo.Inside(T.Touched(G.Group.shader(), vs, k, n, m), zs):
  whole(G.Vars(), Begin(), G.Group.slice(G.Group.pass()), End(), vs, k, n, m, zs, h)
