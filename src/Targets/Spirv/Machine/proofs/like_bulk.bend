import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ../impl.bend as Ma
import ./together.bend as T
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./like_flow.bend as Lf
import ./like_same.bend as Sa

# A turn with the cells in two memories that are the same for it
# ==============================================================
#
# As ./like_turn.bend, for the code of the turn of many lanes. It asks for nothing, so the text has no more to say than that it writes only the first three buffers

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def clear(q: Unit, i: U32, e: Sh.Exp) -> Unit:
  Unit{}

def meet(q: Unit, r: Unit) -> Unit:
  Unit{}

def When(b: Bool) -> Maybe<&2, Unit>:
  match b:
    case True{}:
      Some{Unit{}}
    case False{}:
      None{}

def puts(q: Unit, +b: U32, y: Sh.Exp, e: Sh.Exp, d: Sh.Code) -> Maybe<&2, Unit>:
  When(Sa.Three(b))

def when(b: Bool, +q: Unit, h: {When(b) == Some{q} : Maybe<&2, Unit>}) -> Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Unit, Yes(False{}), q, h)

def Rel(r: Sa.Run, +q: Unit, +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Sa.Same(r, m, u)

def reads(+r: Sa.Run, +q: Unit, +vs: List<&2, U32>, +b: U32, +i: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(r, q, vs, m, u), lo: Yes(Lf.Four(b)), g: St.In(T.Touch{False{}, b, i}, Sa.Run.ts(r)), h: Lf.Got(m, b, i, y)) -> Lf.Got(u, b, i, y):
  Sa.reads(r, b, i, y, m, u, a, lo, g, h)

def sets(+r: Sa.Run, +q: Unit, +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +e: Sh.Exp, +n: U32, h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}, a: Rel(r, q, vs, m, u)) -> Rel(r, clear(q, i, e), Me.With(U32, vs, i, 0, x), m, u):
  a

def one(+r: Sa.Run, +q: Unit, +q2: Unit, +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(r, q, vs, m, u)) -> Rel(r, meet(q, q2), vs, m, u):
  a

def other(+r: Sa.Run, +q: Unit, +q2: Unit, +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(r, q2, vs, m, u)) -> Rel(r, meet(q, q2), vs, m, u):
  a

def writes(+r: Sa.Run, +q: Unit, +q2: Unit, +w: Lf.Put.at, +u: Mm.Buffers, a: Rel(r, q, Lf.Put.vs(w), Lf.Put.m(w), u), +f: {puts(q, Lf.Put.b(w), Lf.Put.y(w), Lf.Put.e(w), Lf.Put.d(w)) == Some{q2} : Maybe<&2, Unit>}, ok: Lf.Put.ok(w, Sa.Run.ts(r))) ->
  Sigma<&2, &2, Mm.Buffers, u2 => K.P2({Me.Write(u, Lf.Put.b(w), Lf.Put.v(w), Lf.Put.x(w)) == Some{u2} : Maybe<&2, Mm.Buffers>}, Rel(r, q2, Lf.Put.vs(w), Lf.Put.z(w), u2))>:
  match w:
    case Lf.Put.at{+b, +yy, +e, +d, +n, +kk, +i, +vs, +v, +x, +m, +z}:
      (_, g1) = ok
      (_, g2) = g1
      (_, g3) = g2
      (_, g4) = g3
      (_, h) = g4
      Sa.writes(r, b, v, x, m, u, z, a, when(Sa.Three(b), q2, f), h)

def turn.flow() -> {Lf.Flow(~Unit, ~clear, ~puts, ~meet, G.Group.turn(), Unit{}) == Some{Unit{}} : Maybe<&2, Unit>}:
  {==}

def turn.low() -> Yes(Lf.Code.low(G.Group.turn())):
  {==}

# LEMMA
def turn(+r: Sa.Run, +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Me.Code.run(G.Group.turn(), 0, 0, 0, vs, m) == Some{s} : Maybe<&2, Me.St>}, t: Xt.Subs(T.Code.touches(G.Group.turn(), 0, 0, 0, vs, m), Sa.Run.ts(r)), a: Sa.Same(r, m, u)) ->
  Lf.Out(~Sa.Run, ~Unit, ~Rel, r, Unit{}, Me.Code.run(G.Group.turn(), 0, 0, 0, vs, u), T.Code.touches(G.Group.turn(), 0, 0, 0, vs, u), T.Code.touches(G.Group.turn(), 0, 0, 0, vs, m), s):
  Lf.code(~Sa.Run, ~Unit, ~Rel, ~Sa.Run.ts, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~other, ~writes, r, G.Group.turn(), Unit{}, Unit{}, 0, 0, 0, vs, m, u, s, h, turn.flow(), turn.low(), t, a)

# A turn of the first module too, when nothing has to be said of the words that it writes: u may be other buffers of the model
def plain.flow() -> {Lf.Flow(~Unit, ~clear, ~puts, ~meet, Ma.Turn(), Unit{}) == Some{Unit{}} : Maybe<&2, Unit>}:
  {==}

def plain.low() -> Yes(Lf.Code.low(Ma.Turn())):
  {==}

def plain(+r: Sa.Run, +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m) == Some{s} : Maybe<&2, Me.St>}, t: Xt.Subs(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), Sa.Run.ts(r)), a: Sa.Same(r, m, u)) ->
  Lf.Out(~Sa.Run, ~Unit, ~Rel, r, Unit{}, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), s):
  Lf.code(~Sa.Run, ~Unit, ~Rel, ~Sa.Run.ts, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~other, ~writes, r, Ma.Turn(), Unit{}, Unit{}, 0, 0, 0, vs, m, u, s, h, plain.flow(), plain.low(), t, a)
