import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ./together.bend as T
import ./zones.bend as Zo

# Turn by turn
# ============
#
# What a whole shader touches is in the zones zs when it is so for each turn of its loop. A proof goes over the turns with these rules, and says of each one only what holds before it.

def inside(xs: T.Touches(), +ys: T.Touches(), +zs: Zo.Zones(), h: Zo.Inside(xs, zs), g: Zo.Inside(ys, zs)) -> Zo.Inside(T.Both(xs, ys), zs):
  match xs h:
    case Nil{} _:
      g
    case Con{+t, rest} Tuple{a, b}:
      (a, inside(rest, ys, zs, b, g))

def next(-m: Maybe<&2, U32>, -f: U32 -> T.Touches(), +x: U32, +zs: Zo.Zones(), e: {m == Some{x} : Maybe<&2, U32>}, h: Zo.Inside(f(x), zs)) -> Zo.Inside(T.Next(m, f), zs):
  %Equal.sym(Maybe<&2, U32>, m, Some{x}, e) : Zo.Inside(T.Next(_, f), zs)
  h

def after(-m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +ws: List<&2, U32>, +ds: Mm.Buffers, +zs: Zo.Zones(), e: {m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, h: Zo.Inside(f(ws)(ds), zs)) -> Zo.Inside(T.After(m, f), zs):
  %Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, ds}}, e) : Zo.Inside(T.After(_, f), zs)
  h

# the loop ends here
def stop(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +zs: Zo.Zones(), +e: {Me.Exp.eval(t, n, vs, m) == Some{0} : Maybe<&2, U32>}, h: Zo.Inside(T.Exp.touches(t, n, vs, m), zs)) -> Zo.Inside(T.Loop.touches(k, t, b, n, vs, m), zs):
  match k:
    case 0n:
      h
    case 1n++p:
      inside(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{})), zs, h, next(Me.Exp.eval(t, n, vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{}), 0, zs, e, Unit{}))

def on(b: Bool, -xs: T.Touches(), -zs: Zo.Zones(), e: {b == True{} : Bool}, h: Zo.Inside(xs, zs)) -> Zo.Inside(Bool.pick(T.Touches(), b, xs, Nil{}), zs):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

# one turn more: it takes vs, m to ws, ds
def turn(+p: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +x: U32, +zs: Zo.Zones(), +e: {Me.Exp.eval(t, n, vs, m) == Some{x} : Maybe<&2, U32>}, +o: {U32.is_ne(x, 0) == True{} : Bool},
  +r: {Me.Code.run(b, n, 0, 0, vs, m) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, h: Zo.Inside(T.Exp.touches(t, n, vs, m), zs), g: Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs), more: Zo.Inside(T.Loop.touches(p, t, b, n, ws, ds), zs)) ->
  Zo.Inside(T.Loop.touches(1n+p, t, b, n, vs, m), zs):
  inside(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{})), zs, h, next(Me.Exp.eval(t, n, vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{}), x, zs, e,
    on(U32.is_ne(x, 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), zs, o,
      inside(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds)), zs, g, after(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds), ws, ds, zs, r, more)))))

# the first code, the loop, and the last code: a takes vs, m to ws, ds, and the loop takes these to us, cs
def shader(+vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +us: List<&2, U32>, +cs: Mm.Buffers, +zs: Zo.Zones(),
  +r1: {Me.Code.run(a, n, 0, 0, vs, m) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +r2: {Lo.Loop.run(k, t, b, n, ws, ds) == Some{Me.St{us, cs}} : Maybe<&2, Me.St>},
  h: Zo.Inside(T.Code.touches(a, n, 0, 0, vs, m), zs), g: Zo.Inside(T.Loop.touches(k, t, b, n, ws, ds), zs), i: Zo.Inside(T.Code.touches(c, n, 0, 0, us, cs), zs)) -> Zo.Inside(T.Touched(Sh.Shader{vars, a, t, b, c}, vs, k, n, m), zs):
  inside(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs))), zs, h, inside(T.After(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs)), zs, after(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs), ws, ds, zs, r1, g),
    after(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs), us, cs, zs, (%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(a, n, 0, 0, vs, m), Some{Me.St{ws, ds}}, r1) : {Me.St.then(_, ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)) == Some{Me.St{us, cs}} : Maybe<&2, Me.St>}; r2), i)))
