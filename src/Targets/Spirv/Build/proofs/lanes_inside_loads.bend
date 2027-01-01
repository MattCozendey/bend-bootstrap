# A code with no store
# ====================
#
# LEMMA code: a code that has no store only loads, so a helper stores nothing in the first word of the memory (First.all of ./lanes_inside_owned.bend). LEMMA head: so the head of a turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/ks.bend as Ks
import ./lanes_inside_owned.bend as Ow

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Loads(c: Sh.Code) -> Data:
  match c:
    case Sh.Code.end{}:
      Unit
    case Sh.Code.set{_, _, d}:
      Loads(d)
    case Sh.Code.if{_, a, b, d}:
      Gc.And(Loads(a), Gc.And(Loads(b), Loads(d)))
    case _:
      Empty

def both(a: T.Touches(), +b: T.Touches(), x: Ow.First.all(a), y: Ow.First.all(b)) -> Ow.First.all(T.Both(a, b)):
  match a x:
    case Nil{} _:
      y
    case Con{+t, +rest} Tuple{p, q}:
      (p, both(rest, b, q, y))

def at(x: Mu(), +b: U32) -> Ow.First.all(T.Next(x, j => [T.Touch{False{}, b, j}])):
  match x:
    case None{}:
      Unit{}
    case Some{_}:
      (Unit{}, Unit{})

def exp(e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> Ow.First.all(T.Exp.touches(e, n, vs, m)):
  match e:
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.at{+b, +i}:
      both(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), exp(i, n, vs, m), at(Me.Exp.eval(i, n, vs, m), b))
    case Sh.Exp.op{_, +x, +y}:
      both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), exp(x, n, vs, m), exp(y, n, vs, m))
    case Sh.Exp.ones{+x}:
      exp(x, n, vs, m)
    case Sh.Exp.pick{+c, +x, +y}:
      both(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), exp(c, n, vs, m), both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), exp(x, n, vs, m), exp(y, n, vs, m)))
    case Sh.Exp.lane{}:
      Unit{}

def next(x: Mu(), -f: U32 -> T.Touches(), g: @+y: U32 -> Ow.First.all(f(y))) -> Ow.First.all(T.Next(x, f)):
  match x:
    case None{}:
      Unit{}
    case Some{+y}:
      g(y)

def after(x: Maybe<&2, Me.St>, -f: Vs() -> Mm.Buffers -> T.Touches(), g: @+ws: Vs() -> @+cs: Mm.Buffers -> Ow.First.all(f(ws)(cs))) -> Ow.First.all(T.After(x, f)):
  match x:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +cs}}:
      g(ws)(cs)

def pick(b: Bool, +x: T.Touches(), +y: T.Touches(), p: Ow.First.all(x), q: Ow.First.all(y)) -> Ow.First.all(Bool.pick(T.Touches(), b, x, y)):
  match b:
    case True{}:
      p
    case False{}:
      q

# LEMMA
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, h: Loads(c)) -> Ow.First.all(T.Code.touches(c, n, k, i, vs, m)):
  match c h:
    case Sh.Code.end{} _:
      Unit{}
    case Sh.Code.set{+v, +e, +d} +h:
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), exp(e, n, vs, m),
        next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), +y => code(d, n, k, i, Me.With(U32, vs, v, 0, y), m, h)))
    case Sh.Code.if{+t, +a, +b, +d} Tuple{+ha, Tuple{+hb, +hd}}:
      both(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), exp(t, n, vs, m),
        next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))),
          +x => both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)),
            pick(U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), code(a, n, k, i, vs, m, ha), code(b, n, k, i, vs, m, hb)),
            after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), +ws => +cs => code(d, n, k, i, ws, cs, hd)))))
    case Sh.Code.put{_, _, _, _} h:
      Empty.absurd(Ow.First.all(T.Code.touches(c, n, k, i, vs, m)), h)
    case Sh.Code.switch{_, _, _} h:
      Empty.absurd(Ow.First.all(T.Code.touches(c, n, k, i, vs, m)), h)
    case Sh.Code.case{_, _} h:
      Empty.absurd(Ow.First.all(T.Code.touches(c, n, k, i, vs, m)), h)

def all(l: Nat, +ts: T.Touches(), h: Ow.First.all(ts)) -> Ow.Firsts(l, ts):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      h

def head.loads() -> Loads(Ks.Turn.head()):
  (Unit{}, ((Unit{}, (Unit{}, Unit{})), (Unit{}, ((Unit{}, (Unit{}, Unit{})), Unit{}))))

# LEMMA
def head(+l: Nat, +vs: Vs(), +m: Mm.Buffers) -> Ow.Firsts(l, T.Code.touches(Ks.Turn.head(), 0, 0, 0, vs, m)):
  all(l, T.Code.touches(Ks.Turn.head(), 0, 0, 0, vs, m), code(Ks.Turn.head(), 0, 0, 0, vs, m, head.loads()))
