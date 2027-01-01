# A code that puts no word leaves the buffers
# -------------------------------------------

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ./lanes_lane.bend as L

def Vs() -> Data:
  List<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def None.puts(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      None.puts(d)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, a, b, d}:
      None.puts(a) && (None.puts(b) && None.puts(d))
    case Sh.Code.switch{_, cs, d}:
      None.puts(cs) && None.puts(d)
    case Sh.Code.case{a, rest}:
      None.puts(a) && None.puts(rest)

def Yes(+b: Bool) -> Data:
  {b == True{} : Bool}

# what the end y has
def Ends(m: Ms(), +bs: Mm.Buffers) -> Data:
  match m:
    case None{}:
      Unit
    case Some{y}:
      {C.St.bs(y) == bs : Mm.Buffers}

def bind(m: Maybe<&2, U32>, -f: U32 -> Ms(), +bs: Mm.Buffers, k: @+x: U32 -> Ends(f(x), bs)) -> Ends(Maybe.bind(&2, U32, Me.St, m, f), bs):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)

def then(m: Ms(), -f: Vs() -> Mm.Buffers -> Ms(), +bs: Mm.Buffers, h: Ends(m, bs), k: @+ws: Vs() -> Ends(f(ws)(bs), bs)) -> Ends(Me.St.then(m, f), bs):
  match m h:
    case None{} _:
      Unit{}
    case Some{Me.St{+ws, +cs}} +e:
      %Equal.sym(Mm.Buffers, cs, bs, e) : Ends(f(ws)(_), bs)
      k(ws)

def pick(b: Bool, +x: Ms(), +y: Ms(), +bs: Mm.Buffers, h: Ends(x, bs), g: Ends(y, bs)) -> Ends(Bool.pick(Ms(), b, x, y), bs):
  match b:
    case True{}:
      h
    case False{}:
      g

def run(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ok: Yes(None.puts(c))) -> Ends(Me.Code.run(c, n, k, i, vs, bs), bs):
  match c ok:
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.set{+v, +e, +d} +ok:
      bind(Me.Exp.eval(e, n, vs, bs), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), bs), bs, +x => run(d, n, k, i, Me.With(U32, vs, v, 0, x), bs, ok))
    case Sh.Code.put{+b, +j, +e, +d} ok:
      K.ff(Ends(Me.Code.run(Sh.Code.put{b, j, e, d}, n, k, i, vs, bs), bs), ok)
    case Sh.Code.if{+t, +a, +b, +d} +ok:
      +o2 = {K.and.r(None.puts(a), None.puts(b) && None.puts(d), ok) : Yes(None.puts(b) && None.puts(d))}
      bind(Me.Exp.eval(t, n, vs, bs), x => Me.St.then(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), bs,
        +x => then(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), bs,
          pick(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs), bs, run(a, n, k, i, vs, bs, K.and.l(None.puts(a), None.puts(b) && None.puts(d), ok)), run(b, n, k, i, vs, bs, K.and.l(None.puts(b), None.puts(d), o2))), +ws => run(d, n, k, i, ws, bs, K.and.r(None.puts(b), None.puts(d), o2))))
    case Sh.Code.switch{+e, +cs, +d} +ok:
      bind(Me.Exp.eval(e, n, vs, bs), x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, bs), ws => ds => Me.Code.run(d, n, k, i, ws, ds)), bs,
        +x => then(Me.Code.run(cs, n, x, 0, vs, bs), ws => ds => Me.Code.run(d, n, k, i, ws, ds), bs, run(cs, n, x, 0, vs, bs, K.and.l(None.puts(cs), None.puts(d), ok)), +ws => run(d, n, k, i, ws, bs, K.and.r(None.puts(cs), None.puts(d), ok))))
    case Sh.Code.case{+a, +rest} +ok:
      pick(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(rest, n, k, U32.inc(i), vs, bs), bs, run(a, n, k, i, vs, bs, K.and.l(None.puts(a), None.puts(rest), ok)), run(rest, n, k, U32.inc(i), vs, bs, K.and.r(None.puts(a), None.puts(rest), ok)))

# LEMMA. y: behind the code c, on the slice of the lane n
def does(+c: Sh.Code, +n: U32, +x: Me.St, +y: Me.St, +ok: Yes(None.puts(G.Group.slice(c))), e: {L.Does(c, n, x) == Some{y} : Ms()}) -> {C.St.bs(y) == C.St.bs(x) : Mm.Buffers}:
  match x:
    case Me.St{+vs, +bs}:
      %e : Ends(_, bs)
      run(G.Group.slice(c), n, 0, 0, vs, bs, ok)

def from.of(m: Ms(), +x: Me.St, h: Ends(m, C.St.bs(x))) -> {C.St.bs(L.From(m, x)) == C.St.bs(x) : Mm.Buffers}:
  match m h:
    case None{} _:
      {==}
    case Some{+y} h:
      h

# LEMMA. Also where the code does not run
def from(+c: Sh.Code, +n: U32, +x: Me.St, +ok: Yes(None.puts(G.Group.slice(c)))) -> {C.St.bs(L.From(L.Does(c, n, x), x)) == C.St.bs(x) : Mm.Buffers}:
  from.of(L.Does(c, n, x), x, run(G.Group.slice(c), n, 0, 0, C.St.vs(x), C.St.bs(x), ok))
