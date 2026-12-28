import Base
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma

# Runs of the machine's code
# ==========================
#
# P is what is to be shown of the end of a run. Each step says that it holds when it holds after the first
# statement. The lane has the number 0; k and i are those of a chain of cases, which only a case looks at.

def End() -> Data:
  Maybe<&2, Me.St>

def Run(c: Sh.Code, k: U32, i: U32, vs: List<&2, U32>, m: Mm.Buffers) -> End():
  Me.Code.run(c, 0, k, i, vs, m)

def Is(e: Sh.Exp, vs: List<&2, U32>, m: Mm.Buffers, x: U32) -> Data:
  {Me.Exp.eval(e, 0, vs, m) == Some{x} : Maybe<&2, U32>}

def set(-P: End() -> Data, +v: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: Is(e, vs, m, x), next: P(Run(d, k, i, Me.With(U32, vs, v, 0, x), m))) ->
  P(Run(Sh.Code.set{v, e, d}, k, i, vs, m)):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, m), Some{x}, h) : P(Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, 0, k, i, Me.With(U32, vs, v, 0, y), m)))
  next

def put(-P: End() -> Data, +b: U32, +at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +j: U32, +x: U32, +m2: Mm.Buffers, g: Is(at, vs, m, j), h: Is(e, vs, m, x),
  w: {Me.Write(m, b, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, next: P(Run(d, k, i, vs, m2))) -> P(Run(Sh.Code.put{b, at, e, d}, k, i, vs, m)):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(at, 0, vs, m), Some{j}, g) :
    P(Maybe.bind(&2, U32, Me.St, _, +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs)))))
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, m), Some{x}, h) :
    P(Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs))))
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, b, j, x), Some{m2}, w) : P(Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => Me.Code.run(d, 0, k, i, vs, cs)))
  next

# a, then d
def Then(a: End(), d: Sh.Code, +k: U32, +i: U32) -> End():
  Me.St.then(a, vs => m => Me.Code.run(d, 0, k, i, vs, m))

def if.yes(-P: End() -> Data, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: Is(t, vs, m, x), +y: {U32.is_ne(x, 0) == True{} : Bool},
  next: P(Then(Run(a, k, i, vs, m), d, k, i))) -> P(Run(Sh.Code.if{t, a, b, d}, k, i, vs, m)):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, vs, m), Some{x}, h) :
    P(Maybe.bind(&2, U32, Me.St, _, x => Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Run(a, k, i, vs, m), Run(b, k, i, vs, m)), d, k, i)))
  %Equal.sym(Bool, U32.is_ne(x, 0), True{}, y) : P(Then(Bool.pick(Maybe<&2, Me.St>, _, Run(a, k, i, vs, m), Run(b, k, i, vs, m)), d, k, i))
  next

def if.no(-P: End() -> Data, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: Is(t, vs, m, x), +y: {U32.is_ne(x, 0) == False{} : Bool},
  next: P(Then(Run(b, k, i, vs, m), d, k, i))) -> P(Run(Sh.Code.if{t, a, b, d}, k, i, vs, m)):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, vs, m), Some{x}, h) :
    P(Maybe.bind(&2, U32, Me.St, _, x => Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Run(a, k, i, vs, m), Run(b, k, i, vs, m)), d, k, i)))
  %Equal.sym(Bool, U32.is_ne(x, 0), False{}, y) : P(Then(Bool.pick(Maybe<&2, Me.St>, _, Run(a, k, i, vs, m), Run(b, k, i, vs, m)), d, k, i))
  next

# the code a ends with ws and m2, and then comes d
def then(-P: End() -> Data, +a: End(), +d: Sh.Code, +k: U32, +i: U32, +ws: List<&2, U32>, +m2: Mm.Buffers, h: {a == Some{Me.St{ws, m2}} : End()}, next: P(Run(d, k, i, ws, m2))) -> P(Then(a, d, k, i)):
  %Equal.sym(End(), a, Some{Me.St{ws, m2}}, h) : P(Then(_, d, k, i))
  next

# the case x of cs
def switch(-P: End() -> Data, +e: Sh.Exp, +cs: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: Is(e, vs, m, x), next: P(Then(Run(cs, x, 0, vs, m), d, k, i))) ->
  P(Run(Sh.Code.switch{e, cs, d}, k, i, vs, m)):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, m), Some{x}, h) :
    P(Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => Me.Code.run(d, 0, k, i, ws, ds))))
  next

# the word j of the buffer b
def at(+b: U32, +e: Sh.Exp, +vs: List<&2, U32>, +m: Mm.Buffers, +j: U32, +x: U32, g: Is(e, vs, m, j), h: {Me.Read(m, b, j) == Some{x} : Maybe<&2, U32>}) -> Is(Sh.Exp.at{b, e}, vs, m, x):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, m), Some{j}, g) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(m, b, j)) == Some{x} : Maybe<&2, U32>}
  h

def bin(+o: Sh.Bin, +e: Sh.Exp, +d: Sh.Exp, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, +y: U32, +z: U32, g: Is(e, vs, m, x), h: Is(d, vs, m, y), r: {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>}) ->
  Is(Sh.Exp.op{o, e, d}, vs, m, z):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, m), Some{x}, g) :
    {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(d, 0, vs, m), b => Me.Bin.eval(o, a, b))) == Some{z} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(d, 0, vs, m), Some{y}, h) : {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(o, x, b)) == Some{z} : Maybe<&2, U32>}
  r

# m gives a: what holds for the one holds for the other
def back(-A: Data, -Q: Maybe<&2, A> -> Data, -m: Maybe<&2, A>, -a: A, h: {m == Some{a} : Maybe<&2, A>}, q: Q(Some{a})) -> Q(m):
  %Equal.sym(Maybe<&2, A>, m, Some{a}, h) : Q(_)
  q

def some(+a: U32, +b: U32, h: {a == b : U32}) -> {Some{a} == Some{b} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, a, b, h)

def pick(+c: Sh.Exp, +e: Sh.Exp, +d: Sh.Exp, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, +y: U32, +z: U32, f: Is(c, vs, m, x), g: Is(e, vs, m, y), h: Is(d, vs, m, z)) -> Is(Sh.Exp.pick{c, e, d}, vs, m, Me.Pick(x, y, z)):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(c, 0, vs, m), Some{x}, f) :
    {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(e, 0, vs, m), +b => Maybe.bind(&2, U32, U32, Me.Exp.eval(d, 0, vs, m), w => Some{Me.Pick(a, b, w)}))) == Some{Me.Pick(x, y, z)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, m), Some{y}, g) :
    {Maybe.bind(&2, U32, U32, _, +b => Maybe.bind(&2, U32, U32, Me.Exp.eval(d, 0, vs, m), w => Some{Me.Pick(x, b, w)})) == Some{Me.Pick(x, y, z)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(d, 0, vs, m), Some{z}, h) : {Maybe.bind(&2, U32, U32, _, w => Some{Me.Pick(x, y, w)}) == Some{Me.Pick(x, y, z)} : Maybe<&2, U32>}
  {==}
