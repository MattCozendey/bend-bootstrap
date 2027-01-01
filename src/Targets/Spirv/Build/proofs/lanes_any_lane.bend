# A code that does not name the lane does the same in each lane
# =============================================================
#
# Exp.lane is the one expression that reads the number of the lane. LEMMA code: a code without it has the same run for each number n as for the number 0 (Run of ../../Machine/proofs/run.bend). So what is proven for the machine holds for the code of a lane too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/run.bend as R

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Exp.free(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{_}:
      True{}
    case Sh.Exp.at{_, i}:
      Exp.free(i)
    case Sh.Exp.op{_, x, y}:
      Exp.free(x) && Exp.free(y)
    case Sh.Exp.ones{x}:
      Exp.free(x)
    case Sh.Exp.pick{c, x, y}:
      Exp.free(c) && (Exp.free(x) && Exp.free(y))
    case Sh.Exp.lane{}:
      False{}

def Code.free(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, e, d}:
      Exp.free(e) && Code.free(d)
    case Sh.Code.put{_, i, e, d}:
      Exp.free(i) && (Exp.free(e) && Code.free(d))
    case Sh.Code.if{t, a, b, d}:
      Exp.free(t) && (Code.free(a) && (Code.free(b) && Code.free(d)))
    case Sh.Code.switch{e, cs, d}:
      Exp.free(e) && (Code.free(cs) && Code.free(d))
    case Sh.Code.case{a, rest}:
      Code.free(a) && Code.free(rest)

def Ms() -> Data:
  Maybe<&2, Me.St>

def bind(-B: Data, m: Mu(), -f: U32 -> Maybe<&2, B>, -g: U32 -> Maybe<&2, B>, h: @+x: U32 -> {f(x) == g(x) : Maybe<&2, B>}) -> {Maybe.bind(&2, U32, B, m, f) == Maybe.bind(&2, U32, B, m, g) : Maybe<&2, B>}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def wrote(m: Maybe<&2, Mm.Buffers>, -f: Mm.Buffers -> Ms(), -g: Mm.Buffers -> Ms(), h: @+x: Mm.Buffers -> {f(x) == g(x) : Ms()}) -> {Maybe.bind(&2, Mm.Buffers, Me.St, m, f) == Maybe.bind(&2, Mm.Buffers, Me.St, m, g) : Ms()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def then(m: Ms(), -f: Vs() -> Mm.Buffers -> Ms(), -g: Vs() -> Mm.Buffers -> Ms(), h: @+ws: Vs() -> @+u: Mm.Buffers -> {f(ws)(u) == g(ws)(u) : Ms()}) -> {Me.St.then(m, f) == Me.St.then(m, g) : Ms()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+ws, +u}}:
      h(ws)(u)

def pick(b: Bool, +A: Ms(), +B: Ms(), +C: Ms(), +D: Ms(), p: {A == C : Ms()}, q: {B == D : Ms()}) -> {Bool.pick(Ms(), b, A, B) == Bool.pick(Ms(), b, C, D) : Ms()}:
  match b:
    case True{}:
      p
    case False{}:
      q

def exp(e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ok: Yes(Exp.free(e))) -> {Me.Exp.eval(e, n, vs, bs) == Me.Exp.eval(e, 0, vs, bs) : Mu()}:
  match e ok:
    case Sh.Exp.k{_} _:
      {==}
    case Sh.Exp.var{_} _:
      {==}
    case Sh.Exp.at{+b, +i} +ok:
      %Equal.sym(Mu(), Me.Exp.eval(i, n, vs, bs), Me.Exp.eval(i, 0, vs, bs), exp(i, n, vs, bs, ok)) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, b, j)) == Maybe.bind(&2, U32, U32, Me.Exp.eval(i, 0, vs, bs), j => Me.Read(bs, b, j)) : Mu()}
      {==}
    case Sh.Exp.op{+o, +x, +y} +ok:
      +f = {Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, vs, bs), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, bs), b => Me.Bin.eval(o, a, b))) : Mu()}
      %Equal.sym(Mu(), Me.Exp.eval(x, n, vs, bs), Me.Exp.eval(x, 0, vs, bs), exp(x, n, vs, bs, K.and.l(Exp.free(x), Exp.free(y), ok))) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, bs), b => Me.Bin.eval(o, a, b))) == f : Mu()}
      %Equal.sym(Mu(), Me.Exp.eval(y, n, vs, bs), Me.Exp.eval(y, 0, vs, bs), exp(y, n, vs, bs, K.and.r(Exp.free(x), Exp.free(y), ok))) : {Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, vs, bs), +a => Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(o, a, b))) == f : Mu()}
      {==}
    case Sh.Exp.ones{+x} +ok:
      %Equal.sym(Mu(), Me.Exp.eval(x, n, vs, bs), Me.Exp.eval(x, 0, vs, bs), exp(x, n, vs, bs, ok)) : {Maybe.bind(&2, U32, U32, _, a => Some{Me.Ones(a)}) == Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, vs, bs), a => Some{Me.Ones(a)}) : Mu()}
      {==}
    case Sh.Exp.pick{+c, +x, +y} +ok:
      +ok2 = K.and.r(Exp.free(c), Exp.free(x) && Exp.free(y), ok)
      +f = {Maybe.bind(&2, U32, U32, Me.Exp.eval(c, 0, vs, bs), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, vs, bs), +b => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, bs), d => Some{Me.Pick(a, b, d)}))) : Mu()}
      %Equal.sym(Mu(), Me.Exp.eval(c, n, vs, bs), Me.Exp.eval(c, 0, vs, bs), exp(c, n, vs, bs, K.and.l(Exp.free(c), Exp.free(x) && Exp.free(y), ok))) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, bs), +b => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, bs), d => Some{Me.Pick(a, b, d)}))) == f : Mu()}
      %Equal.sym(Mu(), Me.Exp.eval(x, n, vs, bs), Me.Exp.eval(x, 0, vs, bs), exp(x, n, vs, bs, K.and.l(Exp.free(x), Exp.free(y), ok2))) : {Maybe.bind(&2, U32, U32, Me.Exp.eval(c, 0, vs, bs), +a => Maybe.bind(&2, U32, U32, _, +b => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, bs), d => Some{Me.Pick(a, b, d)}))) == f : Mu()}
      %Equal.sym(Mu(), Me.Exp.eval(y, n, vs, bs), Me.Exp.eval(y, 0, vs, bs), exp(y, n, vs, bs, K.and.r(Exp.free(x), Exp.free(y), ok2))) : {Maybe.bind(&2, U32, U32, Me.Exp.eval(c, 0, vs, bs), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, vs, bs), +b => Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(a, b, d)}))) == f : Mu()}
      {==}
    case Sh.Exp.lane{} no:
      K.ff({Me.Exp.eval(Sh.Exp.lane{}, n, vs, bs) == Me.Exp.eval(Sh.Exp.lane{}, 0, vs, bs) : Mu()}, no)

# LEMMA
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ok: Yes(Code.free(c))) -> {Me.Code.run(c, n, k, i, vs, bs) == R.Run(c, k, i, vs, bs) : Ms()}:
  match c ok:
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.set{+v, +e, +d} +ok:
      %Equal.sym(Mu(), Me.Exp.eval(e, n, vs, bs), Me.Exp.eval(e, 0, vs, bs), exp(e, n, vs, bs, K.and.l(Exp.free(e), Code.free(d), ok))) : {Maybe.bind(&2, U32, Me.St, _, x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), bs)) == R.Run(Sh.Code.set{v, e, d}, k, i, vs, bs) : Ms()}
      bind(Me.St, Me.Exp.eval(e, 0, vs, bs), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), bs), x => R.Run(d, k, i, Me.With(U32, vs, v, 0, x), bs), +x => code(d, n, k, i, Me.With(U32, vs, v, 0, x), bs, K.and.r(Exp.free(e), Code.free(d), ok)))
    case Sh.Code.put{+b, +a, +e, +d} +ok:
      +ok2 = K.and.r(Exp.free(a), Exp.free(e) && Code.free(d), ok)
      %Equal.sym(Mu(), Me.Exp.eval(a, n, vs, bs), Me.Exp.eval(a, 0, vs, bs), exp(a, n, vs, bs, K.and.l(Exp.free(a), Exp.free(e) && Code.free(d), ok))) : {Maybe.bind(&2, U32, Me.St, _, +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)))) == R.Run(Sh.Code.put{b, a, e, d}, k, i, vs, bs) : Ms()}
      %Equal.sym(Mu(), Me.Exp.eval(e, n, vs, bs), Me.Exp.eval(e, 0, vs, bs), exp(e, n, vs, bs, K.and.l(Exp.free(e), Code.free(d), ok2))) : {Maybe.bind(&2, U32, Me.St, Me.Exp.eval(a, 0, vs, bs), +j => Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)))) == R.Run(Sh.Code.put{b, a, e, d}, k, i, vs, bs) : Ms()}
      bind(Me.St, Me.Exp.eval(a, 0, vs, bs), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs))), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => R.Run(d, k, i, vs, cs))),
        +j => bind(Me.St, Me.Exp.eval(e, 0, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => R.Run(d, k, i, vs, cs)),
          +x => wrote(Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs), cs => R.Run(d, k, i, vs, cs), +cs => code(d, n, k, i, vs, cs, K.and.r(Exp.free(e), Code.free(d), ok2)))))
    case Sh.Code.if{+t, +a, +b, +d} +ok:
      +ok2 = K.and.r(Exp.free(t), Code.free(a) && (Code.free(b) && Code.free(d)), ok)
      +ok3 = K.and.r(Code.free(a), Code.free(b) && Code.free(d), ok2)
      %Equal.sym(Mu(), Me.Exp.eval(t, n, vs, bs), Me.Exp.eval(t, 0, vs, bs), exp(t, n, vs, bs, K.and.l(Exp.free(t), Code.free(a) && (Code.free(b) && Code.free(d)), ok))) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), ws => cs => Me.Code.run(d, n, k, i, ws, cs))) == R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, bs) : Ms()}
      bind(Me.St, Me.Exp.eval(t, 0, vs, bs), x => Me.St.then(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), x => Me.St.then(Bool.pick(Ms(), U32.is_ne(x, 0), R.Run(a, k, i, vs, bs), R.Run(b, k, i, vs, bs)), ws => cs => R.Run(d, k, i, ws, cs)),
        +x => (%pick(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs), R.Run(a, k, i, vs, bs), R.Run(b, k, i, vs, bs), code(a, n, k, i, vs, bs, K.and.l(Code.free(a), Code.free(b) && Code.free(d), ok2)), code(b, n, k, i, vs, bs, K.and.l(Code.free(b), Code.free(d), ok3)))
            : {Me.St.then(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)) == Me.St.then(_, ws => cs => R.Run(d, k, i, ws, cs)) : Ms()};
          then(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), ws => cs => R.Run(d, k, i, ws, cs), +ws => +cs => code(d, n, k, i, ws, cs, K.and.r(Code.free(b), Code.free(d), ok3)))))
    case Sh.Code.switch{+e, +cs, +d} +ok:
      +ok2 = K.and.r(Exp.free(e), Code.free(cs) && Code.free(d), ok)
      %Equal.sym(Mu(), Me.Exp.eval(e, n, vs, bs), Me.Exp.eval(e, 0, vs, bs), exp(e, n, vs, bs, K.and.l(Exp.free(e), Code.free(cs) && Code.free(d), ok))) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, bs), ws => ds => Me.Code.run(d, n, k, i, ws, ds))) == R.Run(Sh.Code.switch{e, cs, d}, k, i, vs, bs) : Ms()}
      bind(Me.St, Me.Exp.eval(e, 0, vs, bs), x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, bs), ws => ds => Me.Code.run(d, n, k, i, ws, ds)), x => Me.St.then(R.Run(cs, x, 0, vs, bs), ws => ds => R.Run(d, k, i, ws, ds)),
        +x => (%code(cs, n, x, 0, vs, bs, K.and.l(Code.free(cs), Code.free(d), ok2)) : {Me.St.then(Me.Code.run(cs, n, x, 0, vs, bs), ws => ds => Me.Code.run(d, n, k, i, ws, ds)) == Me.St.then(_, ws => ds => R.Run(d, k, i, ws, ds)) : Ms()};
          then(Me.Code.run(cs, n, x, 0, vs, bs), ws => ds => Me.Code.run(d, n, k, i, ws, ds), ws => ds => R.Run(d, k, i, ws, ds), +ws => +ds => code(d, n, k, i, ws, ds, K.and.r(Code.free(cs), Code.free(d), ok2)))))
    case Sh.Code.case{+a, +rest} +ok:
      pick(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(rest, n, k, U32.inc(i), vs, bs), R.Run(a, k, i, vs, bs), R.Run(rest, k, U32.inc(i), vs, bs), code(a, n, k, i, vs, bs, K.and.l(Code.free(a), Code.free(rest), ok)), code(rest, n, k, U32.inc(i), vs, bs, K.and.r(Code.free(a), Code.free(rest), ok)))
