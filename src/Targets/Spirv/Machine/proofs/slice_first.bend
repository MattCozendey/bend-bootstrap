# The slice of the first lane is where control starts
# ===================================================
#
# LEMMA run, touches: on the first lane Group.slice(c) of ../group.bend does what c does on the same buffers, and it touches the same words. The variables say where the slice starts, and that is at 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./slice.bend as Sc
import ./slice_zero.bend as Z
import ./together.bend as T
import ./turn_same.bend as Ts

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def At0(+vs: Vs()) -> Data:
  {Me.At(U32, vs, G.Base(), 0) == Some{0} : Mu()}

# Parts that are the same
# -----------------------

def bind(-A: Data, -B: Data, +m: Maybe<&2, A>, m2: Maybe<&2, A>, -f: A -> Maybe<&2, B>, -g: A -> Maybe<&2, B>, +e: {m == m2 : Maybe<&2, A>}, h: @+x: A -> {m2 == Some{x} : Maybe<&2, A>} -> {f(x) == g(x) : Maybe<&2, B>}) -> {Maybe.bind(&2, A, B, m, f) == Maybe.bind(&2, A, B, m2, g) : Maybe<&2, B>}:
  match m2:
    case None{}:
      %Equal.sym(Maybe<&2, A>, m, None{}, e) : {Maybe.bind(&2, A, B, _, f) == None{} : Maybe<&2, B>}
      {==}
    case Some{+x}:
      %Equal.sym(Maybe<&2, A>, m, Some{x}, e) : {Maybe.bind(&2, A, B, _, f) == g(x) : Maybe<&2, B>}
      h(x)({==})

def next(+m: Mu(), m2: Mu(), -f: U32 -> T.Touches(), -g: U32 -> T.Touches(), +e: {m == m2 : Mu()}, h: @+x: U32 -> {m2 == Some{x} : Mu()} -> {f(x) == g(x) : T.Touches()}) -> {T.Next(m, f) == T.Next(m2, g) : T.Touches()}:
  match m2:
    case None{}:
      %Equal.sym(Mu(), m, None{}, e) : {T.Next(_, f) == Nil{} : T.Touches()}
      {==}
    case Some{+x}:
      %Equal.sym(Mu(), m, Some{x}, e) : {T.Next(_, f) == g(x) : T.Touches()}
      h(x)({==})

def then(+m: End(), m2: End(), -f: Vs() -> Mm.Buffers -> End(), -g: Vs() -> Mm.Buffers -> End(), +e: {m == m2 : End()}, h: @+ws: Vs() -> @+u: Mm.Buffers -> {m2 == Some{Me.St{ws, u}} : End()} -> {f(ws)(u) == g(ws)(u) : End()}) -> {Me.St.then(m, f) == Me.St.then(m2, g) : End()}:
  match m2:
    case None{}:
      %Equal.sym(End(), m, None{}, e) : {Me.St.then(_, f) == None{} : End()}
      {==}
    case Some{Me.St{+ws, +u}}:
      %Equal.sym(End(), m, Some{Me.St{ws, u}}, e) : {Me.St.then(_, f) == g(ws)(u) : End()}
      h(ws)(u)({==})

def after(+m: End(), m2: End(), -f: Vs() -> Mm.Buffers -> T.Touches(), -g: Vs() -> Mm.Buffers -> T.Touches(), +e: {m == m2 : End()}, h: @+ws: Vs() -> @+u: Mm.Buffers -> {m2 == Some{Me.St{ws, u}} : End()} -> {f(ws)(u) == g(ws)(u) : T.Touches()}) -> {T.After(m, f) == T.After(m2, g) : T.Touches()}:
  match m2:
    case None{}:
      %Equal.sym(End(), m, None{}, e) : {T.After(_, f) == Nil{} : T.Touches()}
      {==}
    case Some{Me.St{+ws, +u}}:
      %Equal.sym(End(), m, Some{Me.St{ws, u}}, e) : {T.After(_, f) == g(ws)(u) : T.Touches()}
      h(ws)(u)({==})

def pick(-A: Data, q: Bool, +a: A, +b: A, +c: A, +d: A, +e: {a == c : A}, +f: {b == d : A}) -> {Bool.pick(A, q, a, b) == Bool.pick(A, q, c, d) : A}:
  match q:
    case True{}:
      e
    case False{}:
      f

def both(+a: T.Touches(), +b: T.Touches(), +c: T.Touches(), +d: T.Touches(), +e: {a == c : T.Touches()}, +f: {b == d : T.Touches()}) -> {T.Both(a, b) == T.Both(c, d) : T.Touches()}:
  %e : {T.Both(a, b) == T.Both(_, d) : T.Touches()}
  %f : {T.Both(a, b) == T.Both(a, _) : T.Touches()}
  {==}

# Expressions
# -----------

def exp(e: Sh.Exp, +vs: Vs(), +v: Mm.Buffers, +h: At0(vs), +ok: Yes(Sc.Exp.is_local(e))) -> {Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v) == Me.Exp.eval(e, 0, vs, v) : Mu()}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{+i}:
      {==}
    case Sh.Exp.at{+b, +i}:
      +k = K.and.l(Sc.Buffer.is_known(b), Sc.Exp.is_local(i), ok)
      Equal.trans(Mu(), Me.Exp.eval(Sc.Exp.slice(Sh.Exp.at{b, i}), 0, vs, v), Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(i), 0, vs, v), j => Me.Read(v, b, j)), Me.Exp.eval(Sh.Exp.at{b, i}, 0, vs, v), Z.at(b, Sc.Exp.slice(i), 0, vs, v, k, h),
        (%exp(i, vs, v, h, K.and.r(Sc.Buffer.is_known(b), Sc.Exp.is_local(i), ok)) : {Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(i), 0, vs, v), j => Me.Read(v, b, j)) == Maybe.bind(&2, U32, U32, _, j => Me.Read(v, b, j)) : Mu()}; {==}))
    case Sh.Exp.op{+o, +x, +y}:
      +f = Sc.Exp.is_local(x)
      +g = Sc.Exp.is_local(y)
      %exp(x, vs, v, h, K.and.l(f, g, ok)) : {Me.Exp.eval(Sc.Exp.slice(Sh.Exp.op{o, x, y}), 0, vs, v) == Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, v), d => Me.Bin.eval(o, c, d))) : Mu()}
      %exp(y, vs, v, h, K.and.r(f, g, ok)) : {Me.Exp.eval(Sc.Exp.slice(Sh.Exp.op{o, x, y}), 0, vs, v) == Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(x), 0, vs, v), +c => Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, c, d))) : Mu()}
      {==}
    case Sh.Exp.ones{+x}:
      %exp(x, vs, v, h, ok) : {Me.Exp.eval(Sc.Exp.slice(Sh.Exp.ones{x}), 0, vs, v) == Maybe.bind(&2, U32, U32, _, c => Some{Me.Ones(c)}) : Mu()}
      {==}
    case Sh.Exp.pick{+c, +x, +y}:
      +f = Sc.Exp.is_local(c)
      +g = Sc.Exp.is_local(x)
      +q = Sc.Exp.is_local(y)
      +k = K.and.r(f, g && q, ok)
      +l = {Me.Exp.eval(Sc.Exp.slice(Sh.Exp.pick{c, x, y}), 0, vs, v) : Mu()}
      %exp(c, vs, v, h, K.and.l(f, g && q, ok)) : {l == Maybe.bind(&2, U32, U32, _, +r => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, vs, v), +s => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, v), d => Some{Me.Pick(r, s, d)}))) : Mu()}
      %exp(x, vs, v, h, K.and.l(g, q, k)) : {l == Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(c), 0, vs, v), +r => Maybe.bind(&2, U32, U32, _, +s => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, v), d => Some{Me.Pick(r, s, d)}))) : Mu()}
      %exp(y, vs, v, h, K.and.r(g, q, k)) : {l == Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(c), 0, vs, v), +r => Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(x), 0, vs, v), +s => Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(r, s, d)}))) : Mu()}
      {==}
    case Sh.Exp.lane{}:
      K.ff({Me.Exp.eval(Sc.Exp.slice(Sh.Exp.lane{}), 0, vs, v) == Some{0} : Mu()}, ok)

# the start of the slice is a variable, so to add it touches nothing more
def index.touches(+b: U32, +i: Sh.Exp, +vs: Vs(), +v: Mm.Buffers, +k: Yes(Sc.Buffer.is_known(b))) -> {T.Exp.touches(G.Group.index(b, i), 0, vs, v) == T.Exp.touches(i, 0, vs, v) : T.Touches()}:
  Sc.known(b, c => {T.Exp.touches(G.Group.index(c, i), 0, vs, v) == T.Exp.touches(i, 0, vs, v) : T.Touches()}, k, {==}, {==}, {==}, {==})

def index(+b: U32, +i: Sh.Exp, +vs: Vs(), +v: Mm.Buffers, +h: At0(vs), +k: Yes(Sc.Buffer.is_known(b)), +ok: Yes(Sc.Exp.is_local(i))) -> {Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(i)), 0, vs, v) == Me.Exp.eval(i, 0, vs, v) : Mu()}:
  Equal.trans(Mu(), Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(i)), 0, vs, v), Me.Exp.eval(Sc.Exp.slice(i), 0, vs, v), Me.Exp.eval(i, 0, vs, v), Z.index(b, Sc.Exp.slice(i), 0, vs, v, k, h), exp(i, vs, v, h, ok))

def exp.touches(e: Sh.Exp, +vs: Vs(), +v: Mm.Buffers, +h: At0(vs), +ok: Yes(Sc.Exp.is_local(e))) -> {T.Exp.touches(Sc.Exp.slice(e), 0, vs, v) == T.Exp.touches(e, 0, vs, v) : T.Touches()}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{+i}:
      {==}
    case Sh.Exp.at{+b, +i}:
      +k = K.and.l(Sc.Buffer.is_known(b), Sc.Exp.is_local(i), ok)
      +o = K.and.r(Sc.Buffer.is_known(b), Sc.Exp.is_local(i), ok)
      both(T.Exp.touches(G.Group.index(b, Sc.Exp.slice(i)), 0, vs, v), T.Next(Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(i)), 0, vs, v), j => [T.Touch{False{}, b, j}]), T.Exp.touches(i, 0, vs, v), T.Next(Me.Exp.eval(i, 0, vs, v), j => [T.Touch{False{}, b, j}]),
        Equal.trans(T.Touches(), T.Exp.touches(G.Group.index(b, Sc.Exp.slice(i)), 0, vs, v), T.Exp.touches(Sc.Exp.slice(i), 0, vs, v), T.Exp.touches(i, 0, vs, v), index.touches(b, Sc.Exp.slice(i), vs, v, k), exp.touches(i, vs, v, h, o)),
        next(Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(i)), 0, vs, v), Me.Exp.eval(i, 0, vs, v), j => [T.Touch{False{}, b, j}], j => [T.Touch{False{}, b, j}], index(b, i, vs, v, h, k, o), +x => p => {==}))
    case Sh.Exp.op{+o, +x, +y}:
      +f = Sc.Exp.is_local(x)
      +g = Sc.Exp.is_local(y)
      both(T.Exp.touches(Sc.Exp.slice(x), 0, vs, v), T.Exp.touches(Sc.Exp.slice(y), 0, vs, v), T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v), exp.touches(x, vs, v, h, K.and.l(f, g, ok)), exp.touches(y, vs, v, h, K.and.r(f, g, ok)))
    case Sh.Exp.ones{+x}:
      exp.touches(x, vs, v, h, ok)
    case Sh.Exp.pick{+c, +x, +y}:
      +f = Sc.Exp.is_local(c)
      +g = Sc.Exp.is_local(x)
      +q = Sc.Exp.is_local(y)
      +k = K.and.r(f, g && q, ok)
      both(T.Exp.touches(Sc.Exp.slice(c), 0, vs, v), T.Both(T.Exp.touches(Sc.Exp.slice(x), 0, vs, v), T.Exp.touches(Sc.Exp.slice(y), 0, vs, v)), T.Exp.touches(c, 0, vs, v), T.Both(T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v)), exp.touches(c, vs, v, h, K.and.l(f, g && q, ok)),
        both(T.Exp.touches(Sc.Exp.slice(x), 0, vs, v), T.Exp.touches(Sc.Exp.slice(y), 0, vs, v), T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v), exp.touches(x, vs, v, h, K.and.l(g, q, k)), exp.touches(y, vs, v, h, K.and.r(g, q, k))))
    case Sh.Exp.lane{}:
      {==}

# Code
# ----

def Run(+c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> End():
  Me.Code.run(c, 0, k, i, vs, v)

def Of(+c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, 0, k, i, vs, v)

def set0(+vs: Vs(), +w: U32, +x: U32, +h: At0(vs), +ne: Yes(Bool.not(U32.is_eq(w, G.Base())))) -> At0(Me.With(U32, vs, w, 0, x)):
  Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, w, 0, x), G.Base(), 0), Me.At(U32, vs, G.Base(), 0), Some{0}, Sc.with.other(vs, w, 0, x, G.Base(), Ts.not.no(U32.is_eq(w, G.Base()), ne)), h)

def keeps(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +h: At0(vs), +q: Yes(Ts.Code.keeps(c, G.Base())), +e: {Run(c, k, i, vs, v) == Some{Me.St{ws, u}} : End()}) -> At0(ws):
  Equal.trans(Mu(), Me.At(U32, ws, G.Base(), 0), Me.At(U32, vs, G.Base(), 0), Some{0}, Ts.stays(c, k, i, G.Base(), vs, v, Me.St{ws, u}, q, e), h)

def L(c: Sh.Code) -> Bool:
  Sc.Code.is_local(c)

def chose(z: Bool, +a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +h: At0(vs), +qa: Yes(Ts.Code.keeps(a, G.Base())), +qb: Yes(Ts.Code.keeps(b, G.Base())), +p: {Bool.pick(End(), z, Run(a, k, i, vs, v), Run(b, k, i, vs, v)) == Some{Me.St{ws, u}} : End()}) -> At0(ws):
  match z:
    case True{}:
      keeps(a, k, i, vs, v, ws, u, h, qa, p)
    case False{}:
      keeps(b, k, i, vs, v, ws, u, h, qb, p)

# what the parts of a code touch
def Written(+d: Sh.Code, +b: U32, +j: U32, +x: U32, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => Of(d, k, i, ws, cs))

def Put(+d: Sh.Code, +e: Sh.Exp, +b: U32, +j: U32, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, v), x => Written(d, b, j, x, k, i, vs, v))}

def Arms(+x: U32, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a, k, i, vs, v), Of(b, k, i, vs, v)), T.After(Bool.pick(End(), U32.is_ne(x, 0), Run(a, k, i, vs, v), Run(b, k, i, vs, v)), ws => cs => Of(d, k, i, ws, cs)))

def Cases(+x: U32, +cs: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Both(Of(cs, x, 0, vs, v), T.After(Run(cs, x, 0, vs, v), ws => ds => Of(d, k, i, ws, ds)))

def written(m: Maybe<&2, Mm.Buffers>, +vs: Vs(), -f: Vs() -> Mm.Buffers -> T.Touches(), -g: Vs() -> Mm.Buffers -> T.Touches(), h: @+cs: Mm.Buffers -> {f(vs)(cs) == g(vs)(cs) : T.Touches()}) -> {T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), f) == T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), g) : T.Touches()}:
  match m:
    case None{}:
      {==}
    case Some{+cs}:
      h(cs)

# LEMMA
def run(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +h: At0(vs), +ok: Yes(L(c)), +q: Yes(Ts.Code.keeps(c, G.Base()))) -> {Run(G.Group.slice(c), k, i, vs, v) == Run(c, k, i, vs, v) : End()}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +d}:
      +n = Bool.not(U32.is_eq(w, G.Base()))
      +o = K.and.r(n, Sc.Exp.is_local(e) && L(d), ok)
      bind(U32, Me.St, Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v), Me.Exp.eval(e, 0, vs, v), x => Run(G.Group.slice(d), k, i, Me.With(U32, vs, w, 0, x), v), x => Run(d, k, i, Me.With(U32, vs, w, 0, x), v), exp(e, vs, v, h, K.and.l(Sc.Exp.is_local(e), L(d), o)),
        +x => p => run(d, k, i, Me.With(U32, vs, w, 0, x), v, set0(vs, w, x, h, K.and.l(n, Sc.Exp.is_local(e) && L(d), ok)), K.and.r(Sc.Exp.is_local(e), L(d), o), K.and.r(n, Ts.Code.keeps(d, G.Base()), q)))
    case Sh.Code.put{+b, +a, +e, +d}:
      +kb = K.and.l(Sc.Buffer.is_known(b), Sc.Exp.is_local(a) && (Sc.Exp.is_local(e) && L(d)), ok)
      +o = K.and.r(Sc.Buffer.is_known(b), Sc.Exp.is_local(a) && (Sc.Exp.is_local(e) && L(d)), ok)
      +o2 = K.and.r(Sc.Exp.is_local(a), Sc.Exp.is_local(e) && L(d), o)
      bind(U32, Me.St, Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(a)), 0, vs, v), Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Run(G.Group.slice(d), k, i, vs, cs))),
        +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Run(d, k, i, vs, cs))), index(b, a, vs, v, h, kb, K.and.l(Sc.Exp.is_local(a), Sc.Exp.is_local(e) && L(d), o)),
        +j => p => bind(U32, Me.St, Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Run(G.Group.slice(d), k, i, vs, cs)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Run(d, k, i, vs, cs)),
          exp(e, vs, v, h, K.and.l(Sc.Exp.is_local(e), L(d), o2)), +x => p2 => bind(Mm.Buffers, Me.St, Me.Write(v, b, j, x), Me.Write(v, b, j, x), cs => Run(G.Group.slice(d), k, i, vs, cs), cs => Run(d, k, i, vs, cs), {==}, +cs => p3 => run(d, k, i, vs, cs, h, K.and.r(Sc.Exp.is_local(e), L(d), o2), q))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +o = K.and.r(Sc.Exp.is_local(t), L(a) && (L(b) && L(d)), ok)
      +o2 = K.and.r(L(a), L(b) && L(d), o)
      +qa = K.and.l(Ts.Code.keeps(a, G.Base()), Ts.Code.keeps(b, G.Base()) && Ts.Code.keeps(d, G.Base()), q)
      +q2 = K.and.r(Ts.Code.keeps(a, G.Base()), Ts.Code.keeps(b, G.Base()) && Ts.Code.keeps(d, G.Base()), q)
      +qb = K.and.l(Ts.Code.keeps(b, G.Base()), Ts.Code.keeps(d, G.Base()), q2)
      bind(U32, Me.St, Me.Exp.eval(Sc.Exp.slice(t), 0, vs, v), Me.Exp.eval(t, 0, vs, v), x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Run(G.Group.slice(a), k, i, vs, v), Run(G.Group.slice(b), k, i, vs, v)), ws => cs => Run(G.Group.slice(d), k, i, ws, cs)),
        x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Run(a, k, i, vs, v), Run(b, k, i, vs, v)), ws => cs => Run(d, k, i, ws, cs)), exp(t, vs, v, h, K.and.l(Sc.Exp.is_local(t), L(a) && (L(b) && L(d)), ok)),
        +x => p => then(Bool.pick(End(), U32.is_ne(x, 0), Run(G.Group.slice(a), k, i, vs, v), Run(G.Group.slice(b), k, i, vs, v)), Bool.pick(End(), U32.is_ne(x, 0), Run(a, k, i, vs, v), Run(b, k, i, vs, v)), ws => cs => Run(G.Group.slice(d), k, i, ws, cs), ws => cs => Run(d, k, i, ws, cs),
          pick(End(), U32.is_ne(x, 0), Run(G.Group.slice(a), k, i, vs, v), Run(G.Group.slice(b), k, i, vs, v), Run(a, k, i, vs, v), Run(b, k, i, vs, v), run(a, k, i, vs, v, h, K.and.l(L(a), L(b) && L(d), o), qa), run(b, k, i, vs, v, h, K.and.l(L(b), L(d), o2), qb)),
          +ws => +u => +p2 => run(d, k, i, ws, u, chose(U32.is_ne(x, 0), a, b, k, i, vs, v, ws, u, h, qa, qb, p2), K.and.r(L(b), L(d), o2), K.and.r(Ts.Code.keeps(b, G.Base()), Ts.Code.keeps(d, G.Base()), q2))))
    case Sh.Code.switch{+e, +cs, +d}:
      +o = K.and.r(Sc.Exp.is_local(e), L(cs) && L(d), ok)
      +qa = K.and.l(Ts.Code.keeps(cs, G.Base()), Ts.Code.keeps(d, G.Base()), q)
      bind(U32, Me.St, Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v), Me.Exp.eval(e, 0, vs, v), +x => Me.St.then(Run(G.Group.slice(cs), x, 0, vs, v), ws => ds => Run(G.Group.slice(d), k, i, ws, ds)), +x => Me.St.then(Run(cs, x, 0, vs, v), ws => ds => Run(d, k, i, ws, ds)),
        exp(e, vs, v, h, K.and.l(Sc.Exp.is_local(e), L(cs) && L(d), ok)), +x => p => then(Run(G.Group.slice(cs), x, 0, vs, v), Run(cs, x, 0, vs, v), ws => ds => Run(G.Group.slice(d), k, i, ws, ds), ws => ds => Run(d, k, i, ws, ds), run(cs, x, 0, vs, v, h, K.and.l(L(cs), L(d), o), qa),
          +ws => +u => +p2 => run(d, k, i, ws, u, keeps(cs, x, 0, vs, v, ws, u, h, qa, p2), K.and.r(L(cs), L(d), o), K.and.r(Ts.Code.keeps(cs, G.Base()), Ts.Code.keeps(d, G.Base()), q))))
    case Sh.Code.case{+a, +rest}:
      pick(End(), U32.is_eq(i, k), Run(G.Group.slice(a), k, i, vs, v), Run(G.Group.slice(rest), k, U32.inc(i), vs, v), Run(a, k, i, vs, v), Run(rest, k, U32.inc(i), vs, v), run(a, k, i, vs, v, h, K.and.l(L(a), L(rest), ok), K.and.l(Ts.Code.keeps(a, G.Base()), Ts.Code.keeps(rest, G.Base()), q)),
        run(rest, k, U32.inc(i), vs, v, h, K.and.r(L(a), L(rest), ok), K.and.r(Ts.Code.keeps(a, G.Base()), Ts.Code.keeps(rest, G.Base()), q)))

def put.touches(+b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +h: At0(vs), +ok: Yes(L(Sh.Code.put{b, a, e, d})), go: @+ws: Vs() -> @+u: Mm.Buffers -> At0(ws) -> {Of(G.Group.slice(d), k, i, ws, u) == Of(d, k, i, ws, u) : T.Touches()}) -> {Of(G.Group.slice(Sh.Code.put{b, a, e, d}), k, i, vs, v) == Of(Sh.Code.put{b, a, e, d}, k, i, vs, v) : T.Touches()}:
  +kb = K.and.l(Sc.Buffer.is_known(b), Sc.Exp.is_local(a) && (Sc.Exp.is_local(e) && L(d)), ok)
  +o = K.and.r(Sc.Buffer.is_known(b), Sc.Exp.is_local(a) && (Sc.Exp.is_local(e) && L(d)), ok)
  +oa = K.and.l(Sc.Exp.is_local(a), Sc.Exp.is_local(e) && L(d), o)
  +o2 = K.and.r(Sc.Exp.is_local(a), Sc.Exp.is_local(e) && L(d), o)
  +oe = K.and.l(Sc.Exp.is_local(e), L(d), o2)
  +A1 = T.Exp.touches(G.Group.index(b, Sc.Exp.slice(a)), 0, vs, v)
  both(A1, T.Both(T.Exp.touches(Sc.Exp.slice(e), 0, vs, v), T.Next(Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(a)), 0, vs, v), +j => Put(G.Group.slice(d), Sc.Exp.slice(e), b, j, k, i, vs, v))), T.Exp.touches(a, 0, vs, v), T.Both(T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(a, 0, vs, v), +j => Put(d, e, b, j, k, i, vs, v))),
    Equal.trans(T.Touches(), A1, T.Exp.touches(Sc.Exp.slice(a), 0, vs, v), T.Exp.touches(a, 0, vs, v), index.touches(b, Sc.Exp.slice(a), vs, v, kb), exp.touches(a, vs, v, h, oa)),
    both(T.Exp.touches(Sc.Exp.slice(e), 0, vs, v), T.Next(Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(a)), 0, vs, v), +j => Put(G.Group.slice(d), Sc.Exp.slice(e), b, j, k, i, vs, v)), T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(a, 0, vs, v), +j => Put(d, e, b, j, k, i, vs, v)), exp.touches(e, vs, v, h, oe),
      next(Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(a)), 0, vs, v), Me.Exp.eval(a, 0, vs, v), +j => Put(G.Group.slice(d), Sc.Exp.slice(e), b, j, k, i, vs, v), +j => Put(d, e, b, j, k, i, vs, v), index(b, a, vs, v, h, kb, oa),
        +j => p => Equal.cong(T.Touches(), T.Touches(), z => Con{T.Touch{True{}, b, j}, z}, T.Next(Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v), x => Written(G.Group.slice(d), b, j, x, k, i, vs, v)), T.Next(Me.Exp.eval(e, 0, vs, v), x => Written(d, b, j, x, k, i, vs, v)),
          next(Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v), Me.Exp.eval(e, 0, vs, v), x => Written(G.Group.slice(d), b, j, x, k, i, vs, v), x => Written(d, b, j, x, k, i, vs, v), exp(e, vs, v, h, oe),
            +x => p2 => written(Me.Write(v, b, j, x), vs, ws => cs => Of(G.Group.slice(d), k, i, ws, cs), ws => cs => Of(d, k, i, ws, cs), +cs => go(vs)(cs)(h)))))))

def arms.touches(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +h: At0(vs), +ok: Yes(L(Sh.Code.if{t, a, b, d})), +q: Yes(Ts.Code.keeps(Sh.Code.if{t, a, b, d}, G.Base())), +ia: {Of(G.Group.slice(a), k, i, vs, v) == Of(a, k, i, vs, v) : T.Touches()}, +ib: {Of(G.Group.slice(b), k, i, vs, v) == Of(b, k, i, vs, v) : T.Touches()}, go: @+ws: Vs() -> @+u: Mm.Buffers -> At0(ws) -> {Of(G.Group.slice(d), k, i, ws, u) == Of(d, k, i, ws, u) : T.Touches()}) -> {Of(G.Group.slice(Sh.Code.if{t, a, b, d}), k, i, vs, v) == Of(Sh.Code.if{t, a, b, d}, k, i, vs, v) : T.Touches()}:
  +o = K.and.r(Sc.Exp.is_local(t), L(a) && (L(b) && L(d)), ok)
  +ot = K.and.l(Sc.Exp.is_local(t), L(a) && (L(b) && L(d)), ok)
  +o2 = K.and.r(L(a), L(b) && L(d), o)
  +oa = K.and.l(L(a), L(b) && L(d), o)
  +ob = K.and.l(L(b), L(d), o2)
  +qa = K.and.l(Ts.Code.keeps(a, G.Base()), Ts.Code.keeps(b, G.Base()) && Ts.Code.keeps(d, G.Base()), q)
  +q2 = K.and.r(Ts.Code.keeps(a, G.Base()), Ts.Code.keeps(b, G.Base()) && Ts.Code.keeps(d, G.Base()), q)
  +qb = K.and.l(Ts.Code.keeps(b, G.Base()), Ts.Code.keeps(d, G.Base()), q2)
  both(T.Exp.touches(Sc.Exp.slice(t), 0, vs, v), T.Next(Me.Exp.eval(Sc.Exp.slice(t), 0, vs, v), +x => Arms(x, G.Group.slice(a), G.Group.slice(b), G.Group.slice(d), k, i, vs, v)), T.Exp.touches(t, 0, vs, v), T.Next(Me.Exp.eval(t, 0, vs, v), +x => Arms(x, a, b, d, k, i, vs, v)), exp.touches(t, vs, v, h, ot),
    next(Me.Exp.eval(Sc.Exp.slice(t), 0, vs, v), Me.Exp.eval(t, 0, vs, v), +x => Arms(x, G.Group.slice(a), G.Group.slice(b), G.Group.slice(d), k, i, vs, v), +x => Arms(x, a, b, d, k, i, vs, v), exp(t, vs, v, h, ot),
      +x => p => both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(G.Group.slice(a), k, i, vs, v), Of(G.Group.slice(b), k, i, vs, v)), T.After(Bool.pick(End(), U32.is_ne(x, 0), Run(G.Group.slice(a), k, i, vs, v), Run(G.Group.slice(b), k, i, vs, v)), ws => cs => Of(G.Group.slice(d), k, i, ws, cs)),
        Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a, k, i, vs, v), Of(b, k, i, vs, v)), T.After(Bool.pick(End(), U32.is_ne(x, 0), Run(a, k, i, vs, v), Run(b, k, i, vs, v)), ws => cs => Of(d, k, i, ws, cs)),
        pick(T.Touches(), U32.is_ne(x, 0), Of(G.Group.slice(a), k, i, vs, v), Of(G.Group.slice(b), k, i, vs, v), Of(a, k, i, vs, v), Of(b, k, i, vs, v), ia, ib),
        after(Bool.pick(End(), U32.is_ne(x, 0), Run(G.Group.slice(a), k, i, vs, v), Run(G.Group.slice(b), k, i, vs, v)), Bool.pick(End(), U32.is_ne(x, 0), Run(a, k, i, vs, v), Run(b, k, i, vs, v)), ws => cs => Of(G.Group.slice(d), k, i, ws, cs), ws => cs => Of(d, k, i, ws, cs),
          pick(End(), U32.is_ne(x, 0), Run(G.Group.slice(a), k, i, vs, v), Run(G.Group.slice(b), k, i, vs, v), Run(a, k, i, vs, v), Run(b, k, i, vs, v), run(a, k, i, vs, v, h, oa, qa), run(b, k, i, vs, v, h, ob, qb)),
          +ws => +u => +p2 => go(ws)(u)(chose(U32.is_ne(x, 0), a, b, k, i, vs, v, ws, u, h, qa, qb, p2))))))

def cases.touches(+e: Sh.Exp, +cs: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +h: At0(vs), +ok: Yes(L(Sh.Code.switch{e, cs, d})), +q: Yes(Ts.Code.keeps(Sh.Code.switch{e, cs, d}, G.Base())), ic: @+x: U32 -> {Of(G.Group.slice(cs), x, 0, vs, v) == Of(cs, x, 0, vs, v) : T.Touches()}, go: @+ws: Vs() -> @+u: Mm.Buffers -> At0(ws) -> {Of(G.Group.slice(d), k, i, ws, u) == Of(d, k, i, ws, u) : T.Touches()}) -> {Of(G.Group.slice(Sh.Code.switch{e, cs, d}), k, i, vs, v) == Of(Sh.Code.switch{e, cs, d}, k, i, vs, v) : T.Touches()}:
  +o = K.and.r(Sc.Exp.is_local(e), L(cs) && L(d), ok)
  +oe = K.and.l(Sc.Exp.is_local(e), L(cs) && L(d), ok)
  +oc = K.and.l(L(cs), L(d), o)
  +qa = K.and.l(Ts.Code.keeps(cs, G.Base()), Ts.Code.keeps(d, G.Base()), q)
  both(T.Exp.touches(Sc.Exp.slice(e), 0, vs, v), T.Next(Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v), +x => Cases(x, G.Group.slice(cs), G.Group.slice(d), k, i, vs, v)), T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(e, 0, vs, v), +x => Cases(x, cs, d, k, i, vs, v)), exp.touches(e, vs, v, h, oe),
    next(Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v), Me.Exp.eval(e, 0, vs, v), +x => Cases(x, G.Group.slice(cs), G.Group.slice(d), k, i, vs, v), +x => Cases(x, cs, d, k, i, vs, v), exp(e, vs, v, h, oe),
      +x => p => both(Of(G.Group.slice(cs), x, 0, vs, v), T.After(Run(G.Group.slice(cs), x, 0, vs, v), ws => ds => Of(G.Group.slice(d), k, i, ws, ds)), Of(cs, x, 0, vs, v), T.After(Run(cs, x, 0, vs, v), ws => ds => Of(d, k, i, ws, ds)), ic(x),
        after(Run(G.Group.slice(cs), x, 0, vs, v), Run(cs, x, 0, vs, v), ws => ds => Of(G.Group.slice(d), k, i, ws, ds), ws => ds => Of(d, k, i, ws, ds), run(cs, x, 0, vs, v, h, oc, qa),
          +ws => +u => +p2 => go(ws)(u)(keeps(cs, x, 0, vs, v, ws, u, h, qa, p2))))))

# LEMMA
def touches(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +h: At0(vs), +ok: Yes(L(c)), +q: Yes(Ts.Code.keeps(c, G.Base()))) -> {Of(G.Group.slice(c), k, i, vs, v) == Of(c, k, i, vs, v) : T.Touches()}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +d}:
      +n = Bool.not(U32.is_eq(w, G.Base()))
      +o = K.and.r(n, Sc.Exp.is_local(e) && L(d), ok)
      +oe = K.and.l(Sc.Exp.is_local(e), L(d), o)
      both(T.Exp.touches(Sc.Exp.slice(e), 0, vs, v), T.Next(Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v), x => Of(G.Group.slice(d), k, i, Me.With(U32, vs, w, 0, x), v)), T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(e, 0, vs, v), x => Of(d, k, i, Me.With(U32, vs, w, 0, x), v)), exp.touches(e, vs, v, h, oe),
        next(Me.Exp.eval(Sc.Exp.slice(e), 0, vs, v), Me.Exp.eval(e, 0, vs, v), x => Of(G.Group.slice(d), k, i, Me.With(U32, vs, w, 0, x), v), x => Of(d, k, i, Me.With(U32, vs, w, 0, x), v), exp(e, vs, v, h, oe),
          +x => p => touches(d, k, i, Me.With(U32, vs, w, 0, x), v, set0(vs, w, x, h, K.and.l(n, Sc.Exp.is_local(e) && L(d), ok)), K.and.r(Sc.Exp.is_local(e), L(d), o), K.and.r(n, Ts.Code.keeps(d, G.Base()), q))))
    case Sh.Code.put{+b, +a, +e, +d}:
      +o2 = K.and.r(Sc.Exp.is_local(a), Sc.Exp.is_local(e) && L(d), K.and.r(Sc.Buffer.is_known(b), Sc.Exp.is_local(a) && (Sc.Exp.is_local(e) && L(d)), ok))
      put.touches(b, a, e, d, k, i, vs, v, h, ok, +ws => +u => z => touches(d, k, i, ws, u, z, K.and.r(Sc.Exp.is_local(e), L(d), o2), q))
    case Sh.Code.if{+t, +a, +b, +d}:
      +o = K.and.r(Sc.Exp.is_local(t), L(a) && (L(b) && L(d)), ok)
      +o2 = K.and.r(L(a), L(b) && L(d), o)
      +qa = K.and.l(Ts.Code.keeps(a, G.Base()), Ts.Code.keeps(b, G.Base()) && Ts.Code.keeps(d, G.Base()), q)
      +q2 = K.and.r(Ts.Code.keeps(a, G.Base()), Ts.Code.keeps(b, G.Base()) && Ts.Code.keeps(d, G.Base()), q)
      arms.touches(t, a, b, d, k, i, vs, v, h, ok, q, touches(a, k, i, vs, v, h, K.and.l(L(a), L(b) && L(d), o), qa), touches(b, k, i, vs, v, h, K.and.l(L(b), L(d), o2), K.and.l(Ts.Code.keeps(b, G.Base()), Ts.Code.keeps(d, G.Base()), q2)),
        +ws => +u => z => touches(d, k, i, ws, u, z, K.and.r(L(b), L(d), o2), K.and.r(Ts.Code.keeps(b, G.Base()), Ts.Code.keeps(d, G.Base()), q2)))
    case Sh.Code.switch{+e, +cs, +d}:
      +o = K.and.r(Sc.Exp.is_local(e), L(cs) && L(d), ok)
      cases.touches(e, cs, d, k, i, vs, v, h, ok, q, +x => touches(cs, x, 0, vs, v, h, K.and.l(L(cs), L(d), o), K.and.l(Ts.Code.keeps(cs, G.Base()), Ts.Code.keeps(d, G.Base()), q)),
        +ws => +u => z => touches(d, k, i, ws, u, z, K.and.r(L(cs), L(d), o), K.and.r(Ts.Code.keeps(cs, G.Base()), Ts.Code.keeps(d, G.Base()), q)))
    case Sh.Code.case{+a, +rest}:
      pick(T.Touches(), U32.is_eq(i, k), Of(G.Group.slice(a), k, i, vs, v), Of(G.Group.slice(rest), k, U32.inc(i), vs, v), Of(a, k, i, vs, v), Of(rest, k, U32.inc(i), vs, v), touches(a, k, i, vs, v, h, K.and.l(L(a), L(rest), ok), K.and.l(Ts.Code.keeps(a, G.Base()), Ts.Code.keeps(rest, G.Base()), q)),
        touches(rest, k, U32.inc(i), vs, v, h, K.and.r(L(a), L(rest), ok), K.and.r(Ts.Code.keeps(a, G.Base()), Ts.Code.keeps(rest, G.Base()), q)))
