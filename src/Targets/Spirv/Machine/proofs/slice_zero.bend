import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./slice.bend as Sc
import ./bulk_slide.bend as B

# A slice that starts at 0 is all of control
# ==========================================
#
# Group.slice(c) of ../group.bend with a start of 0 does what c does, so a law on the slice of a lane is a law on what the lane sees as well: its view is its own slice, and starts at 0. The code c may not ask for the start of
# the slice, nor for the number of the lane (is_free).

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Exp.is_free(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{i}:
      Bool.not(U32.is_eq(G.Base(), i))
    case Sh.Exp.at{+b, i}:
      Sc.Buffer.is_known(b) && Exp.is_free(i)
    case Sh.Exp.op{_, x, y}:
      Exp.is_free(x) && Exp.is_free(y)
    case Sh.Exp.ones{x}:
      Exp.is_free(x)
    case Sh.Exp.pick{c, x, y}:
      Exp.is_free(c) && (Exp.is_free(x) && Exp.is_free(y))
    case Sh.Exp.lane{}:
      False{}

def Code.is_free(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{i, e, d}:
      Bool.not(U32.is_eq(G.Base(), i)) && (Exp.is_free(e) && Code.is_free(d))
    case Sh.Code.put{+b, i, e, d}:
      Sc.Buffer.is_known(b) && (Exp.is_free(i) && (Exp.is_free(e) && Code.is_free(d)))
    case Sh.Code.if{t, a, b, d}:
      Exp.is_free(t) && (Code.is_free(a) && (Code.is_free(b) && Code.is_free(d)))
    case Sh.Code.switch{e, a, d}:
      Exp.is_free(e) && (Code.is_free(a) && Code.is_free(d))
    case Sh.Code.case{a, d}:
      Code.is_free(a) && Code.is_free(d)

# the variables with a start of 0
def Z(+vs: Vs()) -> Vs():
  Me.With(U32, vs, G.Base(), 0, 0)

def Has(+vs: Vs(), +a: U32) -> Data:
  {Me.At(U32, vs, G.Base(), 0) == Some{a} : Maybe<&2, U32>}

def not.no(b: Bool, h: Sc.Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# Expressions
# -----------

def place.of(m: Maybe<&2, U32>, +v: Mm.Buffers, +b: U32) -> {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, j => Some{U32.add(0, j)}), i => Me.Read(v, b, i)) == Maybe.bind(&2, U32, U32, m, j => Me.Read(v, b, j)) : Maybe<&2, U32>}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      %Equal.sym(U32, U32.add(0, j), j, Gr.zero.l(j)) : {Me.Read(v, b, _) == Me.Read(v, b, j) : Maybe<&2, U32>}
      {==}

def index.of(m: Maybe<&2, U32>) -> {Maybe.bind(&2, U32, U32, m, j => Some{U32.add(0, j)}) == m : Maybe<&2, U32>}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      %Equal.sym(U32, U32.add(0, j), j, Gr.zero.l(j)) : {Some{_} == Some{j} : Maybe<&2, U32>}
      {==}

# the word i of the buffer b. m: the place in the slice
def place(+m: Maybe<&2, U32>, +xs: Vs(), +v: Mm.Buffers, +b: U32, +e: {Me.At(U32, xs, G.Base(), 0) == Some{0} : Maybe<&2, U32>}) ->
  {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, xs, G.Base(), 0), +s => Maybe.bind(&2, U32, U32, m, j => Some{U32.add(s, j)})), i => Me.Read(v, b, i)) == Maybe.bind(&2, U32, U32, m, j => Me.Read(v, b, j)) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, xs, G.Base(), 0), Some{0}, e) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +s => Maybe.bind(&2, U32, U32, m, j => Some{U32.add(s, j)})), i => Me.Read(v, b, i)) == Maybe.bind(&2, U32, U32, m, j => Me.Read(v, b, j)) : Maybe<&2, U32>}
  place.of(m, v, b)

def at(+b: U32, +i: Sh.Exp, +m: U32, +xs: Vs(), +v: Mm.Buffers, +k: Sc.Yes(Sc.Buffer.is_known(b)), +e: {Me.At(U32, xs, G.Base(), 0) == Some{0} : Maybe<&2, U32>}) ->
  {Me.Exp.eval(Sh.Exp.at{b, G.Group.index(b, i)}, m, xs, v) == Maybe.bind(&2, U32, U32, Me.Exp.eval(i, m, xs, v), j => Me.Read(v, b, j)) : Maybe<&2, U32>}:
  Sc.known(b, c => {Me.Exp.eval(Sh.Exp.at{c, G.Group.index(c, i)}, m, xs, v) == Maybe.bind(&2, U32, U32, Me.Exp.eval(i, m, xs, v), j => Me.Read(v, c, j)) : Maybe<&2, U32>}, k, place(Me.Exp.eval(i, m, xs, v), xs, v, 0, e), {==}, {==}, {==})

# where a write goes
def index(+b: U32, +i: Sh.Exp, +m: U32, +xs: Vs(), +v: Mm.Buffers, +k: Sc.Yes(Sc.Buffer.is_known(b)), +e: {Me.At(U32, xs, G.Base(), 0) == Some{0} : Maybe<&2, U32>}) -> {Me.Exp.eval(G.Group.index(b, i), m, xs, v) == Me.Exp.eval(i, m, xs, v) : Maybe<&2, U32>}:
  Sc.known(b, c => {Me.Exp.eval(G.Group.index(c, i), m, xs, v) == Me.Exp.eval(i, m, xs, v) : Maybe<&2, U32>}, k,
    (%Equal.sym(Maybe<&2, U32>, Me.At(U32, xs, G.Base(), 0), Some{0}, e) : {Maybe.bind(&2, U32, U32, _, +s => Maybe.bind(&2, U32, U32, Me.Exp.eval(i, m, xs, v), j => Some{U32.add(s, j)})) == Me.Exp.eval(i, m, xs, v) : Maybe<&2, U32>}; index.of(Me.Exp.eval(i, m, xs, v))), {==}, {==}, {==})

def zero.is(+vs: Vs(), +a: U32, h: Has(vs, a)) -> {Me.At(U32, Z(vs), G.Base(), 0) == Some{0} : Maybe<&2, U32>}:
  B.with.same(vs, G.Base(), 0, 0, a, h)

# LEMMA
def exp(e: Sh.Exp, +m: U32, +n: U32, +vs: Vs(), +v: Mm.Buffers, +a: U32, +h: Has(vs, a), +ok: Sc.Yes(Exp.is_free(e))) -> {Me.Exp.eval(Sc.Exp.slice(e), m, Z(vs), v) == Me.Exp.eval(e, n, vs, v) : Maybe<&2, U32>}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{+i}:
      B.with.other(vs, G.Base(), i, 0, 0, not.no(U32.is_eq(G.Base(), i), ok))
    case Sh.Exp.at{+b, +i}:
      +k = K.and.l(Sc.Buffer.is_known(b), Exp.is_free(i), ok)
      Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Sc.Exp.slice(Sh.Exp.at{b, i}), m, Z(vs), v), Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(i), m, Z(vs), v), j => Me.Read(v, b, j)), Me.Exp.eval(Sh.Exp.at{b, i}, n, vs, v), at(b, Sc.Exp.slice(i), m, Z(vs), v, k, zero.is(vs, a, h)),
        (%exp(i, m, n, vs, v, a, h, K.and.r(Sc.Buffer.is_known(b), Exp.is_free(i), ok)) : {Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(i), m, Z(vs), v), j => Me.Read(v, b, j)) == Maybe.bind(&2, U32, U32, _, j => Me.Read(v, b, j)) : Maybe<&2, U32>}; {==}))
    case Sh.Exp.op{+o, +x, +y}:
      +f = Exp.is_free(x)
      +g = Exp.is_free(y)
      %exp(x, m, n, vs, v, a, h, K.and.l(f, g, ok)) : {Me.Exp.eval(Sc.Exp.slice(Sh.Exp.op{o, x, y}), m, Z(vs), v) == Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), d => Me.Bin.eval(o, c, d))) : Maybe<&2, U32>}
      %exp(y, m, n, vs, v, a, h, K.and.r(f, g, ok)) : {Me.Exp.eval(Sc.Exp.slice(Sh.Exp.op{o, x, y}), m, Z(vs), v) == Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(x), m, Z(vs), v), +c => Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, c, d))) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.ones{+x}:
      %exp(x, m, n, vs, v, a, h, ok) : {Me.Exp.eval(Sc.Exp.slice(Sh.Exp.ones{x}), m, Z(vs), v) == Maybe.bind(&2, U32, U32, _, c => Some{Me.Ones(c)}) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.pick{+c, +x, +y}:
      +f = Exp.is_free(c)
      +g = Exp.is_free(x)
      +q = Exp.is_free(y)
      +k = K.and.r(f, g && q, ok)
      +l = {Me.Exp.eval(Sc.Exp.slice(Sh.Exp.pick{c, x, y}), m, Z(vs), v) : Maybe<&2, U32>}
      %exp(c, m, n, vs, v, a, h, K.and.l(f, g && q, ok)) : {l == Maybe.bind(&2, U32, U32, _, +r => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, v), +s => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), d => Some{Me.Pick(r, s, d)}))) : Maybe<&2, U32>}
      %exp(x, m, n, vs, v, a, h, K.and.l(g, q, k)) : {l == Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(c), m, Z(vs), v), +r => Maybe.bind(&2, U32, U32, _, +s => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), d => Some{Me.Pick(r, s, d)}))) : Maybe<&2, U32>}
      %exp(y, m, n, vs, v, a, h, K.and.r(g, q, k)) : {l == Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(c), m, Z(vs), v), +r => Maybe.bind(&2, U32, U32, Me.Exp.eval(Sc.Exp.slice(x), m, Z(vs), v), +s => Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(r, s, d)}))) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.lane{}:
      K.ff({Me.Exp.eval(Sc.Exp.slice(Sh.Exp.lane{}), m, Z(vs), v) == Some{n} : Maybe<&2, U32>}, ok)

# Code
# ----

# the end o of the run on the slice and the end p of the other one: both fail, or they are the same but for the start
def Rel(o: End(), p: End(), +a: U32) -> Data:
  match p:
    case None{}:
      {o == None{} : End()}
    case Some{Me.St{+ws, +u}}:
      Gc.And({o == Some{Me.St{Z(ws), u}} : End()}, Has(ws, a))

def bind(-A: Data, m: Maybe<&2, A>, +a: U32, -f: A -> End(), -g: A -> End(), h: @+x: A -> Rel(f(x), g(x), a)) -> Rel(Maybe.bind(&2, A, Me.St, m, f), Maybe.bind(&2, A, Me.St, m, g), a):
  match m:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def then(+o: End(), p: End(), +a: U32, -f: Vs() -> Mm.Buffers -> End(), -g: Vs() -> Mm.Buffers -> End(), r: Rel(o, p, a), h: @+ws: Vs() -> @+u: Mm.Buffers -> Has(ws, a) -> Rel(f(Z(ws))(u), g(ws)(u), a)) -> Rel(Me.St.then(o, f), Me.St.then(p, g), a):
  match p r:
    case None{} e:
      %Equal.sym(End(), o, None{}, e) : {Me.St.then(_, f) == None{} : End()}
      {==}
    case Some{Me.St{+ws, +u}} Tuple{e, b}:
      %Equal.sym(End(), o, Some{Me.St{Z(ws), u}}, e) : Rel(Me.St.then(_, f), g(ws)(u), a)
      h(ws)(u)(b)

def pick(q: Bool, +o1: End(), +o2: End(), +p1: End(), +p2: End(), +a: U32, x: Rel(o1, p1, a), y: Rel(o2, p2, a)) -> Rel(Bool.pick(End(), q, o1, o2), Bool.pick(End(), q, p1, p2), a):
  match q:
    case True{}:
      x
    case False{}:
      y

def has.set(+vs: Vs(), +w: U32, +x: U32, +a: U32, +ne: {U32.is_eq(G.Base(), w) == False{} : Bool}, h: Has(vs, a)) -> Has(Me.With(U32, vs, w, 0, x), a):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, w, 0, x), G.Base(), 0), Me.At(U32, vs, G.Base(), 0), Some{a}, B.with.other(vs, w, G.Base(), 0, x, Q.eq.sym(G.Base(), w, False{}, ne)), h)

# LEMMA
def code(c: Sh.Code, +m: U32, +n: U32, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +a: U32, +h: Has(vs, a), +ok: Sc.Yes(Code.is_free(c))) -> Rel(Me.Code.run(G.Group.slice(c), m, k, i, Z(vs), v), Me.Code.run(c, n, k, i, vs, v), a):
  match c:
    case Sh.Code.end{}:
      ({==}, h)
    case Sh.Code.set{+w, +e, +d}:
      +o1 = Bool.not(U32.is_eq(G.Base(), w))
      +o2 = Exp.is_free(e)
      +o3 = Code.is_free(d)
      +k2 = K.and.r(o1, o2 && o3, ok)
      +ne = not.no(U32.is_eq(G.Base(), w), K.and.l(o1, o2 && o3, ok))
      %exp(e, m, n, vs, v, a, h, K.and.l(o2, o3, k2)) : Rel(Me.Code.run(G.Group.slice(Sh.Code.set{w, e, d}), m, k, i, Z(vs), v), Maybe.bind(&2, U32, Me.St, _, x => Me.Code.run(d, n, k, i, Me.With(U32, vs, w, 0, x), v)), a)
      bind(U32, Me.Exp.eval(Sc.Exp.slice(e), m, Z(vs), v), a, x => Me.Code.run(G.Group.slice(d), m, k, i, Me.With(U32, Z(vs), w, 0, x), v), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, w, 0, x), v), +x =>
        (%B.with.comm(vs, w, G.Base(), 0, x, 0, Q.eq.sym(G.Base(), w, False{}, ne)) : Rel(Me.Code.run(G.Group.slice(d), m, k, i, _, v), Me.Code.run(d, n, k, i, Me.With(U32, vs, w, 0, x), v), a);
          code(d, m, n, k, i, Me.With(U32, vs, w, 0, x), v, a, has.set(vs, w, x, a, ne, h), K.and.r(o2, o3, k2))))
    case Sh.Code.put{+b, +j, +e, +d}:
      +o1 = Sc.Buffer.is_known(b)
      +o2 = Exp.is_free(j)
      +o3 = Exp.is_free(e)
      +o4 = Code.is_free(d)
      +k2 = K.and.r(o1, o2 && (o3 && o4), ok)
      +k3 = K.and.r(o2, o3 && o4, k2)
      +l = {Me.Code.run(G.Group.slice(Sh.Code.put{b, j, e, d}), m, k, i, Z(vs), v) : End()}
      +x1 = {Me.Exp.eval(Sc.Exp.slice(j), m, Z(vs), v) : Maybe<&2, U32>}
      +x2 = {Me.Exp.eval(Sc.Exp.slice(e), m, Z(vs), v) : Maybe<&2, U32>}
      %exp(j, m, n, vs, v, a, h, K.and.l(o2, o3 && o4, k2)) : Rel(l, Maybe.bind(&2, U32, Me.St, _, +p => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, p, x), cs => Me.Code.run(d, n, k, i, vs, cs)))), a)
      %exp(e, m, n, vs, v, a, h, K.and.l(o3, o4, k3)) : Rel(l, Maybe.bind(&2, U32, Me.St, x1, +p => Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, p, x), cs => Me.Code.run(d, n, k, i, vs, cs)))), a)
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(j)), m, Z(vs), v), x1, index(b, Sc.Exp.slice(j), m, Z(vs), v, K.and.l(o1, o2 && (o3 && o4), ok), zero.is(vs, a, h))) :
        Rel(Maybe.bind(&2, U32, Me.St, _, +p => Maybe.bind(&2, U32, Me.St, x2, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, p, x), cs => Me.Code.run(G.Group.slice(d), m, k, i, Z(vs), cs)))),
          Maybe.bind(&2, U32, Me.St, x1, +p => Maybe.bind(&2, U32, Me.St, x2, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, p, x), cs => Me.Code.run(d, n, k, i, vs, cs)))), a)
      bind(U32, x1, a, +p => Maybe.bind(&2, U32, Me.St, x2, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, p, x), cs => Me.Code.run(G.Group.slice(d), m, k, i, Z(vs), cs))), +p => Maybe.bind(&2, U32, Me.St, x2, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, p, x), cs => Me.Code.run(d, n, k, i, vs, cs))), +p =>
        bind(U32, x2, a, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, p, x), cs => Me.Code.run(G.Group.slice(d), m, k, i, Z(vs), cs)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, p, x), cs => Me.Code.run(d, n, k, i, vs, cs)), +x =>
          bind(Mm.Buffers, Me.Write(v, b, p, x), a, cs => Me.Code.run(G.Group.slice(d), m, k, i, Z(vs), cs), cs => Me.Code.run(d, n, k, i, vs, cs), +cs => code(d, m, n, k, i, vs, cs, a, h, K.and.r(o3, o4, k3)))))
    case Sh.Code.if{+t, +c1, +c2, +d}:
      +o1 = Exp.is_free(t)
      +o2 = Code.is_free(c1)
      +o3 = Code.is_free(c2)
      +o4 = Code.is_free(d)
      +k2 = K.and.r(o1, o2 && (o3 && o4), ok)
      +k3 = K.and.r(o2, o3 && o4, k2)
      %exp(t, m, n, vs, v, a, h, K.and.l(o1, o2 && (o3 && o4), ok)) : Rel(Me.Code.run(G.Group.slice(Sh.Code.if{t, c1, c2, d}), m, k, i, Z(vs), v), Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, v), Me.Code.run(c2, n, k, i, vs, v)), ws => cs => Me.Code.run(d, n, k, i, ws, cs))), a)
      bind(U32, Me.Exp.eval(Sc.Exp.slice(t), m, Z(vs), v), a, x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(G.Group.slice(c1), m, k, i, Z(vs), v), Me.Code.run(G.Group.slice(c2), m, k, i, Z(vs), v)), ws => cs => Me.Code.run(G.Group.slice(d), m, k, i, ws, cs)),
        x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, v), Me.Code.run(c2, n, k, i, vs, v)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), +x =>
          then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(G.Group.slice(c1), m, k, i, Z(vs), v), Me.Code.run(G.Group.slice(c2), m, k, i, Z(vs), v)), Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, v), Me.Code.run(c2, n, k, i, vs, v)), a,
            ws => cs => Me.Code.run(G.Group.slice(d), m, k, i, ws, cs), ws => cs => Me.Code.run(d, n, k, i, ws, cs),
            pick(U32.is_ne(x, 0), Me.Code.run(G.Group.slice(c1), m, k, i, Z(vs), v), Me.Code.run(G.Group.slice(c2), m, k, i, Z(vs), v), Me.Code.run(c1, n, k, i, vs, v), Me.Code.run(c2, n, k, i, vs, v), a, code(c1, m, n, k, i, vs, v, a, h, K.and.l(o2, o3 && o4, k2)), code(c2, m, n, k, i, vs, v, a, h, K.and.l(o3, o4, k3))),
            +ws => +u => +g => code(d, m, n, k, i, ws, u, a, g, K.and.r(o3, o4, k3))))
    case Sh.Code.switch{+e, +c1, +d}:
      +o1 = Exp.is_free(e)
      +o2 = Code.is_free(c1)
      +o3 = Code.is_free(d)
      +k2 = K.and.r(o1, o2 && o3, ok)
      %exp(e, m, n, vs, v, a, h, K.and.l(o1, o2 && o3, ok)) : Rel(Me.Code.run(G.Group.slice(Sh.Code.switch{e, c1, d}), m, k, i, Z(vs), v), Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Me.Code.run(c1, n, x, 0, vs, v), ws => cs => Me.Code.run(d, n, k, i, ws, cs))), a)
      bind(U32, Me.Exp.eval(Sc.Exp.slice(e), m, Z(vs), v), a, x => Me.St.then(Me.Code.run(G.Group.slice(c1), m, x, 0, Z(vs), v), ws => cs => Me.Code.run(G.Group.slice(d), m, k, i, ws, cs)), x => Me.St.then(Me.Code.run(c1, n, x, 0, vs, v), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), +x =>
        then(Me.Code.run(G.Group.slice(c1), m, x, 0, Z(vs), v), Me.Code.run(c1, n, x, 0, vs, v), a, ws => cs => Me.Code.run(G.Group.slice(d), m, k, i, ws, cs), ws => cs => Me.Code.run(d, n, k, i, ws, cs), code(c1, m, n, x, 0, vs, v, a, h, K.and.l(o2, o3, k2)),
          +ws => +u => +g => code(d, m, n, k, i, ws, u, a, g, K.and.r(o2, o3, k2))))
    case Sh.Code.case{+c1, +d}:
      +o1 = Code.is_free(c1)
      +o2 = Code.is_free(d)
      pick(U32.is_eq(i, k), Me.Code.run(G.Group.slice(c1), m, k, i, Z(vs), v), Me.Code.run(G.Group.slice(d), m, k, U32.inc(i), Z(vs), v), Me.Code.run(c1, n, k, i, vs, v), Me.Code.run(d, n, k, U32.inc(i), vs, v), a, code(c1, m, n, k, i, vs, v, a, h, K.and.l(o1, o2, ok)), code(d, m, n, k, U32.inc(i), vs, v, a, h, K.and.r(o1, o2, ok)))

# LEMMA: WHAT A SLICE AT 0 DOES, THE CODE DOES. The run on the slice has an end, so the other one has the same, with the start as it was
def Same(+c: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +a: U32, +xs: Vs(), +u: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), ws => Gc.And({Me.Code.run(c, n, 0, 0, vs, v) == Some{Me.St{ws, u}} : End()}, Gc.And({xs == Z(ws) : Vs()}, Has(ws, a))))

def St.vars(s: Me.St) -> Vs():
  match s:
    case Me.St{vs, _}:
      vs

def St.mem(s: Me.St) -> Mm.Buffers:
  match s:
    case Me.St{_, u}:
      u

def none.some(+x: Me.St, e: {Some{x} == None{} : End()}) -> Empty:
  K.ff(Empty, Equal.cong(End(), Bool, m => Maybe.is_none(&2, Me.St, m), Some{x}, None{}, e))

def same.of(p: End(), +c: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +a: U32, +xs: Vs(), +u: Mm.Buffers, +e: {Me.Code.run(c, n, 0, 0, vs, v) == p : End()}, r: Rel(Some{Me.St{xs, u}}, p, a)) -> Same(c, n, vs, v, a, xs, u):
  match p r:
    case None{} q:
      Empty.absurd(Same(c, n, vs, v, a, xs, u), none.some(Me.St{xs, u}, q))
    case Some{Me.St{+ws, +y}} Tuple{+q, b}:
      +t = {K.some.inj(Me.St, Me.St{xs, u}, Me.St{Z(ws), y}, q) : {Me.St{xs, u} == Me.St{Z(ws), y} : Me.St}}
      (ws, ((%Equal.sym(Mm.Buffers, u, y, Equal.cong(Me.St, Mm.Buffers, z => St.mem(z), Me.St{xs, u}, Me.St{Z(ws), y}, t)) : {Me.Code.run(c, n, 0, 0, vs, v) == Some{Me.St{ws, _}} : End()}; e), (Equal.cong(Me.St, Vs(), z => St.vars(z), Me.St{xs, u}, Me.St{Z(ws), y}, t), b)))

def same(+c: Sh.Code, +m: U32, +n: U32, +vs: Vs(), +v: Mm.Buffers, +a: U32, +xs: Vs(), +u: Mm.Buffers, +h: Has(vs, a), +ok: Sc.Yes(Code.is_free(c)), run: {Me.Code.run(G.Group.slice(c), m, 0, 0, Z(vs), v) == Some{Me.St{xs, u}} : End()}) -> Same(c, n, vs, v, a, xs, u):
  same.of(Me.Code.run(c, n, 0, 0, vs, v), c, n, vs, v, a, xs, u, {==}, (%run : Rel(_, Me.Code.run(c, n, 0, 0, vs, v), a); code(c, m, n, 0, 0, vs, v, a, h, ok)))

# the code of a late result asks for neither
def late.free() -> Sc.Yes(Code.is_free(G.Late())):
  {==}
