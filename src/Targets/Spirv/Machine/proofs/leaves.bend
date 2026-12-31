# What the run of one code leaves to another
# ==========================================
#
# A code d sets some variables, and writes to some buffers. What another code or an expression says that names none of them is the same after d. In particular: a code c that changes nothing still changes nothing after d (over).

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/proofs/alone.bend as Al
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lets.bend as L
import ./writes.bend as W
import ./rooms.bend as Ro

def Vs() -> Data:
  List<&2, U32>

def Run(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(c, n, 0, 0, vs, bs)

def Ran(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  {Run(c, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}

# Steps of a run
# --------------

def bind(-A: Data, -B: Data, +m: Maybe<&2, A>, -f: A -> Maybe<&2, B>, +x: A, +y: Maybe<&2, B>, e: {m == Some{x} : Maybe<&2, A>}, h: {f(x) == y : Maybe<&2, B>}) -> {Maybe.bind(&2, A, B, m, f) == y : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, A>, m, Some{x}, e) : {Maybe.bind(&2, A, B, _, f) == y : Maybe<&2, B>}
  h

def then(+m: Maybe<&2, Me.St>, -f: Vs() -> Mm.Buffers -> Maybe<&2, Me.St>, +us: Vs(), +ds: Mm.Buffers, +y: Maybe<&2, Me.St>, e: {m == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, h: {f(us)(ds) == y : Maybe<&2, Me.St>}) -> {Me.St.then(m, f) == y : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{us, ds}}, e) : {Me.St.then(_, f) == y : Maybe<&2, Me.St>}
  h

def St.vs(x: Me.St) -> Vs():
  match x:
    case Me.St{vs, _}:
      vs

def St.bs(x: Me.St) -> Mm.Buffers:
  match x:
    case Me.St{_, bs}:
      bs

def end.vs(+vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, h: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {vs == ws : Vs()}:
  Equal.cong(Me.St, Vs(), x => St.vs(x), Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h))

def end.bs(+vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, h: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {bs == cs : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, x => St.bs(x), Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h))

# Two variables
# -------------

def swap.no(-G: Type, +j: U32, +i: U32, +k: U32, a: {U32.is_eq(j, i) == True{} : Bool}, b: {U32.is_eq(j, k) == True{} : Bool}, ne: {U32.is_eq(i, k) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, U32.is_eq(i, k), True{}, Equal.sym(Bool, U32.is_eq(i, k), False{}, ne), (%No.eq.of(j, i, a) : {U32.is_eq(_, k) == True{} : Bool}; b)))

def swap.if(p: Bool, q: Bool, +y: U32, +rest: Vs(), +i: U32, +k: U32, +j: U32, +x: U32, +z: U32, +e: {U32.is_eq(j, i) == p : Bool}, +f: {U32.is_eq(j, k) == q : Bool}, +ne: {U32.is_eq(i, k) == False{} : Bool},
    next: {Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j), z) == Me.With(U32, Me.With(U32, rest, k, U32.inc(j), z), i, U32.inc(j), x) : Vs()}) ->
    {Me.With(U32, Bool.pick(Vs(), p, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), k, j, z) == Me.With(U32, Bool.pick(Vs(), q, Con{z, rest}, Con{y, Me.With(U32, rest, k, U32.inc(j), z)}), i, j, x) : Vs()}:
  match p q:
    case True{} True{}:
      swap.no({Me.With(U32, Con{x, rest}, k, j, z) == Me.With(U32, Con{z, rest}, i, j, x) : Vs()}, j, i, k, e, f, ne)
    case True{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, k), False{}, f) : {Bool.pick(Vs(), _, Con{z, rest}, Con{x, Me.With(U32, rest, k, U32.inc(j), z)}) == Me.With(U32, Con{y, Me.With(U32, rest, k, U32.inc(j), z)}, i, j, x) : Vs()}
      %Equal.sym(Bool, U32.is_eq(j, i), True{}, e) : {Con{x, Me.With(U32, rest, k, U32.inc(j), z)} == Bool.pick(Vs(), _, Con{x, Me.With(U32, rest, k, U32.inc(j), z)}, Con{y, Me.With(U32, Me.With(U32, rest, k, U32.inc(j), z), i, U32.inc(j), x)}) : Vs()}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, k), True{}, f) : {Bool.pick(Vs(), _, Con{z, Me.With(U32, rest, i, U32.inc(j), x)}, Con{y, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j), z)}) == Me.With(U32, Con{z, rest}, i, j, x) : Vs()}
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : {Con{z, Me.With(U32, rest, i, U32.inc(j), x)} == Bool.pick(Vs(), _, Con{x, rest}, Con{z, Me.With(U32, rest, i, U32.inc(j), x)}) : Vs()}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, k), False{}, f) : {Bool.pick(Vs(), _, Con{z, Me.With(U32, rest, i, U32.inc(j), x)}, Con{y, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j), z)}) == Me.With(U32, Con{y, Me.With(U32, rest, k, U32.inc(j), z)}, i, j, x) : Vs()}
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : {Con{y, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j), z)} == Bool.pick(Vs(), _, Con{x, Me.With(U32, rest, k, U32.inc(j), z)}, Con{y, Me.With(U32, Me.With(U32, rest, k, U32.inc(j), z), i, U32.inc(j), x)}) : Vs()}
      Equal.cong(Vs(), Vs(), r => Con{y, r}, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j), z), Me.With(U32, Me.With(U32, rest, k, U32.inc(j), z), i, U32.inc(j), x), next)

def swap(vs: Vs(), +i: U32, +k: U32, +j: U32, +x: U32, +z: U32, +ne: {U32.is_eq(i, k) == False{} : Bool}) -> {Me.With(U32, Me.With(U32, vs, i, j, x), k, j, z) == Me.With(U32, Me.With(U32, vs, k, j, z), i, j, x) : Vs()}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      swap.if(U32.is_eq(j, i), U32.is_eq(j, k), y, rest, i, k, j, x, z, {==}, {==}, ne, swap(rest, i, k, U32.inc(j), x, z, ne))

def twice.if(p: Bool, +y: U32, +rest: Vs(), +i: U32, +j: U32, +x: U32, +z: U32, +e: {U32.is_eq(j, i) == p : Bool}, next: {Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j), z) == Me.With(U32, rest, i, U32.inc(j), z) : Vs()}) ->
    {Me.With(U32, Bool.pick(Vs(), p, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), i, j, z) == Bool.pick(Vs(), p, Con{z, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), z)}) : Vs()}:
  match p:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, i), True{}, e) : {Bool.pick(Vs(), _, Con{z, rest}, Con{x, Me.With(U32, rest, i, U32.inc(j), z)}) == Con{z, rest} : Vs()}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : {Bool.pick(Vs(), _, Con{z, Me.With(U32, rest, i, U32.inc(j), x)}, Con{y, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j), z)}) == Con{y, Me.With(U32, rest, i, U32.inc(j), z)} : Vs()}
      Equal.cong(Vs(), Vs(), r => Con{y, r}, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j), z), Me.With(U32, rest, i, U32.inc(j), z), next)

# the last value counts
def twice(vs: Vs(), +i: U32, +j: U32, +x: U32, +z: U32) -> {Me.With(U32, Me.With(U32, vs, i, j, x), i, j, z) == Me.With(U32, vs, i, j, z) : Vs()}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      twice.if(U32.is_eq(j, i), y, rest, i, j, x, z, {==}, twice(rest, i, U32.inc(j), x, z))

# A variable that is not named
# ----------------------------

def Exp.free(e: Sh.Exp, +k: U32) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{i}:
      Bool.not(U32.is_eq(k, i))
    case Sh.Exp.at{_, i}:
      Exp.free(i, k)
    case Sh.Exp.op{_, x, y}:
      Exp.free(x, k) && Exp.free(y, k)
    case Sh.Exp.ones{x}:
      Exp.free(x, k)
    case Sh.Exp.pick{c, x, y}:
      Exp.free(c, k) && (Exp.free(x, k) && Exp.free(y, k))
    case Sh.Exp.lane{}:
      True{}

# c does not name the variable k, and has no switch
def Free(c: Sh.Code, +k: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{i, e, d}:
      Bool.not(U32.is_eq(k, i)) && (Exp.free(e, k) && Free(d, k))
    case Sh.Code.put{_, a, e, d}:
      Exp.free(a, k) && (Exp.free(e, k) && Free(d, k))
    case Sh.Code.if{t, a, b, d}:
      Exp.free(t, k) && (Free(a, k) && (Free(b, k) && Free(d, k)))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Eval(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Maybe<&2, U32>:
  Me.Exp.eval(e, n, vs, bs)

def eval.with(e: Sh.Exp, +k: U32, +a: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +w: {Exp.free(e, k) == True{} : Bool}) -> {Eval(e, n, Me.With(U32, vs, k, 0, a), bs) == Eval(e, n, vs, bs) : Maybe<&2, U32>}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{+i}:
      L.with.other(vs, k, i, 0, a, K.not.t(U32.is_eq(k, i), w))
    case Sh.Exp.at{+b, +i}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Maybe.bind(&2, U32, U32, m, j => Me.Read(bs, b, j)), Eval(i, n, Me.With(U32, vs, k, 0, a), bs), Eval(i, n, vs, bs), eval.with(i, k, a, n, vs, bs, w))
    case Sh.Exp.op{+o, +x, +y}:
      %Equal.sym(Maybe<&2, U32>, Eval(x, n, Me.With(U32, vs, k, 0, a), bs), Eval(x, n, vs, bs), eval.with(x, k, a, n, vs, bs, K.and.l(Exp.free(x, k), Exp.free(y, k), w))) :
        {Maybe.bind(&2, U32, U32, _, +p => Maybe.bind(&2, U32, U32, Eval(y, n, Me.With(U32, vs, k, 0, a), bs), q => Me.Bin.eval(o, p, q))) == Eval(Sh.Exp.op{o, x, y}, n, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Eval(y, n, Me.With(U32, vs, k, 0, a), bs), Eval(y, n, vs, bs), eval.with(y, k, a, n, vs, bs, K.and.r(Exp.free(x, k), Exp.free(y, k), w))) :
        {Maybe.bind(&2, U32, U32, Eval(x, n, vs, bs), +p => Maybe.bind(&2, U32, U32, _, q => Me.Bin.eval(o, p, q))) == Eval(Sh.Exp.op{o, x, y}, n, vs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.ones{+x}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Maybe.bind(&2, U32, U32, m, p => Some{Me.Ones(p)}), Eval(x, n, Me.With(U32, vs, k, 0, a), bs), Eval(x, n, vs, bs), eval.with(x, k, a, n, vs, bs, w))
    case Sh.Exp.pick{+c, +x, +y}:
      +r = K.and.r(Exp.free(c, k), Exp.free(x, k) && Exp.free(y, k), w)
      %Equal.sym(Maybe<&2, U32>, Eval(c, n, Me.With(U32, vs, k, 0, a), bs), Eval(c, n, vs, bs), eval.with(c, k, a, n, vs, bs, K.and.l(Exp.free(c, k), Exp.free(x, k) && Exp.free(y, k), w))) :
        {Maybe.bind(&2, U32, U32, _, +p => Maybe.bind(&2, U32, U32, Eval(x, n, Me.With(U32, vs, k, 0, a), bs), +q => Maybe.bind(&2, U32, U32, Eval(y, n, Me.With(U32, vs, k, 0, a), bs), r => Some{Me.Pick(p, q, r)}))) == Eval(Sh.Exp.pick{c, x, y}, n, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Eval(x, n, Me.With(U32, vs, k, 0, a), bs), Eval(x, n, vs, bs), eval.with(x, k, a, n, vs, bs, K.and.l(Exp.free(x, k), Exp.free(y, k), r))) :
        {Maybe.bind(&2, U32, U32, Eval(c, n, vs, bs), +p => Maybe.bind(&2, U32, U32, _, +q => Maybe.bind(&2, U32, U32, Eval(y, n, Me.With(U32, vs, k, 0, a), bs), r => Some{Me.Pick(p, q, r)}))) == Eval(Sh.Exp.pick{c, x, y}, n, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Eval(y, n, Me.With(U32, vs, k, 0, a), bs), Eval(y, n, vs, bs), eval.with(y, k, a, n, vs, bs, K.and.r(Exp.free(x, k), Exp.free(y, k), r))) :
        {Maybe.bind(&2, U32, U32, Eval(c, n, vs, bs), +p => Maybe.bind(&2, U32, U32, Eval(x, n, vs, bs), +q => Maybe.bind(&2, U32, U32, _, r => Some{Me.Pick(p, q, r)}))) == Eval(Sh.Exp.pick{c, x, y}, n, vs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.lane{}:
      {==}

# the same value, with the other variable
def eval.to(+e: Sh.Exp, +k: U32, +a: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, +w: {Exp.free(e, k) == True{} : Bool}, h: {Eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> {Eval(e, n, Me.With(U32, vs, k, 0, a), bs) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Eval(e, n, Me.With(U32, vs, k, 0, a), bs), Eval(e, n, vs, bs), Some{x}, eval.with(e, k, a, n, vs, bs, w), h)

# the same run, with the other variable
def With(+c: Sh.Code, +k: U32, +a: U32) -> Type:
  @+n: U32 -> @+vs: Vs() -> @+bs: Mm.Buffers -> @+ws: Vs() -> @+cs: Mm.Buffers -> Ran(c, n, vs, bs, ws, cs) -> Ran(c, n, Me.With(U32, vs, k, 0, a), bs, Me.With(U32, ws, k, 0, a), cs)

def run.end(+k: U32, +a: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +h: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {Some{Me.St{Me.With(U32, vs, k, 0, a), bs}} == Some{Me.St{Me.With(U32, ws, k, 0, a), cs}} : Maybe<&2, Me.St>}:
  %end.vs(vs, bs, ws, cs, h) : {Some{Me.St{Me.With(U32, vs, k, 0, a), bs}} == Some{Me.St{Me.With(U32, _, k, 0, a), cs}} : Maybe<&2, Me.St>}
  %end.bs(vs, bs, ws, cs, h) : {Some{Me.St{Me.With(U32, vs, k, 0, a), bs}} == Some{Me.St{Me.With(U32, vs, k, 0, a), _}} : Maybe<&2, Me.St>}
  {==}

def run.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +a: U32, +ne: {U32.is_eq(k, i) == False{} : Bool}, +w: {Exp.free(e, k) == True{} : Bool}, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, next: With(d, k, a),
    s: Sigma<U32, x => {Eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & Ran(d, n, Me.With(U32, vs, i, 0, x), bs, ws, cs)>) -> Ran(Sh.Code.set{i, e, d}, n, Me.With(U32, vs, k, 0, a), bs, Me.With(U32, ws, k, 0, a), cs):
  match s:
    case (+x, (e1, h)):
      bind(U32, Me.St, Eval(e, n, Me.With(U32, vs, k, 0, a), bs), y => Run(d, n, Me.With(U32, Me.With(U32, vs, k, 0, a), i, 0, y), bs), x, Some{Me.St{Me.With(U32, ws, k, 0, a), cs}}, eval.to(e, k, a, n, vs, bs, x, w, e1),
        (%Equal.sym(Vs(), Me.With(U32, Me.With(U32, vs, k, 0, a), i, 0, x), Me.With(U32, Me.With(U32, vs, i, 0, x), k, 0, a), swap(vs, k, i, 0, a, x, ne)) : Ran(d, n, _, bs, Me.With(U32, ws, k, 0, a), cs); next(n)(Me.With(U32, vs, i, 0, x))(bs)(ws)(cs)(h)))

def run.write(+b: U32, +j: U32, +x: U32, +d: Sh.Code, +k: U32, +a: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, next: With(d, k, a),
    s: Sigma<Mm.Buffers, ds => {Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & Ran(d, n, vs, ds, ws, cs)>) -> {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, Me.With(U32, vs, k, 0, a), ds)) == Some{Me.St{Me.With(U32, ws, k, 0, a), cs}} : Maybe<&2, Me.St>}:
  match s:
    case (+ds, (e1, h)):
      bind(Mm.Buffers, Me.St, Me.Write(bs, b, j, x), z => Run(d, n, Me.With(U32, vs, k, 0, a), z), ds, Some{Me.St{Me.With(U32, ws, k, 0, a), cs}}, e1, next(n)(vs)(ds)(ws)(cs)(h))

def run.value(+b: U32, +j: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +a: U32, +w: {Exp.free(e, k) == True{} : Bool}, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, next: With(d, k, a),
    s: Sigma<U32, x => {Eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, vs, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) ->
    {Maybe.bind(&2, U32, Me.St, Eval(e, n, Me.With(U32, vs, k, 0, a), bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, Me.With(U32, vs, k, 0, a), ds))) == Some{Me.St{Me.With(U32, ws, k, 0, a), cs}} : Maybe<&2, Me.St>}:
  match s:
    case (+x, (e1, h)):
      bind(U32, Me.St, Eval(e, n, Me.With(U32, vs, k, 0, a), bs), y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, y), ds => Run(d, n, Me.With(U32, vs, k, 0, a), ds)), x, Some{Me.St{Me.With(U32, ws, k, 0, a), cs}}, eval.to(e, k, a, n, vs, bs, x, w, e1),
        run.write(b, j, x, d, k, a, n, vs, bs, ws, cs, next, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, vs, ds), Me.St{ws, cs}, h)))

def run.put(+b: U32, +i: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +k: U32, +a: U32, +wi: {Exp.free(i, k) == True{} : Bool}, +w: {Exp.free(e, k) == True{} : Bool}, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, next: With(d, k, a),
    s: Sigma<U32, j => {Eval(i, n, vs, bs) == Some{j} : Maybe<&2, U32>} & {Maybe.bind(&2, U32, Me.St, Eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, vs, ds))) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) ->
    Ran(Sh.Code.put{b, i, e, d}, n, Me.With(U32, vs, k, 0, a), bs, Me.With(U32, ws, k, 0, a), cs):
  match s:
    case (+j, (e1, h)):
      bind(U32, Me.St, Eval(i, n, Me.With(U32, vs, k, 0, a), bs), +j => Maybe.bind(&2, U32, Me.St, Eval(e, n, Me.With(U32, vs, k, 0, a), bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, Me.With(U32, vs, k, 0, a), ds))), j, Some{Me.St{Me.With(U32, ws, k, 0, a), cs}},
        eval.to(i, k, a, n, vs, bs, j, wi, e1), run.value(b, j, e, d, k, a, w, n, vs, bs, ws, cs, next, Ro.bind.split(U32, Me.St, Eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, vs, ds)), Me.St{ws, cs}, h)))

def Arm(q: Bool, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Bool.pick(Maybe<&2, Me.St>, q, Run(a, n, vs, bs), Run(b, n, vs, bs))

def run.arm(q: Bool, +a: Sh.Code, +b: Sh.Code, +k: U32, +x: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, fa: With(a, k, x), fb: With(b, k, x), h: {Arm(q, a, b, n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> {Arm(q, a, b, n, Me.With(U32, vs, k, 0, x), bs) == Some{Me.St{Me.With(U32, us, k, 0, x), ds}} : Maybe<&2, Me.St>}:
  match q:
    case True{}:
      fa(n)(vs)(bs)(us)(ds)(h)
    case False{}:
      fb(n)(vs)(bs)(us)(ds)(h)

def run.then(+m: Maybe<&2, Me.St>, +p: Maybe<&2, Me.St>, +d: Sh.Code, +k: U32, +x: U32, +n: U32, +ws: Vs(), +cs: Mm.Buffers, next: With(d, k, x), arm: @+us: Vs() -> @+ds: Mm.Buffers -> {m == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} -> {p == Some{Me.St{Me.With(U32, us, k, 0, x), ds}} : Maybe<&2, Me.St>},
    s: Sigma<Vs(), us => Sigma<Mm.Buffers, ds => {m == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & Ran(d, n, us, ds, ws, cs)>>) -> {Me.St.then(p, us => ds => Run(d, n, us, ds)) == Some{Me.St{Me.With(U32, ws, k, 0, x), cs}} : Maybe<&2, Me.St>}:
  match s:
    case (+us, (+ds, (h1, h2))):
      then(p, us => ds => Run(d, n, us, ds), Me.With(U32, us, k, 0, x), ds, Some{Me.St{Me.With(U32, ws, k, 0, x), cs}}, arm(us)(ds)(h1), next(n)(us)(ds)(ws)(cs)(h2))

def run.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +x: U32, +w: {Exp.free(t, k) == True{} : Bool}, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, fa: With(a, k, x), fb: With(b, k, x), next: With(d, k, x),
    s: Sigma<U32, y => {Eval(t, n, vs, bs) == Some{y} : Maybe<&2, U32>} & {Me.St.then(Arm(U32.is_ne(y, 0), a, b, n, vs, bs), us => ds => Run(d, n, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Ran(Sh.Code.if{t, a, b, d}, n, Me.With(U32, vs, k, 0, x), bs, Me.With(U32, ws, k, 0, x), cs):
  match s:
    case (+y, (e1, h)):
      bind(U32, Me.St, Eval(t, n, Me.With(U32, vs, k, 0, x), bs), y => Me.St.then(Arm(U32.is_ne(y, 0), a, b, n, Me.With(U32, vs, k, 0, x), bs), us => ds => Run(d, n, us, ds)), y, Some{Me.St{Me.With(U32, ws, k, 0, x), cs}}, eval.to(t, k, x, n, vs, bs, y, w, e1),
        run.then(Arm(U32.is_ne(y, 0), a, b, n, vs, bs), Arm(U32.is_ne(y, 0), a, b, n, Me.With(U32, vs, k, 0, x), bs), d, k, x, n, ws, cs, next, +us => +ds => g => run.arm(U32.is_ne(y, 0), a, b, k, x, n, vs, bs, us, ds, fa, fb, g),
          Ro.then.split(Arm(U32.is_ne(y, 0), a, b, n, vs, bs), us => ds => Run(d, n, us, ds), Me.St{ws, cs}, h)))

# LEMMA: a run does not see a variable that it does not name
def run.with(c: Sh.Code, +k: U32, +a: U32, +w: {Free(c, k) == True{} : Bool}) -> With(c, k, a):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => +h => run.end(k, a, vs, bs, ws, cs, h)
    case Sh.Code.set{+i, +e, +d}:
      +r = K.and.r(Bool.not(U32.is_eq(k, i)), Exp.free(e, k) && Free(d, k), w)
      +n => +vs => +bs => +ws => +cs => h => run.set(i, e, d, k, a, K.not.t(U32.is_eq(k, i), K.and.l(Bool.not(U32.is_eq(k, i)), Exp.free(e, k) && Free(d, k), w)), K.and.l(Exp.free(e, k), Free(d, k), r), n, vs, bs, ws, cs, run.with(d, k, a, K.and.r(Exp.free(e, k), Free(d, k), r)),
        Ro.bind.split(U32, Me.St, Eval(e, n, vs, bs), x => Run(d, n, Me.With(U32, vs, i, 0, x), bs), Me.St{ws, cs}, h))
    case Sh.Code.put{+b, +i, +e, +d}:
      +r = K.and.r(Exp.free(i, k), Exp.free(e, k) && Free(d, k), w)
      +n => +vs => +bs => +ws => +cs => h => run.put(b, i, e, d, k, a, K.and.l(Exp.free(i, k), Exp.free(e, k) && Free(d, k), w), K.and.l(Exp.free(e, k), Free(d, k), r), n, vs, bs, ws, cs, run.with(d, k, a, K.and.r(Exp.free(e, k), Free(d, k), r)),
        Ro.bind.split(U32, Me.St, Eval(i, n, vs, bs), +j => Maybe.bind(&2, U32, Me.St, Eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, vs, ds))), Me.St{ws, cs}, h))
    case Sh.Code.if{+t, +p, +q, +d}:
      +r = K.and.r(Exp.free(t, k), Free(p, k) && (Free(q, k) && Free(d, k)), w)
      +s = K.and.r(Free(p, k), Free(q, k) && Free(d, k), r)
      +n => +vs => +bs => +ws => +cs => h => run.if(t, p, q, d, k, a, K.and.l(Exp.free(t, k), Free(p, k) && (Free(q, k) && Free(d, k)), w), n, vs, bs, ws, cs, run.with(p, k, a, K.and.l(Free(p, k), Free(q, k) && Free(d, k), r)), run.with(q, k, a, K.and.l(Free(q, k), Free(d, k), s)), run.with(d, k, a, K.and.r(Free(q, k), Free(d, k), s)),
        Ro.bind.split(U32, Me.St, Eval(t, n, vs, bs), y => Me.St.then(Arm(U32.is_ne(y, 0), p, q, n, vs, bs), us => ds => Run(d, n, us, ds)), Me.St{ws, cs}, h))
    case Sh.Code.switch{+e, +p, +d}:
      K.ff(With(Sh.Code.switch{e, p, d}, k, a), w)
    case Sh.Code.case{+p, +d}:
      K.ff(With(Sh.Code.case{p, d}, k, a), w)

# What stays
# ----------

type Fact is Data:
  # the code c changes nothing, on the buffers ds
  Fact.code{c: Sh.Code, n: U32, ds: Mm.Buffers}
  # the value of e on the buffers ds
  Fact.exp{e: Sh.Exp, n: U32, ds: Mm.Buffers, m: Maybe<&2, U32>}
  # the buffer b
  Fact.buf{b: U32, m: Maybe<&2, Mm.Buffer>}
  # how many words the buffer b has
  Fact.size{b: U32, m: Maybe<&2, U32>}
  # all buffers
  Fact.all{ds: Mm.Buffers}
  # how many variables there are
  Fact.long{k: Nat}

def Holds(f: Fact, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  match f:
    case Fact.code{c, n, +ds}:
      Ran(c, n, vs, ds, vs, ds)
    case Fact.exp{e, n, ds, m}:
      {Eval(e, n, vs, ds) == m : Maybe<&2, U32>}
    case Fact.buf{b, m}:
      {Mm.Buffers.at(bs, b) == m : Maybe<&2, Mm.Buffer>}
    case Fact.size{b, m}:
      {W.Size(bs, b) == m : Maybe<&2, U32>}
    case Fact.all{ds}:
      {bs == ds : Mm.Buffers}
    case Fact.long{k}:
      {List.length(&2, U32, vs) == k : Nat}

def Set.ok(f: Fact, +i: U32) -> Bool:
  match f:
    case Fact.code{c, _, _}:
      Free(c, i)
    case Fact.exp{e, _, _, _}:
      Exp.free(e, i)
    case Fact.buf{_, _}:
      True{}
    case Fact.size{_, _}:
      True{}
    case Fact.all{_}:
      True{}
    case Fact.long{_}:
      True{}

def Put.ok(f: Fact, +b: U32) -> Bool:
  match f:
    case Fact.code{_, _, _}:
      True{}
    case Fact.exp{_, _, _, _}:
      True{}
    case Fact.buf{c, _}:
      Bool.not(U32.is_eq(c, b))
    case Fact.size{_, _}:
      True{}
    case Fact.all{_}:
      False{}
    case Fact.long{_}:
      True{}

# d leaves f
def Leaves(d: Sh.Code, +f: Fact) -> Bool:
  match d:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{i, _, r}:
      Set.ok(f, i) && Leaves(r, f)
    case Sh.Code.put{b, _, _, r}:
      Put.ok(f, b) && Leaves(r, f)
    case Sh.Code.if{_, a, b, r}:
      Leaves(a, f) && (Leaves(b, f) && Leaves(r, f))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def long.if(q: Bool, +y: U32, +rest: Vs(), +i: U32, +j: U32, +x: U32, next: {List.length(&2, U32, Me.With(U32, rest, i, U32.inc(j), x)) == List.length(&2, U32, rest) : Nat}) -> {List.length(&2, U32, Bool.pick(Vs(), q, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)})) == 1n+List.length(&2, U32, rest) : Nat}:
  match q:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, U32, Me.With(U32, rest, i, U32.inc(j), x)), List.length(&2, U32, rest), next)

def long(vs: Vs(), +i: U32, +j: U32, +x: U32) -> {List.length(&2, U32, Me.With(U32, vs, i, j, x)) == List.length(&2, U32, vs) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      long.if(U32.is_eq(j, i), y, rest, i, j, x, long(rest, i, U32.inc(j), x))

def holds.set(f: Fact, +i: U32, +x: U32, +vs: Vs(), +bs: Mm.Buffers, +w: {Set.ok(f, i) == True{} : Bool}, h: Holds(f, vs, bs)) -> Holds(f, Me.With(U32, vs, i, 0, x), bs):
  match f:
    case Fact.code{+c, +n, +ds}:
      run.with(c, i, x, w)(n)(vs)(ds)(vs)(ds)(h)
    case Fact.exp{+e, +n, +ds, +m}:
      Equal.trans(Maybe<&2, U32>, Eval(e, n, Me.With(U32, vs, i, 0, x), ds), Eval(e, n, vs, ds), m, eval.with(e, i, x, n, vs, ds, w), h)
    case Fact.buf{_, _}:
      h
    case Fact.size{_, _}:
      h
    case Fact.all{_}:
      h
    case Fact.long{+k}:
      Equal.trans(Nat, List.length(&2, U32, Me.With(U32, vs, i, 0, x)), List.length(&2, U32, vs), k, long(vs, i, 0, x), h)

def buf.other(+c: U32, +b: U32, +j: U32, +x: U32, +bs: Mm.Buffers, +ds: Mm.Buffers, +ne: {U32.is_eq(c, b) == False{} : Bool}, s: W.Changed(bs, b, j, x, ds)) -> {Mm.Buffers.at(ds, c) == Mm.Buffers.at(bs, c) : Maybe<&2, Mm.Buffer>}:
  match s:
    case (+d, (_, (_, e))):
      %e : {Mm.Buffers.at(_, c) == Mm.Buffers.at(bs, c) : Maybe<&2, Mm.Buffer>}
      W.with.other(bs, b, Mm.Buffer.with_word(d, j, Me.Word.of(x)), c, ne)

def holds.put(f: Fact, +b: U32, +j: U32, +x: U32, +vs: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +w: {Put.ok(f, b) == True{} : Bool}, +e: {Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}, h: Holds(f, vs, bs)) -> Holds(f, vs, ds):
  match f:
    case Fact.code{_, _, _}:
      h
    case Fact.exp{_, _, _, _}:
      h
    case Fact.buf{+c, +m}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, c), Mm.Buffers.at(bs, c), m, buf.other(c, b, j, x, bs, ds, K.not.t(U32.is_eq(c, b), w), W.changed(bs, b, j, x, ds, e)), h)
    case Fact.size{+c, +m}:
      Equal.trans(Maybe<&2, U32>, W.Size(ds, c), W.Size(bs, c), m, W.size(bs, b, j, x, ds, c, e), h)
    case Fact.all{+es}:
      K.ff({ds == es : Mm.Buffers}, w)
    case Fact.long{_}:
      h

def Over(+d: Sh.Code, +f: Fact) -> Type:
  @+n: U32 -> @+vs: Vs() -> @+bs: Mm.Buffers -> @+ws: Vs() -> @+cs: Mm.Buffers -> Ran(d, n, vs, bs, ws, cs) -> Holds(f, vs, bs) -> Holds(f, ws, cs)

def over.end(+f: Fact, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: Holds(f, vs, bs)) -> Holds(f, ws, cs):
  %end.vs(vs, bs, ws, cs, r) : Holds(f, _, cs)
  %end.bs(vs, bs, ws, cs, r) : Holds(f, vs, _)
  h

def over.set(+f: Fact, +i: U32, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +m: Maybe<&2, U32>, +w: {Set.ok(f, i) == True{} : Bool}, next: Over(d, f), h: Holds(f, vs, bs), s: Sigma<U32, x => {m == Some{x} : Maybe<&2, U32>} & Ran(d, n, Me.With(U32, vs, i, 0, x), bs, ws, cs)>) -> Holds(f, ws, cs):
  match s:
    case (+x, (_, r)):
      next(n)(Me.With(U32, vs, i, 0, x))(bs)(ws)(cs)(r)(holds.set(f, i, x, vs, bs, w, h))

def over.write(+f: Fact, +b: U32, +j: U32, +x: U32, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +w: {Put.ok(f, b) == True{} : Bool}, next: Over(d, f), h: Holds(f, vs, bs), s: Sigma<Mm.Buffers, ds => {Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & Ran(d, n, vs, ds, ws, cs)>) -> Holds(f, ws, cs):
  match s:
    case (+ds, (e, r)):
      next(n)(vs)(ds)(ws)(cs)(r)(holds.put(f, b, j, x, vs, bs, ds, w, e, h))

def over.value(+f: Fact, +b: U32, +j: U32, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +m: Maybe<&2, U32>, +w: {Put.ok(f, b) == True{} : Bool}, next: Over(d, f), h: Holds(f, vs, bs),
    s: Sigma<U32, x => {m == Some{x} : Maybe<&2, U32>} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, vs, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Holds(f, ws, cs):
  match s:
    case (+x, (_, r)):
      over.write(f, b, j, x, d, n, vs, bs, ws, cs, w, next, h, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, vs, ds), Me.St{ws, cs}, r))

def over.put(+f: Fact, +b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +m: Maybe<&2, U32>, +w: {Put.ok(f, b) == True{} : Bool}, next: Over(d, f), h: Holds(f, vs, bs),
    s: Sigma<U32, j => {m == Some{j} : Maybe<&2, U32>} & {Maybe.bind(&2, U32, Me.St, Eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, vs, ds))) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Holds(f, ws, cs):
  match s:
    case (+j, (_, r)):
      over.value(f, b, j, d, n, vs, bs, ws, cs, Eval(e, n, vs, bs), w, next, h, Ro.bind.split(U32, Me.St, Eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, vs, ds)), Me.St{ws, cs}, r))

def over.arm(q: Bool, +f: Fact, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, fa: Over(a, f), fb: Over(b, f), h: Holds(f, vs, bs), r: {Arm(q, a, b, n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> Holds(f, us, ds):
  match q:
    case True{}:
      fa(n)(vs)(bs)(us)(ds)(r)(h)
    case False{}:
      fb(n)(vs)(bs)(us)(ds)(r)(h)

def over.then(+q: Bool, +f: Fact, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, fa: Over(a, f), fb: Over(b, f), next: Over(d, f), h: Holds(f, vs, bs),
    s: Sigma<Vs(), us => Sigma<Mm.Buffers, ds => {Arm(q, a, b, n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & Ran(d, n, us, ds, ws, cs)>>) -> Holds(f, ws, cs):
  match s:
    case (+us, (+ds, (h1, h2))):
      next(n)(us)(ds)(ws)(cs)(h2)(over.arm(q, f, a, b, n, vs, bs, us, ds, fa, fb, h, h1))

def over.if(+f: Fact, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, fa: Over(a, f), fb: Over(b, f), next: Over(d, f), h: Holds(f, vs, bs),
    s: Sigma<U32, y => {Eval(t, n, vs, bs) == Some{y} : Maybe<&2, U32>} & {Me.St.then(Arm(U32.is_ne(y, 0), a, b, n, vs, bs), us => ds => Run(d, n, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Holds(f, ws, cs):
  match s:
    case (+y, (_, r)):
      over.then(U32.is_ne(y, 0), f, a, b, d, n, vs, bs, ws, cs, fa, fb, next, h, Ro.then.split(Arm(U32.is_ne(y, 0), a, b, n, vs, bs), us => ds => Run(d, n, us, ds), Me.St{ws, cs}, r))

# LEMMA
def over(d: Sh.Code, +f: Fact, +w: {Leaves(d, f) == True{} : Bool}) -> Over(d, f):
  match d:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => r => h => over.end(f, vs, bs, ws, cs, r, h)
    case Sh.Code.set{+i, +e, +d}:
      +n => +vs => +bs => +ws => +cs => r => h => over.set(f, i, d, n, vs, bs, ws, cs, Eval(e, n, vs, bs), K.and.l(Set.ok(f, i), Leaves(d, f), w), over(d, f, K.and.r(Set.ok(f, i), Leaves(d, f), w)), h,
        Ro.bind.split(U32, Me.St, Eval(e, n, vs, bs), x => Run(d, n, Me.With(U32, vs, i, 0, x), bs), Me.St{ws, cs}, r))
    case Sh.Code.put{+b, +i, +e, +d}:
      +n => +vs => +bs => +ws => +cs => r => h => over.put(f, b, e, d, n, vs, bs, ws, cs, Eval(i, n, vs, bs), K.and.l(Put.ok(f, b), Leaves(d, f), w), over(d, f, K.and.r(Put.ok(f, b), Leaves(d, f), w)), h,
        Ro.bind.split(U32, Me.St, Eval(i, n, vs, bs), +j => Maybe.bind(&2, U32, Me.St, Eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, vs, ds))), Me.St{ws, cs}, r))
    case Sh.Code.if{+t, +a, +b, +d}:
      +s = K.and.r(Leaves(a, f), Leaves(b, f) && Leaves(d, f), w)
      +n => +vs => +bs => +ws => +cs => r => h => over.if(f, t, a, b, d, n, vs, bs, ws, cs, over(a, f, K.and.l(Leaves(a, f), Leaves(b, f) && Leaves(d, f), w)), over(b, f, K.and.l(Leaves(b, f), Leaves(d, f), s)), over(d, f, K.and.r(Leaves(b, f), Leaves(d, f), s)), h,
        Ro.bind.split(U32, Me.St, Eval(t, n, vs, bs), y => Me.St.then(Arm(U32.is_ne(y, 0), a, b, n, vs, bs), us => ds => Run(d, n, us, ds)), Me.St{ws, cs}, r))
    case Sh.Code.switch{+e, +p, +r}:
      K.ff(Over(Sh.Code.switch{e, p, r}, f), w)
    case Sh.Code.case{+p, +r}:
      K.ff(Over(Sh.Code.case{p, r}, f), w)

# as over, on one run
def after(+d: Sh.Code, +f: Fact, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +w: {Leaves(d, f) == True{} : Bool}, +r: Ran(d, n, vs, bs, ws, cs), h: Holds(f, vs, bs)) -> Holds(f, ws, cs):
  over(d, f, w)(n)(vs)(bs)(ws)(cs)(r)(h)

# An expression that does not read a buffer
# -----------------------------------------

def Exp.off(e: Sh.Exp, +b: U32) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{_}:
      True{}
    case Sh.Exp.at{c, i}:
      Bool.not(U32.is_eq(c, b)) && Exp.off(i, b)
    case Sh.Exp.op{_, x, y}:
      Exp.off(x, b) && Exp.off(y, b)
    case Sh.Exp.ones{x}:
      Exp.off(x, b)
    case Sh.Exp.pick{c, x, y}:
      Exp.off(c, b) && (Exp.off(x, b) && Exp.off(y, b))
    case Sh.Exp.lane{}:
      True{}

def eval.off(e: Sh.Exp, +b: U32, +j: U32, +a: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +g: {Me.Write(bs, b, j, a) == Some{ds} : Maybe<&2, Mm.Buffers>}, +w: {Exp.off(e, b) == True{} : Bool}) -> {Eval(e, n, vs, ds) == Eval(e, n, vs, bs) : Maybe<&2, U32>}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+c, +i}:
      %Equal.sym(Maybe<&2, U32>, Eval(i, n, vs, ds), Eval(i, n, vs, bs), eval.off(i, b, j, a, n, vs, bs, ds, g, K.and.r(Bool.not(U32.is_eq(c, b)), Exp.off(i, b), w))) : {Maybe.bind(&2, U32, U32, _, k => Me.Read(ds, c, k)) == Eval(Sh.Exp.at{c, i}, n, vs, bs) : Maybe<&2, U32>}
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, U32, U32, Eval(i, n, vs, bs), +k => Maybe.bind(&2, Mm.Buffer, U32, m, d => Me.Read.of(d, k))), Mm.Buffers.at(ds, c), Mm.Buffers.at(bs, c),
        buf.other(c, b, j, a, bs, ds, K.not.t(U32.is_eq(c, b), K.and.l(Bool.not(U32.is_eq(c, b)), Exp.off(i, b), w)), W.changed(bs, b, j, a, ds, g)))
    case Sh.Exp.op{+o, +x, +y}:
      %Equal.sym(Maybe<&2, U32>, Eval(x, n, vs, ds), Eval(x, n, vs, bs), eval.off(x, b, j, a, n, vs, bs, ds, g, K.and.l(Exp.off(x, b), Exp.off(y, b), w))) :
        {Maybe.bind(&2, U32, U32, _, +p => Maybe.bind(&2, U32, U32, Eval(y, n, vs, ds), q => Me.Bin.eval(o, p, q))) == Eval(Sh.Exp.op{o, x, y}, n, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Eval(y, n, vs, ds), Eval(y, n, vs, bs), eval.off(y, b, j, a, n, vs, bs, ds, g, K.and.r(Exp.off(x, b), Exp.off(y, b), w))) :
        {Maybe.bind(&2, U32, U32, Eval(x, n, vs, bs), +p => Maybe.bind(&2, U32, U32, _, q => Me.Bin.eval(o, p, q))) == Eval(Sh.Exp.op{o, x, y}, n, vs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.ones{+x}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Maybe.bind(&2, U32, U32, m, p => Some{Me.Ones(p)}), Eval(x, n, vs, ds), Eval(x, n, vs, bs), eval.off(x, b, j, a, n, vs, bs, ds, g, w))
    case Sh.Exp.pick{+c, +x, +y}:
      +r = K.and.r(Exp.off(c, b), Exp.off(x, b) && Exp.off(y, b), w)
      %Equal.sym(Maybe<&2, U32>, Eval(c, n, vs, ds), Eval(c, n, vs, bs), eval.off(c, b, j, a, n, vs, bs, ds, g, K.and.l(Exp.off(c, b), Exp.off(x, b) && Exp.off(y, b), w))) :
        {Maybe.bind(&2, U32, U32, _, +p => Maybe.bind(&2, U32, U32, Eval(x, n, vs, ds), +q => Maybe.bind(&2, U32, U32, Eval(y, n, vs, ds), r => Some{Me.Pick(p, q, r)}))) == Eval(Sh.Exp.pick{c, x, y}, n, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Eval(x, n, vs, ds), Eval(x, n, vs, bs), eval.off(x, b, j, a, n, vs, bs, ds, g, K.and.l(Exp.off(x, b), Exp.off(y, b), r))) :
        {Maybe.bind(&2, U32, U32, Eval(c, n, vs, bs), +p => Maybe.bind(&2, U32, U32, _, +q => Maybe.bind(&2, U32, U32, Eval(y, n, vs, ds), r => Some{Me.Pick(p, q, r)}))) == Eval(Sh.Exp.pick{c, x, y}, n, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Eval(y, n, vs, ds), Eval(y, n, vs, bs), eval.off(y, b, j, a, n, vs, bs, ds, g, K.and.r(Exp.off(x, b), Exp.off(y, b), r))) :
        {Maybe.bind(&2, U32, U32, Eval(c, n, vs, bs), +p => Maybe.bind(&2, U32, U32, Eval(x, n, vs, bs), +q => Maybe.bind(&2, U32, U32, _, r => Some{Me.Pick(p, q, r)}))) == Eval(Sh.Exp.pick{c, x, y}, n, vs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.lane{}:
      {==}

# A word that is written already
# ------------------------------

def Put.in(d: Mm.Buffer, +a: U32, +x: U32) -> Data:
  match d:
    case Mm.Buffer{_, ws, _}:
      {Tr.Tree.get(Word(32n), ws, a) == Some{Me.Word.of(x)} : Maybe<&2, Word(32n)>}

# the word a of the buffer b was written, and is x
def Held(+m: Mm.Buffers, +b: U32, +a: U32, +x: U32) -> Data:
  Hp.Ex(Mm.Buffer, d => Gc.And({Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}, Gc.And({Me.Has(d, a) == True{} : Bool}, Put.in(d, a, x))))

def in.again(d: Mm.Buffer, +a: U32, +x: U32, h: Put.in(d, a, x)) -> {Mm.Buffer.with_word(d, a, Me.Word.of(x)) == d : Mm.Buffer}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Tr.Tree<Word(32n)>, Mm.Buffer, t => Mm.Buffer{n, t, cs}, Tr.Tree.set(Word(32n), ws, a, Me.Word.of(x)), ws, Tp.same(Word(32n), a, Me.Word.of(x), ws, h))

def in.new(d: Mm.Buffer, +a: U32, +x: U32) -> Put.in(Mm.Buffer.with_word(d, a, Me.Word.of(x)), a, x):
  match d:
    case Mm.Buffer{_, +ws, _}:
      Tp.set(Word(32n), a, Me.Word.of(x), ws)

def in.other(d: Mm.Buffer, +a: U32, +x: U32, +j: U32, +y: U32, +ne: {U32.is_eq(a, j) == False{} : Bool}, h: Put.in(d, a, x)) -> Put.in(Mm.Buffer.with_word(d, j, Me.Word.of(y)), a, x):
  match d:
    case Mm.Buffer{_, +ws, _}:
      Equal.trans(Maybe<&2, Word(32n)>, Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), ws, j, Me.Word.of(y)), a), Tr.Tree.get(Word(32n), ws, a), Some{Me.Word.of(x)}, Tp.other(Word(32n), a, j, Me.Word.of(y), ws, ne), h)

def has.with(d: Mm.Buffer, +a: U32, +j: U32, +y: U32, h: {Me.Has(d, a) == True{} : Bool}) -> {Me.Has(Mm.Buffer.with_word(d, j, Me.Word.of(y)), a) == True{} : Bool}:
  match d:
    case Mm.Buffer{_, _, _}:
      h

def held.write(+m: Mm.Buffers, +b: U32, +a: U32, +x: U32, s: Held(m, b, a, x)) -> {Me.Write(m, b, a, x) == Some{m} : Maybe<&2, Mm.Buffers>}:
  match s:
    case (+d, (+e, (+h, +p))):
      bind(Mm.Buffer, Mm.Buffers, Mm.Buffers.at(m, b), c => Me.Write.of(m, b, a, x, c), d, Some{m}, e,
        (%Equal.sym(Bool, Me.Has(d, a), True{}, h) : {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, a, Me.Word.of(x)))}, None{}) == Some{m} : Maybe<&2, Mm.Buffers>};
          %Equal.sym(Mm.Buffer, Mm.Buffer.with_word(d, a, Me.Word.of(x)), d, in.again(d, a, x, p)) : {Some{Mm.Buffers.with(m, b, _)} == Some{m} : Maybe<&2, Mm.Buffers>};
            Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffers>, z => Some{z}, Mm.Buffers.with(m, b, d), m, Al.with.same(m, b, d, e))))

def held.new.of(+m: Mm.Buffers, +b: U32, +a: U32, +x: U32, +m2: Mm.Buffers, s: W.Changed(m, b, a, x, m2)) -> Held(m2, b, a, x):
  match s:
    case (+d, (_, (+h, e))):
      %e : Held(_, b, a, x)
      (Mm.Buffer.with_word(d, a, Me.Word.of(x)), (W.with.same(m, b, Mm.Buffer.with_word(d, a, Me.Word.of(x))), (has.with(d, a, a, x, h), in.new(d, a, x))))

def held.new(+m: Mm.Buffers, +b: U32, +a: U32, +x: U32, +m2: Mm.Buffers, h: {Me.Write(m, b, a, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Held(m2, b, a, x):
  held.new.of(m, b, a, x, m2, W.changed(m, b, a, x, m2, h))

def held.other.of(+m: Mm.Buffers, +b: U32, +a: U32, +x: U32, +j: U32, +y: U32, +m2: Mm.Buffers, +ne: {U32.is_eq(a, j) == False{} : Bool}, h: Held(m, b, a, x), s: W.Changed(m, b, j, y, m2)) -> Held(m2, b, a, x):
  match h s:
    case Tuple{+c, Tuple{+ec, Tuple{+hc, +p}}} Tuple{+d, Tuple{+ed, Tuple{_, e}}}:
      +q = K.some.inj(Mm.Buffer, c, d, Equal.trans(Maybe<&2, Mm.Buffer>, Some{c}, Mm.Buffers.at(m, b), Some{d}, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{c}, ec), ed))
      %e : Held(_, b, a, x)
      (Mm.Buffer.with_word(d, j, Me.Word.of(y)), (W.with.same(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(y))), (has.with(d, a, j, y, (%q : {Me.Has(_, a) == True{} : Bool}; hc)), in.other(d, a, x, j, y, ne, (%q : Put.in(_, a, x); p)))))

def held.other(+m: Mm.Buffers, +b: U32, +a: U32, +x: U32, +j: U32, +y: U32, +m2: Mm.Buffers, +ne: {U32.is_eq(a, j) == False{} : Bool}, h: Held(m, b, a, x), g: {Me.Write(m, b, j, y) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Held(m2, b, a, x):
  held.other.of(m, b, a, x, j, y, m2, ne, h, W.changed(m, b, j, y, m2, g))

# in other buffers, where b is the same
def held.move(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +a: U32, +x: U32, +e: {Mm.Buffers.at(m2, b) == Mm.Buffers.at(m, b) : Maybe<&2, Mm.Buffer>}, h: Held(m, b, a, x)) -> Held(m2, b, a, x):
  match h:
    case (+d, (f, r)):
      (d, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, b), Mm.Buffers.at(m, b), Some{d}, e, f), r))

# A write, and what comes behind it
# ---------------------------------

def Wrote(+b: U32, +i: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, j => Hp.Ex(U32, x => Hp.Ex(Mm.Buffers, ds => Gc.And({Eval(i, n, us, bs) == Some{j} : Maybe<&2, U32>}, Gc.And({Eval(e, n, us, bs) == Some{x} : Maybe<&2, U32>}, Gc.And({Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}, Ran(d, n, us, ds, ws, cs)))))))

def wrote.three(+b: U32, +i: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +j: U32, +x: U32, vi: {Eval(i, n, us, bs) == Some{j} : Maybe<&2, U32>}, ve: {Eval(e, n, us, bs) == Some{x} : Maybe<&2, U32>}, s: Sigma<Mm.Buffers, ds => {Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & Ran(d, n, us, ds, ws, cs)>) -> Wrote(b, i, e, d, n, us, bs, ws, cs):
  match s:
    case (+ds, (w, r)):
      (j, (x, (ds, (vi, (ve, (w, r))))))

def wrote.two(+b: U32, +i: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +j: U32, vi: {Eval(i, n, us, bs) == Some{j} : Maybe<&2, U32>}, s: Sigma<U32, x => {Eval(e, n, us, bs) == Some{x} : Maybe<&2, U32>} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Wrote(b, i, e, d, n, us, bs, ws, cs):
  match s:
    case (+x, (ve, h)):
      wrote.three(b, i, e, d, n, us, bs, ws, cs, j, x, vi, ve, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, us, ds), Me.St{ws, cs}, h))

def wrote.one(+b: U32, +i: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, s: Sigma<U32, j => {Eval(i, n, us, bs) == Some{j} : Maybe<&2, U32>} & {Maybe.bind(&2, U32, Me.St, Eval(e, n, us, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, us, ds))) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Wrote(b, i, e, d, n, us, bs, ws, cs):
  match s:
    case (+j, (vi, h)):
      wrote.two(b, i, e, d, n, us, bs, ws, cs, j, vi, Ro.bind.split(U32, Me.St, Eval(e, n, us, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, us, ds)), Me.St{ws, cs}, h))

def wrote(+b: U32, +i: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, r: Ran(Sh.Code.put{b, i, e, d}, n, us, bs, ws, cs)) -> Wrote(b, i, e, d, n, us, bs, ws, cs):
  wrote.one(b, i, e, d, n, us, bs, ws, cs, Ro.bind.split(U32, Me.St, Eval(i, n, us, bs), +j => Maybe.bind(&2, U32, Me.St, Eval(e, n, us, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Run(d, n, us, ds))), Me.St{ws, cs}, r))

# A question, and what comes behind it
# ------------------------------------

# the code that comes when the first question of c has the answer q
def Code.arm(q: Bool, c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, b, _}:
      Bool.pick(Sh.Code, q, a, b)
    case _:
      Sh.Code.end{}

def Chose(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Hp.Ex(Vs(), vs => Hp.Ex(Mm.Buffers, ds => Gc.And({Eval(t, n, us, bs) == Some{x} : Maybe<&2, U32>}, Gc.And({Arm(U32.is_ne(x, 0), a, b, n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}, Ran(d, n, vs, ds, ws, cs))))))

def chose.two(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +x: U32, v: {Eval(t, n, us, bs) == Some{x} : Maybe<&2, U32>}, s: Sigma<Vs(), vs => Sigma<Mm.Buffers, ds => {Arm(U32.is_ne(x, 0), a, b, n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>} & Ran(d, n, vs, ds, ws, cs)>>) -> Chose(t, a, b, d, n, us, bs, ws, cs):
  match s:
    case (+vs, (+ds, (h, r))):
      (x, (vs, (ds, (v, (h, r)))))

def chose.one(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, s: Sigma<U32, x => {Eval(t, n, us, bs) == Some{x} : Maybe<&2, U32>} & {Me.St.then(Arm(U32.is_ne(x, 0), a, b, n, us, bs), vs => ds => Run(d, n, vs, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Chose(t, a, b, d, n, us, bs, ws, cs):
  match s:
    case (+x, (v, h)):
      chose.two(t, a, b, d, n, us, bs, ws, cs, x, v, Ro.then.split(Arm(U32.is_ne(x, 0), a, b, n, us, bs), vs => ds => Run(d, n, vs, ds), Me.St{ws, cs}, h))

def chose(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, r: Ran(Sh.Code.if{t, a, b, d}, n, us, bs, ws, cs)) -> Chose(t, a, b, d, n, us, bs, ws, cs):
  chose.one(t, a, b, d, n, us, bs, ws, cs, Ro.bind.split(U32, Me.St, Eval(t, n, us, bs), x => Me.St.then(Arm(U32.is_ne(x, 0), a, b, n, us, bs), vs => ds => Run(d, n, vs, ds)), Me.St{ws, cs}, r))

# Expressions that always have a value
# ------------------------------------

def Bin.total(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.div{}:
      False{}
    case Sh.Bin.mod{}:
      False{}
    case Sh.Bin.shl{}:
      False{}
    case Sh.Bin.shr{}:
      False{}
    case _:
      True{}

# it reads no buffer, and has no division and no shift. v: a variable behind those of the lane, that is there too
def Total(e: Sh.Exp, +v: U32) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{+i}:
      L.Ok(i) || U32.is_eq(i, v)
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{o, x, y}:
      Bin.total(o) && (Total(x, v) && Total(y, v))
    case Sh.Exp.ones{x}:
      Total(x, v)
    case Sh.Exp.pick{c, x, y}:
      Total(c, v) && (Total(x, v) && Total(y, v))
    case Sh.Exp.lane{}:
      True{}

def Value(+m: Maybe<&2, U32>) -> Data:
  Hp.Ex(U32, x => {m == Some{x} : Maybe<&2, U32>})

def value.of(m: Maybe<&2, U32>, h: L.Yes(Maybe.is_some(&2, U32, m))) -> Value(m):
  match m:
    case None{}:
      K.ff(Value(None{}), h)
    case Some{+x}:
      (x, {==})

def value.bin(o: Sh.Bin, +x: U32, +y: U32, w: {Bin.total(o) == True{} : Bool}) -> Value(Me.Bin.eval(o, x, y)):
  match o:
    case Sh.Bin.add{}:
      (U32.add(x, y), {==})
    case Sh.Bin.sub{}:
      (U32.sub(x, y), {==})
    case Sh.Bin.mul{}:
      (U32.mul(x, y), {==})
    case Sh.Bin.div{}:
      K.ff(Value(Me.Bin.eval(Sh.Bin.div{}, x, y)), w)
    case Sh.Bin.mod{}:
      K.ff(Value(Me.Bin.eval(Sh.Bin.mod{}, x, y)), w)
    case Sh.Bin.and{}:
      (U32.and(x, y), {==})
    case Sh.Bin.or{}:
      (U32.or(x, y), {==})
    case Sh.Bin.xor{}:
      (U32.xor(x, y), {==})
    case Sh.Bin.shl{}:
      K.ff(Value(Me.Bin.eval(Sh.Bin.shl{}, x, y)), w)
    case Sh.Bin.shr{}:
      K.ff(Value(Me.Bin.eval(Sh.Bin.shr{}, x, y)), w)
    case Sh.Bin.eq{}:
      (Me.Bit(U32.is_eq(x, y)), {==})
    case Sh.Bin.ne{}:
      (Me.Bit(U32.is_ne(x, y)), {==})
    case Sh.Bin.lt{}:
      (Me.Bit(U32.is_lt(x, y)), {==})
    case Sh.Bin.ge{}:
      (Me.Bit(U32.is_ge(x, y)), {==})

def value.op(+o: Sh.Bin, +p: Maybe<&2, U32>, +q: Maybe<&2, U32>, +w: {Bin.total(o) == True{} : Bool}, a: Value(p), b: Value(q)) -> Value(Maybe.bind(&2, U32, U32, p, +x => Maybe.bind(&2, U32, U32, q, y => Me.Bin.eval(o, x, y)))):
  match a b:
    case Tuple{+x, e} Tuple{+y, f}:
      %Equal.sym(Maybe<&2, U32>, p, Some{x}, e) : Value(Maybe.bind(&2, U32, U32, _, +x => Maybe.bind(&2, U32, U32, q, y => Me.Bin.eval(o, x, y))))
      %Equal.sym(Maybe<&2, U32>, q, Some{y}, f) : Value(Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(o, x, y)))
      value.bin(o, x, y, w)

def value.ones(+p: Maybe<&2, U32>, a: Value(p)) -> Value(Maybe.bind(&2, U32, U32, p, a => Some{Me.Ones(a)})):
  match a:
    case (+x, e):
      (Me.Ones(x), bind(U32, U32, p, a => Some{Me.Ones(a)}, x, Some{Me.Ones(x)}, e, {==}))

def value.pick(+p: Maybe<&2, U32>, +q: Maybe<&2, U32>, +r: Maybe<&2, U32>, a: Value(p), b: Value(q), c: Value(r)) -> Value(Maybe.bind(&2, U32, U32, p, +a => Maybe.bind(&2, U32, U32, q, +b => Maybe.bind(&2, U32, U32, r, d => Some{Me.Pick(a, b, d)})))):
  match a b c:
    case Tuple{+x, e} Tuple{+y, f} Tuple{+z, g}:
      %Equal.sym(Maybe<&2, U32>, p, Some{x}, e) : Value(Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, q, +b => Maybe.bind(&2, U32, U32, r, d => Some{Me.Pick(a, b, d)}))))
      %Equal.sym(Maybe<&2, U32>, q, Some{y}, f) : Value(Maybe.bind(&2, U32, U32, _, +b => Maybe.bind(&2, U32, U32, r, d => Some{Me.Pick(x, b, d)})))
      %Equal.sym(Maybe<&2, U32>, r, Some{z}, g) : Value(Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(x, y, d)}))
      (Me.Pick(x, y, z), {==})

def value.var(q: Bool, +i: U32, +v: U32, +vs: Vs(), +rm: L.Room(vs), +e: {L.Ok(i) == q : Bool}, hv: Value(Me.At(U32, vs, v, 0)), w: {q || U32.is_eq(i, v) == True{} : Bool}) -> Value(Me.At(U32, vs, i, 0)):
  match q:
    case True{}:
      value.of(Me.At(U32, vs, i, 0), L.there(vs, i, rm, e))
    case False{}:
      %Equal.sym(U32, i, v, No.eq.of(i, v, w)) : Value(Me.At(U32, vs, _, 0))
      hv

def value(e: Sh.Exp, +v: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +rm: L.Room(vs), +hv: Value(Me.At(U32, vs, v, 0)), +w: {Total(e, v) == True{} : Bool}) -> Value(Eval(e, n, vs, bs)):
  match e:
    case Sh.Exp.k{+x}:
      (x, {==})
    case Sh.Exp.var{+i}:
      value.var(L.Ok(i), i, v, vs, rm, {==}, hv, w)
    case Sh.Exp.at{+b, +i}:
      K.ff(Value(Eval(Sh.Exp.at{b, i}, n, vs, bs)), w)
    case Sh.Exp.op{+o, +x, +y}:
      +r = K.and.r(Bin.total(o), Total(x, v) && Total(y, v), w)
      value.op(o, Eval(x, n, vs, bs), Eval(y, n, vs, bs), K.and.l(Bin.total(o), Total(x, v) && Total(y, v), w), value(x, v, n, vs, bs, rm, hv, K.and.l(Total(x, v), Total(y, v), r)), value(y, v, n, vs, bs, rm, hv, K.and.r(Total(x, v), Total(y, v), r)))
    case Sh.Exp.ones{+x}:
      value.ones(Eval(x, n, vs, bs), value(x, v, n, vs, bs, rm, hv, w))
    case Sh.Exp.pick{+c, +x, +y}:
      +r = K.and.r(Total(c, v), Total(x, v) && Total(y, v), w)
      value.pick(Eval(c, n, vs, bs), Eval(x, n, vs, bs), Eval(y, n, vs, bs), value(c, v, n, vs, bs, rm, hv, K.and.l(Total(c, v), Total(x, v) && Total(y, v), w)), value(x, v, n, vs, bs, rm, hv, K.and.l(Total(x, v), Total(y, v), r)), value(y, v, n, vs, bs, rm, hv, K.and.r(Total(x, v), Total(y, v), r)))
    case Sh.Exp.lane{}:
      (n, {==})
