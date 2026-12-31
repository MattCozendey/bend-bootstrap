# lanes: variables that are what a code gives them
# ================================================
#
# Known, Stays and Holds of lanes_lane.bend say that a code of lets leaves a state as it is. This is the same as to say of each let that its variable has the value already (Lets). So it goes over to another state, let by let:
# where the variables and the words that an expression reads are the same, its value is (Agree).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/touched.bend as To

def Vs() -> Data:
  List<&2, U32>

def Val(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Maybe<&2, U32>:
  Me.Exp.eval(e, n, vs, bs)

def Var(+vs: Vs(), +i: U32) -> Maybe<&2, U32>:
  Me.At(U32, vs, i, 0)

def Out() -> Data:
  Maybe<&2, Me.St>

# The lets of a code
# ------------------

# each variable that c sets has the value already
def Lets(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  match c:
    case Sh.Code.set{+i, +e, d}:
      Gc.And(Hp.Ex(U32, a => Gc.And({Val(e, n, vs, bs) == Some{a} : Maybe<&2, U32>}, {Var(vs, i) == Some{a} : Maybe<&2, U32>})), Lets(d, n, vs, bs))
    case _:
      Unit

# c has only lets, and none is of a variable that a later one sets again
def Plain(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+i, _, +d}:
      Bool.and(L.Ok(i), Bool.and(To.Code.leaves(d, [i]), Plain(d)))
    case _:
      False{}

# LEMMA. Then c leaves the state as it is
def run(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, p: {Plain(c) == True{} : Bool}, h: Lets(c, n, vs, bs)) -> {Me.Code.run(c, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Out()}:
  match c p h:
    case Sh.Code.end{} _ _:
      {==}
    case Sh.Code.set{+i, +e, +d} +p Tuple{Tuple{+a, Tuple{+ee, +ev}}, rest}:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, bs), Some{a}, ee) : {Maybe.bind(&2, U32, Me.St, _, x => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs)) == Some{Me.St{vs, bs}} : Out()}
      %Equal.sym(Vs(), Me.With(U32, vs, i, 0, a), vs, L.with.self(vs, i, 0, a, ev)) : {Me.Code.run(d, n, 0, 0, _, bs) == Some{Me.St{vs, bs}} : Out()}
      run(d, n, vs, bs, K.and.r(To.Code.leaves(d, [i]), Plain(d), K.and.r(L.Ok(i), Bool.and(To.Code.leaves(d, [i]), Plain(d)), p)), rest)
    case Sh.Code.put{+b, +i, +e, +d} p _:
      K.ff({Me.Code.run(Sh.Code.put{b, i, e, d}, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Out()}, p)
    case Sh.Code.if{+t, +a, +b, +d} p _:
      K.ff({Me.Code.run(Sh.Code.if{t, a, b, d}, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Out()}, p)
    case Sh.Code.switch{+e, +cs, +d} p _:
      K.ff({Me.Code.run(Sh.Code.switch{e, cs, d}, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Out()}, p)
    case Sh.Code.case{+a, +cs} p _:
      K.ff({Me.Code.run(Sh.Code.case{a, cs}, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Out()}, p)

# One let
def set.of(m: Maybe<&2, U32>, +i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +em: {Me.Exp.eval(e, n, vs, bs) == m : Maybe<&2, U32>}, +r: L.Room(vs), +ok: {L.Ok(i) == True{} : Bool}, +le: {To.Code.leaves(d, [i]) == True{} : Bool},
  h: {Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs)) == Some{Me.St{vs, bs}} : Out()}) ->
  Hp.Ex(U32, a => Gc.And(Gc.And({Val(e, n, vs, bs) == Some{a} : Maybe<&2, U32>}, {Var(vs, i) == Some{a} : Maybe<&2, U32>}), {Me.Code.run(d, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Out()})):
  match m em h:
    case None{} _ h:
      K.none.some(Me.St, Hp.Ex(U32, a => Gc.And(Gc.And({Val(e, n, vs, bs) == Some{a} : Maybe<&2, U32>}, {Var(vs, i) == Some{a} : Maybe<&2, U32>}), {Me.Code.run(d, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Out()})), Me.St{vs, bs}, h)
    case Some{+a} +em +h:
      +ws = {Me.With(U32, vs, i, 0, a) : Vs()}
      +ev = Equal.trans(Maybe<&2, U32>, Var(vs, i), Var(ws, i), Some{a}, Equal.sym(Maybe<&2, U32>, Var(ws, i), Var(vs, i), K.p2.fst({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}, Unit, To.kept(d, n, 0, 0, [i], ws, ws, bs, Me.St{vs, bs}, h, le, To.kept.all([i], ws)))), L.with.same(vs, i, 0, a, L.there(vs, i, r, ok)))
      (a, ((em, ev), (%L.with.self(vs, i, 0, a, ev) : {Me.Code.run(d, n, 0, 0, _, bs) == Some{Me.St{vs, bs}} : Out()}; h)))

def set.then(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, x: Hp.Ex(U32, a => Gc.And(Gc.And({Val(e, n, vs, bs) == Some{a} : Maybe<&2, U32>}, {Var(vs, i) == Some{a} : Maybe<&2, U32>}), {Me.Code.run(d, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Out()})), next: {Me.Code.run(d, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Out()} -> Lets(d, n, vs, bs)) -> Lets(Sh.Code.set{i, e, d}, n, vs, bs):
  match x:
    case (+a, (ee, g)):
      ((a, ee), next(g))

# LEMMA. And when c leaves the state as it is, each let has its value
def of(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +r: L.Room(vs), p: {Plain(c) == True{} : Bool}, h: {Me.Code.run(c, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Out()}) -> Lets(c, n, vs, bs):
  match c p h:
    case Sh.Code.set{+i, +e, +d} +p h:
      +q = K.and.r(L.Ok(i), Bool.and(To.Code.leaves(d, [i]), Plain(d)), p)
      set.then(i, e, d, n, vs, bs, set.of(Me.Exp.eval(e, n, vs, bs), i, e, d, n, vs, bs, {==}, r, K.and.l(L.Ok(i), Bool.and(To.Code.leaves(d, [i]), Plain(d)), p), K.and.l(To.Code.leaves(d, [i]), Plain(d), q), h), g => of(d, n, vs, bs, r, K.and.r(To.Code.leaves(d, [i]), Plain(d), q), g))
    case Sh.Code.end{} _ _:
      Unit{}
    case Sh.Code.put{_, _, _, _} _ _:
      Unit{}
    case Sh.Code.if{_, _, _, _} _ _:
      Unit{}
    case Sh.Code.switch{_, _, _} _ _:
      Unit{}
    case Sh.Code.case{_, _} _ _:
      Unit{}

# Another state
# -------------

# what e reads of vs and bs is the same in ws and cs
def Agree(e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  match e:
    case Sh.Exp.var{+i}:
      {Var(ws, i) == Var(vs, i) : Maybe<&2, U32>}
    case Sh.Exp.at{+b, +i}:
      Gc.And(Agree(i, n, vs, bs, ws, cs), Hp.Ex(U32, j => Gc.And({Val(i, n, vs, bs) == Some{j} : Maybe<&2, U32>}, {Me.Read(cs, b, j) == Me.Read(bs, b, j) : Maybe<&2, U32>})))
    case Sh.Exp.op{_, x, y}:
      Gc.And(Agree(x, n, vs, bs, ws, cs), Agree(y, n, vs, bs, ws, cs))
    case Sh.Exp.ones{x}:
      Agree(x, n, vs, bs, ws, cs)
    case Sh.Exp.pick{c, x, y}:
      Gc.And(Agree(c, n, vs, bs, ws, cs), Gc.And(Agree(x, n, vs, bs, ws, cs), Agree(y, n, vs, bs, ws, cs)))
    case _:
      Unit

# LEMMA. Then e has the same value
def val(e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, h: Agree(e, n, vs, bs, ws, cs)) -> {Val(e, n, ws, cs) == Val(e, n, vs, bs) : Maybe<&2, U32>}:
  match e h:
    case Sh.Exp.k{_} _:
      {==}
    case Sh.Exp.lane{} _:
      {==}
    case Sh.Exp.var{_} h:
      h
    case Sh.Exp.at{+b, +i} Tuple{g, Tuple{+j, Tuple{+ej, er}}}:
      %Equal.sym(Maybe<&2, U32>, Val(i, n, ws, cs), Val(i, n, vs, bs), val(i, n, vs, bs, ws, cs, g)) : {Maybe.bind(&2, U32, U32, _, k => Me.Read(cs, b, k)) == Maybe.bind(&2, U32, U32, Val(i, n, vs, bs), k => Me.Read(bs, b, k)) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Val(i, n, vs, bs), Some{j}, ej) : {Maybe.bind(&2, U32, U32, _, k => Me.Read(cs, b, k)) == Maybe.bind(&2, U32, U32, _, k => Me.Read(bs, b, k)) : Maybe<&2, U32>}
      er
    case Sh.Exp.op{+o, +x, +y} Tuple{g, f}:
      %Equal.sym(Maybe<&2, U32>, Val(x, n, ws, cs), Val(x, n, vs, bs), val(x, n, vs, bs, ws, cs, g)) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Val(y, n, ws, cs), b => Me.Bin.eval(o, a, b))) == Maybe.bind(&2, U32, U32, Val(x, n, vs, bs), +a => Maybe.bind(&2, U32, U32, Val(y, n, vs, bs), b => Me.Bin.eval(o, a, b))) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Val(y, n, ws, cs), Val(y, n, vs, bs), val(y, n, vs, bs, ws, cs, f)) : {Maybe.bind(&2, U32, U32, Val(x, n, vs, bs), +a => Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(o, a, b))) == Maybe.bind(&2, U32, U32, Val(x, n, vs, bs), +a => Maybe.bind(&2, U32, U32, Val(y, n, vs, bs), b => Me.Bin.eval(o, a, b))) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.ones{+x} g:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Maybe.bind(&2, U32, U32, m, a => Some{Me.Ones(a)}), Val(x, n, ws, cs), Val(x, n, vs, bs), val(x, n, vs, bs, ws, cs, g))
    case Sh.Exp.pick{+c, +x, +y} Tuple{g, Tuple{f, k}}:
      +end = {Val(Sh.Exp.pick{c, x, y}, n, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Val(c, n, ws, cs), Val(c, n, vs, bs), val(c, n, vs, bs, ws, cs, g)) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Val(x, n, ws, cs), +b => Maybe.bind(&2, U32, U32, Val(y, n, ws, cs), d => Some{Me.Pick(a, b, d)}))) == end : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Val(x, n, ws, cs), Val(x, n, vs, bs), val(x, n, vs, bs, ws, cs, f)) : {Maybe.bind(&2, U32, U32, Val(c, n, vs, bs), +a => Maybe.bind(&2, U32, U32, _, +b => Maybe.bind(&2, U32, U32, Val(y, n, ws, cs), d => Some{Me.Pick(a, b, d)}))) == end : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Val(y, n, ws, cs), Val(y, n, vs, bs), val(y, n, vs, bs, ws, cs, k)) : {Maybe.bind(&2, U32, U32, Val(c, n, vs, bs), +a => Maybe.bind(&2, U32, U32, Val(x, n, vs, bs), +b => Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(a, b, d)}))) == end : Maybe<&2, U32>}
      {==}

# each let of c reads the same in both, and its variable is the same
def Agrees(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  match c:
    case Sh.Code.set{+i, +e, d}:
      Gc.And(Gc.And(Agree(e, n, vs, bs, ws, cs), {Var(ws, i) == Var(vs, i) : Maybe<&2, U32>}), Agrees(d, n, vs, bs, ws, cs))
    case _:
      Unit

def One(+i: U32, +e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Gc.And({Val(e, n, vs, bs) == Some{a} : Maybe<&2, U32>}, {Var(vs, i) == Some{a} : Maybe<&2, U32>}))

# LEMMA. One let goes over
def one(+i: U32, +e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, g: Agree(e, n, vs, bs, ws, cs), +v: {Var(ws, i) == Var(vs, i) : Maybe<&2, U32>}, h: One(i, e, n, vs, bs)) -> One(i, e, n, ws, cs):
  (+a, (ee, ev)) = h
  (a, (Equal.trans(Maybe<&2, U32>, Val(e, n, ws, cs), Val(e, n, vs, bs), Some{a}, val(e, n, vs, bs, ws, cs, g), ee), Equal.trans(Maybe<&2, U32>, Var(ws, i), Var(vs, i), Some{a}, v, ev)))

# LEMMA. All of them do
def lets(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, g: Agrees(c, n, vs, bs, ws, cs), h: Lets(c, n, vs, bs)) -> Lets(c, n, ws, cs):
  match c g h:
    case Sh.Code.set{+i, +e, +d} Tuple{Tuple{g1, +v}, g2} Tuple{h1, h2}:
      (one(i, e, n, vs, bs, ws, cs, g1, v, h1), lets(d, n, vs, bs, ws, cs, g2, h2))
    case Sh.Code.end{} _ _:
      Unit{}
    case Sh.Code.put{_, _, _, _} _ _:
      Unit{}
    case Sh.Code.if{_, _, _, _} _ _:
      Unit{}
    case Sh.Code.switch{_, _, _} _ _:
      Unit{}
    case Sh.Code.case{_, _} _ _:
      Unit{}
