import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ./areas_eval.bend as V
import ./areas_then.bend as T
import ./lets.bend as L
import ./names.bend as Na
import ./rooms.bend as Ro
import ./spares.bend as Sp
import ./width.bend as Wd
import ./writes.bend as W

# A code does not change a word of the lanes that it does not write
# =================================================================
#
# When each write of a code to the buffer 0 names its word by a number, behind the start of the slice or behind its machine, then these numbers are all that it writes there. So each other word of the buffer stays, in the slice of the
# lane and in all others. The code sets neither the start of the slice nor that of the words behind the machine.

# a word of the slice. far: behind the machine
type Spot is Data:
  Spot{far: Bool, k: U32}

def Spots() -> Data:
  List<&2, Spot>

def At(x: Spot, +s: U32, +h: U32) -> U32:
  match x:
    case Spot{True{}, k}:
      U32.add(s, U32.add(h, k))
    case Spot{False{}, k}:
      U32.add(s, k)

def Spot.of(e: Sh.Exp) -> Maybe<&2, Spot>:
  match e:
    case Sh.Exp.k{k}:
      Some{Spot{False{}, k}}
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{v}, Sh.Exp.k{k}}:
      Bool.pick(Maybe<&2, Spot>, U32.is_eq(v, G.Rel()), Some{Spot{True{}, k}}, None{})
    case _:
      None{}

def Same.spot(x: Spot, y: Spot) -> Bool:
  match x y:
    case Spot{True{}, k} Spot{True{}, j}:
      U32.is_eq(k, j)
    case Spot{False{}, k} Spot{False{}, j}:
      U32.is_eq(k, j)
    case _ _:
      False{}

def In(xs: Spots(), +x: Spot) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, rest}:
      Same.spot(x, y) || In(rest, x)

def Known(m: Maybe<&2, Spot>, +xs: Spots()) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+x}:
      In(xs, x)

# c writes only the words xs of the buffer 0
def Fine(c: Sh.Code, +xs: Spots()) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+i, _, d}:
      Bool.not(U32.is_eq(i, G.Base())) && (Bool.not(U32.is_eq(i, G.Rel())) && Fine(d, xs))
    case Sh.Code.put{b, a, _, d}:
      (Bool.not(U32.is_eq(0, b)) || Known(Spot.of(a), xs)) && Fine(d, xs)
    case Sh.Code.if{_, a, b, d}:
      Fine(a, xs) && (Fine(b, xs) && Fine(d, xs))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

# the word j is none of them
def Miss(xs: Spots(), +s: U32, +h: U32, +j: U32) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And({U32.is_eq(j, At(x, s, h)) == False{} : Bool}, Miss(rest, s, h, j))

def Has(+vs: List<&2, U32>, +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

def Both(+vs: List<&2, U32>, +s: U32, +h: U32) -> Data:
  Gc.And(Has(vs, G.Base(), s), Has(vs, G.Rel(), h))

def Kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +ws: List<&2, U32>, +s: U32, +h: U32) -> Data:
  Gc.And({Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, Both(ws, s, h))

def Keeps(+c: Sh.Code, +s: U32, +h: U32, +j: U32) -> Type:
  @+n: U32 -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> Both(vs, s, h) -> {T.Code(c, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} -> Kept(bs, cs, j, ws, s, h)

# The words
# ---------

def same.spot(x: Spot, y: Spot, h: {Same.spot(x, y) == True{} : Bool}) -> {x == y : Spot}:
  match x y h:
    case Spot{True{}, +k} Spot{True{}, +j} h:
      %No.eq.of(k, j, h) : {Spot{True{}, k} == Spot{True{}, _} : Spot}
      {==}
    case Spot{False{}, +k} Spot{False{}, +j} h:
      %No.eq.of(k, j, h) : {Spot{False{}, k} == Spot{False{}, _} : Spot}
      {==}
    case Spot{True{}, +k} Spot{False{}, +j} h:
      K.ff({Spot{True{}, k} == Spot{False{}, j} : Spot}, h)
    case Spot{False{}, +k} Spot{True{}, +j} h:
      K.ff({Spot{False{}, k} == Spot{True{}, j} : Spot}, h)

def in.if(q: Bool, +x: Spot, +y: Spot, +rest: Spots(), +s: U32, +h: U32, +j: U32, +e: {Same.spot(x, y) == q : Bool}, i: {q || In(rest, x) == True{} : Bool}, a: {U32.is_eq(j, At(y, s, h)) == False{} : Bool}, next: {In(rest, x) == True{} : Bool} -> {U32.is_eq(j, At(x, s, h)) == False{} : Bool}) -> {U32.is_eq(j, At(x, s, h)) == False{} : Bool}:
  match q:
    case True{}:
      %Equal.sym(Spot, x, y, same.spot(x, y, e)) : {U32.is_eq(j, At(_, s, h)) == False{} : Bool}
      a
    case False{}:
      next(i)

def in.miss(xs: Spots(), +x: Spot, +s: U32, +h: U32, +j: U32, i: {In(xs, x) == True{} : Bool}, m: Miss(xs, s, h, j)) -> {U32.is_eq(j, At(x, s, h)) == False{} : Bool}:
  match xs m:
    case Nil{} _:
      K.ff({U32.is_eq(j, At(x, s, h)) == False{} : Bool}, i)
    case Con{+y, +rest} Tuple{a, +more}:
      in.if(Same.spot(x, y), x, y, rest, s, h, j, {==}, i, a, g => in.miss(rest, x, s, h, j, g, more))

# where a write of this shape goes
def Goes(+a: Sh.Exp, +xs: Spots(), +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +h: U32) -> Data:
  Sigma<&2, &2, Spot, x => Gc.And({In(xs, x) == True{} : Bool}, {V.At(0, a, n, vs, bs) == Some{At(x, s, h)} : Maybe<&2, U32>})>

def near(+k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +a: Has(vs, G.Base(), s)) -> {V.At(0, Sh.Exp.k{k}, n, vs, bs) == Some{U32.add(s, k)} : Maybe<&2, U32>}:
  Wd.op(Sh.Bin.add{}, Sh.Exp.var{G.Base()}, Sh.Exp.k{k}, n, vs, bs, s, k, U32.add(s, k), a, {==}, {==})

def far(+k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +h: U32, +a: Has(vs, G.Base(), s), +b: Has(vs, G.Rel(), h)) -> {V.At(0, Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{G.Rel()}, Sh.Exp.k{k}}, n, vs, bs) == Some{U32.add(s, U32.add(h, k))} : Maybe<&2, U32>}:
  Wd.op(Sh.Bin.add{}, Sh.Exp.var{G.Base()}, Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{G.Rel()}, Sh.Exp.k{k}}, n, vs, bs, s, U32.add(h, k), U32.add(s, U32.add(h, k)), a, Wd.op(Sh.Bin.add{}, Sh.Exp.var{G.Rel()}, Sh.Exp.k{k}, n, vs, bs, h, k, U32.add(h, k), b, {==}, {==}), {==})

def far.if(q: Bool, +v: U32, +k: U32, +xs: Spots(), +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +h: U32, +a: Has(vs, G.Base(), s), +b: Has(vs, G.Rel(), h), +e: {U32.is_eq(v, G.Rel()) == q : Bool}, i: {Known(Bool.pick(Maybe<&2, Spot>, q, Some{Spot{True{}, k}}, None{}), xs) == True{} : Bool}) -> Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{v}, Sh.Exp.k{k}}, xs, n, vs, bs, s, h):
  match q:
    case True{}:
      %Equal.sym(U32, v, G.Rel(), No.eq.of(v, G.Rel(), e)) : Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{_}, Sh.Exp.k{k}}, xs, n, vs, bs, s, h)
      (Spot{True{}, k}, (i, far(k, n, vs, bs, s, h, a, b)))
    case False{}:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{v}, Sh.Exp.k{k}}, xs, n, vs, bs, s, h), i)

def goes(a: Sh.Exp, +xs: Spots(), +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +h: U32, +ha: Has(vs, G.Base(), s), +hb: Has(vs, G.Rel(), h), i: {Known(Spot.of(a), xs) == True{} : Bool}) -> Goes(a, xs, n, vs, bs, s, h):
  match a i:
    case Sh.Exp.k{+k} i:
      (Spot{False{}, k}, (i, near(k, n, vs, bs, s, ha)))
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{+v}, Sh.Exp.k{+k}} i:
      far.if(U32.is_eq(v, G.Rel()), v, k, xs, n, vs, bs, s, h, ha, hb, {==}, i)
    case Sh.Exp.var{+v1} i:
      K.ff(Goes(Sh.Exp.var{v1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.at{+b1, +i1} i:
      K.ff(Goes(Sh.Exp.at{b1, i1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.ones{+x1} i:
      K.ff(Goes(Sh.Exp.ones{x1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.pick{+c1, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.pick{c1, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.lane{} i:
      K.ff(Goes(Sh.Exp.lane{}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.sub{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.sub{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.mul{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.mul{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.div{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.div{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.mod{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.mod{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.and{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.and{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.or{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.or{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.xor{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.xor{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.shl{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.shl{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.shr{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.shr{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.eq{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.eq{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.ne{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.ne{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.lt{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.lt{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.ge{}, +x1, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.ge{}, x1, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.k{+k2}, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.k{k2}, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.at{+b2, +i2}, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.at{b2, i2}, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.op{+o2, +x2, +y2}, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.op{o2, x2, y2}, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.ones{+x2}, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.ones{x2}, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.pick{+c2, +x2, +y2}, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.pick{c2, x2, y2}, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.lane{}, +y1} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.lane{}, y1}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{+v}, Sh.Exp.var{+v3}} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{v}, Sh.Exp.var{v3}}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{+v}, Sh.Exp.at{+b3, +i3}} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{v}, Sh.Exp.at{b3, i3}}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{+v}, Sh.Exp.op{+o3, +x3, +y3}} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{v}, Sh.Exp.op{o3, x3, y3}}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{+v}, Sh.Exp.ones{+x3}} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{v}, Sh.Exp.ones{x3}}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{+v}, Sh.Exp.pick{+c3, +x3, +y3}} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{v}, Sh.Exp.pick{c3, x3, y3}}, xs, n, vs, bs, s, h), i)
    case Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{+v}, Sh.Exp.lane{}} i:
      K.ff(Goes(Sh.Exp.op{Sh.Bin.add{}, Sh.Exp.var{v}, Sh.Exp.lane{}}, xs, n, vs, bs, s, h), i)

# The run
# -------

def both.with(+i: U32, +x: U32, +vs: List<&2, U32>, +s: U32, +h: U32, +n1: {U32.is_eq(i, G.Base()) == False{} : Bool}, +n2: {U32.is_eq(i, G.Rel()) == False{} : Bool}, b: Both(vs, s, h)) -> Both(Me.With(U32, vs, i, 0, x), s, h):
  match b:
    case (b1, b2):
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, i, 0, x), G.Base(), 0), Me.At(U32, vs, G.Base(), 0), Some{s}, L.with.other(vs, i, G.Base(), 0, x, n1), b1),
        Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, i, 0, x), G.Rel(), 0), Me.At(U32, vs, G.Rel(), 0), Some{h}, L.with.other(vs, i, G.Rel(), 0, x, n2), b2))

def kept.end(+vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +j: U32, +s: U32, +h: U32, b: Both(vs, s, h), +e: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Kept(bs, cs, j, ws, s, h):
  +q = K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, e)
  %Equal.cong(Me.St, Mm.Buffers, x => Sp.St.buffers(x), Me.St{vs, bs}, Me.St{ws, cs}, q) : Kept(bs, _, j, ws, s, h)
  %Equal.cong(Me.St, List<&2, U32>, x => Na.Vars.of(x), Me.St{vs, bs}, Me.St{ws, cs}, q) : Kept(bs, bs, j, _, s, h)
  ({==}, b)

def kept.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +s: U32, +h: U32, +j: U32, +n1: {U32.is_eq(i, G.Base()) == False{} : Bool}, +n2: {U32.is_eq(i, G.Rel()) == False{} : Bool}, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, b: Both(vs, s, h), more: Keeps(d, s, h, j),
    q: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {T.Code(d, n, Me.With(U32, vs, i, 0, x), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Kept(bs, cs, j, ws, s, h):
  match q:
    case (+x, (_, r)):
      more(n)(Me.With(U32, vs, i, 0, x))(bs)(ws)(cs)(both.with(i, x, vs, s, h, n1, n2, b))(r)

def then.kept(+bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +ws: List<&2, U32>, +s: U32, +h: U32, +e: {Me.Read(ds, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, k: Kept(ds, cs, j, ws, s, h)) -> Kept(bs, cs, j, ws, s, h):
  match k:
    case (a, b):
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(ds, 0, j), Me.Read(bs, 0, j), a, e), b)

def kept.write(+b: U32, +i: U32, +x: U32, +d: Sh.Code, +s: U32, +h: U32, +j: U32, +ap: {W.Apart(b, i, 0, j) == True{} : Bool}, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, bo: Both(vs, s, h), more: Keeps(d, s, h, j),
    q: Sigma<Mm.Buffers, ds => {Me.Write(bs, b, i, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Code(d, n, vs, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Kept(bs, cs, j, ws, s, h):
  match q:
    case (+ds, (w, r)):
      then.kept(bs, ds, cs, j, ws, s, h, W.other(bs, b, i, x, ds, 0, j, w, ap), more(n)(vs)(ds)(ws)(cs)(bo)(r))

def kept.value(+b: U32, +i: U32, +e: Sh.Exp, +d: Sh.Code, +s: U32, +h: U32, +j: U32, +ap: {W.Apart(b, i, 0, j) == True{} : Bool}, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, bo: Both(vs, s, h), more: Keeps(d, s, h, j),
    q: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Kept(bs, cs, j, ws, s, h):
  match q:
    case (+x, (_, r)):
      kept.write(b, i, x, d, s, h, j, ap, n, vs, bs, ws, cs, bo, more, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds), Me.St{ws, cs}, r))

def apart(+b: U32, +i: U32, +j: U32, h: Gc.Alt({U32.is_eq(0, b) == False{} : Bool}, {U32.is_eq(j, i) == False{} : Bool})) -> {W.Apart(b, i, 0, j) == True{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(Bool, U32.is_eq(0, b), False{}, e) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(j, i))) == True{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : {Bool.or(Bool.not(U32.is_eq(0, b)), Bool.not(_)) == True{} : Bool}
      K.or.t(Bool.not(U32.is_eq(0, b)))

def apart.at(+a: Sh.Exp, +xs: Spots(), +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +h: U32, +i: U32, +j: U32, +m: Miss(xs, s, h, j), +e: {V.At(0, a, n, vs, bs) == Some{i} : Maybe<&2, U32>}, g: Goes(a, xs, n, vs, bs, s, h)) -> {U32.is_eq(j, i) == False{} : Bool}:
  match g:
    case (+x, (+q, f)):
      %K.some.inj(U32, At(x, s, h), i, Equal.trans(Maybe<&2, U32>, Some{At(x, s, h)}, V.At(0, a, n, vs, bs), Some{i}, Equal.sym(Maybe<&2, U32>, V.At(0, a, n, vs, bs), Some{At(x, s, h)}, f), e)) : {U32.is_eq(j, _) == False{} : Bool}
      in.miss(xs, x, s, h, j, q, m)

# where the write goes, for each buffer
def aims(q: Bool, +b: U32, +a: Sh.Exp, +xs: Spots(), +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +h: U32, +i: U32, +j: U32, +eq: {U32.is_eq(0, b) == q : Bool}, +m: Miss(xs, s, h, j), bo: Both(vs, s, h), +e: {V.At(b, a, n, vs, bs) == Some{i} : Maybe<&2, U32>}, k: {Bool.not(q) || Known(Spot.of(a), xs) == True{} : Bool}) -> Gc.Alt({U32.is_eq(0, b) == False{} : Bool}, {U32.is_eq(j, i) == False{} : Bool}):
  match q bo:
    case False{} _:
      Inl{eq}
    case True{} Tuple{+b1, +b2}:
      Inr{apart.at(a, xs, n, vs, bs, s, h, i, j, m, (%Equal.sym(U32, 0, b, No.eq.of(0, b, eq)) : {V.At(_, a, n, vs, bs) == Some{i} : Maybe<&2, U32>}; e), goes(a, xs, n, vs, bs, s, h, b1, b2, k))}

def kept.place(+b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +xs: Spots(), +s: U32, +h: U32, +j: U32, +m: Miss(xs, s, h, j), +k: {Bool.not(U32.is_eq(0, b)) || Known(Spot.of(a), xs) == True{} : Bool}, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +bo: Both(vs, s, h), more: Keeps(d, s, h, j),
    q: Sigma<U32, i => {V.At(b, a, n, vs, bs) == Some{i} : Maybe<&2, U32>} & {Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds))) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Kept(bs, cs, j, ws, s, h):
  match q:
    case (+i, (+f, r)):
      kept.value(b, i, e, d, s, h, j, apart(b, i, j, aims(U32.is_eq(0, b), b, a, xs, n, vs, bs, s, h, i, j, {==}, m, bo, f, k)), n, vs, bs, ws, cs, bo, more, Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds)), Me.St{ws, cs}, r))

def either(q: Bool, +a: Sh.Code, +b: Sh.Code, +s: U32, +h: U32, +j: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers, bo: Both(vs, s, h), fa: Keeps(a, s, h, j), fb: Keeps(b, s, h, j), r: {Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> Kept(bs, ds, j, us, s, h):
  match q:
    case True{}:
      fa(n)(vs)(bs)(us)(ds)(bo)(r)
    case False{}:
      fb(n)(vs)(bs)(us)(ds)(bo)(r)

def kept.next(+d: Sh.Code, +s: U32, +h: U32, +j: U32, +n: U32, +us: List<&2, U32>, +bs: Mm.Buffers, +ds: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, more: Keeps(d, s, h, j), r: {T.Code(d, n, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, k: Kept(bs, ds, j, us, s, h)) -> Kept(bs, cs, j, ws, s, h):
  match k:
    case (+e, bo):
      then.kept(bs, ds, cs, j, ws, s, h, e, more(n)(us)(ds)(ws)(cs)(bo)(r))

def kept.either(+x: U32, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +s: U32, +h: U32, +j: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, bo: Both(vs, s, h), fa: Keeps(a, s, h, j), fb: Keeps(b, s, h, j), more: Keeps(d, s, h, j),
    q: Sigma<List<&2, U32>, us => Sigma<Mm.Buffers, ds => {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {T.Code(d, n, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>>) -> Kept(bs, cs, j, ws, s, h):
  match q:
    case (+us, (+ds, (r1, r2))):
      kept.next(d, s, h, j, n, us, bs, ds, ws, cs, more, r2, either(U32.is_ne(x, 0), a, b, s, h, j, n, vs, bs, us, ds, bo, fa, fb, r1))

def kept.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +s: U32, +h: U32, +j: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, bo: Both(vs, s, h), fa: Keeps(a, s, h, j), fb: Keeps(b, s, h, j), more: Keeps(d, s, h, j),
    q: Sigma<U32, x => {V.Num(t, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> Kept(bs, cs, j, ws, s, h):
  match q:
    case (+x, (_, r)):
      kept.either(x, a, b, d, s, h, j, n, vs, bs, ws, cs, bo, fa, fb, more, Ro.then.split(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds), Me.St{ws, cs}, r))

# THE WORD j STAYS
def keeps(c: Sh.Code, +xs: Spots(), +s: U32, +h: U32, +j: U32, +m: Miss(xs, s, h, j), +w: {Fine(c, xs) == True{} : Bool}) -> Keeps(c, s, h, j):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => bo => r => kept.end(vs, bs, ws, cs, j, s, h, bo, r)
    case Sh.Code.set{+i, +e, +d}:
      +w1 = K.and.l(Bool.not(U32.is_eq(i, G.Base())), Bool.not(U32.is_eq(i, G.Rel())) && Fine(d, xs), w)
      +w2 = K.and.r(Bool.not(U32.is_eq(i, G.Base())), Bool.not(U32.is_eq(i, G.Rel())) && Fine(d, xs), w)
      +n => +vs => +bs => +ws => +cs => bo => r => kept.set(i, e, d, s, h, j, K.not.t(U32.is_eq(i, G.Base()), w1), K.not.t(U32.is_eq(i, G.Rel()), K.and.l(Bool.not(U32.is_eq(i, G.Rel())), Fine(d, xs), w2)), n, vs, bs, ws, cs, bo, keeps(d, xs, s, h, j, m, K.and.r(Bool.not(U32.is_eq(i, G.Rel())), Fine(d, xs), w2)),
        Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => T.Code(d, n, Me.With(U32, vs, i, 0, x), bs), Me.St{ws, cs}, r))
    case Sh.Code.put{+b, +a, +e, +d}:
      +k = Bool.not(U32.is_eq(0, b)) || Known(Spot.of(a), xs)
      +n => +vs => +bs => +ws => +cs => +bo => r => kept.place(b, a, e, d, xs, s, h, j, m, K.and.l(k, Fine(d, xs), w), n, vs, bs, ws, cs, bo, keeps(d, xs, s, h, j, m, K.and.r(k, Fine(d, xs), w)),
        Ro.bind.split(U32, Me.St, V.At(b, a, n, vs, bs), i => Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds))), Me.St{ws, cs}, r))
    case Sh.Code.if{+t, +a, +b, +d}:
      +r2 = K.and.r(Fine(a, xs), Fine(b, xs) && Fine(d, xs), w)
      +n => +vs => +bs => +ws => +cs => bo => r => kept.if(t, a, b, d, s, h, j, n, vs, bs, ws, cs, bo, keeps(a, xs, s, h, j, m, K.and.l(Fine(a, xs), Fine(b, xs) && Fine(d, xs), w)), keeps(b, xs, s, h, j, m, K.and.l(Fine(b, xs), Fine(d, xs), r2)), keeps(d, xs, s, h, j, m, K.and.r(Fine(b, xs), Fine(d, xs), r2)),
        Ro.bind.split(U32, Me.St, V.Num(t, n, vs, bs), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)), Me.St{ws, cs}, r))
    case Sh.Code.switch{+e, +a, +d}:
      K.ff(Keeps(Sh.Code.switch{e, a, d}, s, h, j), w)
    case Sh.Code.case{+a, +d}:
      K.ff(Keeps(Sh.Code.case{a, d}, s, h, j), w)
