# A lane that gives up says that it has no entry
# ==============================================
#
# L.Save.code of ./lanes_lane.bend writes the number of entries into the word 20 behind the machine. LEMMA quiet: after it the lane did not give up (Quiet of ./lanes_save_keeps.bend), or this word is 0. So a lane whose task has an
# entry after its save did not give up, and saved of ./lanes_save_keeps.bend speaks of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/marks.bend as M
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/keeps.bend as Ke
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ./lanes_lane.bend as L
import ./lanes_save_keeps.bend as Sk

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Us() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# A variable that a code does not set
# -----------------------------------

def Spare(c: Sh.Code, +w: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{i, _, d}:
      Bool.not(U32.is_eq(i, w)) && Spare(d, w)
    case Sh.Code.put{_, _, _, d}:
      Spare(d, w)
    case Sh.Code.if{_, a, b, d}:
      Spare(a, w) && (Spare(b, w) && Spare(d, w))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Holds(+c: Sh.Code, +w: U32, +x: U32) -> Type:
  @+n: U32 -> @+vs: Us() -> @+bs: Mm.Buffers -> @+ws: Us() -> @+cs: Mm.Buffers -> Ke.Has(vs, w, x) -> {T.Code(c, n, vs, bs) == Some{Me.St{ws, cs}} : End()} -> Ke.Has(ws, w, x)

def holds.end(+vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +w: U32, +x: U32, b: Ke.Has(vs, w, x), e: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : End()}) -> Ke.Has(ws, w, x):
  %Equal.cong(Me.St, Us(), x => C.St.vs(x), Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, e)) : Ke.Has(_, w, x)
  b

def holds.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +w: U32, +x: U32, +ne: {U32.is_eq(i, w) == False{} : Bool}, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, b: Ke.Has(vs, w, x), more: Holds(d, w, x),
    q: Sigma<U32, y => {V.Num(e, n, vs, bs) == Some{y} : Mu()} & {T.Code(d, n, Me.With(U32, vs, i, 0, y), bs) == Some{Me.St{ws, cs}} : End()}>) -> Ke.Has(ws, w, x):
  match q:
    case (+y, (_, r)):
      more(n)(Me.With(U32, vs, i, 0, y))(bs)(ws)(cs)(Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, i, 0, y), w, 0), Me.At(U32, vs, w, 0), Some{x}, Le.with.other(vs, i, w, 0, y, ne), b))(r)

def Put(+a: Sh.Exp, +b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St) -> Data:
  Hp.Ex(U32, i => Hp.Ex(U32, x => Hp.Ex(Mm.Buffers, ds => Gc.And({V.At(b, a, n, vs, bs) == Some{i} : Mu()}, Gc.And({V.Num(e, n, vs, bs) == Some{x} : Mu()}, Gc.And({Me.Write(bs, b, i, x) == Some{ds} : Maybe<&2, Mm.Buffers>}, {T.Code(d, n, vs, ds) == Some{y} : End()}))))))

def put.three(+a: Sh.Exp, +b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St, +i: U32, +x: U32, +f: {V.At(b, a, n, vs, bs) == Some{i} : Mu()}, +g: {V.Num(e, n, vs, bs) == Some{x} : Mu()},
    q: Sigma<Mm.Buffers, ds => {Me.Write(bs, b, i, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Code(d, n, vs, ds) == Some{y} : End()}>) -> Put(a, b, e, d, n, vs, bs, y):
  match q:
    case (+ds, (w, r)):
      (i, (x, (ds, (f, (g, (w, r))))))

def put.two(+a: Sh.Exp, +b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St, +i: U32, +f: {V.At(b, a, n, vs, bs) == Some{i} : Mu()},
    q: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Mu()} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds)) == Some{y} : End()}>) -> Put(a, b, e, d, n, vs, bs, y):
  match q:
    case (+x, (+g, r)):
      put.three(a, b, e, d, n, vs, bs, y, i, x, f, g, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds), y, r))

def put.one(+a: Sh.Exp, +b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St,
    q: Sigma<U32, i => {V.At(b, a, n, vs, bs) == Some{i} : Mu()} & {Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds))) == Some{y} : End()}>) -> Put(a, b, e, d, n, vs, bs, y):
  match q:
    case (+i, (+f, r)):
      put.two(a, b, e, d, n, vs, bs, y, i, f, Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds)), y, r))

def put(+a: Sh.Exp, +b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St, r: {T.Code(Sh.Code.put{b, a, e, d}, n, vs, bs) == Some{y} : End()}) -> Put(a, b, e, d, n, vs, bs, y):
  put.one(a, b, e, d, n, vs, bs, y, Ro.bind.split(U32, Me.St, V.At(b, a, n, vs, bs), i => Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds))), y, r))

def holds.put(+b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +w: U32, +x: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, v: Ke.Has(vs, w, x), more: Holds(d, w, x), q: Put(a, b, e, d, n, vs, bs, Me.St{ws, cs})) -> Ke.Has(ws, w, x):
  match q:
    case Tuple{_, Tuple{_, Tuple{+ds, Tuple{_, Tuple{_, Tuple{_, r}}}}}}:
      more(n)(vs)(ds)(ws)(cs)(v)(r)

def holds.pick(q: Bool, +a: Sh.Code, +b: Sh.Code, +w: U32, +x: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +us: Us(), +ds: Mm.Buffers, v: Ke.Has(vs, w, x), fa: Holds(a, w, x), fb: Holds(b, w, x), r: {Bool.pick(End(), q, T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : End()}) -> Ke.Has(us, w, x):
  match q:
    case True{}:
      fa(n)(vs)(bs)(us)(ds)(v)(r)
    case False{}:
      fb(n)(vs)(bs)(us)(ds)(v)(r)

def holds.then(+t: U32, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +w: U32, +x: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, v: Ke.Has(vs, w, x), fa: Holds(a, w, x), fb: Holds(b, w, x), more: Holds(d, w, x),
    q: Sigma<Us(), us => Sigma<Mm.Buffers, ds => {Bool.pick(End(), U32.is_ne(t, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : End()} & {T.Code(d, n, us, ds) == Some{Me.St{ws, cs}} : End()}>>) -> Ke.Has(ws, w, x):
  match q:
    case (+us, (+ds, (r1, r2))):
      more(n)(us)(ds)(ws)(cs)(holds.pick(U32.is_ne(t, 0), a, b, w, x, n, vs, bs, us, ds, v, fa, fb, r1))(r2)

def holds.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +w: U32, +x: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, v: Ke.Has(vs, w, x), fa: Holds(a, w, x), fb: Holds(b, w, x), more: Holds(d, w, x),
    q: Sigma<U32, y => {V.Num(t, n, vs, bs) == Some{y} : Mu()} & {Me.St.then(Bool.pick(End(), U32.is_ne(y, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)) == Some{Me.St{ws, cs}} : End()}>) -> Ke.Has(ws, w, x):
  match q:
    case (+y, (_, r)):
      holds.then(y, a, b, d, w, x, n, vs, bs, ws, cs, v, fa, fb, more, Ro.then.split(Bool.pick(End(), U32.is_ne(y, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds), Me.St{ws, cs}, r))

def holds(c: Sh.Code, +w: U32, +x: U32, +o: Yes(Spare(c, w))) -> Holds(c, w, x):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => v => r => holds.end(vs, bs, ws, cs, w, x, v, r)
    case Sh.Code.set{+i, +e, +d}:
      +n => +vs => +bs => +ws => +cs => v => r => holds.set(i, e, d, w, x, K.not.t(U32.is_eq(i, w), K.and.l(Bool.not(U32.is_eq(i, w)), Spare(d, w), o)), n, vs, bs, ws, cs, v, holds(d, w, x, K.and.r(Bool.not(U32.is_eq(i, w)), Spare(d, w), o)),
        Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), y => T.Code(d, n, Me.With(U32, vs, i, 0, y), bs), Me.St{ws, cs}, r))
    case Sh.Code.put{+b, +a, +e, +d}:
      +n => +vs => +bs => +ws => +cs => v => r => holds.put(b, a, e, d, w, x, n, vs, bs, ws, cs, v, holds(d, w, x, o), put(a, b, e, d, n, vs, bs, Me.St{ws, cs}, r))
    case Sh.Code.if{+t, +a, +b, +d}:
      +r2 = K.and.r(Spare(a, w), Spare(b, w) && Spare(d, w), o)
      +n => +vs => +bs => +ws => +cs => v => r => holds.if(t, a, b, d, w, x, n, vs, bs, ws, cs, v, holds(a, w, x, K.and.l(Spare(a, w), Spare(b, w) && Spare(d, w), o)), holds(b, w, x, K.and.l(Spare(b, w), Spare(d, w), r2)), holds(d, w, x, K.and.r(Spare(b, w), Spare(d, w), r2)),
        Ro.bind.split(U32, Me.St, V.Num(t, n, vs, bs), y => Me.St.then(Bool.pick(End(), U32.is_ne(y, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)), Me.St{ws, cs}, r))
    case Sh.Code.switch{+e, +a, +d}:
      K.ff(Holds(Sh.Code.switch{e, a, d}, w, x), o)
    case Sh.Code.case{+a, +d}:
      K.ff(Holds(Sh.Code.case{a, d}, w, x), o)

# the slice, and the number of entries
def Has.all(+vs: Us(), +s: U32, +h: U32, +x: U32) -> Data:
  Gc.And(Ke.Both(vs, s, h), Ke.Has(vs, G.Ent(), x))

def Spares(+c: Sh.Code) -> Data:
  Gc.And(Yes(Spare(c, G.Base())), Gc.And(Yes(Spare(c, G.Rel())), Yes(Spare(c, G.Ent()))))

def all(+c: Sh.Code, +s: U32, +h: U32, +x: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, o: Spares(c), v: Has.all(vs, s, h, x), +r: {T.Code(c, n, vs, bs) == Some{Me.St{ws, cs}} : End()}) -> Has.all(ws, s, h, x):
  match o v:
    case Tuple{oa, Tuple{ob, oc}} Tuple{Tuple{a, b}, e}:
      ((holds(c, G.Base(), s, oa)(n)(vs)(bs)(ws)(cs)(a)(r), holds(c, G.Rel(), h, ob)(n)(vs)(bs)(ws)(cs)(b)(r)), holds(c, G.Ent(), x, oc)(n)(vs)(bs)(ws)(cs)(e)(r))

# The word 20
# -----------

def Place(+s: U32, +h: U32) -> U32:
  U32.add(s, U32.add(h, 20))

def Zero(+y: Me.St, +s: U32, +h: U32) -> Data:
  {Me.Read(C.St.bs(y), 0, Place(s, h)) == Some{0} : Mu()}

def Kept.c() -> Sh.Code:
  G.Hold(G.K(21), G.V(G.Join()), G.Hold(G.K(22), G.V(G.Spec()), G.Hold(G.K(44), G.V(G.Fc()), G.Hold(G.K(G.At.ready()), G.V(G.Ready()), Ma.End()))))

def Kept.b() -> Sh.Code:
  G.Hold(G.K(20), G.V(G.Ent()), Kept.c())

def Others() -> Ke.Spots():
  [Ke.Spot{True{}, 21}, Ke.Spot{True{}, 22}, Ke.Spot{True{}, 44}, Ke.Spot{True{}, G.At.ready()}]

def far.ne(+s: U32, +h: U32, +k: U32, e: {U32.is_eq(20, k) == False{} : Bool}) -> {U32.is_eq(Place(s, h), U32.add(s, U32.add(h, k))) == False{} : Bool}:
  Sc.add.ne(s, U32.add(h, 20), U32.add(h, k), Sc.add.ne(h, 20, k, e))

def miss(+s: U32, +h: U32) -> Ke.Miss(Others(), s, h, Place(s, h)):
  (far.ne(s, h, 21, {==}), (far.ne(s, h, 22, {==}), (far.ne(s, h, 44, {==}), (far.ne(s, h, G.At.ready(), {==}), Unit{}))))

def read.kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +ws: Us(), +s: U32, +h: U32, k: Ke.Kept(bs, cs, j, ws, s, h)) -> {Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Mu()}:
  (a, _) = k
  a

def word.at(+vs: Us(), +ws: Us(), +ds: Mm.Buffers, +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +b: Ke.Both(vs, s, h), +w: {Me.Read(ds, 0, Place(s, h)) == Some{0} : Mu()}, r: {T.Code(Kept.c(), n, vs, ds) == Some{Me.St{ws, cs}} : End()}) -> Zero(Me.St{ws, cs}, s, h):
  Equal.trans(Mu(), Me.Read(cs, 0, Place(s, h)), Me.Read(ds, 0, Place(s, h)), Some{0}, read.kept(ds, cs, Place(s, h), ws, s, h, Ke.keeps(Kept.c(), Others(), s, h, Place(s, h), miss(s, h), {==})(n)(vs)(ds)(ws)(cs)(b)(r)), w)

def zero.b(+vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, v: Has.all(vs, s, h, 0), q: Put(Ma.Add(G.V(G.Rel()), G.K(20)), 0, G.V(G.Ent()), Kept.c(), n, vs, bs, Me.St{ws, cs})) -> Zero(Me.St{ws, cs}, s, h):
  match v q:
    case Tuple{Tuple{+a, +b}, e} Tuple{+i, Tuple{+x, Tuple{+ds, Tuple{f, Tuple{g, Tuple{w, r}}}}}}:
      +i2 = {K.some.inj(U32, i, Place(s, h), Equal.trans(Mu(), Some{i}, V.At(0, Ma.Add(G.V(G.Rel()), G.K(20)), n, vs, bs), Some{Place(s, h)}, Equal.sym(Mu(), V.At(0, Ma.Add(G.V(G.Rel()), G.K(20)), n, vs, bs), Some{i}, f), Ke.far(20, n, vs, bs, s, h, a, b))) : {i == Place(s, h) : U32}}
      +x2 = {K.some.inj(U32, x, 0, Equal.trans(Mu(), Some{x}, Me.At(U32, vs, G.Ent(), 0), Some{0}, Equal.sym(Mu(), Me.At(U32, vs, G.Ent(), 0), Some{x}, g), e)) : {x == 0 : U32}}
      word.at(vs, ws, ds, cs, s, h, n, (a, b), (%x2 : {Me.Read(ds, 0, Place(s, h)) == Some{_} : Mu()}; (%i2 : {Me.Read(ds, 0, _) == Some{x} : Mu()}; W.there(bs, 0, i, x, ds, w))), r)

def zero.a(+vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, v: Has.all(vs, s, h, 0), q: Put(Ma.Add(G.V(G.Rel()), G.K(45)), 0, G.V(G.Ripe()), Kept.b(), n, vs, bs, Me.St{ws, cs})) -> Zero(Me.St{ws, cs}, s, h):
  match q:
    case Tuple{_, Tuple{_, Tuple{+ds, Tuple{_, Tuple{_, Tuple{_, r}}}}}}:
      zero.b(vs, ds, ws, cs, s, h, n, v, put(Ma.Add(G.V(G.Rel()), G.K(20)), 0, G.V(G.Ent()), Kept.c(), n, vs, ds, Me.St{ws, cs}, r))

def zero.skip(+vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, v: Has.all(vs, s, h, 0), q: Sk.Two(G.Skip(), L.Kept.code(), n, vs, bs, Me.St{ws, cs})) -> Zero(Me.St{ws, cs}, s, h):
  match q:
    case Tuple{+us, Tuple{+ds, Tuple{r1, r2}}}:
      zero.a(us, ds, ws, cs, s, h, n, all(G.Skip(), s, h, 0, n, vs, bs, us, ds, ({==}, ({==}, {==})), v, r1), put(Ma.Add(G.V(G.Rel()), G.K(45)), 0, G.V(G.Ripe()), Kept.b(), n, us, ds, Me.St{ws, cs}, r2))

def zero.tail(+vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, v: Has.all(vs, s, h, 0), q: Sk.Two(Ma.Machine.save(), G.Seq(G.Skip(), L.Kept.code()), n, vs, bs, Me.St{ws, cs})) -> Zero(Me.St{ws, cs}, s, h):
  match q:
    case Tuple{+us, Tuple{+ds, Tuple{r1, r2}}}:
      zero.skip(us, ds, ws, cs, s, h, n, all(Ma.Machine.save(), s, h, 0, n, vs, bs, us, ds, ({==}, ({==}, {==})), v, r1), Sk.seq(G.Skip(), L.Kept.code(), n, us, ds, Me.St{ws, cs}, r2))

# A lane whose work failed
# ------------------------

def Rest() -> Sh.Code:
  Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Say(G.K(3), Ma.End()))))

def there(+vs: Us(), +i: U32, +x: U32, e: Ke.Has(vs, i, x)) -> Le.There(vs, i):
  %Equal.sym(Mu(), Me.At(U32, vs, i, 0), Some{x}, e) : Yes(Maybe.is_some(&2, U32, _))
  {==}

def all.with(+vs: Us(), +s: U32, +h: U32, +x: U32, v: Has.all(vs, s, h, x)) -> Has.all(Me.With(U32, vs, G.Ent(), 0, 0), s, h, 0):
  match v:
    case Tuple{b, e}:
      (Ke.both.with(G.Ent(), 0, vs, s, h, {==}, {==}, b), Le.with.same(vs, G.Ent(), 0, 0, there(vs, G.Ent(), x, e)))

def fails.two(+vs: Us(), +bs: Mm.Buffers, +us: Us(), +ds: Mm.Buffers, +s: U32, +h: U32, +n: U32, +x: U32, v: Has.all(vs, s, h, x), q: Sk.Two(G.Drops(G.K(0)), Ma.Let(G.Ent(), G.K(0), Rest()), n, vs, bs, Me.St{us, ds})) -> Has.all(us, s, h, 0):
  match q:
    case Tuple{+vs1, Tuple{+bs1, Tuple{r1, r2}}}:
      all(Rest(), s, h, 0, n, Me.With(U32, vs1, G.Ent(), 0, 0), bs1, us, ds, ({==}, ({==}, {==})), all.with(vs1, s, h, x, all(G.Drops(G.K(0)), s, h, x, n, vs, bs, vs1, bs1, ({==}, ({==}, {==})), v, r1)), r2)

def failed(+vs: Us(), +bs: Mm.Buffers, +us: Us(), +ds: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +x: U32, v: Has.all(vs, s, h, x), r1: {T.Code(Sk.Fails.code(), n, vs, bs) == Some{Me.St{us, ds}} : End()}, r2: {T.Code(Sk.Tail(), n, us, ds) == Some{Me.St{ws, cs}} : End()}) -> Zero(Me.St{ws, cs}, s, h):
  zero.tail(us, ds, ws, cs, s, h, n, fails.two(vs, bs, us, ds, s, h, n, x, v, Sk.seq(G.Drops(G.K(0)), Ma.Let(G.Ent(), G.K(0), Rest()), n, vs, bs, Me.St{us, ds}, r1)), Sk.seq(Ma.Machine.save(), G.Seq(G.Skip(), L.Kept.code()), n, us, ds, Me.St{ws, cs}, r2))

# The two questions
# -----------------

def ne.if(b: Bool, +x: U32, e: {U32.is_eq(x, 0) == b : Bool}, h: {Bool.not(b) == False{} : Bool}) -> {x == 0 : U32}:
  match b:
    case True{}:
      Q.eq.of(x, 0, e)
    case False{}:
      K.ff({x == 0 : U32}, Equal.sym(Bool, True{}, False{}, h))

def ne.no(+x: U32, h: {U32.is_ne(x, 0) == False{} : Bool}) -> {x == 0 : U32}:
  ne.if(U32.is_eq(x, 0), x, {==}, h)

def No.fail(+n: U32, +vs: Us(), +bs: Mm.Buffers) -> Data:
  {V.Num(Sk.Fails(), n, vs, bs) == Some{0} : Mu()}

def fork(q: Bool, +t: U32, +vs: Us(), +bs: Mm.Buffers, +us: Us(), +ds: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +x: U32, v: Has.all(vs, s, h, x), +e: {U32.is_ne(t, 0) == q : Bool}, +f: {V.Num(Sk.Fails(), n, vs, bs) == Some{t} : Mu()}, r1: Sk.Ran(q, Sk.Fails.code(), n, vs, bs, Me.St{us, ds}),
    r2: {T.Code(Sk.Tail(), n, us, ds) == Some{Me.St{ws, cs}} : End()}) -> Gc.Alt(No.fail(n, vs, bs), Zero(Me.St{ws, cs}, s, h)):
  match q:
    case True{}:
      Inr{failed(vs, bs, us, ds, ws, cs, s, h, n, x, v, r1, r2)}
    case False{}:
      Inl{(%ne.no(t, e) : {V.Num(Sk.Fails(), n, vs, bs) == Some{_} : Mu()}; f)}

def second.of(+vs: Us(), +bs: Mm.Buffers, +us: Us(), +ds: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +x: U32, v: Has.all(vs, s, h, x), a: Sk.Asked(Sk.Fails(), Sk.Fails.code(), n, vs, bs, Me.St{us, ds}),
    r2: {T.Code(Sk.Tail(), n, us, ds) == Some{Me.St{ws, cs}} : End()}) -> Gc.Alt(No.fail(n, vs, bs), Zero(Me.St{ws, cs}, s, h)):
  match a:
    case Tuple{+t, Tuple{+f, r1}}:
      fork(U32.is_ne(t, 0), t, vs, bs, us, ds, ws, cs, s, h, n, x, v, {==}, f, r1, r2)

def Then() -> Sh.Code:
  G.Seq(G.When(Sk.Fails(), Sk.Fails.code()), Sk.Tail())

def second.two(+vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +x: U32, v: Has.all(vs, s, h, x), q: Sk.Two(G.When(Sk.Fails(), Sk.Fails.code()), Sk.Tail(), n, vs, bs, Me.St{ws, cs})) -> Gc.Alt(No.fail(n, vs, bs), Zero(Me.St{ws, cs}, s, h)):
  match q:
    case Tuple{+us, Tuple{+ds, Tuple{r1, r2}}}:
      second.of(vs, bs, us, ds, ws, cs, s, h, n, x, v, Sk.asked(Sk.Fails(), Sk.Fails.code(), n, vs, bs, Me.St{us, ds}, r1), r2)

def second(+vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +x: U32, v: Has.all(vs, s, h, x), r: {T.Code(Then(), n, vs, bs) == Some{Me.St{ws, cs}} : End()}) -> Gc.Alt(No.fail(n, vs, bs), Zero(Me.St{ws, cs}, s, h)):
  second.two(vs, bs, ws, cs, s, h, n, x, v, Sk.seq(G.When(Sk.Fails(), Sk.Fails.code()), Sk.Tail(), n, vs, bs, Me.St{ws, cs}, r))

# Lent has the same value after the first part, and Fail is 1
# m, a: the two variables of Lent
def Vals(+vs: Us(), +m: U32, +a: U32, +f: U32) -> Data:
  Gc.And(Ke.Has(vs, G.Me(), m), Gc.And(Ke.Has(vs, G.Aside(), a), Ke.Has(vs, G.Fail(), f)))

def Are(+m: U32, +a: U32) -> U32:
  Me.Bit(U32.is_ne(U32.or(m, a), 0))

def lent(+vs: Us(), +m: U32, +a: U32, +n: U32, +bs: Mm.Buffers, hm: Ke.Has(vs, G.Me(), m), ha: Ke.Has(vs, G.Aside(), a)) -> {V.Num(Ma.Ne(G.Lent(), G.K(0)), n, vs, bs) == Some{Are(m, a)} : Mu()}:
  Wd.op(Sh.Bin.ne{}, G.Lent(), G.K(0), n, vs, bs, U32.or(m, a), 0, Are(m, a), Wd.op(Sh.Bin.or{}, G.V(G.Me()), G.V(G.Aside()), n, vs, bs, m, a, U32.or(m, a), hm, ha, {==}), {==}, {==})

def fails.is(+vs: Us(), +m: U32, +a: U32, +f: U32, +n: U32, +bs: Mm.Buffers, v: Vals(vs, m, a, f)) -> {V.Num(Sk.Fails(), n, vs, bs) == Some{U32.and(f, Are(m, a))} : Mu()}:
  match v:
    case Tuple{hm, Tuple{ha, hf}}:
      Wd.op(Sh.Bin.and{}, G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0)), n, vs, bs, f, Are(m, a), U32.and(f, Are(m, a)), hf, lent(vs, m, a, n, bs, hm, ha), {==})

def vals.with(+vs: Us(), +m: U32, +a: U32, +f: U32, v: Vals(vs, m, a, f)) -> Vals(Me.With(U32, vs, G.Fail(), 0, 1), m, a, 1):
  match v:
    case Tuple{hm, Tuple{ha, hf}}:
      (Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, G.Fail(), 0, 1), G.Me(), 0), Me.At(U32, vs, G.Me(), 0), Some{m}, Le.with.other(vs, G.Fail(), G.Me(), 0, 1, {==}), hm),
        (Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, G.Fail(), 0, 1), G.Aside(), 0), Me.At(U32, vs, G.Aside(), 0), Some{a}, Le.with.other(vs, G.Fail(), G.Aside(), 0, 1, {==}), ha),
          Le.with.same(vs, G.Fail(), 0, 1, there(vs, G.Fail(), f, hf))))

def all.fail(+vs: Us(), +s: U32, +h: U32, +x: U32, v: Has.all(vs, s, h, x)) -> Has.all(Me.With(U32, vs, G.Fail(), 0, 1), s, h, x):
  match v:
    case Tuple{b, e}:
      (Ke.both.with(G.Fail(), 1, vs, s, h, {==}, {==}, b), Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, G.Fail(), 0, 1), G.Ent(), 0), Me.At(U32, vs, G.Ent(), 0), Some{x}, Le.with.other(vs, G.Fail(), G.Ent(), 0, 1, {==}), e))

def one.zero(-A: Data, h: {Some{1} == Some{0} : Mu()}) -> A:
  K.ff(A, Equal.sym(Bool, True{}, False{}, Equal.cong(U32, Bool, x => U32.is_eq(x, 1), 1, 0, K.some.inj(U32, 1, 0, h))))

def drop(+n: U32, +vs: Us(), +bs: Mm.Buffers, -Z: Data, e: {V.Num(Sk.Fails(), n, vs, bs) == Some{1} : Mu()}, h: Gc.Alt(No.fail(n, vs, bs), Z)) -> Z:
  match h:
    case Inl{a}:
      one.zero(Z, Equal.trans(Mu(), Some{1}, V.Num(Sk.Fails(), n, vs, bs), Some{0}, Equal.sym(Mu(), V.Num(Sk.Fails(), n, vs, bs), Some{1}, e), a))
    case Inr{z}:
      z

def lost(+vs: Us(), +bs: Mm.Buffers, +us: Us(), +ds: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +x: U32, +m: U32, +a: U32, +f: U32, +v: Has.all(vs, s, h, x), +w: Vals(vs, m, a, f), +ar: {U32.is_ne(U32.or(m, a), 0) == True{} : Bool},
    q: Put(G.K(0), 0, G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End()), n, vs, bs, Me.St{us, ds}), r2: {T.Code(Then(), n, us, ds) == Some{Me.St{ws, cs}} : End()}) -> Zero(Me.St{ws, cs}, s, h):
  match q:
    case Tuple{_, Tuple{_, Tuple{+es, Tuple{_, Tuple{_, Tuple{_, r}}}}}}:
      +us1 = Me.With(U32, vs, G.Fail(), 0, 1)
      drop(n, us1, es, Zero(Me.St{ws, cs}, s, h), (%ar : {V.Num(Sk.Fails(), n, us1, es) == Some{U32.and(1, Me.Bit(_))} : Mu()}; fails.is(us1, m, a, 1, n, es, vals.with(vs, m, a, f, w))),
        second(us1, es, ws, cs, s, h, n, x, all.fail(vs, s, h, x, v), (%Equal.sym(Me.St, Me.St{us1, es}, Me.St{us, ds}, K.some.inj(Me.St, Me.St{us1, es}, Me.St{us, ds}, r)) : Sk.Runs(Then(), n, _, Me.St{ws, cs}); r2)))

def Six() -> Sh.Exp:
  Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6))

def lost.is(+vs: Us(), +m: U32, +a: U32, +f: U32, +c: U32, +n: U32, +bs: Mm.Buffers, v: Vals(vs, m, a, f), e: {V.Num(Six(), n, vs, bs) == Some{c} : Mu()}) -> {V.Num(Sk.Lost(), n, vs, bs) == Some{U32.and(Are(m, a), c)} : Mu()}:
  match v:
    case Tuple{hm, Tuple{ha, _}}:
      Wd.op(Sh.Bin.and{}, Ma.Ne(G.Lent(), G.K(0)), M.X(Six()), n, vs, bs, Are(m, a), c, U32.and(Are(m, a), c), lent(vs, m, a, n, bs, hm, ha), e, {==})

def and.zero.l(n: Nat, w: Word(n)) -> {Word.and(n, Word.zero(n), w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, Word.zero(p), t), Word.zero(p), and.zero.l(p, t))

def zero.and(x: U32) -> {U32.and(0, x) == 0 : U32}:
  match x:
    case U32{w}:
      Equal.cong(Word(Nu.n32()), U32, z => U32{z}, Word.and(Nu.n32(), Word.zero(Nu.n32()), w), Word.zero(Nu.n32()), and.zero.l(Nu.n32(), w))

def Ends(+vs: Us(), +bs: Mm.Buffers, +y: Me.St, +s: U32, +h: U32, +n: U32) -> Data:
  Gc.Alt(Sk.Quiet(n, vs, bs), Zero(y, s, h))

def calm(+vs: Us(), +bs: Mm.Buffers, +y: Me.St, +s: U32, +h: U32, +n: U32, l: {V.Num(Sk.Lost(), n, vs, bs) == Some{0} : Mu()}, k: Gc.Alt(No.fail(n, vs, bs), Zero(y, s, h))) -> Ends(vs, bs, y, s, h, n):
  match k:
    case Inl{a}:
      Inl{(l, a)}
    case Inr{z}:
      Inr{z}

def first.fork(q: Bool, +t: U32, +vs: Us(), +bs: Mm.Buffers, +us: Us(), +ds: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +x: U32, +m: U32, +a: U32, +f: U32, +v: Has.all(vs, s, h, x), +w: Vals(vs, m, a, f), +e: {U32.is_ne(t, 0) == q : Bool}, +l: {V.Num(Sk.Lost(), n, vs, bs) == Some{t} : Mu()},
    ar: {q == True{} : Bool} -> {U32.is_ne(U32.or(m, a), 0) == True{} : Bool}, r1: Sk.Ran(q, Sk.Lost.code(), n, vs, bs, Me.St{us, ds}), r2: {T.Code(Then(), n, us, ds) == Some{Me.St{ws, cs}} : End()}) -> Ends(vs, bs, Me.St{ws, cs}, s, h, n):
  match q:
    case True{}:
      Inr{lost(vs, bs, us, ds, ws, cs, s, h, n, x, m, a, f, v, w, ar({==}), put(G.K(0), 0, G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End()), n, vs, bs, Me.St{us, ds}, r1), r2)}
    case False{}:
      calm(vs, bs, Me.St{ws, cs}, s, h, n, (%ne.no(t, e) : {V.Num(Sk.Lost(), n, vs, bs) == Some{_} : Mu()}; l), second(vs, bs, ws, cs, s, h, n, x, v, (%Equal.sym(Me.St, Me.St{vs, bs}, Me.St{us, ds}, r1) : Sk.Runs(Then(), n, _, Me.St{ws, cs}); r2)))

def lent.if(b: Bool, +c: U32, h: {U32.is_ne(U32.and(Me.Bit(b), c), 0) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, (%zero.and(c) : {U32.is_ne(_, 0) == True{} : Bool}; h))

def lent.six(+t: U32, +vs: Us(), +bs: Mm.Buffers, +n: U32, +m: U32, +a: U32, +f: U32, +u: U32, w: Vals(vs, m, a, f), +l: {V.Num(Sk.Lost(), n, vs, bs) == Some{t} : Mu()}, q: Sigma<U32, c => {V.Num(Six(), n, vs, bs) == Some{c} : Mu()} & {Some{U32.and(u, c)} == Some{t} : Mu()}>,
    h: {U32.is_ne(t, 0) == True{} : Bool}) -> {U32.is_ne(U32.or(m, a), 0) == True{} : Bool}:
  match q:
    case (+c, (e, _)):
      +z = {K.some.inj(U32, t, U32.and(Are(m, a), c), Equal.trans(Mu(), Some{t}, V.Num(Sk.Lost(), n, vs, bs), Some{U32.and(Are(m, a), c)}, Equal.sym(Mu(), V.Num(Sk.Lost(), n, vs, bs), Some{t}, l), lost.is(vs, m, a, f, c, n, bs, w, e))) : {t == U32.and(Are(m, a), c) : U32}}
      lent.if(U32.is_ne(U32.or(m, a), 0), c, (%z : {U32.is_ne(_, 0) == True{} : Bool}; h))

# t is not 0, so something is lent
def lent.of(+t: U32, +vs: Us(), +bs: Mm.Buffers, +n: U32, +m: U32, +a: U32, +f: U32, w: Vals(vs, m, a, f), +l: {V.Num(Sk.Lost(), n, vs, bs) == Some{t} : Mu()}, q: Sigma<U32, u => {V.Num(Ma.Ne(G.Lent(), G.K(0)), n, vs, bs) == Some{u} : Mu()} & {Maybe.bind(&2, U32, U32, V.Num(Six(), n, vs, bs), c => Some{U32.and(u, c)}) == Some{t} : Mu()}>,
    h: {U32.is_ne(t, 0) == True{} : Bool}) -> {U32.is_ne(U32.or(m, a), 0) == True{} : Bool}:
  match q:
    case (+u, (_, r)):
      lent.six(t, vs, bs, n, m, a, f, u, w, l, Ro.bind.split(U32, U32, V.Num(Six(), n, vs, bs), c => Some{U32.and(u, c)}, t, r), h)

def first.of(+vs: Us(), +bs: Mm.Buffers, +us: Us(), +ds: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +x: U32, +m: U32, +a: U32, +f: U32, +v: Has.all(vs, s, h, x), +w: Vals(vs, m, a, f), k: Sk.Asked(Sk.Lost(), Sk.Lost.code(), n, vs, bs, Me.St{us, ds}),
    r2: {T.Code(Then(), n, us, ds) == Some{Me.St{ws, cs}} : End()}) -> Ends(vs, bs, Me.St{ws, cs}, s, h, n):
  match k:
    case Tuple{+t, Tuple{+l, r1}}:
      first.fork(U32.is_ne(t, 0), t, vs, bs, us, ds, ws, cs, s, h, n, x, m, a, f, v, w, {==}, l, g => lent.of(t, vs, bs, n, m, a, f, w, l, Ro.bind.split(U32, U32, V.Num(Ma.Ne(G.Lent(), G.K(0)), n, vs, bs), u => Maybe.bind(&2, U32, U32, V.Num(Six(), n, vs, bs), c => Some{U32.and(u, c)}), t, l), g), r1, r2)

def first(+vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +x: U32, +m: U32, +a: U32, +f: U32, +v: Has.all(vs, s, h, x), +w: Vals(vs, m, a, f), q: Sk.Two(G.When(Sk.Lost(), Sk.Lost.code()), Then(), n, vs, bs, Me.St{ws, cs})) -> Ends(vs, bs, Me.St{ws, cs}, s, h, n):
  match q:
    case Tuple{+us, Tuple{+ds, Tuple{r1, r2}}}:
      first.of(vs, bs, us, ds, ws, cs, s, h, n, x, m, a, f, v, w, Sk.asked(Sk.Lost(), Sk.Lost.code(), n, vs, bs, Me.St{us, ds}, r1), r2)

def Value(+vs: Us(), +i: U32) -> Data:
  Hp.Ex(U32, x => Ke.Has(vs, i, x))

def value.of(+m: Mu(), h: Yes(Maybe.is_some(&2, U32, m))) -> Hp.Ex(U32, x => {m == Some{x} : Mu()}):
  match m:
    case None{}:
      K.ff((Hp.Ex(U32, x => {None{} == Some{x} : Mu()})), h)
    case Some{+x}:
      (x, {==})

def value(+vs: Us(), +i: U32, +r: Le.Room(vs), o: Yes(Le.Ok(i))) -> Value(vs, i):
  value.of(Me.At(U32, vs, i, 0), Le.there(vs, i, r, o))

def quiet.of(+vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, b: Ke.Both(vs, s, h), e: Value(vs, G.Ent()), m: Value(vs, G.Me()), a: Value(vs, G.Aside()), f: Value(vs, G.Fail()), r: {T.Code(L.Save.code(), n, vs, bs) == Some{Me.St{ws, cs}} : End()}) -> Ends(vs, bs, Me.St{ws, cs}, s, h, n):
  match e m a f:
    case Tuple{+x, he} Tuple{+m1, hm} Tuple{+a1, ha} Tuple{+f1, hf}:
      first(vs, bs, ws, cs, s, h, n, x, m1, a1, f1, (b, he), (hm, (ha, hf)), Sk.seq(G.When(Sk.Lost(), Sk.Lost.code()), Then(), n, vs, bs, Me.St{ws, cs}, r))

# LEMMA
def quiet(+vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, +n: U32, +o: Le.Room(vs), b: Ke.Both(vs, s, h), r: {T.Code(L.Save.code(), n, vs, bs) == Some{Me.St{ws, cs}} : End()}) -> Ends(vs, bs, Me.St{ws, cs}, s, h, n):
  quiet.of(vs, bs, ws, cs, s, h, n, b, value(vs, G.Ent(), o, {==}), value(vs, G.Me(), o, {==}), value(vs, G.Aside(), o, {==}), value(vs, G.Fail(), o, {==}), r)
