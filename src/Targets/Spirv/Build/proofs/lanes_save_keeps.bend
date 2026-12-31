# The words that a lane saves are its own
# =======================================
#
# L.Save.code of ./lanes_lane.bend, when the lane does not give up: neither the request of the host was lost (Wrong) nor did its work fail (Quiet). Then it writes the words 6 to 10 of its slice, and of those behind its machine
# 20, 21, 22, 44, 45 and 103. LEMMAS:
#   saved          so the buffers after it come from those before it by writes in the zones (From of ./lanes_saved.bend), if these words are in the zones
#   quiet.entries  a lane that has an entry after it (the word 20 is not 0) did not give up: who gives up has none
#   quiet.lone     a lane that has nothing lent does not give up
#   quiet.calm     nor one whose work did not fail, when the host asks for no memory

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/keeps.bend as Ke
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_law.bend as Kl
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_lane.bend as L
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_turn_keeps.bend as Tk

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Us() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# A code that names each word it writes
# -------------------------------------

# as Fine of ../../Machine/proofs/keeps.bend, and it writes nothing but control
def Fine(c: Sh.Code, +xs: Ke.Spots()) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+i, _, d}:
      Bool.not(U32.is_eq(i, G.Base())) && (Bool.not(U32.is_eq(i, G.Rel())) && Fine(d, xs))
    case Sh.Code.put{b, a, _, d}:
      (U32.is_eq(0, b) && Ke.Known(Ke.Spot.of(a), xs)) && Fine(d, xs)
    case Sh.Code.if{_, a, b, d}:
      Fine(a, xs) && (Fine(b, xs) && Fine(d, xs))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

# s: where the slice starts, h: where the words behind the machine start in it
def Spots.in(xs: Ke.Spots(), +zs: Zo.Zones(), +s: U32, +h: U32) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And(Yes(Tt.Writes(zs, 0, Ke.At(x, s, h))), Spots.in(rest, zs, s, h))

def in.if(q: Bool, +x: Ke.Spot, +y: Ke.Spot, +rest: Ke.Spots(), +zs: Zo.Zones(), +s: U32, +h: U32, +e: {Ke.Same.spot(x, y) == q : Bool}, i: Yes(q || Ke.In(rest, x)), a: Yes(Tt.Writes(zs, 0, Ke.At(y, s, h))), next: Yes(Ke.In(rest, x)) -> Yes(Tt.Writes(zs, 0, Ke.At(x, s, h)))) -> Yes(Tt.Writes(zs, 0, Ke.At(x, s, h))):
  match q:
    case True{}:
      %Equal.sym(Ke.Spot, x, y, Ke.same.spot(x, y, e)) : Yes(Tt.Writes(zs, 0, Ke.At(_, s, h)))
      a
    case False{}:
      next(i)

def in.zones(xs: Ke.Spots(), +x: Ke.Spot, +zs: Zo.Zones(), +s: U32, +h: U32, i: Yes(Ke.In(xs, x)), m: Spots.in(xs, zs, s, h)) -> Yes(Tt.Writes(zs, 0, Ke.At(x, s, h))):
  match xs m:
    case Nil{} _:
      K.ff(Yes(Tt.Writes(zs, 0, Ke.At(x, s, h))), i)
    case Con{+y, +rest} Tuple{a, +more}:
      in.if(Ke.Same.spot(x, y), x, y, rest, zs, s, h, {==}, i, a, g => in.zones(rest, x, zs, s, h, g, more))

def Done(+zs: Zo.Zones(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Us(), +s: U32, +h: U32) -> Data:
  Gc.And(Sa.From(zs, bs, cs), Ke.Both(ws, s, h))

def Goes(+c: Sh.Code, +zs: Zo.Zones(), +s: U32, +h: U32) -> Type:
  @+n: U32 -> @+vs: Us() -> @+bs: Mm.Buffers -> @+ws: Us() -> @+cs: Mm.Buffers -> Ke.Both(vs, s, h) -> {T.Code(c, n, vs, bs) == Some{Me.St{ws, cs}} : End()} -> Done(zs, bs, cs, ws, s, h)

def done.end(+zs: Zo.Zones(), +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +s: U32, +h: U32, b: Ke.Both(vs, s, h), +e: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : End()}) -> Done(zs, bs, cs, ws, s, h):
  +q = K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, e)
  %Equal.cong(Me.St, Mm.Buffers, x => C.St.bs(x), Me.St{vs, bs}, Me.St{ws, cs}, q) : Done(zs, bs, _, ws, s, h)
  %Equal.cong(Me.St, Us(), x => C.St.vs(x), Me.St{vs, bs}, Me.St{ws, cs}, q) : Done(zs, bs, bs, _, s, h)
  (Pl.from.none(zs, bs), b)

def done.then(+zs: Zo.Zones(), +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +ws: Us(), +s: U32, +h: U32, e: Sa.From(zs, bs, ds), k: Done(zs, ds, cs, ws, s, h)) -> Done(zs, bs, cs, ws, s, h):
  match k:
    case Tuple{a, b}:
      (Pl.from.then(zs, bs, ds, cs, e, a), b)

def done.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +zs: Zo.Zones(), +s: U32, +h: U32, +n1: No(U32.is_eq(i, G.Base())), +n2: No(U32.is_eq(i, G.Rel())), +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, b: Ke.Both(vs, s, h), more: Goes(d, zs, s, h),
    q: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Mu()} & {T.Code(d, n, Me.With(U32, vs, i, 0, x), bs) == Some{Me.St{ws, cs}} : End()}>) -> Done(zs, bs, cs, ws, s, h):
  match q:
    case (+x, (_, r)):
      more(n)(Me.With(U32, vs, i, 0, x))(bs)(ws)(cs)(Ke.both.with(i, x, vs, s, h, n1, n2, b))(r)

def done.write(+i: U32, +x: U32, +d: Sh.Code, +zs: Zo.Zones(), +s: U32, +h: U32, +iz: Yes(Tt.Writes(zs, 0, i)), +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, bo: Ke.Both(vs, s, h), more: Goes(d, zs, s, h),
    q: Sigma<Mm.Buffers, ds => {Me.Write(bs, 0, i, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Code(d, n, vs, ds) == Some{Me.St{ws, cs}} : End()}>) -> Done(zs, bs, cs, ws, s, h):
  match q:
    case (+ds, (w, r)):
      done.then(zs, bs, ds, cs, ws, s, h, Pl.from.put(zs, bs, 0, i, x, ds, w, iz), more(n)(vs)(ds)(ws)(cs)(bo)(r))

def done.value(+i: U32, +e: Sh.Exp, +d: Sh.Code, +zs: Zo.Zones(), +s: U32, +h: U32, +iz: Yes(Tt.Writes(zs, 0, i)), +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, bo: Ke.Both(vs, s, h), more: Goes(d, zs, s, h),
    q: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Mu()} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, i, x), ds => T.Code(d, n, vs, ds)) == Some{Me.St{ws, cs}} : End()}>) -> Done(zs, bs, cs, ws, s, h):
  match q:
    case (+x, (_, r)):
      done.write(i, x, d, zs, s, h, iz, n, vs, bs, ws, cs, bo, more, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, 0, i, x), ds => T.Code(d, n, vs, ds), Me.St{ws, cs}, r))

def zone.at(+a: Sh.Exp, +xs: Ke.Spots(), +zs: Zo.Zones(), +n: U32, +vs: Us(), +bs: Mm.Buffers, +s: U32, +h: U32, +i: U32, +m: Spots.in(xs, zs, s, h), +e: {V.At(0, a, n, vs, bs) == Some{i} : Mu()}, g: Ke.Goes(a, xs, n, vs, bs, s, h)) -> Yes(Tt.Writes(zs, 0, i)):
  match g:
    case (+x, (+q, f)):
      %K.some.inj(U32, Ke.At(x, s, h), i, Equal.trans(Mu(), Some{Ke.At(x, s, h)}, V.At(0, a, n, vs, bs), Some{i}, Equal.sym(Mu(), V.At(0, a, n, vs, bs), Some{Ke.At(x, s, h)}, f), e)) : Yes(Tt.Writes(zs, 0, _))
      in.zones(xs, x, zs, s, h, q, m)

def both.fst(+vs: Us(), +s: U32, +h: U32, b: Ke.Both(vs, s, h)) -> Ke.Has(vs, G.Base(), s):
  (a, _) = b
  a

def both.snd(+vs: Us(), +s: U32, +h: U32, b: Ke.Both(vs, s, h)) -> Ke.Has(vs, G.Rel(), h):
  (_, a) = b
  a

def done.place(+a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +xs: Ke.Spots(), +zs: Zo.Zones(), +s: U32, +h: U32, +m: Spots.in(xs, zs, s, h), +k: Yes(Ke.Known(Ke.Spot.of(a), xs)), +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +bo: Ke.Both(vs, s, h), more: Goes(d, zs, s, h),
    q: Sigma<U32, i => {V.At(0, a, n, vs, bs) == Some{i} : Mu()} & {Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, i, x), ds => T.Code(d, n, vs, ds))) == Some{Me.St{ws, cs}} : End()}>) -> Done(zs, bs, cs, ws, s, h):
  match q:
    case (+i, (+f, r)):
      done.value(i, e, d, zs, s, h, zone.at(a, xs, zs, n, vs, bs, s, h, i, m, f, Ke.goes(a, xs, n, vs, bs, s, h, both.fst(vs, s, h, bo), both.snd(vs, s, h, bo), k)), n, vs, bs, ws, cs, bo, more,
        Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, i, x), ds => T.Code(d, n, vs, ds)), Me.St{ws, cs}, r))

def done.next(+d: Sh.Code, +zs: Zo.Zones(), +s: U32, +h: U32, +n: U32, +us: Us(), +bs: Mm.Buffers, +ds: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, more: Goes(d, zs, s, h), r: {T.Code(d, n, us, ds) == Some{Me.St{ws, cs}} : End()}, k: Done(zs, bs, ds, us, s, h)) -> Done(zs, bs, cs, ws, s, h):
  match k:
    case Tuple{e, bo}:
      done.then(zs, bs, ds, cs, ws, s, h, e, more(n)(us)(ds)(ws)(cs)(bo)(r))

def either(q: Bool, +a: Sh.Code, +b: Sh.Code, +zs: Zo.Zones(), +s: U32, +h: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +us: Us(), +ds: Mm.Buffers, bo: Ke.Both(vs, s, h), fa: Goes(a, zs, s, h), fb: Goes(b, zs, s, h), r: {Bool.pick(End(), q, T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : End()}) -> Done(zs, bs, ds, us, s, h):
  match q:
    case True{}:
      fa(n)(vs)(bs)(us)(ds)(bo)(r)
    case False{}:
      fb(n)(vs)(bs)(us)(ds)(bo)(r)

def done.either(+x: U32, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +zs: Zo.Zones(), +s: U32, +h: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, bo: Ke.Both(vs, s, h), fa: Goes(a, zs, s, h), fb: Goes(b, zs, s, h), more: Goes(d, zs, s, h),
    q: Sigma<Us(), us => Sigma<Mm.Buffers, ds => {Bool.pick(End(), U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : End()} & {T.Code(d, n, us, ds) == Some{Me.St{ws, cs}} : End()}>>) -> Done(zs, bs, cs, ws, s, h):
  match q:
    case (+us, (+ds, (r1, r2))):
      done.next(d, zs, s, h, n, us, bs, ds, ws, cs, more, r2, either(U32.is_ne(x, 0), a, b, zs, s, h, n, vs, bs, us, ds, bo, fa, fb, r1))

def done.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +zs: Zo.Zones(), +s: U32, +h: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, bo: Ke.Both(vs, s, h), fa: Goes(a, zs, s, h), fb: Goes(b, zs, s, h), more: Goes(d, zs, s, h),
    q: Sigma<U32, x => {V.Num(t, n, vs, bs) == Some{x} : Mu()} & {Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)) == Some{Me.St{ws, cs}} : End()}>) -> Done(zs, bs, cs, ws, s, h):
  match q:
    case (+x, (_, r)):
      done.either(x, a, b, d, zs, s, h, n, vs, bs, ws, cs, bo, fa, fb, more, Ro.then.split(Bool.pick(End(), U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds), Me.St{ws, cs}, r))

def goes.put(+b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +xs: Ke.Spots(), +zs: Zo.Zones(), +s: U32, +h: U32, +m: Spots.in(xs, zs, s, h), +w: Yes((U32.is_eq(0, b) && Ke.Known(Ke.Spot.of(a), xs)) && Fine(d, xs)), more: Goes(d, zs, s, h)) -> Goes(Sh.Code.put{b, a, e, d}, zs, s, h):
  +k = {K.and.l(U32.is_eq(0, b) && Ke.Known(Ke.Spot.of(a), xs), Fine(d, xs), w) : Yes(U32.is_eq(0, b) && Ke.Known(Ke.Spot.of(a), xs))}
  %Q.eq.of(0, b, K.and.l(U32.is_eq(0, b), Ke.Known(Ke.Spot.of(a), xs), k)) : Goes(Sh.Code.put{_, a, e, d}, zs, s, h)
  +n => +vs => +bs => +ws => +cs => +bo => r => done.place(a, e, d, xs, zs, s, h, m, K.and.r(U32.is_eq(0, b), Ke.Known(Ke.Spot.of(a), xs), k), n, vs, bs, ws, cs, bo, more,
    Ro.bind.split(U32, Me.St, V.At(0, a, n, vs, bs), i => Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, i, x), ds => T.Code(d, n, vs, ds))), Me.St{ws, cs}, r))

# LEMMA
def goes(c: Sh.Code, +xs: Ke.Spots(), +zs: Zo.Zones(), +s: U32, +h: U32, +m: Spots.in(xs, zs, s, h), +w: Yes(Fine(c, xs))) -> Goes(c, zs, s, h):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => bo => r => done.end(zs, vs, bs, ws, cs, s, h, bo, r)
    case Sh.Code.set{+i, +e, +d}:
      +w1 = K.and.l(Bool.not(U32.is_eq(i, G.Base())), Bool.not(U32.is_eq(i, G.Rel())) && Fine(d, xs), w)
      +w2 = K.and.r(Bool.not(U32.is_eq(i, G.Base())), Bool.not(U32.is_eq(i, G.Rel())) && Fine(d, xs), w)
      +n => +vs => +bs => +ws => +cs => bo => r => done.set(i, e, d, zs, s, h, K.not.t(U32.is_eq(i, G.Base()), w1), K.not.t(U32.is_eq(i, G.Rel()), K.and.l(Bool.not(U32.is_eq(i, G.Rel())), Fine(d, xs), w2)), n, vs, bs, ws, cs, bo, goes(d, xs, zs, s, h, m, K.and.r(Bool.not(U32.is_eq(i, G.Rel())), Fine(d, xs), w2)),
        Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => T.Code(d, n, Me.With(U32, vs, i, 0, x), bs), Me.St{ws, cs}, r))
    case Sh.Code.put{+b, +a, +e, +d}:
      goes.put(b, a, e, d, xs, zs, s, h, m, w, goes(d, xs, zs, s, h, m, K.and.r(U32.is_eq(0, b) && Ke.Known(Ke.Spot.of(a), xs), Fine(d, xs), w)))
    case Sh.Code.if{+t, +a, +b, +d}:
      +r2 = K.and.r(Fine(a, xs), Fine(b, xs) && Fine(d, xs), w)
      +n => +vs => +bs => +ws => +cs => bo => r => done.if(t, a, b, d, zs, s, h, n, vs, bs, ws, cs, bo, goes(a, xs, zs, s, h, m, K.and.l(Fine(a, xs), Fine(b, xs) && Fine(d, xs), w)), goes(b, xs, zs, s, h, m, K.and.l(Fine(b, xs), Fine(d, xs), r2)), goes(d, xs, zs, s, h, m, K.and.r(Fine(b, xs), Fine(d, xs), r2)),
        Ro.bind.split(U32, Me.St, V.Num(t, n, vs, bs), x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)), Me.St{ws, cs}, r))
    case Sh.Code.switch{+e, +a, +d}:
      K.ff(Goes(Sh.Code.switch{e, a, d}, zs, s, h), w)
    case Sh.Code.case{+a, +d}:
      K.ff(Goes(Sh.Code.case{a, d}, zs, s, h), w)

# The save, part by part
# ----------------------

def Lost() -> Sh.Exp:
  Ma.And(Ma.Ne(G.Lent(), G.K(0)), Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)))

def Lost.code() -> Sh.Code:
  Ma.Put(0, G.K(0), G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End()))

def Fails() -> Sh.Exp:
  Ma.And(G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0)))

def Fails.code() -> Sh.Code:
  G.Seq(G.Drops(G.K(0)), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Say(G.K(3), Ma.End()))))))

def Tail() -> Sh.Code:
  G.Seq(Ma.Machine.save(), G.Seq(G.Skip(), L.Kept.code()))

# the lane does not give up
def Quiet(+n: U32, +vs: Us(), +bs: Mm.Buffers) -> Data:
  Gc.And({V.Num(Lost(), n, vs, bs) == Some{0} : Mu()}, {V.Num(Fails(), n, vs, bs) == Some{0} : Mu()})

def quiet.fst(+n: U32, +vs: Us(), +bs: Mm.Buffers, q: Quiet(n, vs, bs)) -> {V.Num(Lost(), n, vs, bs) == Some{0} : Mu()}:
  (a, _) = q
  a

def quiet.snd(+n: U32, +vs: Us(), +bs: Mm.Buffers, q: Quiet(n, vs, bs)) -> {V.Num(Fails(), n, vs, bs) == Some{0} : Mu()}:
  (_, a) = q
  a

def Two(+a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St) -> Data:
  Hp.Ex(Us(), us => Hp.Ex(Mm.Buffers, ds => Gc.And({T.Code(a, n, vs, bs) == Some{Me.St{us, ds}} : End()}, {T.Code(b, n, us, ds) == Some{y} : End()})))

def two.of(+a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St, h: Sigma<Us(), us => Sigma<Mm.Buffers, ds => {T.Code(a, n, vs, bs) == Some{Me.St{us, ds}} : End()} & {T.Code(b, n, us, ds) == Some{y} : End()}>>) -> Two(a, b, n, vs, bs, y):
  match h:
    case (+us, (+ds, (r1, r2))):
      (us, (ds, (r1, r2)))

def seq(+a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St, h: {T.Code(G.Seq(a, b), n, vs, bs) == Some{y} : End()}) -> Two(a, b, n, vs, bs, y):
  two.of(a, b, n, vs, bs, y, Ro.then.split(T.Code(a, n, vs, bs), us => ds => T.Code(b, n, us, ds), y, h))

def Ran(q: Bool, +a: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St) -> Data:
  match q:
    case True{}:
      {T.Code(a, n, vs, bs) == Some{y} : End()}
    case False{}:
      {Me.St{vs, bs} == y : Me.St}

def Asked(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St) -> Data:
  Hp.Ex(U32, x => Gc.And({V.Num(t, n, vs, bs) == Some{x} : Mu()}, Ran(U32.is_ne(x, 0), a, n, vs, bs, y)))

def ran(q: Bool, +a: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +us: Us(), +ds: Mm.Buffers, +y: Me.St, r: {Bool.pick(End(), q, T.Code(a, n, vs, bs), T.Code(Ma.End(), n, vs, bs)) == Some{Me.St{us, ds}} : End()}, +e: {Some{Me.St{us, ds}} == Some{y} : End()}) -> Ran(q, a, n, vs, bs, y):
  match q:
    case True{}:
      Equal.trans(End(), T.Code(a, n, vs, bs), Some{Me.St{us, ds}}, Some{y}, r, e)
    case False{}:
      K.some.inj(Me.St, Me.St{vs, bs}, y, Equal.trans(End(), Some{Me.St{vs, bs}}, Some{Me.St{us, ds}}, Some{y}, r, e))

def ran.of(+q: Bool, +a: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St, h: Sigma<Us(), us => Sigma<Mm.Buffers, ds => {Bool.pick(End(), q, T.Code(a, n, vs, bs), T.Code(Ma.End(), n, vs, bs)) == Some{Me.St{us, ds}} : End()} & {T.Code(Ma.End(), n, us, ds) == Some{y} : End()}>>) -> Ran(q, a, n, vs, bs, y):
  match h:
    case (+us, (+ds, (r1, r2))):
      ran(q, a, n, vs, bs, us, ds, y, r1, r2)

def asked.of(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St,
  h: Sigma<U32, x => {V.Num(t, n, vs, bs) == Some{x} : Mu()} & {Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(Ma.End(), n, vs, bs)), us => ds => T.Code(Ma.End(), n, us, ds)) == Some{y} : End()}>) -> Asked(t, a, n, vs, bs, y):
  match h:
    case (+x, (e, r)):
      (x, (e, ran.of(U32.is_ne(x, 0), a, n, vs, bs, y, Ro.then.split(Bool.pick(End(), U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(Ma.End(), n, vs, bs)), us => ds => T.Code(Ma.End(), n, us, ds), y, r))))

def asked(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St, h: {T.Code(G.When(t, a), n, vs, bs) == Some{y} : End()}) -> Asked(t, a, n, vs, bs, y):
  asked.of(t, a, n, vs, bs, y, Ro.bind.split(U32, Me.St, V.Num(t, n, vs, bs), x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(Ma.End(), n, vs, bs)), us => ds => T.Code(Ma.End(), n, us, ds)), y, h))

def still(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St, e: {V.Num(t, n, vs, bs) == Some{0} : Mu()}, h: Asked(t, a, n, vs, bs, y)) -> {Me.St{vs, bs} == y : Me.St}:
  match h:
    case Tuple{+x, Tuple{f, r}}:
      +z = {K.some.inj(U32, x, 0, Equal.trans(Mu(), Some{x}, V.Num(t, n, vs, bs), Some{0}, Equal.sym(Mu(), V.Num(t, n, vs, bs), Some{x}, f), e)) : {x == 0 : U32}}
      (%z : Ran(U32.is_ne(_, 0), a, n, vs, bs, y); r)

def At.st(+t: Sh.Exp, +n: U32, +x: Me.St) -> Data:
  {V.Num(t, n, C.St.vs(x), C.St.bs(x)) == Some{0} : Mu()}

def Runs(+c: Sh.Code, +n: U32, +x: Me.St, +y: Me.St) -> Data:
  {T.Code(c, n, C.St.vs(x), C.St.bs(x)) == Some{y} : End()}

# the run of the save is that of its last parts
def tail.two(+n: U32, +us: Us(), +ds: Mm.Buffers, +y: Me.St, +e: {V.Num(Fails(), n, us, ds) == Some{0} : Mu()}, h: Two(G.When(Fails(), Fails.code()), Tail(), n, us, ds, y)) -> Runs(Tail(), n, Me.St{us, ds}, y):
  match h:
    case Tuple{+us2, Tuple{+ds2, Tuple{r1, r2}}}:
      %Equal.sym(Me.St, Me.St{us, ds}, Me.St{us2, ds2}, still(Fails(), Fails.code(), n, us, ds, Me.St{us2, ds2}, e, asked(Fails(), Fails.code(), n, us, ds, Me.St{us2, ds2}, r1))) : Runs(Tail(), n, _, y)
      r2

def tail.one(+n: U32, +vs: Us(), +bs: Mm.Buffers, +y: Me.St, +q: Quiet(n, vs, bs), h: Two(G.When(Lost(), Lost.code()), G.Seq(G.When(Fails(), Fails.code()), Tail()), n, vs, bs, y)) -> Runs(Tail(), n, Me.St{vs, bs}, y):
  match h:
    case Tuple{+us, Tuple{+ds, Tuple{r1, r2}}}:
      +f = {still(Lost(), Lost.code(), n, vs, bs, Me.St{us, ds}, quiet.fst(n, vs, bs, q), asked(Lost(), Lost.code(), n, vs, bs, Me.St{us, ds}, r1)) : {Me.St{vs, bs} == Me.St{us, ds} : Me.St}}
      %Equal.sym(Me.St, Me.St{vs, bs}, Me.St{us, ds}, f) : Runs(Tail(), n, _, y)
      tail.two(n, us, ds, y, (%f : At.st(Fails(), n, _); quiet.snd(n, vs, bs, q)), seq(G.When(Fails(), Fails.code()), Tail(), n, us, ds, y, r2))

# The words that it writes
def Saved() -> Ke.Spots():
  [Ke.Spot{False{}, 6}, Ke.Spot{False{}, 7}, Ke.Spot{False{}, 8}, Ke.Spot{False{}, 9}, Ke.Spot{False{}, 10}, Ke.Spot{True{}, 45}, Ke.Spot{True{}, 20}, Ke.Spot{True{}, 21}, Ke.Spot{True{}, 22}, Ke.Spot{True{}, 44}, Ke.Spot{True{}, G.At.ready()}]

def done.from(+zs: Zo.Zones(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Us(), +s: U32, +h: U32, d: Done(zs, bs, cs, ws, s, h)) -> Sa.From(zs, bs, cs):
  (a, _) = d
  a

# LEMMA
def saved(+n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +zs: Zo.Zones(), +s: U32, +h: U32, +m: Spots.in(Saved(), zs, s, h), +b: Ke.Both(vs, s, h), +q: Quiet(n, vs, bs), r: {T.Code(L.Save.code(), n, vs, bs) == Some{Me.St{ws, cs}} : End()}) -> Sa.From(zs, bs, cs):
  done.from(zs, bs, cs, ws, s, h, goes(Tail(), Saved(), zs, s, h, m, {==})(n)(vs)(bs)(ws)(cs)(b)(tail.one(n, vs, bs, Me.St{ws, cs}, q, seq(G.When(Lost(), Lost.code()), G.Seq(G.When(Fails(), Fails.code()), Tail()), n, vs, bs, Me.St{ws, cs}, r))))
