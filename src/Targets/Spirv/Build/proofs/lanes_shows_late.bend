# lanes: what Top before the end of a pass leaves
# ===============================================
#
# Behind a jump the lane clears a mark, and runs Top when its entries changed (Top.late). LEMMA sets: a code without a write only sets the variables that it names. LAW late: from the run on the slice, the buffers have at most two new
# words, in the memory of the lane, at the places of the count and of the last word of the list; and only the variables Late.vars are others.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/pass_end.bend as Pe

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

# A code without a write
# ----------------------

# it sets only variables of js
def Only(c: Sh.Code, +js: List<&2, U32>) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+i, _, d}:
      (Bt.Numbers.has(js, i) && Le.Ok(i)) && Only(d, js)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, a, b, d}:
      Only(a, js) && (Only(b, js) && Only(d, js))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Sets(+js: List<&2, U32>, +vs: Vs(), +ws: Vs()) -> Data:
  Hp.Ex(Le.Sets(), us => Gc.And({ws == Le.Puts(us, vs) : Vs()}, Gc.And(Le.Yes(Le.Sets.ok(us)), Le.Yes(Le.Sets.of(us, js)))))

def Left(+js: List<&2, U32>, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs()) -> Data:
  Gc.And({cs == bs : Bs()}, Sets(js, vs, ws))

def app(xs: Le.Sets(), ys: Le.Sets()) -> Le.Sets():
  match xs:
    case Nil{}:
      ys
    case Con{+x, rest}:
      Con{x, app(rest, ys)}

def app.puts(xs: Le.Sets(), +ys: Le.Sets(), +vs: Vs()) -> {Le.Puts(app(xs, ys), vs) == Le.Puts(xs, Le.Puts(ys, vs)) : Vs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Le.Known{+i, +x}, +rest}:
      Equal.cong(Vs(), Vs(), z => Me.With(U32, z, i, 0, x), Le.Puts(app(rest, ys), vs), Le.Puts(rest, Le.Puts(ys, vs)), app.puts(rest, ys, vs))

def app.ok(xs: Le.Sets(), +ys: Le.Sets(), h: Le.Yes(Le.Sets.ok(xs)), g: Le.Yes(Le.Sets.ok(ys))) -> Le.Yes(Le.Sets.ok(app(xs, ys))):
  match xs h:
    case Nil{} _:
      g
    case Con{Le.Known{+i, _}, +rest} +h:
      K.and.i(Le.Ok(i), Le.Sets.ok(app(rest, ys)), K.and.l(Le.Ok(i), Le.Sets.ok(rest), h), app.ok(rest, ys, K.and.r(Le.Ok(i), Le.Sets.ok(rest), h), g))

def app.of(xs: Le.Sets(), +ys: Le.Sets(), +js: List<&2, U32>, h: Le.Yes(Le.Sets.of(xs, js)), g: Le.Yes(Le.Sets.of(ys, js))) -> Le.Yes(Le.Sets.of(app(xs, ys), js)):
  match xs h:
    case Nil{} _:
      g
    case Con{Le.Known{+i, _}, +rest} +h:
      K.and.i(Bt.Numbers.has(js, i), Le.Sets.of(app(rest, ys), js), K.and.l(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), h), app.of(rest, ys, js, K.and.r(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), h), g))

def sets.trans(+js: List<&2, U32>, +vs: Vs(), +us: Vs(), +ws: Vs(), a: Sets(js, vs, us), b: Sets(js, us, ws)) -> Sets(js, vs, ws):
  match a b:
    case Tuple{+xs, Tuple{+e, Tuple{o1, f1}}} Tuple{+ys, Tuple{+g, Tuple{o2, f2}}}:
      (app(ys, xs), (Equal.trans(Vs(), ws, Le.Puts(ys, us), Le.Puts(app(ys, xs), vs), g, Equal.trans(Vs(), Le.Puts(ys, us), Le.Puts(ys, Le.Puts(xs, vs)), Le.Puts(app(ys, xs), vs), Equal.cong(Vs(), Vs(), z => Le.Puts(ys, z), us, Le.Puts(xs, vs), e),
        Equal.sym(Vs(), Le.Puts(app(ys, xs), vs), Le.Puts(ys, Le.Puts(xs, vs)), app.puts(ys, xs, vs)))), (app.ok(ys, xs, o2, o1), app.of(ys, xs, js, f2, f1))))

def sets.one(+js: List<&2, U32>, +vs: Vs(), +i: U32, +x: U32, +w: {Bt.Numbers.has(js, i) && Le.Ok(i) == True{} : Bool}) -> Sets(js, vs, Me.With(U32, vs, i, 0, x)):
  ([Le.Known{i, x}], ({==}, (K.and.i(Le.Ok(i), True{}, K.and.r(Bt.Numbers.has(js, i), Le.Ok(i), w), {==}), K.and.i(Bt.Numbers.has(js, i), True{}, K.and.l(Bt.Numbers.has(js, i), Le.Ok(i), w), {==}))))

def Leaves(+c: Sh.Code, +js: List<&2, U32>) -> Type:
  @+n: U32 -> @+vs: Vs() -> @+bs: Bs() -> @+ws: Vs() -> @+cs: Bs() -> Lv.Ran(c, n, vs, bs, ws, cs) -> Left(js, vs, bs, ws, cs)

def left.end(+js: List<&2, U32>, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +h: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Left(js, vs, bs, ws, cs):
  (Equal.sym(Bs(), bs, cs, Lv.end.bs(vs, bs, ws, cs, h)), (Nil{}, (Equal.sym(Vs(), vs, ws, Lv.end.vs(vs, bs, ws, cs, h)), ({==}, {==}))))

def left.trans(+js: List<&2, U32>, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), a: Left(js, vs, bs, us, ds), b: Left(js, us, ds, ws, cs)) -> Left(js, vs, bs, ws, cs):
  match a b:
    case Tuple{e, s} Tuple{f, t}:
      (Equal.trans(Bs(), cs, ds, bs, f, e), sets.trans(js, vs, us, ws, s, t))

def left.set(+js: List<&2, U32>, +i: U32, +e: Sh.Exp, +d: Sh.Code, +w: {Bt.Numbers.has(js, i) && Le.Ok(i) == True{} : Bool}, +n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), next: Leaves(d, js), s: Tw.Step(i, e, d, n, vs, bs, ws, cs)) -> Left(js, vs, bs, ws, cs):
  match s:
    case (+x, (_, r)):
      left.trans(js, vs, bs, Me.With(U32, vs, i, 0, x), bs, ws, cs, ({==}, sets.one(js, vs, i, x, w)), next(n)(Me.With(U32, vs, i, 0, x))(bs)(ws)(cs)(r))

def left.arm(o: Bool, +js: List<&2, U32>, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), fa: Leaves(a, js), fb: Leaves(b, js), h: {Lv.Arm(o, a, b, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Left(js, vs, bs, ws, cs):
  match o:
    case True{}:
      fa(n)(vs)(bs)(ws)(cs)(h)
    case False{}:
      fb(n)(vs)(bs)(ws)(cs)(h)

def left.if(+js: List<&2, U32>, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), fa: Leaves(a, js), fb: Leaves(b, js), next: Leaves(d, js), s: Lv.Chose(t, a, b, d, n, vs, bs, ws, cs)) -> Left(js, vs, bs, ws, cs):
  match s:
    case (+x, (+us, (+ds, (_, (h, r))))):
      left.trans(js, vs, bs, us, ds, ws, cs, left.arm(U32.is_ne(x, 0), js, a, b, n, vs, bs, us, ds, fa, fb, h), next(n)(us)(ds)(ws)(cs)(r))

# LEMMA
def sets(c: Sh.Code, +js: List<&2, U32>, +w: {Only(c, js) == True{} : Bool}) -> Leaves(c, js):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => +h => left.end(js, vs, bs, ws, cs, h)
    case Sh.Code.set{+i, +e, +d}:
      +n => +vs => +bs => +ws => +cs => h => left.set(js, i, e, d, K.and.l(Bt.Numbers.has(js, i) && Le.Ok(i), Only(d, js), w), n, vs, bs, ws, cs, sets(d, js, K.and.r(Bt.Numbers.has(js, i) && Le.Ok(i), Only(d, js), w)), Tw.set.split(i, e, d, n, vs, bs, ws, cs, h))
    case Sh.Code.put{+b, +i, +e, +d}:
      K.ff(Leaves(Sh.Code.put{b, i, e, d}, js), w)
    case Sh.Code.if{+t, +a, +b, +d}:
      +w1 = K.and.r(Only(a, js), Only(b, js) && Only(d, js), w)
      +n => +vs => +bs => +ws => +cs => h => left.if(js, t, a, b, d, n, vs, bs, ws, cs, sets(a, js, K.and.l(Only(a, js), Only(b, js) && Only(d, js), w)), sets(b, js, K.and.l(Only(b, js), Only(d, js), w1)), sets(d, js, K.and.r(Only(b, js), Only(d, js), w1)), Lv.chose(t, a, b, d, n, vs, bs, ws, cs, h))
    case Sh.Code.switch{+e, +p, +r}:
      K.ff(Leaves(Sh.Code.switch{e, p, r}, js), w)
    case Sh.Code.case{+p, +r}:
      K.ff(Leaves(Sh.Code.case{p, r}, js), w)

# A write that was made
# ---------------------

def in.of(+m: Bs(), +b: U32, +i: U32, +x: U32, +m2: Bs(), h: W.Changed(m, b, i, x, m2)) -> W.In(m, b, i):
  match h:
    case (+d, (+e, (+g, _))):
      (Mm.Buffer.size(d), (Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => W.Size.of(z), Mm.Buffers.at(m, b), Some{d}, e), g))

def do.of(+m: Bs(), +b: U32, +i: U32, +x: U32, +m2: Bs(), +h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Bs()>}) -> Gc.And(W.In(m, b, i), {m2 == St.Do(m, b, i, x) : Bs()}):
  +t = {in.of(m, b, i, x, m2, W.changed(m, b, i, x, m2, h)) : W.In(m, b, i)}
  (t, K.some.inj(Bs(), m2, St.Do(m, b, i, x), Equal.trans(Maybe<&2, Bs()>, Some{m2}, Me.Write(m, b, i, x), Some{St.Do(m, b, i, x)}, Equal.sym(Maybe<&2, Bs()>, Me.Write(m, b, i, x), Some{m2}, h), St.do.is(m, b, i, x, t))))

# Top
# ---

# at most the two words
type Two is Data:
  Two.none{}
  Two.both{x: U32, y: U32}

# t: the first word of the memory of the lane, as a place
def Puts(p: Two, +t: U32) -> St.Stores():
  match p:
    case Two.none{}:
      Nil{}
    case Two.both{x, y}:
      [St.Store{1, U32.sub(t, 2), y}, St.Store{1, U32.sub(t, 1920), x}]

def Late.vars() -> List<&2, U32>:
  [G.Goes(), G.Again(), G.Aged(), G.Fc(), G.Ripe(), G.Spec(), G.Ready(), G.Watch(), G.Phase()]

# from vs, bs to ws, cs
def Late(+t: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs()) -> Data:
  Gc.And(Hp.Ex(Two, p => Gc.And(St.There(Puts(p, t), bs), {cs == St.After(Puts(p, t), bs) : Bs()})), Sets(Late.vars(), vs, ws))

def place(+t: U32, +k: U32, +n: U32, +us: Vs(), +bs: Bs(), +h: {Lv.Eval(Tw.First(), n, us, bs) == Some{t} : Maybe<&2, U32>}) -> {Lv.Eval(Tw.Place(k), n, us, bs) == Some{U32.sub(t, k)} : Maybe<&2, U32>}:
  Lv.bind(U32, U32, Lv.Eval(Tw.First(), n, us, bs), a => Some{U32.sub(a, k)}, t, Some{U32.sub(t, k)}, h, {==})

def first.after(+n: U32, +us: Vs(), +bs: Bs(), +ds: Bs(), +j: U32, +x: U32, +t: U32, +e: {Me.Write(bs, 1, j, x) == Some{ds} : Maybe<&2, Bs()>}, h: {Lv.Eval(Tw.First(), n, us, bs) == Some{t} : Maybe<&2, U32>}) -> {Lv.Eval(Tw.First(), n, us, ds) == Some{t} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lv.Eval(Tw.First(), n, us, ds), Lv.Eval(Tw.First(), n, us, bs), Some{t}, Lv.eval.off(Tw.First(), 1, j, x, n, us, bs, ds, e, {==}), h)

def top.close(+t: U32, +vs: Vs(), +us: Vs(), +bs: Bs(), +ds: Bs(), +es: Bs(), +ws: Vs(), +cs: Bs(), +x: U32, +y: U32, +s: Sets(Late.vars(), vs, us), a: Gc.And(W.In(bs, 1, U32.sub(t, 1920)), {ds == St.Do(bs, 1, U32.sub(t, 1920), x) : Bs()}), b: Gc.And(W.In(ds, 1, U32.sub(t, 2)), {es == St.Do(ds, 1, U32.sub(t, 2), y) : Bs()}), c: Left(Late.vars(), us, es, ws, cs)) -> Late(t, vs, bs, ws, cs):
  match a b c:
    case Tuple{+i1, +e1} Tuple{+i2, +e2} Tuple{+e3, s2}:
      +j2 = U32.sub(t, 2)
      +j1 = U32.sub(t, 1920)
      +i3 = {(%e1 : W.In(_, 1, j2); i2) : W.In(St.Do(bs, 1, j1, x), 1, j2)}
      ((Two.both{x, y}, ((W.in.move(St.Do(bs, 1, j1, x), bs, 1, j2, Equal.sym(Maybe<&2, U32>, W.Size(St.Do(bs, 1, j1, x), 1), W.Size(bs, 1), St.do.size(bs, 1, j1, x, 1, i1)), i3), (i1, Unit{})),
        Equal.trans(Bs(), cs, es, St.Do(St.Do(bs, 1, j1, x), 1, j2, y), e3, Equal.trans(Bs(), es, St.Do(ds, 1, j2, y), St.Do(St.Do(bs, 1, j1, x), 1, j2, y), e2, Equal.cong(Bs(), Bs(), z => St.Do(z, 1, j2, y), ds, St.Do(bs, 1, j1, x), e1))))), sets.trans(Late.vars(), vs, us, ws, s, s2))

def top.two(+t: U32, +n: U32, +vs: Vs(), +us: Vs(), +bs: Bs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +x: U32, +s: Sets(Late.vars(), vs, us), +h: {Lv.Eval(Tw.First(), n, us, ds) == Some{t} : Maybe<&2, U32>}, a: Gc.And(W.In(bs, 1, U32.sub(t, 1920)), {ds == St.Do(bs, 1, U32.sub(t, 1920), x) : Bs()}), r: Lv.Wrote(1, Tw.Place(2), Tw.Keeps(), Tw.Seven(), n, us, ds, ws, cs)) -> Late(t, vs, bs, ws, cs):
  match r:
    case (+j, (+y, (+es, (+vj, (_, (+w, r)))))):
      +e = Tw.same(Lv.Eval(Tw.Place(2), n, us, ds), j, U32.sub(t, 2), vj, place(t, 2, n, us, ds, h))
      top.close(t, vs, us, bs, ds, es, ws, cs, x, y, s, a, do.of(ds, 1, U32.sub(t, 2), y, es, (%e : {Me.Write(ds, 1, _, y) == Some{es} : Maybe<&2, Bs()>}; w)), sets(Tw.Seven(), Late.vars(), {==})(n)(us)(es)(ws)(cs)(r))

def top.one(+t: U32, +n: U32, +vs: Vs(), +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +s: Sets(Late.vars(), vs, us), +h: {Lv.Eval(Tw.First(), n, us, bs) == Some{t} : Maybe<&2, U32>}, r: Lv.Wrote(1, Tw.Place(1920), G.V(G.Ent()), Ma.Put(1, Tw.Place(2), Tw.Keeps(), Tw.Seven()), n, us, bs, ws, cs)) -> Late(t, vs, bs, ws, cs):
  match r:
    case (+j, (+x, (+ds, (+vj, (_, (+w, r)))))):
      +e = Tw.same(Lv.Eval(Tw.Place(1920), n, us, bs), j, U32.sub(t, 1920), vj, place(t, 1920, n, us, bs, h))
      +g = {(%e : {Me.Write(bs, 1, _, x) == Some{ds} : Maybe<&2, Bs()>}; w) : {Me.Write(bs, 1, U32.sub(t, 1920), x) == Some{ds} : Maybe<&2, Bs()>}}
      top.two(t, n, vs, us, bs, ds, ws, cs, x, s, first.after(n, us, bs, ds, U32.sub(t, 1920), x, t, g, h), do.of(bs, 1, U32.sub(t, 1920), x, ds, g), Lv.wrote(1, Tw.Place(2), Tw.Keeps(), Tw.Seven(), n, us, ds, ws, cs, r))

def top(+t: U32, +n: U32, +vs: Vs(), +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +s: Sets(Late.vars(), vs, us), +h: {Lv.Eval(Tw.First(), n, us, bs) == Some{t} : Maybe<&2, U32>}, r: Lv.Ran(Tw.Top(), n, us, bs, ws, cs)) -> Late(t, vs, bs, ws, cs):
  top.one(t, n, vs, us, bs, ws, cs, s, h, Lv.wrote(1, Tw.Place(1920), G.V(G.Ent()), Ma.Put(1, Tw.Place(2), Tw.Keeps(), Tw.Seven()), n, us, bs, ws, cs, r))

def again(+t: U32, +n: U32, +vs: Vs(), +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +s: Sets(Late.vars(), vs, us), +h: {Lv.Eval(Tw.First(), n, us, bs) == Some{t} : Maybe<&2, U32>}, r: Tw.Step(G.Again(), G.K(0), Tw.Top(), n, us, bs, ws, cs)) -> Late(t, vs, bs, ws, cs):
  match r:
    case (+x, (_, r)):
      top(t, n, vs, Me.With(U32, us, G.Again(), 0, x), bs, ws, cs, sets.trans(Late.vars(), vs, us, Me.With(U32, us, G.Again(), 0, x), s, sets.one(Late.vars(), us, G.Again(), x, {==})), Lv.eval.to(Tw.First(), G.Again(), x, n, us, bs, t, {==}, h), r)

def late.arm(o: Bool, +t: U32, +n: U32, +vs: Vs(), +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +s: Sets(Late.vars(), vs, us), +h: {Lv.Eval(Tw.First(), n, us, bs) == Some{t} : Maybe<&2, U32>}, +r: {Lv.Arm(o, Ma.Let(G.Again(), G.K(0), Tw.Top()), Ma.End(), n, us, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Late(t, vs, bs, ws, cs):
  match o:
    case True{}:
      again(t, n, vs, us, bs, ws, cs, s, h, Tw.set.split(G.Again(), G.K(0), Tw.Top(), n, us, bs, ws, cs, r))
    case False{}:
      ((Two.none{}, (Unit{}, Equal.sym(Bs(), bs, cs, Lv.end.bs(us, bs, ws, cs, r)))), (%Lv.end.vs(us, bs, ws, cs, r) : Sets(Late.vars(), vs, _); s))

def late.if(+t: U32, +n: U32, +vs: Vs(), +us: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +s: Sets(Late.vars(), vs, us), +h: {Lv.Eval(Tw.First(), n, us, bs) == Some{t} : Maybe<&2, U32>}, r: Lv.Chose(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), Tw.Top()), Ma.End(), Ma.End(), n, us, bs, ws, cs)) -> Late(t, vs, bs, ws, cs):
  match r:
    case (+x, (+ys, (+ds, (_, (+a, +r))))):
      %Lv.end.vs(ys, ds, ws, cs, r) : Late(t, vs, bs, _, cs)
      %Lv.end.bs(ys, ds, ws, cs, r) : Late(t, vs, bs, ys, _)
      late.arm(U32.is_ne(x, 0), t, n, vs, us, bs, ys, ds, s, h, a)

# LAW. With the mark cleared
def late(+t: U32, +n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +h: {Lv.Eval(Tw.First(), n, vs, bs) == Some{t} : Maybe<&2, U32>}, r: Lv.Ran(Pe.Late(), n, Me.With(U32, vs, G.Goes(), 0, 0), bs, ws, cs)) -> Late(t, vs, bs, ws, cs):
  late.if(t, n, vs, Me.With(U32, vs, G.Goes(), 0, 0), bs, ws, cs, sets.one(Late.vars(), vs, G.Goes(), 0, {==}), Lv.eval.to(Tw.First(), G.Goes(), 0, n, vs, bs, t, {==}, h), Lv.chose(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), Tw.Top()), Ma.End(), Ma.End(), n, Me.With(U32, vs, G.Goes(), 0, 0), bs, ws, cs, r))
