# lanes: the end of a pass, from other words
# ==========================================
#
# Tested of ../../Machine/impl.bend with the end of the turn reads no buffer: it tests the instruction, or gives the values of the jump to the frame, and goes to the next place. LEMMA tail: when it has an end on the slice of the lane,
# then it has the same one on each view of a lane with the same variables, with the same values in the same frame. LEMMA free: also when variables differ that it does not name.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/pass_end.bend as Pe
import ./lanes_steps_known.bend as Kn
import ./lanes_show_code.bend as Sc

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

# A code that touches no buffer
# -----------------------------

def Blind.exp(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{_}:
      True{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{_, x, y}:
      Blind.exp(x) && Blind.exp(y)
    case Sh.Exp.ones{x}:
      Blind.exp(x)
    case Sh.Exp.pick{c, x, y}:
      Blind.exp(c) && (Blind.exp(x) && Blind.exp(y))
    case Sh.Exp.lane{}:
      False{}

def Blind(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, e, d}:
      Blind.exp(e) && Blind(d)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{t, a, b, d}:
      Blind.exp(t) && (Blind(a) && (Blind(b) && Blind(d)))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def ev.blind(e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +w: {Blind.exp(e) == True{} : Bool}) -> {Lv.Eval(e, 0, vs, ds) == Lv.Eval(e, n, vs, bs) : Maybe<&2, U32>}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b, +i}:
      K.ff({Lv.Eval(Sh.Exp.at{b, i}, 0, vs, ds) == Lv.Eval(Sh.Exp.at{b, i}, n, vs, bs) : Maybe<&2, U32>}, w)
    case Sh.Exp.op{+o, +x, +y}:
      %Equal.sym(Maybe<&2, U32>, Lv.Eval(x, 0, vs, ds), Lv.Eval(x, n, vs, bs), ev.blind(x, n, vs, bs, ds, K.and.l(Blind.exp(x), Blind.exp(y), w))) :
        {Maybe.bind(&2, U32, U32, _, +p => Maybe.bind(&2, U32, U32, Lv.Eval(y, 0, vs, ds), q => Me.Bin.eval(o, p, q))) == Lv.Eval(Sh.Exp.op{o, x, y}, n, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Lv.Eval(y, 0, vs, ds), Lv.Eval(y, n, vs, bs), ev.blind(y, n, vs, bs, ds, K.and.r(Blind.exp(x), Blind.exp(y), w))) :
        {Maybe.bind(&2, U32, U32, Lv.Eval(x, n, vs, bs), +p => Maybe.bind(&2, U32, U32, _, q => Me.Bin.eval(o, p, q))) == Lv.Eval(Sh.Exp.op{o, x, y}, n, vs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.ones{+x}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Maybe.bind(&2, U32, U32, m, p => Some{Me.Ones(p)}), Lv.Eval(x, 0, vs, ds), Lv.Eval(x, n, vs, bs), ev.blind(x, n, vs, bs, ds, w))
    case Sh.Exp.pick{+c, +x, +y}:
      +r = K.and.r(Blind.exp(c), Blind.exp(x) && Blind.exp(y), w)
      %Equal.sym(Maybe<&2, U32>, Lv.Eval(c, 0, vs, ds), Lv.Eval(c, n, vs, bs), ev.blind(c, n, vs, bs, ds, K.and.l(Blind.exp(c), Blind.exp(x) && Blind.exp(y), w))) :
        {Maybe.bind(&2, U32, U32, _, +p => Maybe.bind(&2, U32, U32, Lv.Eval(x, 0, vs, ds), +q => Maybe.bind(&2, U32, U32, Lv.Eval(y, 0, vs, ds), r => Some{Me.Pick(p, q, r)}))) == Lv.Eval(Sh.Exp.pick{c, x, y}, n, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Lv.Eval(x, 0, vs, ds), Lv.Eval(x, n, vs, bs), ev.blind(x, n, vs, bs, ds, K.and.l(Blind.exp(x), Blind.exp(y), r))) :
        {Maybe.bind(&2, U32, U32, Lv.Eval(c, n, vs, bs), +p => Maybe.bind(&2, U32, U32, _, +q => Maybe.bind(&2, U32, U32, Lv.Eval(y, 0, vs, ds), r => Some{Me.Pick(p, q, r)}))) == Lv.Eval(Sh.Exp.pick{c, x, y}, n, vs, bs) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Lv.Eval(y, 0, vs, ds), Lv.Eval(y, n, vs, bs), ev.blind(y, n, vs, bs, ds, K.and.r(Blind.exp(x), Blind.exp(y), r))) :
        {Maybe.bind(&2, U32, U32, Lv.Eval(c, n, vs, bs), +p => Maybe.bind(&2, U32, U32, Lv.Eval(x, n, vs, bs), +q => Maybe.bind(&2, U32, U32, _, r => Some{Me.Pick(p, q, r)}))) == Lv.Eval(Sh.Exp.pick{c, x, y}, n, vs, bs) : Maybe<&2, U32>}
      {==}
    case Sh.Exp.lane{}:
      K.ff({Lv.Eval(Sh.Exp.lane{}, 0, vs, ds) == Lv.Eval(Sh.Exp.lane{}, n, vs, bs) : Maybe<&2, U32>}, w)

def ev.to(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +x: U32, +w: {Blind.exp(e) == True{} : Bool}, h: {Lv.Eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> {Lv.Eval(e, 0, vs, ds) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lv.Eval(e, 0, vs, ds), Lv.Eval(e, n, vs, bs), Some{x}, ev.blind(e, n, vs, bs, ds, w), h)

# the run on bs changes no buffer, and ds has the same one
def Both(+c: Sh.Code, +vs: Vs(), +bs: Bs(), +ds: Bs(), +ws: Vs(), +cs: Bs()) -> Data:
  Gc.And({cs == bs : Bs()}, Lv.Ran(c, 0, vs, ds, ws, ds))

def Still(+c: Sh.Code) -> Type:
  @+n: U32 -> @+vs: Vs() -> @+bs: Bs() -> @+ds: Bs() -> @+ws: Vs() -> @+cs: Bs() -> Lv.Ran(c, n, vs, bs, ws, cs) -> Both(c, vs, bs, ds, ws, cs)

def still.end(+vs: Vs(), +bs: Bs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +h: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Both(Sh.Code.end{}, vs, bs, ds, ws, cs):
  (Equal.sym(Bs(), bs, cs, Lv.end.bs(vs, bs, ws, cs, h)), Equal.cong(Vs(), Maybe<&2, Me.St>, x => Some{Me.St{x, ds}}, vs, ws, Lv.end.vs(vs, bs, ws, cs, h)))

def both.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +vs: Vs(), +bs: Bs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +x: U32, +v: {Lv.Eval(e, 0, vs, ds) == Some{x} : Maybe<&2, U32>}, h: Both(d, Me.With(U32, vs, i, 0, x), bs, ds, ws, cs)) -> Both(Sh.Code.set{i, e, d}, vs, bs, ds, ws, cs):
  match h:
    case (g, r):
      (g, Lv.bind(U32, Me.St, Lv.Eval(e, 0, vs, ds), y => Lv.Run(d, 0, Me.With(U32, vs, i, 0, y), ds), x, Some{Me.St{ws, ds}}, v, r))

def still.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +w: {Blind.exp(e) == True{} : Bool}, +n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), next: Still(d), s: Tw.Step(i, e, d, n, vs, bs, ws, cs)) -> Both(Sh.Code.set{i, e, d}, vs, bs, ds, ws, cs):
  match s:
    case (+x, (+v, r)):
      both.set(i, e, d, vs, bs, ds, ws, cs, x, ev.to(e, n, vs, bs, ds, x, w, v), next(n)(Me.With(U32, vs, i, 0, x))(bs)(ds)(ws)(cs)(r))

def arms(o: Bool, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), fa: Still(a), fb: Still(b), h: {Lv.Arm(o, a, b, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Gc.And({cs == bs : Bs()}, {Lv.Arm(o, a, b, 0, vs, ds) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}):
  match o:
    case True{}:
      fa(n)(vs)(bs)(ds)(ws)(cs)(h)
    case False{}:
      fb(n)(vs)(bs)(ds)(ws)(cs)(h)

# a question on ds, from its parts
def asked(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +vs: Vs(), +ds: Bs(), +us: Vs(), +es: Bs(), +ws: Vs(), +cs: Bs(), +x: U32, +v: {Lv.Eval(t, 0, vs, ds) == Some{x} : Maybe<&2, U32>}, +h: {Lv.Arm(U32.is_ne(x, 0), a, b, 0, vs, ds) == Some{Me.St{us, es}} : Maybe<&2, Me.St>}, +r: Lv.Ran(d, 0, us, es, ws, cs)) -> Lv.Ran(Sh.Code.if{t, a, b, d}, 0, vs, ds, ws, cs):
  Lv.bind(U32, Me.St, Lv.Eval(t, 0, vs, ds), y => Me.St.then(Lv.Arm(U32.is_ne(y, 0), a, b, 0, vs, ds), us => es => Lv.Run(d, 0, us, es)), x, Some{Me.St{ws, cs}}, v,
    Lv.then(Lv.Arm(U32.is_ne(x, 0), a, b, 0, vs, ds), us => es => Lv.Run(d, 0, us, es), us, es, Some{Me.St{ws, cs}}, h, r))

def both.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +vs: Vs(), +bs: Bs(), +ds: Bs(), +us: Vs(), +es: Bs(), +ws: Vs(), +cs: Bs(), +x: U32, +v: {Lv.Eval(t, 0, vs, ds) == Some{x} : Maybe<&2, U32>}, h: Gc.And({es == bs : Bs()}, {Lv.Arm(U32.is_ne(x, 0), a, b, 0, vs, ds) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}), g: Both(d, us, es, ds, ws, cs)) -> Both(Sh.Code.if{t, a, b, d}, vs, bs, ds, ws, cs):
  match h g:
    case Tuple{+e1, +r1} Tuple{+e2, +r2}:
      (Equal.trans(Bs(), cs, es, bs, e2, e1), asked(t, a, b, d, vs, ds, us, ds, ws, ds, x, v, r1, r2))

def still.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +w: {Blind.exp(t) == True{} : Bool}, +n: U32, +vs: Vs(), +bs: Bs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), fa: Still(a), fb: Still(b), next: Still(d), s: Lv.Chose(t, a, b, d, n, vs, bs, ws, cs)) -> Both(Sh.Code.if{t, a, b, d}, vs, bs, ds, ws, cs):
  match s:
    case (+x, (+us, (+es, (+v, (h, r))))):
      both.if(t, a, b, d, vs, bs, ds, us, es, ws, cs, x, ev.to(t, n, vs, bs, ds, x, w, v), arms(U32.is_ne(x, 0), a, b, n, vs, bs, ds, us, es, fa, fb, h), next(n)(us)(es)(ds)(ws)(cs)(r))

# LEMMA
def still(c: Sh.Code, +w: {Blind(c) == True{} : Bool}) -> Still(c):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ds => +ws => +cs => +h => still.end(vs, bs, ds, ws, cs, h)
    case Sh.Code.set{+i, +e, +d}:
      +n => +vs => +bs => +ds => +ws => +cs => h => still.set(i, e, d, K.and.l(Blind.exp(e), Blind(d), w), n, vs, bs, ds, ws, cs, still(d, K.and.r(Blind.exp(e), Blind(d), w)), Tw.set.split(i, e, d, n, vs, bs, ws, cs, h))
    case Sh.Code.put{+b, +i, +e, +d}:
      K.ff(Still(Sh.Code.put{b, i, e, d}), w)
    case Sh.Code.if{+t, +a, +b, +d}:
      +w1 = K.and.r(Blind.exp(t), Blind(a) && (Blind(b) && Blind(d)), w)
      +w2 = K.and.r(Blind(a), Blind(b) && Blind(d), w1)
      +n => +vs => +bs => +ds => +ws => +cs => h => still.if(t, a, b, d, K.and.l(Blind.exp(t), Blind(a) && (Blind(b) && Blind(d)), w), n, vs, bs, ds, ws, cs, still(a, K.and.l(Blind(a), Blind(b) && Blind(d), w1)), still(b, K.and.l(Blind(b), Blind(d), w2)), still(d, K.and.r(Blind(b), Blind(d), w2)), Lv.chose(t, a, b, d, n, vs, bs, ws, cs, h))
    case Sh.Code.switch{+e, +p, +r}:
      K.ff(Still(Sh.Code.switch{e, p, r}), w)
    case Sh.Code.case{+p, +r}:
      K.ff(Still(Sh.Code.case{p, r}), w)

def floats.are() -> {G.Group.slice(Ma.Floats()) == Ma.Floats() : Sh.Code}:
  {==}

def floats.blind() -> {Blind(Pe.Floats()) == True{} : Bool}:
  {==}

# The values
# ----------

# what the end of the pass writes into the frame: nothing, or one value of two words, or two of them
type Gave is Data:
  Gave.none{}
  Gave.one{lo: U32, hi: U32}
  Gave.two{lo: U32, hi: U32, yl: U32, yh: U32}

def Gives(g: Gave, +j: U32) -> St.Stores():
  match g:
    case Gave.none{}:
      Nil{}
    case Gave.one{lo, hi}:
      [St.Store{0, U32.add(j, 1), hi}, St.Store{0, j, lo}]
    case Gave.two{lo, hi, yl, yh}:
      [St.Store{0, U32.add(j, 3), yh}, St.Store{0, U32.add(j, 2), yl}, St.Store{0, U32.add(j, 1), hi}, St.Store{0, j, lo}]

# all of them are before the links. i: the first word, m: how many values the jump gives
def Within(g: Gave, +i: Nat, +top: Nat) -> Data:
  match g:
    case Gave.none{}:
      Unit
    case Gave.one{_, _}:
      Gc.Le(2n+i, top)
    case Gave.two{_, _, _, _}:
      Gc.Le(4n+i, top)

def Many(+m: U32, +i: Nat, +top: Nat) -> Data:
  Gc.Alt(Gc.And({m == 1 : U32}, Gc.Le(2n+i, top)), Gc.And({m == 2 : U32}, Gc.Le(4n+i, top)))

def var.of(m: Maybe<&2, U32>, h: Le.Yes(Maybe.is_some(&2, U32, m))) -> Hp.Ex(U32, x => {m == Some{x} : Maybe<&2, U32>}):
  match m:
    case None{}:
      K.ff(Hp.Ex(U32, x => {None{} == Some{x} : Maybe<&2, U32>}), h)
    case Some{+x}:
      (x, {==})

def var(+vs: Vs(), +i: U32, +r: Le.Room(vs), +o: Le.Yes(Le.Ok(i))) -> Hp.Ex(U32, x => Tw.Is(vs, i, x)):
  var.of(Me.At(U32, vs, i, 0), Le.there(vs, i, r, o))

# the code on a view
def More() -> Sh.Code:
  Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End()))

def Second() -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), More(), Ma.End(), Ma.End()}

def First() -> Sh.Code:
  Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Second()))

def View.given() -> {Ma.Given() == Sh.Code.if{Ma.V(Ma.Many.var()), Ma.Let(Ma.U(), Pe.At(), First()), Ma.End(), Ma.End()} : Sh.Code}:
  {==}

def With.u(+vs: Vs(), +j: U32) -> Vs():
  Me.With(U32, vs, Ma.U(), 0, j)

def add(+c: Kn.At, +j: U32, +k: U32, h: Kn.Ev(c, Ma.V(Ma.U()), j)) -> Kn.Ev(c, Ma.Add(Ma.V(Ma.U()), Ma.K(k)), U32.add(j, k)):
  Kn.op(c, Sh.Bin.add{}, Ma.V(Ma.U()), Ma.K(k), j, k, U32.add(j, k), h, Sc.const(c, k), {==})

def spot(+c: Kn.At, +a: U32, +b: U32, +j: U32, ha: Kn.Ev(c, Ma.V(Ma.To()), a), hb: Kn.Ev(c, Ma.V(Ma.PD()), b), e: {Me.Bin.eval(Sh.Bin.shl{}, U32.add(a, b), 1) == Some{j} : Maybe<&2, U32>}) -> Kn.Ev(c, Pe.At(), j):
  Kn.op(c, Sh.Bin.shl{}, Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), Ma.K(1), U32.add(a, b), 1, j, Kn.op(c, Sh.Bin.add{}, Ma.V(Ma.To()), Ma.V(Ma.PD()), a, b, U32.add(a, b), ha, hb, {==}), Sc.const(c, 1), e)

# LEMMA: one value
def one(+vs: Vs(), +v: Bs(), +a: U32, +b: U32, +j: U32, +lo: U32, +hi: U32, +r: Le.Room(vs), +ha: Tw.Is(vs, Ma.To(), a), +hb: Tw.Is(vs, Ma.PD(), b), +e: {Me.Bin.eval(Sh.Bin.shl{}, U32.add(a, b), 1) == Some{j} : Maybe<&2, U32>}, +hm: Tw.Is(vs, Ma.Many.var(), 1), +hl: Tw.Is(vs, Ma.RL(), lo), +hh: Tw.Is(vs, Ma.RH(), hi),
  t: St.There(Gives(Gave.one{lo, hi}, j), v)) -> Lv.Ran(Ma.Given(), 0, vs, v, With.u(vs, j), St.After(Gives(Gave.one{lo, hi}, j), v)):
  (+i1, (+i0, _)) = t
  +us = {[Le.Known{Ma.U(), j}] : Le.Sets()}
  +c0 = {Kn.At{0, Nil{}, vs, Nil{}, v} : Kn.At}
  +c1 = {Kn.At{0, us, vs, Nil{}, v} : Kn.At}
  +c2 = {Kn.At{0, us, vs, [St.Store{0, j, lo}], v} : Kn.At}
  +z = {Kn.At{0, us, vs, [St.Store{0, U32.add(j, 1), hi}, St.Store{0, j, lo}], v} : Kn.At}
  Kn.ask(True{}, Ma.V(Ma.Many.var()), Ma.Let(Ma.U(), Pe.At(), First()), Ma.End(), c0, 1, z, (r, ({==}, Unit{})), hm, {==},
    Kn.set(c0, Ma.U(), Pe.At(), First(), j, z, (r, ({==}, Unit{})), spot(c0, a, b, j, ha, hb, e),
      Kn.put(c1, 0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Second()), j, lo, z, (r, ({==}, Unit{})), {==}, hl, i0,
        Kn.put(c2, 0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Second(), U32.add(j, 1), hi, z, (r, ({==}, (i0, Unit{}))), add(c2, j, 1, {==}), hh, i1,
          Kn.ask(False{}, Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), More(), Ma.End(), z, 0, z, (r, ({==}, (i1, (i0, Unit{})))), Kn.op(z, Sh.Bin.eq{}, Ma.V(Ma.Many.var()), Ma.K(2), 1, 2, 0, hm, Sc.const(z, 2), {==}), {==}, Kn.end(z))))))

# LEMMA: two values
def two(+vs: Vs(), +v: Bs(), +a: U32, +b: U32, +j: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32, +r: Le.Room(vs), +ha: Tw.Is(vs, Ma.To(), a), +hb: Tw.Is(vs, Ma.PD(), b), +e: {Me.Bin.eval(Sh.Bin.shl{}, U32.add(a, b), 1) == Some{j} : Maybe<&2, U32>}, +hm: Tw.Is(vs, Ma.Many.var(), 2), +hl: Tw.Is(vs, Ma.RL(), lo), +hh: Tw.Is(vs, Ma.RH(), hi),
  +hy: Tw.Is(vs, Ma.YL(), yl), +hz: Tw.Is(vs, Ma.YHi(), yh), t: St.There(Gives(Gave.two{lo, hi, yl, yh}, j), v)) -> Lv.Ran(Ma.Given(), 0, vs, v, With.u(vs, j), St.After(Gives(Gave.two{lo, hi, yl, yh}, j), v)):
  (+i3, (+i2, (+i1, (+i0, _)))) = t
  +us = {[Le.Known{Ma.U(), j}] : Le.Sets()}
  +c0 = {Kn.At{0, Nil{}, vs, Nil{}, v} : Kn.At}
  +c1 = {Kn.At{0, us, vs, Nil{}, v} : Kn.At}
  +c2 = {Kn.At{0, us, vs, [St.Store{0, j, lo}], v} : Kn.At}
  +c3 = {Kn.At{0, us, vs, [St.Store{0, U32.add(j, 1), hi}, St.Store{0, j, lo}], v} : Kn.At}
  +c4 = {Kn.At{0, us, vs, [St.Store{0, U32.add(j, 2), yl}, St.Store{0, U32.add(j, 1), hi}, St.Store{0, j, lo}], v} : Kn.At}
  +z = {Kn.At{0, us, vs, Gives(Gave.two{lo, hi, yl, yh}, j), v} : Kn.At}
  Kn.ask(True{}, Ma.V(Ma.Many.var()), Ma.Let(Ma.U(), Pe.At(), First()), Ma.End(), c0, 2, z, (r, ({==}, Unit{})), hm, {==},
    Kn.set(c0, Ma.U(), Pe.At(), First(), j, z, (r, ({==}, Unit{})), spot(c0, a, b, j, ha, hb, e),
      Kn.put(c1, 0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Second()), j, lo, z, (r, ({==}, Unit{})), {==}, hl, i0,
        Kn.put(c2, 0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Second(), U32.add(j, 1), hi, z, (r, ({==}, (i0, Unit{}))), add(c2, j, 1, {==}), hh, i1,
          Kn.ask(True{}, Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), More(), Ma.End(), c3, 1, z, (r, ({==}, (i1, (i0, Unit{})))), Kn.op(c3, Sh.Bin.eq{}, Ma.V(Ma.Many.var()), Ma.K(2), 2, 2, 1, hm, Sc.const(c3, 2), {==}), {==},
            Kn.put(c3, 0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End()), U32.add(j, 2), yl, z, (r, ({==}, (i1, (i0, Unit{})))), add(c3, j, 2, {==}), hy, i2,
              Kn.put(c4, 0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End(), U32.add(j, 3), yh, z, (r, ({==}, (i2, (i1, (i0, Unit{}))))), add(c4, j, 3, {==}), hz, i3, Kn.end(z))))))))

# The variables behind it
# -----------------------

# a code that sets no variable
def Fixed(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, _}:
      False{}
    case Sh.Code.put{_, _, _, d}:
      Fixed(d)
    case Sh.Code.if{_, a, b, d}:
      Fixed(a) && (Fixed(b) && Fixed(d))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Keeps(+c: Sh.Code) -> Type:
  @+n: U32 -> @+vs: Vs() -> @+bs: Bs() -> @+ws: Vs() -> @+cs: Bs() -> Lv.Ran(c, n, vs, bs, ws, cs) -> {ws == vs : Vs()}

def fixed.put(+d: Sh.Code, +b: U32, +i: Sh.Exp, +e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), next: Keeps(d), s: Lv.Wrote(b, i, e, d, n, vs, bs, ws, cs)) -> {ws == vs : Vs()}:
  match s:
    case (_, (_, (+ds, (_, (_, (_, r)))))):
      next(n)(vs)(ds)(ws)(cs)(r)

def fixed.arm(o: Bool, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), fa: Keeps(a), fb: Keeps(b), h: {Lv.Arm(o, a, b, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {ws == vs : Vs()}:
  match o:
    case True{}:
      fa(n)(vs)(bs)(ws)(cs)(h)
    case False{}:
      fb(n)(vs)(bs)(ws)(cs)(h)

def fixed.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), fa: Keeps(a), fb: Keeps(b), next: Keeps(d), s: Lv.Chose(t, a, b, d, n, vs, bs, ws, cs)) -> {ws == vs : Vs()}:
  match s:
    case (+x, (+us, (+es, (_, (h, r))))):
      Equal.trans(Vs(), ws, us, vs, next(n)(us)(es)(ws)(cs)(r), fixed.arm(U32.is_ne(x, 0), a, b, n, vs, bs, us, es, fa, fb, h))

def fixed(c: Sh.Code, +w: {Fixed(c) == True{} : Bool}) -> Keeps(c):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => h => Equal.sym(Vs(), vs, ws, Lv.end.vs(vs, bs, ws, cs, h))
    case Sh.Code.set{+i, +e, +d}:
      K.ff(Keeps(Sh.Code.set{i, e, d}), w)
    case Sh.Code.put{+b, +i, +e, +d}:
      +n => +vs => +bs => +ws => +cs => h => fixed.put(d, b, i, e, n, vs, bs, ws, cs, fixed(d, w), Lv.wrote(b, i, e, d, n, vs, bs, ws, cs, h))
    case Sh.Code.if{+t, +a, +b, +d}:
      +w1 = K.and.r(Fixed(a), Fixed(b) && Fixed(d), w)
      +n => +vs => +bs => +ws => +cs => h => fixed.if(t, a, b, d, n, vs, bs, ws, cs, fixed(a, K.and.l(Fixed(a), Fixed(b) && Fixed(d), w)), fixed(b, K.and.l(Fixed(b), Fixed(d), w1)), fixed(d, K.and.r(Fixed(b), Fixed(d), w1)), Lv.chose(t, a, b, d, n, vs, bs, ws, cs, h))
    case Sh.Code.switch{+e, +p, +r}:
      K.ff(Keeps(Sh.Code.switch{e, p, r}), w)
    case Sh.Code.case{+p, +r}:
      K.ff(Keeps(Sh.Code.case{p, r}), w)

def given.set(+n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +j: U32, +hj: {Lv.Eval(Pe.At(), n, vs, bs) == Some{j} : Maybe<&2, U32>}, s: Tw.Step(Ma.U(), Pe.At(), Pe.Both(), n, vs, bs, ws, cs)) -> {ws == With.u(vs, j) : Vs()}:
  match s:
    case (+x, (+v, r)):
      %Tw.same(Lv.Eval(Pe.At(), n, vs, bs), x, j, v, hj) : {ws == With.u(vs, _) : Vs()}
      fixed(Pe.Both(), {==})(n)(With.u(vs, x))(bs)(ws)(cs)(r)

def given.arm(o: Bool, +n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +j: U32, +hj: {Lv.Eval(Pe.At(), n, vs, bs) == Some{j} : Maybe<&2, U32>}, +t: {o == True{} : Bool}, h: {Lv.Arm(o, Ma.Let(Ma.U(), Pe.At(), Pe.Both()), Ma.End(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {ws == With.u(vs, j) : Vs()}:
  match o:
    case True{}:
      given.set(n, vs, bs, ws, cs, j, hj, Tw.set.split(Ma.U(), Pe.At(), Pe.Both(), n, vs, bs, ws, cs, h))
    case False{}:
      K.ff({ws == With.u(vs, j) : Vs()}, t)

def given.vars(+n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +j: U32, +m: U32, +hj: {Lv.Eval(Pe.At(), n, vs, bs) == Some{j} : Maybe<&2, U32>}, +hm: Tw.Is(vs, Ma.Many.var(), m), +ne: {U32.is_ne(m, 0) == True{} : Bool}, s: Lv.Chose(G.V(Ma.Many.var()), Ma.Let(Ma.U(), Pe.At(), Pe.Both()), Ma.End(), Ma.End(), n, vs, bs, ws, cs)) -> {ws == With.u(vs, j) : Vs()}:
  match s:
    case (+x, (+us, (+ds, (+v, (h, r))))):
      Equal.trans(Vs(), ws, us, With.u(vs, j), Equal.sym(Vs(), us, ws, Lv.end.vs(us, ds, ws, cs, r)), given.arm(U32.is_ne(x, 0), n, vs, bs, us, ds, j, hj, (%Tw.same(Me.At(U32, vs, Ma.Many.var(), 0), m, x, hm, v) : {U32.is_ne(_, 0) == True{} : Bool}; ne), h))

# The whole end
# -------------

def Inner() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Ma.Given()}

def End.code() -> Sh.Code:
  Ma.Tested(Pe.Step())

def end.is() -> {End.code() == Sh.Code.if{Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Inner(), Pe.Step()} : Sh.Code}:
  {==}

# from vs to ws on each view where the places are
def Goes(+c: Sh.Code, +vs: Vs(), +ws: Vs(), +g: Gave, +j: U32) -> Type:
  @+v: Bs() -> St.There(Gives(g, j), v) -> Lv.Ran(c, 0, vs, v, ws, St.After(Gives(g, j), v))

# twice, as a proof has a function once
def Ends(+c: Sh.Code, +vs: Vs(), +ws: Vs(), +j: U32, +i: Nat, +top: Nat) -> Type:
  Sigma<&2, &1, Gave, g => Within(g, i, top) & Goes(c, vs, ws, g, j) & Goes(c, vs, ws, g, j)>

# To, PD and Many: j is the first word of the values
def Aim(+vs: Vs(), +j: U32, +i: Nat, +top: Nat) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And(Gc.And(Tw.Is(vs, Ma.To(), a), Tw.Is(vs, Ma.PD(), b)), Gc.And({Me.Bin.eval(Sh.Bin.shl{}, U32.add(a, b), 1) == Some{j} : Maybe<&2, U32>}, Gc.Alt(Gc.And(Tw.Is(vs, Ma.Many.var(), 1), Gc.Le(2n+i, top)), Gc.And(Tw.Is(vs, Ma.Many.var(), 2), Gc.Le(4n+i, top)))))))

def given.one(+vs: Vs(), +j: U32, +i: Nat, +top: Nat, +a: U32, +b: U32, +r: Le.Room(vs), +ha: Tw.Is(vs, Ma.To(), a), +hb: Tw.Is(vs, Ma.PD(), b), +e: {Me.Bin.eval(Sh.Bin.shl{}, U32.add(a, b), 1) == Some{j} : Maybe<&2, U32>}, +hm: Tw.Is(vs, Ma.Many.var(), 1), +l: Gc.Le(2n+i, top), hl: Hp.Ex(U32, x => Tw.Is(vs, Ma.RL(), x)), hh: Hp.Ex(U32, x => Tw.Is(vs, Ma.RH(), x))) -> Ends(Ma.Given(), vs, With.u(vs, j), j, i, top):
  match hl hh:
    case Tuple{+lo, +hl} Tuple{+hi, +hh}:
      (Gave.one{lo, hi}, (l, (+v => t => one(vs, v, a, b, j, lo, hi, r, ha, hb, e, hm, hl, hh, t), +v => t => one(vs, v, a, b, j, lo, hi, r, ha, hb, e, hm, hl, hh, t))))

def given.two(+vs: Vs(), +j: U32, +i: Nat, +top: Nat, +a: U32, +b: U32, +r: Le.Room(vs), +ha: Tw.Is(vs, Ma.To(), a), +hb: Tw.Is(vs, Ma.PD(), b), +e: {Me.Bin.eval(Sh.Bin.shl{}, U32.add(a, b), 1) == Some{j} : Maybe<&2, U32>}, +hm: Tw.Is(vs, Ma.Many.var(), 2), +l: Gc.Le(4n+i, top), hl: Hp.Ex(U32, x => Tw.Is(vs, Ma.RL(), x)), hh: Hp.Ex(U32, x => Tw.Is(vs, Ma.RH(), x)),
  hy: Hp.Ex(U32, x => Tw.Is(vs, Ma.YL(), x)), hz: Hp.Ex(U32, x => Tw.Is(vs, Ma.YHi(), x))) -> Ends(Ma.Given(), vs, With.u(vs, j), j, i, top):
  match hl hh hy hz:
    case Tuple{+lo, +hl} Tuple{+hi, +hh} Tuple{+yl, +hy} Tuple{+yh, +hz}:
      (Gave.two{lo, hi, yl, yh}, (l, (+v => t => two(vs, v, a, b, j, lo, hi, yl, yh, r, ha, hb, e, hm, hl, hh, hy, hz, t), +v => t => two(vs, v, a, b, j, lo, hi, yl, yh, r, ha, hb, e, hm, hl, hh, hy, hz, t))))

def given(+vs: Vs(), +j: U32, +i: Nat, +top: Nat, +r: Le.Room(vs), h: Aim(vs, j, i, top)) -> Ends(Ma.Given(), vs, With.u(vs, j), j, i, top):
  match h:
    case (+a, (+b, ((+ha, +hb), (+e, Inl{(+hm, +l)})))):
      given.one(vs, j, i, top, a, b, r, ha, hb, e, hm, l, var(vs, Ma.RL(), r, {==}), var(vs, Ma.RH(), r, {==}))
    case (+a, (+b, ((+ha, +hb), (+e, Inr{(+hm, +l)})))):
      given.two(vs, j, i, top, a, b, r, ha, hb, e, hm, l, var(vs, Ma.RL(), r, {==}), var(vs, Ma.RH(), r, {==}), var(vs, Ma.YL(), r, {==}), var(vs, Ma.YHi(), r, {==}))

# how many values there are is not 0
def aim.many(+vs: Vs(), +j: U32, +i: Nat, +top: Nat, h: Aim(vs, j, i, top)) -> Hp.Ex(U32, m => Gc.And(Tw.Is(vs, Ma.Many.var(), m), {U32.is_ne(m, 0) == True{} : Bool})):
  match h:
    case (_, (_, (_, (_, Inl{(hm, _)})))):
      (1, (hm, {==}))
    case (_, (_, (_, (_, Inr{(hm, _)})))):
      (2, (hm, {==}))

def aim.eval(+n: U32, +vs: Vs(), +bs: Bs(), +j: U32, +i: Nat, +top: Nat, h: Aim(vs, j, i, top)) -> {Lv.Eval(Pe.At(), n, vs, bs) == Some{j} : Maybe<&2, U32>}:
  match h:
    case (+a, (+b, ((+ha, +hb), (+e, _)))):
      spot(Kn.At{n, Nil{}, vs, Nil{}, bs}, a, b, j, ha, hb, e)

# after an operation on floats, or none
def aim.two(+vs: Vs(), +us: Vs(), +i: Nat, +top: Nat, +l: Gc.Le(4n+i, top), h: Gc.Alt(Tw.Is(us, Ma.Many.var(), 2), Tw.Is(us, Ma.Many.var(), 1))) -> Gc.Alt(Gc.And(Tw.Is(us, Ma.Many.var(), 1), Gc.Le(2n+i, top)), Gc.And(Tw.Is(us, Ma.Many.var(), 2), Gc.Le(4n+i, top))):
  match h:
    case Inl{hm}:
      Inr{(hm, l)}
    case Inr{hm}:
      Inl{(hm, K.le.trans(2n+i, 4n+i, top, K.le.right(2n, 2n+i), l))}

def aim.one(+us: Vs(), +i: Nat, +top: Nat, +l: Gc.Le(2n+i, top), h: Gc.Alt(Tw.Is(us, Ma.Many.var(), 1), Tw.Is(us, Ma.Many.var(), 1))) -> Gc.Alt(Gc.And(Tw.Is(us, Ma.Many.var(), 1), Gc.Le(2n+i, top)), Gc.And(Tw.Is(us, Ma.Many.var(), 2), Gc.Le(4n+i, top))):
  match h:
    case Inl{hm}:
      Inl{(hm, l)}
    case Inr{hm}:
      Inl{(hm, l)}

def keep(o: Bool, +n: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +i: U32, +x: U32, +w: {Lv.Leaves(Pe.Floats(), Lv.Fact.exp{G.V(i), n, bs, Some{x}}) == True{} : Bool}, h: {Lv.Arm(o, Ma.End(), Pe.Floats(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, p: Tw.Is(vs, i, x)) -> Tw.Is(us, i, x):
  Pe.middle(o, n, vs, bs, us, ds, Lv.Fact.exp{G.V(i), n, bs, Some{x}}, w, h, p)

def aim.move(+o: Bool, +n: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +j: U32, +i: Nat, +top: Nat, +r: Le.Room(vs), +h: {Lv.Arm(o, Ma.End(), Pe.Floats(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, a: Aim(vs, j, i, top)) -> Aim(us, j, i, top):
  match a:
    case (+a, (+b, ((+ha, +hb), (+e, Inl{(+hm, +l)})))):
      (a, (b, ((keep(o, n, vs, bs, us, ds, Ma.To(), a, {==}, h, ha), keep(o, n, vs, bs, us, ds, Ma.PD(), b, {==}, h, hb)), (e, aim.one(us, i, top, l, Pe.middle.many(o, n, vs, bs, us, ds, 1, r, h, hm))))))
    case (+a, (+b, ((+ha, +hb), (+e, Inr{(+hm, +l)})))):
      (a, (b, ((keep(o, n, vs, bs, us, ds, Ma.To(), a, {==}, h, ha), keep(o, n, vs, bs, us, ds, Ma.PD(), b, {==}, h, hb)), (e, aim.two(vs, us, i, top, l, Pe.middle.many(o, n, vs, bs, us, ds, 2, r, h, hm))))))

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  match h:
    case (_, b):
      b

def middle.view(+o: Bool, +n: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +v: Bs(), +h: {Lv.Arm(o, Ma.End(), Pe.Floats(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> {Lv.Arm(o, Ma.End(), Pe.Floats(), 0, vs, v) == Some{Me.St{us, v}} : Maybe<&2, Me.St>}:
  snd({ds == bs : Bs()}, {Lv.Arm(o, Ma.End(), Pe.Floats(), 0, vs, v) == Some{Me.St{us, v}} : Maybe<&2, Me.St>}, arms(o, Ma.End(), Pe.Floats(), n, vs, bs, v, us, ds, still(Ma.End(), {==}), still(Pe.Floats(), {==}), h))

# the values, and the operation before them. us: behind that
def inner.join(+n: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +j: U32, +i: Nat, +top: Nat, +x: U32, +hx: {Lv.Eval(Ma.Lt(Pe.Op(), G.K(71)), n, vs, bs) == Some{x} : Maybe<&2, U32>}, +h: {Lv.Arm(U32.is_ne(x, 0), Ma.End(), Pe.Floats(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>},
  +e: {ws == With.u(us, j) : Vs()}, k: Ends(Ma.Given(), us, With.u(us, j), j, i, top)) -> Ends(Inner(), vs, ws, j, i, top):
  match k:
    case (+g, (l, (f1, f2))):
      (g, (l, (+v => t => asked(Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Ma.Given(), vs, v, us, v, ws, St.After(Gives(g, j), v), x, ev.to(Ma.Lt(Pe.Op(), G.K(71)), n, vs, bs, v, x, {==}, hx), middle.view(U32.is_ne(x, 0), n, vs, bs, us, ds, v, h),
        (%Equal.sym(Vs(), ws, With.u(us, j), e) : Lv.Ran(Ma.Given(), 0, us, v, _, St.After(Gives(g, j), v)); f1(v)(t))), +v => t => asked(Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Ma.Given(), vs, v, us, v, ws, St.After(Gives(g, j), v), x, ev.to(Ma.Lt(Pe.Op(), G.K(71)), n, vs, bs, v, x, {==}, hx), middle.view(U32.is_ne(x, 0), n, vs, bs, us, ds, v, h),
        (%Equal.sym(Vs(), ws, With.u(us, j), e) : Lv.Ran(Ma.Given(), 0, us, v, _, St.After(Gives(g, j), v)); f2(v)(t))))))

def inner.vars(+n: U32, +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +j: U32, +i: Nat, +top: Nat, +a: Aim(us, j, i, top), m: Hp.Ex(U32, m => Gc.And(Tw.Is(us, Ma.Many.var(), m), {U32.is_ne(m, 0) == True{} : Bool})), +r: Lv.Ran(Pe.Given(), n, us, ds, ws, cs)) -> {ws == With.u(us, j) : Vs()}:
  match m:
    case (+m, (+hm, +ne)):
      given.vars(n, us, ds, ws, cs, j, m, aim.eval(n, us, ds, j, i, top, a), hm, ne, Lv.chose(G.V(Ma.Many.var()), Ma.Let(Ma.U(), Pe.At(), Pe.Both()), Ma.End(), Ma.End(), n, us, ds, ws, cs, r))

def inner(+n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +j: U32, +i: Nat, +top: Nat, +r: Le.Room(vs), +a: Aim(vs, j, i, top), s: Lv.Chose(Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given(), n, vs, bs, ws, cs)) -> Ends(Inner(), vs, ws, j, i, top):
  match s:
    case (+x, (+us, (+ds, (+hx, (+h, +g))))):
      +b = {aim.move(U32.is_ne(x, 0), n, vs, bs, us, ds, j, i, top, r, h, a) : Aim(us, j, i, top)}
      inner.join(n, vs, bs, us, ds, ws, j, i, top, x, hx, h, inner.vars(n, us, ds, ws, cs, j, i, top, b, aim.many(us, j, i, top, b), g), given(us, j, i, top, Pe.middle.room(U32.is_ne(x, 0), n, vs, bs, us, ds, r, h), b))

# a test gives no value
def Arm.code(o: Bool) -> Sh.Code:
  match o:
    case True{}:
      Pe.Test()
    case False{}:
      Inner()

def arm(o: Bool, +n: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +j: U32, +i: Nat, +top: Nat, +r: Le.Room(vs), +a: Aim(vs, j, i, top), h: {Lv.Arm(o, Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> Ends(Arm.code(o), vs, us, j, i, top):
  match o h:
    case True{} +h:
      (Gave.none{}, (Unit{}, (+v => _ => snd({ds == bs : Bs()}, Lv.Ran(Pe.Test(), 0, vs, v, us, v), still(Pe.Test(), {==})(n)(vs)(bs)(v)(us)(ds)(h)), +v => _ => snd({ds == bs : Bs()}, Lv.Ran(Pe.Test(), 0, vs, v, us, v), still(Pe.Test(), {==})(n)(vs)(bs)(v)(us)(ds)(h)))))
    case False{} h:
      inner(n, vs, bs, us, ds, j, i, top, r, a, Lv.chose(Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given(), n, vs, bs, us, ds, h))


def arm.run(o: Bool, +vs: Vs(), +v: Bs(), +us: Vs(), +u: Bs(), h: Lv.Ran(Arm.code(o), 0, vs, v, us, u)) -> {Lv.Arm(o, Pe.Test(), Inner(), 0, vs, v) == Some{Me.St{us, u}} : Maybe<&2, Me.St>}:
  match o:
    case True{}:
      h
    case False{}:
      h

def step.view(+n: U32, +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +v: Bs(), +h: Lv.Ran(Pe.Step(), n, us, ds, ws, cs)) -> Lv.Ran(Pe.Step(), 0, us, v, ws, v):
  snd({cs == ds : Bs()}, Lv.Ran(Pe.Step(), 0, us, v, ws, v), still(Pe.Step(), {==})(n)(us)(ds)(v)(ws)(cs)(h))

def tail.join(+n: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +j: U32, +i: Nat, +top: Nat, +x: U32, +hx: {Lv.Eval(Ma.Lt(Pe.Op(), G.K(6)), n, vs, bs) == Some{x} : Maybe<&2, U32>}, +s: Lv.Ran(Pe.Step(), n, us, ds, ws, cs), k: Ends(Arm.code(U32.is_ne(x, 0)), vs, us, j, i, top)) -> Ends(End.code(), vs, ws, j, i, top):
  match k:
    case (+g, (l, (f1, f2))):
      (g, (l, (+v => t => asked(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Inner(), Pe.Step(), vs, v, us, St.After(Gives(g, j), v), ws, St.After(Gives(g, j), v), x, ev.to(Ma.Lt(Pe.Op(), G.K(6)), n, vs, bs, v, x, {==}, hx), arm.run(U32.is_ne(x, 0), vs, v, us, St.After(Gives(g, j), v), f1(v)(t)), step.view(n, us, ds, ws, cs, St.After(Gives(g, j), v), s)), +v => t => asked(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Inner(), Pe.Step(), vs, v, us, St.After(Gives(g, j), v), ws, St.After(Gives(g, j), v), x, ev.to(Ma.Lt(Pe.Op(), G.K(6)), n, vs, bs, v, x, {==}, hx), arm.run(U32.is_ne(x, 0), vs, v, us, St.After(Gives(g, j), v), f2(v)(t)), step.view(n, us, ds, ws, cs, St.After(Gives(g, j), v), s)))))

def tail.of(+n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +j: U32, +i: Nat, +top: Nat, +r: Le.Room(vs), +a: Aim(vs, j, i, top), s: Lv.Chose(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, Pe.Step(), n, vs, bs, ws, cs)) -> Ends(End.code(), vs, ws, j, i, top):
  match s:
    case (+x, (+us, (+ds, (+hx, (h, +g))))):
      tail.join(n, vs, bs, us, ds, ws, cs, j, i, top, x, hx, g, arm(U32.is_ne(x, 0), n, vs, bs, us, ds, j, i, top, r, a, h))

# LEMMA
def tail(+n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +j: U32, +i: Nat, +top: Nat, +r: Le.Room(vs), +a: Aim(vs, j, i, top), +h: Lv.Ran(Pe.Behind(), n, vs, bs, ws, cs)) -> Ends(End.code(), vs, ws, j, i, top):
  tail.of(n, vs, bs, ws, cs, j, i, top, r, a, Lv.chose(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, Pe.Step(), n, vs, bs, ws, cs, h))

# Other variables
# ---------------

# the code names none of us
def Free(us: Le.Sets(), +c: Sh.Code) -> Bool:
  match us:
    case Nil{}:
      True{}
    case Con{Le.Known{i, _}, rest}:
      Lv.Free(c, i) && Free(rest, c)

# LEMMA
def free(us: Le.Sets(), +c: Sh.Code, +n: U32, +vs: Vs(), +v: Bs(), +ws: Vs(), +u: Bs(), +w: {Free(us, c) == True{} : Bool}, +h: Lv.Ran(c, n, vs, v, ws, u)) -> Lv.Ran(c, n, Le.Puts(us, vs), v, Le.Puts(us, ws), u):
  match us:
    case Nil{}:
      h
    case Con{Le.Known{+i, +x}, +rest}:
      Lv.run.with(c, i, x, K.and.l(Lv.Free(c, i), Free(rest, c), w))(n)(Le.Puts(rest, vs))(v)(Le.Puts(rest, ws))(u)(free(rest, c, n, vs, v, ws, u, K.and.r(Lv.Free(c, i), Free(rest, c), w), h))
