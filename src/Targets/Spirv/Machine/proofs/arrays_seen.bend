import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lets.bend as L
import ./rooms.bend as Ro
import ./spares.bend as Sp
import ./writes.bend as W

# The first lane knows whether it has arrays
# ==========================================
#
# The variable Flat of ../group.bend is 0 only when the word 0 of the arrays is 0, so when there is none. The first lane asks this word when a dispatch starts, and each code that writes to the arrays sets the
# variable first. Here: a walk over the code says what is known at its end, and what it says is right for each run. So one walk over the turn is the proof for all turns.

# What is known
# -------------

type Known is Data:
  # the variable is 1
  Known.some{}
  # the word is 0
  Known.none{}
  # one of these
  Known.either{}
  Known.nothing{}

def Zero(+bs: Mm.Buffers) -> Data:
  {Me.Read(bs, 2, 0) == Some{0} : Maybe<&2, U32>}

def Seen(+vs: Ro.Vs()) -> Data:
  {Me.At(U32, vs, G.Flat(), 0) == Some{1} : Maybe<&2, U32>}

def Is(k: Known, +vs: Ro.Vs(), +bs: Mm.Buffers) -> Data:
  match k:
    case Known.some{}:
      Seen(vs)
    case Known.none{}:
      Zero(bs)
    case Known.either{}:
      Gc.Alt(Seen(vs), Zero(bs))
    case Known.nothing{}:
      Unit

def Join(a: Known, b: Known) -> Known:
  match a b:
    case Known.some{} Known.some{}:
      Known.some{}
    case Known.none{} Known.none{}:
      Known.none{}
    case Known.nothing{} _:
      Known.nothing{}
    case _ Known.nothing{}:
      Known.nothing{}
    case _ _:
      Known.either{}

# The walk
# --------

def Exp.is_k(e: Sh.Exp, +x: U32) -> Bool:
  match e:
    case Sh.Exp.k{y}:
      U32.is_eq(y, x)
    case _:
      False{}

def Exp.num(e: Sh.Exp) -> Maybe<&2, U32>:
  match e:
    case Sh.Exp.k{y}:
      Some{y}
    case _:
      None{}

def Bin.is_ne(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.ne{}:
      True{}
    case _:
      False{}

# the word 0 of the arrays
def Exp.is_first(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{b, i}:
      U32.is_eq(b, 2) && Exp.is_k(i, 0)
    case _:
      False{}

# whether e asks if that word is not 0
def Exp.asks(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.op{o, x, y}:
      Bin.is_ne(o) && (Exp.is_first(x) && Exp.is_k(y, 0))
    case _:
      False{}

def Num.apart(x: Maybe<&2, U32>, y: Maybe<&2, U32>) -> Bool:
  match x y:
    case Some{a} Some{b}:
      U32.is_ne(a, b)
    case _ _:
      False{}

# a test that always holds
def Exp.holds(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{x}:
      U32.is_ne(x, 0)
    case Sh.Exp.op{o, x, y}:
      Bin.is_ne(o) && Num.apart(Exp.num(x), Exp.num(y))
    case _:
      False{}

def Known.forgets(k: Known) -> Known:
  match k:
    case Known.none{}:
      Known.none{}
    case _:
      Known.nothing{}

# after a variable is set. is_flat: it is Flat; one: to 1; asks: to what the word says
def Known.set(is_flat: Bool, one: Bool, asks: Bool, k: Known) -> Known:
  match is_flat one asks:
    case False{} _ _:
      k
    case True{} True{} _:
      Known.some{}
    case True{} False{} True{}:
      Known.either{}
    case True{} False{} False{}:
      Known.forgets(k)

# after a word is written. arrays: it is one of the arrays; zero: 0 is written; first: into the word 0
def Known.put(arrays: Bool, zero: Bool, first: Bool, k: Known) -> Known:
  match arrays zero first k:
    case True{} _ _ Known.some{}:
      Known.some{}
    case True{} True{} True{} _:
      Known.none{}
    case True{} False{} _ _:
      Known.nothing{}
    case _ _ _ k0:
      k0

def After(c: Sh.Code, k: Known) -> Known:
  match c:
    case Sh.Code.end{}:
      k
    case Sh.Code.set{i, +e, d}:
      After(d, Known.set(U32.is_eq(i, G.Flat()), Exp.is_k(e, 1), Exp.asks(e), k))
    case Sh.Code.put{b, a, e, d}:
      After(d, Known.put(U32.is_eq(b, 2), Exp.is_k(e, 0), Exp.is_k(a, 0), k))
    case Sh.Code.if{t, +a, b, d}:
      +k0 = {k : Known}
      After(d, Bool.pick(Known, Exp.holds(t), After(a, k0), Join(After(a, k0), After(b, k0))))
    case Sh.Code.switch{_, cs, d}:
      After(d, After(cs, k))
    case Sh.Code.case{a, rest}:
      +k0 = {k : Known}
      Join(After(a, k0), After(rest, k0))

# What it says is right
# ---------------------

def join.l(a: Known, b: Known, +vs: Ro.Vs(), +bs: Mm.Buffers, h: Is(a, vs, bs)) -> Is(Join(a, b), vs, bs):
  match a b:
    case Known.some{} Known.some{}:
      h
    case Known.some{} Known.none{}:
      Inl{h}
    case Known.some{} Known.either{}:
      Inl{h}
    case Known.some{} Known.nothing{}:
      Unit{}
    case Known.none{} Known.some{}:
      Inr{h}
    case Known.none{} Known.none{}:
      h
    case Known.none{} Known.either{}:
      Inr{h}
    case Known.none{} Known.nothing{}:
      Unit{}
    case Known.either{} Known.some{}:
      h
    case Known.either{} Known.none{}:
      h
    case Known.either{} Known.either{}:
      h
    case Known.either{} Known.nothing{}:
      Unit{}
    case Known.nothing{} Known.some{}:
      Unit{}
    case Known.nothing{} Known.none{}:
      Unit{}
    case Known.nothing{} Known.either{}:
      Unit{}
    case Known.nothing{} Known.nothing{}:
      Unit{}

def join.r(a: Known, b: Known, +vs: Ro.Vs(), +bs: Mm.Buffers, h: Is(b, vs, bs)) -> Is(Join(a, b), vs, bs):
  match a b:
    case Known.some{} Known.some{}:
      h
    case Known.some{} Known.none{}:
      Inr{h}
    case Known.some{} Known.either{}:
      h
    case Known.some{} Known.nothing{}:
      Unit{}
    case Known.none{} Known.some{}:
      Inl{h}
    case Known.none{} Known.none{}:
      h
    case Known.none{} Known.either{}:
      h
    case Known.none{} Known.nothing{}:
      Unit{}
    case Known.either{} Known.some{}:
      Inl{h}
    case Known.either{} Known.none{}:
      Inr{h}
    case Known.either{} Known.either{}:
      h
    case Known.either{} Known.nothing{}:
      Unit{}
    case Known.nothing{} Known.some{}:
      Unit{}
    case Known.nothing{} Known.none{}:
      Unit{}
    case Known.nothing{} Known.either{}:
      Unit{}
    case Known.nothing{} Known.nothing{}:
      Unit{}

# the same variable and the same word
def same(k: Known, +vs: Ro.Vs(), +us: Ro.Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, v: {Me.At(U32, us, G.Flat(), 0) == Me.At(U32, vs, G.Flat(), 0) : Maybe<&2, U32>}, w: {Me.Read(ds, 2, 0) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, h: Is(k, vs, bs)) -> Is(k, us, ds):
  match k h:
    case Known.some{} a:
      Equal.trans(Maybe<&2, U32>, Me.At(U32, us, G.Flat(), 0), Me.At(U32, vs, G.Flat(), 0), Some{1}, v, a)
    case Known.none{} a:
      Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 0), Me.Read(bs, 2, 0), Some{0}, w, a)
    case Known.either{} Inl{a}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.At(U32, us, G.Flat(), 0), Me.At(U32, vs, G.Flat(), 0), Some{1}, v, a)}
    case Known.either{} Inr{a}:
      Inr{Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 0), Me.Read(bs, 2, 0), Some{0}, w, a)}
    case Known.nothing{} _:
      Unit{}

def k.value(e: Sh.Exp, +y: U32, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +x: U32, o: {Exp.is_k(e, y) == True{} : Bool}, h: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> {x == y : U32}:
  match e:
    case Sh.Exp.k{+z}:
      Equal.trans(U32, x, z, y, Equal.sym(U32, z, x, K.some.inj(U32, z, x, h)), Q.eq.of(z, y, o))
    case Sh.Exp.var{_}:
      K.ff({x == y : U32}, o)
    case Sh.Exp.at{_, _}:
      K.ff({x == y : U32}, o)
    case Sh.Exp.op{_, _, _}:
      K.ff({x == y : U32}, o)
    case Sh.Exp.ones{_}:
      K.ff({x == y : U32}, o)
    case Sh.Exp.pick{_, _, _}:
      K.ff({x == y : U32}, o)
    case Sh.Exp.lane{}:
      K.ff({x == y : U32}, o)

def is_k(e: Sh.Exp, +y: U32, o: {Exp.is_k(e, y) == True{} : Bool}) -> {e == Sh.Exp.k{y} : Sh.Exp}:
  match e:
    case Sh.Exp.k{+z}:
      Equal.cong(U32, Sh.Exp, w => Sh.Exp.k{w}, z, y, Q.eq.of(z, y, o))
    case Sh.Exp.var{+i}:
      K.ff({Sh.Exp.var{i} == Sh.Exp.k{y} : Sh.Exp}, o)
    case Sh.Exp.at{+b, +i}:
      K.ff({Sh.Exp.at{b, i} == Sh.Exp.k{y} : Sh.Exp}, o)
    case Sh.Exp.op{+q, +a, +b}:
      K.ff({Sh.Exp.op{q, a, b} == Sh.Exp.k{y} : Sh.Exp}, o)
    case Sh.Exp.ones{+a}:
      K.ff({Sh.Exp.ones{a} == Sh.Exp.k{y} : Sh.Exp}, o)
    case Sh.Exp.pick{+a, +b, +c}:
      K.ff({Sh.Exp.pick{a, b, c} == Sh.Exp.k{y} : Sh.Exp}, o)
    case Sh.Exp.lane{}:
      K.ff({Sh.Exp.lane{} == Sh.Exp.k{y} : Sh.Exp}, o)

def is_ne(o: Sh.Bin, h: {Bin.is_ne(o) == True{} : Bool}) -> {o == Sh.Bin.ne{} : Sh.Bin}:
  match o:
    case Sh.Bin.add{}:
      K.ff({Sh.Bin.add{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.sub{}:
      K.ff({Sh.Bin.sub{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.mul{}:
      K.ff({Sh.Bin.mul{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.div{}:
      K.ff({Sh.Bin.div{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.mod{}:
      K.ff({Sh.Bin.mod{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.and{}:
      K.ff({Sh.Bin.and{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.or{}:
      K.ff({Sh.Bin.or{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.xor{}:
      K.ff({Sh.Bin.xor{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.shl{}:
      K.ff({Sh.Bin.shl{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.shr{}:
      K.ff({Sh.Bin.shr{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.eq{}:
      K.ff({Sh.Bin.eq{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.ne{}:
      {==}
    case Sh.Bin.lt{}:
      K.ff({Sh.Bin.lt{} == Sh.Bin.ne{} : Sh.Bin}, h)
    case Sh.Bin.ge{}:
      K.ff({Sh.Bin.ge{} == Sh.Bin.ne{} : Sh.Bin}, h)

def first.at(+b: U32, +i: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +o: {U32.is_eq(b, 2) && Exp.is_k(i, 0) == True{} : Bool}) -> {Me.Exp.eval(Sh.Exp.at{b, i}, n, vs, bs) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}:
  %Equal.sym(U32, b, 2, Q.eq.of(b, 2, K.and.l(U32.is_eq(b, 2), Exp.is_k(i, 0), o))) : {Me.Exp.eval(Sh.Exp.at{_, i}, n, vs, bs) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}
  %Equal.sym(Sh.Exp, i, Sh.Exp.k{0}, is_k(i, 0, K.and.r(U32.is_eq(b, 2), Exp.is_k(i, 0), o))) : {Me.Exp.eval(Sh.Exp.at{2, _}, n, vs, bs) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}
  {==}

def first(e: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +o: {Exp.is_first(e) == True{} : Bool}) -> {Me.Exp.eval(e, n, vs, bs) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}:
  match e:
    case Sh.Exp.at{+b, +i}:
      first.at(b, i, n, vs, bs, o)
    case Sh.Exp.var{+i}:
      K.ff({Me.Exp.eval(Sh.Exp.var{i}, n, vs, bs) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, o)
    case Sh.Exp.op{+q, +a, +b}:
      K.ff({Me.Exp.eval(Sh.Exp.op{q, a, b}, n, vs, bs) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, o)
    case Sh.Exp.ones{+a}:
      K.ff({Me.Exp.eval(Sh.Exp.ones{a}, n, vs, bs) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, o)
    case Sh.Exp.pick{+a, +b, +c}:
      K.ff({Me.Exp.eval(Sh.Exp.pick{a, b, c}, n, vs, bs) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, o)
    case Sh.Exp.lane{}:
      K.ff({Me.Exp.eval(Sh.Exp.lane{}, n, vs, bs) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, o)
    case Sh.Exp.k{+z}:
      K.ff({Me.Exp.eval(Sh.Exp.k{z}, n, vs, bs) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, o)

def not.false(b: Bool, e: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft(({False{} == True{} : Bool}), e)

def bit.zero(b: Bool, +y: U32, +x: U32, +e: {U32.is_ne(y, 0) == b : Bool}, h: {Some{Me.Bit(U32.is_ne(y, 0))} == Some{x} : Maybe<&2, U32>}) -> Gc.Alt({x == 1 : U32}, {y == 0 : U32}):
  match b:
    case True{}:
      Inl{Equal.sym(U32, 1, x, (%e : {Me.Bit(_) == x : U32}; K.some.inj(U32, Me.Bit(U32.is_ne(y, 0)), x, h)))}
    case False{}:
      Inr{Q.eq.of(y, 0, not.false(U32.is_eq(y, 0), e))}

def answer(+y: U32, +x: U32, h: Gc.Alt({x == 1 : U32}, {y == 0 : U32})) -> Gc.Alt({x == 1 : U32}, {Some{y} == Some{0} : Maybe<&2, U32>}):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, 0, e)}

# the answer to the question
def asks.read(m: Maybe<&2, U32>, +x: U32, h: {Maybe.bind(&2, U32, U32, m, y => Some{Me.Bit(U32.is_ne(y, 0))}) == Some{x} : Maybe<&2, U32>}) -> Gc.Alt({x == 1 : U32}, {m == Some{0} : Maybe<&2, U32>}):
  match m:
    case None{}:
      K.none.some(U32, Gc.Alt({x == 1 : U32}, {None{} == Some{0} : Maybe<&2, U32>}), x, h)
    case Some{+y}:
      answer(y, x, bit.zero(U32.is_ne(y, 0), y, x, {==}, h))

def asks.op(+q: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +x: U32, +o: {Bin.is_ne(q) && (Exp.is_first(a) && Exp.is_k(b, 0)) == True{} : Bool}, h: {Me.Exp.eval(Sh.Exp.op{q, a, b}, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> Gc.Alt({x == 1 : U32}, Zero(bs)):
  +o2 = K.and.r(Bin.is_ne(q), Exp.is_first(a) && Exp.is_k(b, 0), o)
  asks.read(Me.Read(bs, 2, 0), x, (%first(a, n, vs, bs, K.and.l(Exp.is_first(a), Exp.is_k(b, 0), o2)) : {Maybe.bind(&2, U32, U32, _, y => Some{Me.Bit(U32.is_ne(y, 0))}) == Some{x} : Maybe<&2, U32>};
    %is_k(b, 0, K.and.r(Exp.is_first(a), Exp.is_k(b, 0), o2)) : {Me.Exp.eval(Sh.Exp.op{Sh.Bin.ne{}, a, _}, n, vs, bs) == Some{x} : Maybe<&2, U32>};
    %is_ne(q, K.and.l(Bin.is_ne(q), Exp.is_first(a) && Exp.is_k(b, 0), o)) : {Me.Exp.eval(Sh.Exp.op{_, a, b}, n, vs, bs) == Some{x} : Maybe<&2, U32>}; h))

def asks(e: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +x: U32, o: {Exp.asks(e) == True{} : Bool}, h: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> Gc.Alt({x == 1 : U32}, Zero(bs)):
  match e:
    case Sh.Exp.op{+q, +a, +b}:
      asks.op(q, a, b, n, vs, bs, x, o, h)
    case Sh.Exp.var{+i}:
      K.ff(Gc.Alt({x == 1 : U32}, Zero(bs)), o)
    case Sh.Exp.at{+b, +i}:
      K.ff(Gc.Alt({x == 1 : U32}, Zero(bs)), o)
    case Sh.Exp.ones{+a}:
      K.ff(Gc.Alt({x == 1 : U32}, Zero(bs)), o)
    case Sh.Exp.pick{+a, +b, +c}:
      K.ff(Gc.Alt({x == 1 : U32}, Zero(bs)), o)
    case Sh.Exp.lane{}:
      K.ff(Gc.Alt({x == 1 : U32}, Zero(bs)), o)
    case Sh.Exp.k{+z}:
      K.ff(Gc.Alt({x == 1 : U32}, Zero(bs)), o)

def holds.op(m: Maybe<&2, U32>, k: Maybe<&2, U32>, +a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +x: U32, o: {Num.apart(m, k) == True{} : Bool}, f: @+y: U32 -> {m == Some{y} : Maybe<&2, U32>} -> {a == Some{y} : Maybe<&2, U32>}, g: @+y: U32 -> {k == Some{y} : Maybe<&2, U32>} -> {b == Some{y} : Maybe<&2, U32>},
  h: {Maybe.bind(&2, U32, U32, a, +y => Maybe.bind(&2, U32, U32, b, z => Some{Me.Bit(U32.is_ne(y, z))})) == Some{x} : Maybe<&2, U32>}) -> {U32.is_ne(x, 0) == True{} : Bool}:
  match m k:
    case Some{+y} Some{+z}:
      %K.some.inj(U32, Me.Bit(U32.is_ne(y, z)), x, (%g(z)({==}) : {Maybe.bind(&2, U32, U32, Some{y}, +y => Maybe.bind(&2, U32, U32, _, z => Some{Me.Bit(U32.is_ne(y, z))})) == Some{x} : Maybe<&2, U32>};
        %f(y)({==}) : {Maybe.bind(&2, U32, U32, _, +y => Maybe.bind(&2, U32, U32, b, z => Some{Me.Bit(U32.is_ne(y, z))})) == Some{x} : Maybe<&2, U32>}; h)) : {U32.is_ne(_, 0) == True{} : Bool}
      %Equal.sym(Bool, U32.is_ne(y, z), True{}, o) : {U32.is_ne(Me.Bit(_), 0) == True{} : Bool}
      {==}
    case Some{_} None{}:
      K.ff({U32.is_ne(x, 0) == True{} : Bool}, o)
    case None{} _:
      K.ff({U32.is_ne(x, 0) == True{} : Bool}, o)

def num(e: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +y: U32, h: {Exp.num(e) == Some{y} : Maybe<&2, U32>}) -> {Me.Exp.eval(e, n, vs, bs) == Some{y} : Maybe<&2, U32>}:
  match e:
    case Sh.Exp.k{+z}:
      h
    case Sh.Exp.var{+i}:
      K.none.some(U32, ({Me.Exp.eval(Sh.Exp.var{i}, n, vs, bs) == Some{y} : Maybe<&2, U32>}), y, h)
    case Sh.Exp.at{+b, +i}:
      K.none.some(U32, ({Me.Exp.eval(Sh.Exp.at{b, i}, n, vs, bs) == Some{y} : Maybe<&2, U32>}), y, h)
    case Sh.Exp.op{+q, +a, +b}:
      K.none.some(U32, ({Me.Exp.eval(Sh.Exp.op{q, a, b}, n, vs, bs) == Some{y} : Maybe<&2, U32>}), y, h)
    case Sh.Exp.ones{+a}:
      K.none.some(U32, ({Me.Exp.eval(Sh.Exp.ones{a}, n, vs, bs) == Some{y} : Maybe<&2, U32>}), y, h)
    case Sh.Exp.pick{+a, +b, +c}:
      K.none.some(U32, ({Me.Exp.eval(Sh.Exp.pick{a, b, c}, n, vs, bs) == Some{y} : Maybe<&2, U32>}), y, h)
    case Sh.Exp.lane{}:
      K.none.some(U32, ({Me.Exp.eval(Sh.Exp.lane{}, n, vs, bs) == Some{y} : Maybe<&2, U32>}), y, h)

def holds(e: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +x: U32, +o: {Exp.holds(e) == True{} : Bool}, h: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> {U32.is_ne(x, 0) == True{} : Bool}:
  match e:
    case Sh.Exp.k{+z}:
      %K.some.inj(U32, z, x, h) : {U32.is_ne(_, 0) == True{} : Bool}
      o
    case Sh.Exp.op{+q, +a, +b}:
      holds.op(Exp.num(a), Exp.num(b), Me.Exp.eval(a, n, vs, bs), Me.Exp.eval(b, n, vs, bs), x, K.and.r(Bin.is_ne(q), Num.apart(Exp.num(a), Exp.num(b)), o), +y => e1 => num(a, n, vs, bs, y, e1), +y => e1 => num(b, n, vs, bs, y, e1),
        (%is_ne(q, K.and.l(Bin.is_ne(q), Num.apart(Exp.num(a), Exp.num(b)), o)) : {Me.Exp.eval(Sh.Exp.op{_, a, b}, n, vs, bs) == Some{x} : Maybe<&2, U32>}; h))
    case Sh.Exp.var{+i}:
      K.ff({U32.is_ne(x, 0) == True{} : Bool}, o)
    case Sh.Exp.at{+b, +i}:
      K.ff({U32.is_ne(x, 0) == True{} : Bool}, o)
    case Sh.Exp.ones{+a}:
      K.ff({U32.is_ne(x, 0) == True{} : Bool}, o)
    case Sh.Exp.pick{+a, +b, +c}:
      K.ff({U32.is_ne(x, 0) == True{} : Bool}, o)
    case Sh.Exp.lane{}:
      K.ff({U32.is_ne(x, 0) == True{} : Bool}, o)

# A variable is set, a word is written
# ------------------------------------

# a room of all variables has this one
def there(+vs: Ro.Vs(), r: L.Room(vs)) -> L.There(vs, G.Flat()):
  L.there(vs, G.Flat(), r, {==})

def now.one(+vs: Ro.Vs(), +bs: Mm.Buffers, +i: U32, +x: U32, ef: {U32.is_eq(i, G.Flat()) == True{} : Bool}, e: {x == 1 : U32}, +r: L.Room(vs)) -> Seen(Me.With(U32, vs, i, 0, x)):
  %Equal.sym(U32, i, G.Flat(), Q.eq.of(i, G.Flat(), ef)) : Seen(Me.With(U32, vs, _, 0, x))
  %Equal.sym(U32, x, 1, e) : Seen(Me.With(U32, vs, G.Flat(), 0, _))
  L.with.same(vs, G.Flat(), 0, 1, there(vs, r))

def now.asked(+vs: Ro.Vs(), +bs: Mm.Buffers, +i: U32, +x: U32, +ef: {U32.is_eq(i, G.Flat()) == True{} : Bool}, h: Gc.Alt({x == 1 : U32}, Zero(bs)), +r: L.Room(vs)) -> Gc.Alt(Seen(Me.With(U32, vs, i, 0, x)), Zero(bs)):
  match h:
    case Inl{e}:
      Inl{now.one(vs, bs, i, x, ef, e, r)}
    case Inr{z}:
      Inr{z}

def set.right(f: Bool, o: Bool, q: Bool, k: Known, +i: U32, +e: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +x: U32, +ef: {U32.is_eq(i, G.Flat()) == f : Bool}, +eo: {Exp.is_k(e, 1) == o : Bool}, +eq: {Exp.asks(e) == q : Bool}, +h: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, +r: L.Room(vs),
  p: Is(k, vs, bs)) -> Is(Known.set(f, o, q, k), Me.With(U32, vs, i, 0, x), bs):
  match f o q k:
    case False{} _ _ +k0:
      same(k0, vs, Me.With(U32, vs, i, 0, x), bs, bs, L.with.other(vs, i, G.Flat(), 0, x, ef), {==}, p)
    case True{} True{} _ _:
      now.one(vs, bs, i, x, ef, k.value(e, 1, n, vs, bs, x, eo, h), r)
    case True{} False{} True{} _:
      now.asked(vs, bs, i, x, ef, asks(e, n, vs, bs, x, eq, h), r)
    case True{} False{} False{} Known.none{}:
      p
    case True{} False{} False{} Known.some{}:
      Unit{}
    case True{} False{} False{} Known.either{}:
      Unit{}
    case True{} False{} False{} Known.nothing{}:
      Unit{}

def elsewhere(+b: U32, +j: U32, e: {U32.is_eq(b, 2) == False{} : Bool}) -> {W.Apart(b, j, 2, 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(2, b), False{}, Q.eq.sym(b, 2, False{}, e)) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(0, j))) == True{} : Bool}
  {==}

def wrote.zero(+b: U32, +a: Sh.Exp, +e: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +j: U32, +x: U32, +ds: Mm.Buffers, eq: {U32.is_eq(b, 2) == True{} : Bool}, ez: {Exp.is_k(e, 0) == True{} : Bool}, ef: {Exp.is_k(a, 0) == True{} : Bool},
  ha: {Me.Exp.eval(a, n, vs, bs) == Some{j} : Maybe<&2, U32>}, he: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, +w: {Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> Zero(ds):
  %Q.eq.of(b, 2, eq) : {Me.Read(ds, _, 0) == Some{0} : Maybe<&2, U32>}
  %k.value(a, 0, n, vs, bs, j, ef, ha) : {Me.Read(ds, b, _) == Some{0} : Maybe<&2, U32>}
  %k.value(e, 0, n, vs, bs, x, ez, he) : {Me.Read(ds, b, j) == Some{_} : Maybe<&2, U32>}
  W.there(bs, b, j, x, ds, w)

# a 0 written to another word, or to this one
def stays.at(c: Bool, +j: U32, +bs: Mm.Buffers, +ds: Mm.Buffers, +e: {U32.is_eq(0, j) == c : Bool}, +w: {Me.Write(bs, 2, j, 0) == Some{ds} : Maybe<&2, Mm.Buffers>}, p: Zero(bs)) -> Zero(ds):
  match c:
    case True{}:
      W.there(bs, 2, 0, 0, ds, (%Equal.sym(U32, 0, j, Q.eq.of(0, j, e)) : {Me.Write(bs, 2, _, 0) == Some{ds} : Maybe<&2, Mm.Buffers>}; w))
    case False{}:
      Equal.trans(Maybe<&2, U32>, Me.Read(ds, 2, 0), Me.Read(bs, 2, 0), Some{0}, W.other(bs, 2, j, 0, ds, 2, 0, w, (%Equal.sym(Bool, U32.is_eq(0, j), False{}, e) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}; {==})), p)

def stays.zero(+b: U32, +e: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +j: U32, +x: U32, +ds: Mm.Buffers, eq: {U32.is_eq(b, 2) == True{} : Bool}, ez: {Exp.is_k(e, 0) == True{} : Bool}, he: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>},
  +w: {Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}, p: Zero(bs)) -> Zero(ds):
  stays.at(U32.is_eq(0, j), j, bs, ds, {==}, (%Q.eq.of(b, 2, eq) : {Me.Write(bs, _, j, 0) == Some{ds} : Maybe<&2, Mm.Buffers>}; %k.value(e, 0, n, vs, bs, x, ez, he) : {Me.Write(bs, b, j, _) == Some{ds} : Maybe<&2, Mm.Buffers>}; w), p)

def either.zero(+b: U32, +e: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +j: U32, +x: U32, +ds: Mm.Buffers, +eq: {U32.is_eq(b, 2) == True{} : Bool}, +ez: {Exp.is_k(e, 0) == True{} : Bool}, +he: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>},
  +w: {Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}, p: Gc.Alt(Seen(vs), Zero(bs))) -> Gc.Alt(Seen(vs), Zero(ds)):
  match p:
    case Inl{s}:
      Inl{s}
    case Inr{z}:
      Inr{stays.zero(b, e, n, vs, bs, j, x, ds, eq, ez, he, w, z)}

def put.right(q: Bool, z: Bool, f: Bool, k: Known, +b: U32, +a: Sh.Exp, +e: Sh.Exp, +n: U32, +vs: Ro.Vs(), +bs: Mm.Buffers, +j: U32, +x: U32, +ds: Mm.Buffers, +eq: {U32.is_eq(b, 2) == q : Bool}, +ez: {Exp.is_k(e, 0) == z : Bool}, +ef: {Exp.is_k(a, 0) == f : Bool},
  +ha: {Me.Exp.eval(a, n, vs, bs) == Some{j} : Maybe<&2, U32>}, +he: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, +w: {Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}, p: Is(k, vs, bs)) -> Is(Known.put(q, z, f, k), vs, ds):
  match q z f k:
    case True{} _ _ Known.some{}:
      p
    case True{} True{} True{} Known.none{}:
      wrote.zero(b, a, e, n, vs, bs, j, x, ds, eq, ez, ef, ha, he, w)
    case True{} True{} True{} Known.either{}:
      wrote.zero(b, a, e, n, vs, bs, j, x, ds, eq, ez, ef, ha, he, w)
    case True{} True{} True{} Known.nothing{}:
      wrote.zero(b, a, e, n, vs, bs, j, x, ds, eq, ez, ef, ha, he, w)
    case True{} True{} False{} Known.none{}:
      stays.zero(b, e, n, vs, bs, j, x, ds, eq, ez, he, w, p)
    case True{} True{} False{} Known.either{}:
      either.zero(b, e, n, vs, bs, j, x, ds, eq, ez, he, w, p)
    case True{} True{} False{} Known.nothing{}:
      Unit{}
    case True{} False{} _ Known.none{}:
      Unit{}
    case True{} False{} _ Known.either{}:
      Unit{}
    case True{} False{} _ Known.nothing{}:
      Unit{}
    case False{} _ _ +k0:
      same(k0, vs, vs, bs, ds, {==}, W.other(bs, b, j, x, ds, 2, 0, w, elsewhere(b, j, eq)), p)

# The walk is right
# -----------------

def Vs() -> Data:
  Ro.Vs()

# what a code leads to, whatever is known before
def Leads(+c: Sh.Code, +n: U32, +k: U32, +i: U32, +ws: Vs(), +cs: Mm.Buffers) -> Type:
  @+q: Known -> @+us: Vs() -> @+ds: Mm.Buffers -> L.Room(us) -> Is(q, us, ds) -> Ro.Ran(c, n, k, i, us, ds, ws, cs) -> Is(After(c, q), ws, cs)

def set.on(+d: Sh.Code, +v: U32, +e: Sh.Exp, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), p: Is(q, vs, bs),
  s: Sigma<U32, x => {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>, next: Leads(d, n, k, i, ws, cs)) -> Is(After(Sh.Code.set{v, e, d}, q), ws, cs):
  match s:
    case (+x, (+h, g)):
      next(Known.set(U32.is_eq(v, G.Flat()), Exp.is_k(e, 1), Exp.asks(e), q))(Me.With(U32, vs, v, 0, x))(bs)(L.room.puts([L.Known{v, x}], vs, r))(set.right(U32.is_eq(v, G.Flat()), Exp.is_k(e, 1), Exp.asks(e), q, v, e, n, vs, bs, x, {==}, {==}, {==}, h, r, p))(g)

def put.last(+d: Sh.Code, +b: U32, +a: Sh.Exp, +e: Sh.Exp, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), p: Is(q, vs, bs), +j: U32, +x: U32, +ha: {Me.Exp.eval(a, n, vs, bs) == Some{j} : Maybe<&2, U32>}, +he: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>},
  s: Sigma<Mm.Buffers, ds => {Me.Write(bs, b, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & {Me.Code.run(d, n, k, i, vs, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>, next: Leads(d, n, k, i, ws, cs)) -> Is(After(Sh.Code.put{b, a, e, d}, q), ws, cs):
  match s:
    case (+ds, (+w, g)):
      next(Known.put(U32.is_eq(b, 2), Exp.is_k(e, 0), Exp.is_k(a, 0), q))(vs)(ds)(r)(put.right(U32.is_eq(b, 2), Exp.is_k(e, 0), Exp.is_k(a, 0), q, b, a, e, n, vs, bs, j, x, ds, {==}, {==}, {==}, ha, he, w, p))(g)

def put.value(+d: Sh.Code, +b: U32, +a: Sh.Exp, +e: Sh.Exp, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), p: Is(q, vs, bs), +j: U32, +ha: {Me.Exp.eval(a, n, vs, bs) == Some{j} : Maybe<&2, U32>},
  s: Sigma<U32, x => {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>, next: Leads(d, n, k, i, ws, cs)) -> Is(After(Sh.Code.put{b, a, e, d}, q), ws, cs):
  match s:
    case (+x, (+he, h)):
      put.last(d, b, a, e, q, n, k, i, vs, bs, ws, cs, r, p, j, x, ha, he, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds), Me.St{ws, cs}, h), next)

def put.on(+d: Sh.Code, +b: U32, +a: Sh.Exp, +e: Sh.Exp, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), p: Is(q, vs, bs),
  s: Sigma<U32, j => {Me.Exp.eval(a, n, vs, bs) == Some{j} : Maybe<&2, U32>} & {Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds))) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>, next: Leads(d, n, k, i, ws, cs)) -> Is(After(Sh.Code.put{b, a, e, d}, q), ws, cs):
  match s:
    case (+j, (+ha, h)):
      put.value(d, b, a, e, q, n, k, i, vs, bs, ws, cs, r, p, j, ha, Ro.bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds)), Me.St{ws, cs}, h), next)

# one of two parts ran. always: the test always holds, so it was the first one
def parts(always: Bool, one: Bool, +a: Sh.Code, +b: Sh.Code, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, e: Gc.Alt({always == False{} : Bool}, {one == True{} : Bool}), +r: L.Room(vs), +p: Is(q, vs, bs),
  h: {Bool.pick(Maybe<&2, Me.St>, one, Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, fa: Leads(a, n, k, i, us, ds), fb: Leads(b, n, k, i, us, ds)) ->
  K.P2(Is(Bool.pick(Known, always, After(a, q), Join(After(a, q), After(b, q))), us, ds), L.Room(us)):
  match always one e:
    case True{} True{} _:
      +g = {h : Ro.Ran(a, n, k, i, vs, bs, us, ds)}
      (fa(q)(vs)(bs)(r)(p)(g), Ro.room(a, n, k, i, vs, bs, us, ds, r, g))
    case True{} False{} Inl{x}:
      K.ft(K.P2(Is(After(a, q), us, ds), L.Room(us)), x)
    case True{} False{} Inr{x}:
      K.ff(K.P2(Is(After(a, q), us, ds), L.Room(us)), x)
    case False{} True{} _:
      +g = {h : Ro.Ran(a, n, k, i, vs, bs, us, ds)}
      (join.l(After(a, q), After(b, q), us, ds, fa(q)(vs)(bs)(r)(p)(g)), Ro.room(a, n, k, i, vs, bs, us, ds, r, g))
    case False{} False{} _:
      +g = {h : Ro.Ran(b, n, k, i, vs, bs, us, ds)}
      (join.r(After(a, q), After(b, q), us, ds, fb(q)(vs)(bs)(r)(p)(g)), Ro.room(b, n, k, i, vs, bs, us, ds, r, g))

def then.on(+d: Sh.Code, +m: Known, +n: U32, +k: U32, +i: U32, +us: Vs(), +ds: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, x: K.P2(Is(m, us, ds), L.Room(us)), h: Ro.Ran(d, n, k, i, us, ds, ws, cs), next: Leads(d, n, k, i, ws, cs)) -> Is(After(d, m), ws, cs):
  match x:
    case (+p, +r):
      next(m)(us)(ds)(r)(p)(h)

def always.of(b: Bool, +t: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, e: {Exp.holds(t) == b : Bool}, h: {Me.Exp.eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> Gc.Alt({b == False{} : Bool}, {U32.is_ne(x, 0) == True{} : Bool}):
  match b:
    case True{}:
      Inr{holds(t, n, vs, bs, x, e, h)}
    case False{}:
      Inl{{==}}

# the two parts of a test, whatever they end with
def Parts(+c: Sh.Code, +n: U32, +k: U32, +i: U32) -> Type:
  @+us: Vs() -> @+ds: Mm.Buffers -> Leads(c, n, k, i, us, ds)

def if.last(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), +p: Is(q, vs, bs), +x: U32, +ht: {Me.Exp.eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>},
  s: Sigma<Vs(), us => Sigma<Mm.Buffers, ds => {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {Me.Code.run(d, n, k, i, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>>,
  fa: Parts(a, n, k, i), fb: Parts(b, n, k, i), next: Leads(d, n, k, i, ws, cs)) -> Is(After(Sh.Code.if{t, a, b, d}, q), ws, cs):
  match s:
    case (+us, (+ds, (+h, g))):
      then.on(d, Bool.pick(Known, Exp.holds(t), After(a, q), Join(After(a, q), After(b, q))), n, k, i, us, ds, ws, cs,
        parts(Exp.holds(t), U32.is_ne(x, 0), a, b, q, n, k, i, vs, bs, us, ds, always.of(Exp.holds(t), t, n, vs, bs, x, {==}, ht), r, p, h, fa(us)(ds), fb(us)(ds)), g, next)

def if.on(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), +p: Is(q, vs, bs),
  s: Sigma<U32, x => {Me.Exp.eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => ds => Me.Code.run(d, n, k, i, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>,
  fa: Parts(a, n, k, i), fb: Parts(b, n, k, i), next: Leads(d, n, k, i, ws, cs)) -> Is(After(Sh.Code.if{t, a, b, d}, q), ws, cs):
  match s:
    case (+x, (+ht, h)):
      if.last(t, a, b, d, q, n, k, i, vs, bs, ws, cs, r, p, x, ht, Ro.then.split(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => ds => Me.Code.run(d, n, k, i, us, ds), Me.St{ws, cs}, h), fa, fb, next)

def cases.last(+c: Sh.Code, +d: Sh.Code, +e: Sh.Exp, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), +p: Is(q, vs, bs), +x: U32,
  s: Sigma<Vs(), us => Sigma<Mm.Buffers, ds => {Me.Code.run(c, n, x, 0, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {Me.Code.run(d, n, k, i, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>>, fc: Parts(c, n, x, 0), next: Leads(d, n, k, i, ws, cs)) -> Is(After(Sh.Code.switch{e, c, d}, q), ws, cs):
  match s:
    case (+us, (+ds, (+h, g))):
      then.on(d, After(c, q), n, k, i, us, ds, ws, cs, (fc(us)(ds)(q)(vs)(bs)(r)(p)(h), Ro.room(c, n, x, 0, vs, bs, us, ds, r, h)), g, next)

def cases.on(+c: Sh.Code, +d: Sh.Code, +e: Sh.Exp, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), +p: Is(q, vs, bs),
  s: Sigma<U32, x => {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Me.St.then(Me.Code.run(c, n, x, 0, vs, bs), us => ds => Me.Code.run(d, n, k, i, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>, fc: @+x: U32 -> Parts(c, n, x, 0), next: Leads(d, n, k, i, ws, cs)) -> Is(After(Sh.Code.switch{e, c, d}, q), ws, cs):
  match s:
    case (+x, (_, h)):
      cases.last(c, d, e, q, n, k, i, vs, bs, ws, cs, r, p, x, Ro.then.split(Me.Code.run(c, n, x, 0, vs, bs), us => ds => Me.Code.run(d, n, k, i, us, ds), Me.St{ws, cs}, h), fc(x), next)

def case.on(b: Bool, +a: Sh.Code, +d: Sh.Code, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), +p: Is(q, vs, bs),
  h: {Bool.pick(Maybe<&2, Me.St>, b, Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(d, n, k, U32.inc(i), vs, bs)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, fa: Leads(a, n, k, i, ws, cs), fd: Leads(d, n, k, U32.inc(i), ws, cs)) -> Is(Join(After(a, q), After(d, q)), ws, cs):
  match b:
    case True{}:
      join.l(After(a, q), After(d, q), ws, cs, fa(q)(vs)(bs)(r)(p)(h))
    case False{}:
      join.r(After(a, q), After(d, q), ws, cs, fd(q)(vs)(bs)(r)(p)(h))

# LAW: what is known after a code is right after each run of it
def after(c: Sh.Code, +q: Known, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), +p: Is(q, vs, bs), h: Ro.Ran(c, n, k, i, vs, bs, ws, cs)) -> Is(After(c, q), ws, cs):
  match c:
    case Sh.Code.end{}:
      +e = K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h)
      %Equal.cong(Me.St, Vs(), s => Ro.St.vars(s), Me.St{vs, bs}, Me.St{ws, cs}, e) : Is(q, _, cs)
      %Equal.cong(Me.St, Mm.Buffers, s => Sp.St.buffers(s), Me.St{vs, bs}, Me.St{ws, cs}, e) : Is(q, vs, _)
      p
    case Sh.Code.set{+v, +e, +d}:
      set.on(d, v, e, q, n, k, i, vs, bs, ws, cs, r, p, Ro.bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), bs), Me.St{ws, cs}, h), +m => +us => +ds => +r1 => +p1 => g => after(d, m, n, k, i, us, ds, ws, cs, r1, p1, g))
    case Sh.Code.put{+b, +a, +e, +d}:
      put.on(d, b, a, e, q, n, k, i, vs, bs, ws, cs, r, p, Ro.bind.split(U32, Me.St, Me.Exp.eval(a, n, vs, bs), j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds))), Me.St{ws, cs}, h),
        +m => +us => +ds => +r1 => +p1 => g => after(d, m, n, k, i, us, ds, ws, cs, r1, p1, g))
    case Sh.Code.if{+t, +a, +b, +d}:
      if.on(t, a, b, d, q, n, k, i, vs, bs, ws, cs, r, p, Ro.bind.split(U32, Me.St, Me.Exp.eval(t, n, vs, bs), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => ds => Me.Code.run(d, n, k, i, us, ds)), Me.St{ws, cs}, h),
        +xs => +ys => +m => +us => +ds => +r1 => +p1 => g => after(a, m, n, k, i, us, ds, xs, ys, r1, p1, g), +xs => +ys => +m => +us => +ds => +r1 => +p1 => g => after(b, m, n, k, i, us, ds, xs, ys, r1, p1, g), +m => +us => +ds => +r1 => +p1 => g => after(d, m, n, k, i, us, ds, ws, cs, r1, p1, g))
    case Sh.Code.switch{+e, +c0, +d}:
      cases.on(c0, d, e, q, n, k, i, vs, bs, ws, cs, r, p, Ro.bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Me.St.then(Me.Code.run(c0, n, x, 0, vs, bs), us => ds => Me.Code.run(d, n, k, i, us, ds)), Me.St{ws, cs}, h),
        +x => +xs => +ys => +m => +us => +ds => +r1 => +p1 => g => after(c0, m, n, x, 0, us, ds, xs, ys, r1, p1, g), +m => +us => +ds => +r1 => +p1 => g => after(d, m, n, k, i, us, ds, ws, cs, r1, p1, g))
    case Sh.Code.case{+a, +d}:
      case.on(U32.is_eq(i, k), a, d, q, n, k, i, vs, bs, ws, cs, r, p, h, +m => +us => +ds => +r1 => +p1 => g => after(a, m, n, k, i, us, ds, ws, cs, r1, p1, g), +m => +us => +ds => +r1 => +p1 => g => after(d, m, n, k, U32.inc(i), us, ds, ws, cs, r1, p1, g))

# The turn of a lane
# ------------------

# the walk over the turn: what is known when it starts is known at its end
def turn.walk() -> {After(G.Group.turn(), Known.either{}) == Known.either{} : Known}:
  {==}

# the question at the start of a dispatch
def asked.walk(+k: Known, +d: Sh.Code) -> {After(Ma.Let(G.Flat(), Ma.Ne(Sh.Exp.at{2, G.K(0)}, G.K(0)), d), k) == After(d, Known.either{}) : Known}:
  {==}

# LAW: a turn keeps it: the first lane has seen that there are arrays, or there are none
def turn(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), +p: Is(Known.either{}, vs, bs), h: Ro.Ran(G.Group.turn(), n, 0, 0, vs, bs, ws, cs)) -> Is(Known.either{}, ws, cs):
  %turn.walk() : Is(_, ws, cs)
  after(G.Group.turn(), Known.either{}, n, 0, 0, vs, bs, ws, cs, r, p, h)

# LAW: so where the variable is 0, there is no array
def none.seen(+vs: Vs(), +bs: Mm.Buffers, p: Is(Known.either{}, vs, bs), +z: {Me.At(U32, vs, G.Flat(), 0) == Some{0} : Maybe<&2, U32>}) -> Zero(bs):
  match p:
    case Inl{s}:
      K.ff(Zero(bs), Equal.cong(U32, Bool, x => U32.is_eq(x, 1), 0, 1, K.some.inj(U32, 0, 1, Equal.trans(Maybe<&2, U32>, Some{0}, Me.At(U32, vs, G.Flat(), 0), Some{1}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Flat(), 0), Some{0}, z), s))))
    case Inr{e}:
      e
