# The collector in bulk: Slide.turn
# =================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as Hf
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as Gr
import ./run.bend as R
import ./tail.bend as T
import ./operand.bend as O
import ./words.bend as Wd
import ./writes.bend as Wr
import ./bulk_spec.bend as B

# Variables
# ---------

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def W(vs: Vs(), +i: U32, +x: U32) -> Vs():
  Me.With(U32, vs, i, 0, x)

def same.if(z: Bool, +y: U32, +rest: Vs(), +i: U32, +j: U32, +x: U32, +a: U32, +q: {U32.is_eq(j, i) == z : Bool}, e: {Bool.pick(Mu(), z, Some{y}, Me.At(U32, rest, i, U32.inc(j))) == Some{a} : Mu()},
  ih: @e: {Me.At(U32, rest, i, U32.inc(j)) == Some{a} : Mu()} -> {Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j)) == Some{x} : Mu()}) -> {Me.At(U32, Bool.pick(Vs(), z, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), i, j) == Some{x} : Mu()}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, i), True{}, q) : {Bool.pick(Mu(), _, Some{x}, Me.At(U32, rest, i, U32.inc(j))) == Some{x} : Mu()}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, q) : {Bool.pick(Mu(), _, Some{y}, Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j))) == Some{x} : Mu()}
      ih(e)

# a variable that is there has the value that it gets
def with.same(vs: Vs(), +i: U32, +j: U32, +x: U32, +a: U32, +e: {Me.At(U32, vs, i, j) == Some{a} : Mu()}) -> {Me.At(U32, Me.With(U32, vs, i, j, x), i, j) == Some{x} : Mu()}:
  match vs:
    case Nil{}:
      K.none.some(U32, {None{} == Some{x} : Mu()}, a, e)
    case Con{+y, +rest}:
      same.if(U32.is_eq(j, i), y, rest, i, j, x, a, {==}, e, e2 => with.same(rest, i, U32.inc(j), x, a, e2))

def other.if(z: Bool, +y: U32, +rest: Vs(), +i: U32, +k: U32, +j: U32, +x: U32, +q: {U32.is_eq(j, i) == z : Bool}, +n: {U32.is_eq(i, k) == False{} : Bool}, ih: {Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j)) == Me.At(U32, rest, k, U32.inc(j)) : Mu()}) ->
  {Me.At(U32, Bool.pick(Vs(), z, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), k, j) == Bool.pick(Mu(), U32.is_eq(j, k), Some{y}, Me.At(U32, rest, k, U32.inc(j))) : Mu()}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, k), False{}, (%Equal.sym(U32, j, i, Q.eq.of(j, i, q)) : {U32.is_eq(_, k) == False{} : Bool}; n)) : {Bool.pick(Mu(), _, Some{x}, Me.At(U32, rest, k, U32.inc(j))) == Bool.pick(Mu(), _, Some{y}, Me.At(U32, rest, k, U32.inc(j))) : Mu()}
      {==}
    case False{}:
      Equal.cong(Mu(), Mu(), r => Bool.pick(Mu(), U32.is_eq(j, k), Some{y}, r), Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j)), Me.At(U32, rest, k, U32.inc(j)), ih)

def with.other(vs: Vs(), +i: U32, +k: U32, +j: U32, +x: U32, +n: {U32.is_eq(i, k) == False{} : Bool}) -> {Me.At(U32, Me.With(U32, vs, i, j, x), k, j) == Me.At(U32, vs, k, j) : Mu()}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      other.if(U32.is_eq(j, i), y, rest, i, k, j, x, {==}, n, with.other(rest, i, k, U32.inc(j), x, n))

def twice.if(z: Bool, +y: U32, +rest: Vs(), +i: U32, +j: U32, +x: U32, +w: U32, +q: {U32.is_eq(j, i) == z : Bool}, ih: {Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j), w) == Me.With(U32, rest, i, U32.inc(j), w) : Vs()}) ->
  {Me.With(U32, Bool.pick(Vs(), z, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), i, j, w) == Bool.pick(Vs(), z, Con{w, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), w)}) : Vs()}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, i), True{}, q) : {Bool.pick(Vs(), _, Con{w, rest}, Con{x, Me.With(U32, rest, i, U32.inc(j), w)}) == Con{w, rest} : Vs()}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, q) : {Bool.pick(Vs(), _, Con{w, Me.With(U32, rest, i, U32.inc(j), x)}, Con{y, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j), w)}) == Con{y, Me.With(U32, rest, i, U32.inc(j), w)} : Vs()}
      Equal.cong(Vs(), Vs(), r => Con{y, r}, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j), w), Me.With(U32, rest, i, U32.inc(j), w), ih)

# the last value counts
def with.twice(vs: Vs(), +i: U32, +j: U32, +x: U32, +w: U32) -> {Me.With(U32, Me.With(U32, vs, i, j, x), i, j, w) == Me.With(U32, vs, i, j, w) : Vs()}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      twice.if(U32.is_eq(j, i), y, rest, i, j, x, w, {==}, with.twice(rest, i, U32.inc(j), x, w))

def comm.if(z: Bool, r: Bool, +y: U32, +rest: Vs(), +i: U32, +k: U32, +j: U32, +x: U32, +w: U32, +q: {U32.is_eq(j, i) == z : Bool}, +p: {U32.is_eq(j, k) == r : Bool}, +n: {U32.is_eq(i, k) == False{} : Bool},
  ih: {Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j), w) == Me.With(U32, Me.With(U32, rest, k, U32.inc(j), w), i, U32.inc(j), x) : Vs()}) ->
  {Me.With(U32, Bool.pick(Vs(), z, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), k, j, w) == Me.With(U32, Bool.pick(Vs(), r, Con{w, rest}, Con{y, Me.With(U32, rest, k, U32.inc(j), w)}), i, j, x) : Vs()}:
  match z r:
    case True{} True{}:
      K.ft({Me.With(U32, Con{x, rest}, k, j, w) == Me.With(U32, Con{w, rest}, i, j, x) : Vs()}, Equal.trans(Bool, True{}, U32.is_eq(i, k), False{}, (%Q.eq.of(j, i, q) : {True{} == U32.is_eq(_, k) : Bool}; Equal.sym(Bool, U32.is_eq(j, k), True{}, p)), n))
    case True{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, k), False{}, p) : {Bool.pick(Vs(), _, Con{w, rest}, Con{x, Me.With(U32, rest, k, U32.inc(j), w)}) == Me.With(U32, Con{y, Me.With(U32, rest, k, U32.inc(j), w)}, i, j, x) : Vs()}
      %Equal.sym(Bool, U32.is_eq(j, i), True{}, q) : {Con{x, Me.With(U32, rest, k, U32.inc(j), w)} == Bool.pick(Vs(), _, Con{x, Me.With(U32, rest, k, U32.inc(j), w)}, Con{y, Me.With(U32, Me.With(U32, rest, k, U32.inc(j), w), i, U32.inc(j), x)}) : Vs()}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, k), True{}, p) : {Bool.pick(Vs(), _, Con{w, Me.With(U32, rest, i, U32.inc(j), x)}, Con{y, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j), w)}) == Me.With(U32, Con{w, rest}, i, j, x) : Vs()}
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, q) : {Con{w, Me.With(U32, rest, i, U32.inc(j), x)} == Bool.pick(Vs(), _, Con{x, rest}, Con{w, Me.With(U32, rest, i, U32.inc(j), x)}) : Vs()}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, k), False{}, p) : {Bool.pick(Vs(), _, Con{w, Me.With(U32, rest, i, U32.inc(j), x)}, Con{y, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j), w)}) == Me.With(U32, Con{y, Me.With(U32, rest, k, U32.inc(j), w)}, i, j, x) : Vs()}
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, q) : {Con{y, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j), w)} == Bool.pick(Vs(), _, Con{x, Me.With(U32, rest, k, U32.inc(j), w)}, Con{y, Me.With(U32, Me.With(U32, rest, k, U32.inc(j), w), i, U32.inc(j), x)}) : Vs()}
      Equal.cong(Vs(), Vs(), a => Con{y, a}, Me.With(U32, Me.With(U32, rest, i, U32.inc(j), x), k, U32.inc(j), w), Me.With(U32, Me.With(U32, rest, k, U32.inc(j), w), i, U32.inc(j), x), ih)

def with.comm(vs: Vs(), +i: U32, +k: U32, +j: U32, +x: U32, +w: U32, +n: {U32.is_eq(i, k) == False{} : Bool}) -> {Me.With(U32, Me.With(U32, vs, i, j, x), k, j, w) == Me.With(U32, Me.With(U32, vs, k, j, w), i, j, x) : Vs()}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      comm.if(U32.is_eq(j, i), U32.is_eq(j, k), y, rest, i, k, j, x, w, {==}, {==}, n, with.comm(rest, i, k, U32.inc(j), x, w, n))

# What a turn does not change
# ---------------------------

# the variables of the list is are 0
def Mask(xs: Vs(), vs: Vs()) -> Vs():
  match xs:
    case Nil{}:
      vs
    case Con{+i, rest}:
      Mask(rest, W(vs, i, 0))

def Has(xs: Vs(), +i: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+j, rest}:
      Bool.or(U32.is_eq(i, j), Has(rest, i))

def mask.if(z: Bool, +j: U32, +rest: Vs(), +vs: Vs(), +i: U32, +x: U32, +q: {U32.is_eq(i, j) == z : Bool}, h: {Bool.or(z, Has(rest, i)) == True{} : Bool}, ih: @+us: Vs() -> @h: {Has(rest, i) == True{} : Bool} -> {Mask(rest, W(us, i, x)) == Mask(rest, us) : Vs()}) ->
  {Mask(rest, W(W(vs, i, x), j, 0)) == Mask(rest, W(vs, j, 0)) : Vs()}:
  match z:
    case True{}:
      %Q.eq.of(i, j, q) : {Mask(rest, W(W(vs, i, x), _, 0)) == Mask(rest, W(vs, _, 0)) : Vs()}
      Equal.cong(Vs(), Vs(), a => Mask(rest, a), W(W(vs, i, x), i, 0), W(vs, i, 0), with.twice(vs, i, 0, x, 0))
    case False{}:
      %Equal.sym(Vs(), W(W(vs, i, x), j, 0), W(W(vs, j, 0), i, x), with.comm(vs, i, j, 0, x, 0, q)) : {Mask(rest, _) == Mask(rest, W(vs, j, 0)) : Vs()}
      ih(W(vs, j, 0), h)

# a new value for one of them is not seen
def mask.with(xs: Vs(), +vs: Vs(), +i: U32, +x: U32, +h: {Has(xs, i) == True{} : Bool}) -> {Mask(xs, W(vs, i, x)) == Mask(xs, vs) : Vs()}:
  match xs:
    case Nil{}:
      K.ff({W(vs, i, x) == vs : Vs()}, h)
    case Con{+j, +rest}:
      mask.if(U32.is_eq(i, j), j, rest, vs, i, x, {==}, h, +us => h2 => mask.with(rest, us, i, x, h2))

# Runs
# ----

def v.other(+vs: Vs(), +i: U32, +k: U32, +x: U32, +a: U32, +n: {U32.is_eq(i, k) == False{} : Bool}, h: B.V(vs, k, a)) -> B.V(W(vs, i, x), k, a):
  Equal.trans(Mu(), Me.At(U32, W(vs, i, x), k, 0), Me.At(U32, vs, k, 0), Some{a}, with.other(vs, i, k, 0, x, n), h)

def V(i: U32) -> Sh.Exp:
  Ma.V(i)

def KL() -> U32:
  Gr.KL()

def KF() -> U32:
  Gr.KF()

def GL() -> U32:
  Gr.GL()

def GH() -> U32:
  Gr.GH()

# what is known of the variables between two steps
def Known(+vs0: Vs(), +vs: Vs(), +x: U32, +y: U32, +next: U32) -> Data:
  K.P2(K.P2(B.V(vs, KL(), x), B.V(vs, KF(), y)), K.P2(K.P2(Sigma<&2, &2, U32, g => B.V(vs, GL(), g)>, Sigma<&2, &2, U32, g => B.V(vs, GH(), g)>), K.P2(B.V(vs, Ma.Next(), next), {B.Slide.rest(vs) == B.Slide.rest(vs0) : Vs()})))

def rest.with(+vs: Vs(), +vs0: Vs(), +i: U32, +x: U32, +h: {Has([KL(), KF(), GL(), GH(), Ma.Next()], i) == True{} : Bool}, e: {B.Slide.rest(vs) == B.Slide.rest(vs0) : Vs()}) -> {B.Slide.rest(W(vs, i, x)) == B.Slide.rest(vs0) : Vs()}:
  Equal.trans(Vs(), Mask([KL(), KF(), GL(), GH(), Ma.Next()], W(vs, i, x)), Mask([KL(), KF(), GL(), GH(), Ma.Next()], vs), B.Slide.rest(vs0), mask.with([KL(), KF(), GL(), GH(), Ma.Next()], vs, i, x, h), e)

def right(+x: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{O.Right(x, 2n)} : Mu()}:
  Wd.shr(x, 2)

# the first word of the cell at the address e
def low.is(+b: U32, +e: Sh.Exp, +vs: Vs(), +m: Mm.Buffers, +a: U32, +l: U32, g: R.Is(e, vs, m, a), h: {Me.Read(m, b, O.Right(a, 2n)) == Some{l} : Mu()}) -> R.Is(Sh.Exp.at{b, Ma.Shr(e, 2)}, vs, m, l):
  R.at(b, Ma.Shr(e, 2), vs, m, O.Right(a, 2n), l, R.bin(Sh.Bin.shr{}, e, Ma.K(2), vs, m, a, 2, O.Right(a, 2n), g, {==}, right(a)), h)

def place.is(+e: Sh.Exp, +vs: Vs(), +m: Mm.Buffers, +a: U32, g: R.Is(e, vs, m, a)) -> R.Is(Ma.Shr(e, 2), vs, m, O.Right(a, 2n)):
  R.bin(Sh.Bin.shr{}, e, Ma.K(2), vs, m, a, 2, O.Right(a, 2n), g, {==}, right(a))

def place2.is(+e: Sh.Exp, +vs: Vs(), +m: Mm.Buffers, +a: U32, g: R.Is(e, vs, m, a)) -> R.Is(Ma.Add(Ma.Shr(e, 2), Ma.K(1)), vs, m, U32.add(O.Right(a, 2n), 1)):
  R.bin(Sh.Bin.add{}, Ma.Shr(e, 2), Ma.K(1), vs, m, O.Right(a, 2n), 1, U32.add(O.Right(a, 2n), 1), place.is(e, vs, m, a, g), {==}, {==})

def high.is(+b: U32, +e: Sh.Exp, +vs: Vs(), +m: Mm.Buffers, +a: U32, +l: U32, g: R.Is(e, vs, m, a), h: {Me.Read(m, b, U32.add(O.Right(a, 2n), 1)) == Some{l} : Mu()}) -> R.Is(Sh.Exp.at{b, Ma.Add(Ma.Shr(e, 2), Ma.K(1))}, vs, m, l):
  R.at(b, Ma.Add(Ma.Shr(e, 2), Ma.K(1)), vs, m, U32.add(O.Right(a, 2n), 1), l, place2.is(e, vs, m, a, g), h)

def reg.is(+i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32, h: {Me.Read(m, 0, i) == Some{x} : Mu()}) -> R.Is(Gr.Reg(i), vs, m, x):
  R.at(0, Ma.K(i), vs, m, i, x, {==}, h)

# Bulk.within
def within.is(+vs: Vs(), +m: Mm.Buffers, +el: Sh.Exp, +eh: Sh.Exp, +l: U32, +h: U32, +lo: U32, +hi: U32, a: B.V(vs, GL(), l), +b: B.V(vs, GH(), h), c: R.Is(el, vs, m, lo), d: R.Is(eh, vs, m, hi)) -> R.Is(Gr.Bulk.within(el, eh), vs, m, Me.Bit(B.Two.within(B.Two{l, h}, lo, hi))):
  +a1 = {a : B.V(vs, GL(), l)}
  +p = U32.is_ne(U32.and(h, 32), 0)
  +q = U32.is_ge(l, lo)
  +r = U32.is_lt(l, hi)
  R.bin(Sh.Bin.and{}, Ma.Ne(Ma.And(V(GH()), Ma.K(32)), Ma.K(0)), Ma.And(Ma.Ge(V(GL()), el), Ma.Lt(V(GL()), eh)), vs, m, Me.Bit(p), Me.Bit(Bool.and(q, r)), Me.Bit(Bool.and(p, Bool.and(q, r))),
    R.bin(Sh.Bin.ne{}, Ma.And(V(GH()), Ma.K(32)), Ma.K(0), vs, m, U32.and(h, 32), 0, Me.Bit(p), R.bin(Sh.Bin.and{}, V(GH()), Ma.K(32), vs, m, h, 32, U32.and(h, 32), b, {==}, {==}), {==}, {==}),
    R.bin(Sh.Bin.and{}, Ma.Ge(V(GL()), el), Ma.Lt(V(GL()), eh), vs, m, Me.Bit(q), Me.Bit(r), Me.Bit(Bool.and(q, r)),
      R.bin(Sh.Bin.ge{}, V(GL()), el, vs, m, l, lo, Me.Bit(q), a1, c, {==}), R.bin(Sh.Bin.lt{}, V(GL()), eh, vs, m, l, hi, Me.Bit(r), a1, d, {==}), R.some(U32.and(Me.Bit(q), Me.Bit(r)), Me.Bit(Bool.and(q, r)), Wd.bit.and(q, r))),
    R.some(U32.and(Me.Bit(p), Me.Bit(Bool.and(q, r))), Me.Bit(Bool.and(p, Bool.and(q, r))), Wd.bit.and(p, Bool.and(q, r))))

# The word of a step
# ------------------

def Span(z: Bool, +x: U32, +y: U32) -> U32:
  Me.Pick(Me.Bit(z), U32.sub(x, y), 0)

def down.if(z: Bool, +l: U32, +h: U32, +x: U32, +y: U32) -> {B.Two{U32.sub(l, Span(z, x, y)), h} == Bool.pick(B.Two, z, B.Two{U32.sub(l, U32.sub(x, y)), h}, B.Two{l, h}) : B.Two}:
  match z:
    case True{}:
      {==}
    case False{}:
      Equal.cong(U32, B.Two, a => B.Two{a, h}, U32.sub(l, 0), l, Hf.u32.sub.zero(l))

def down(+l: U32, +h: U32, +to: U32, +top: U32, +x: U32, +y: U32) -> {B.Two{U32.sub(l, Span(B.Two.within(B.Two{l, h}, to, top), x, y)), h} == B.Slide.moved(B.Two{l, h}, to, top, x, y) : B.Two}:
  down.if(B.Two.within(B.Two{l, h}, to, top), l, h, x, y)

# what a step finds
def Found(+m: Mm.Buffers, +x: U32, +l: U32, +h: U32) -> Data:
  K.P2({Me.Read(m, 1, O.Right(x, 2n)) == Some{l} : Mu()}, {Me.Read(m, 1, U32.add(O.Right(x, 2n), 1)) == Some{h} : Mu()})

def Regs(+m: Mm.Buffers, +to: U32, +top: U32) -> Data:
  K.P2({Me.Read(m, 0, 22) == Some{to} : Mu()}, {Me.Read(m, 0, 24) == Some{top} : Mu()})

# the variables after a step
def After(+vs: Vs(), +l: U32, +h: U32, +d: U32, +x: U32, +y: U32) -> Vs():
  W(W(W(W(W(vs, GL(), l), GH(), h), GL(), d), KL(), U32.add(x, 8)), KF(), U32.add(y, 8))

def known.after(+vs0: Vs(), +vs: Vs(), +x: U32, +y: U32, +next: U32, +l: U32, +h: U32, +d: U32, kn: Known(vs0, vs, x, y, next)) -> Known(vs0, After(vs, l, h, d, x, y), U32.add(x, 8), U32.add(y, 8), next):
  (k1, k2) = kn
  (+kl, +kf) = k1
  (k3, k4) = k2
  (k5, k6) = k3
  (+g1, +gl) = k5
  (+g2, +gh) = k6
  (+nx, +re) = k4
  +v1 = W(vs, GL(), l)
  +v2 = W(v1, GH(), h)
  +v3 = W(v2, GL(), d)
  +v4 = W(v3, KL(), U32.add(x, 8))
  +gl2 = {v.other(v1, GH(), GL(), h, l, {==}, with.same(vs, GL(), 0, l, g1, gl)) : B.V(v2, GL(), l)}
  +gl3 = {with.same(v2, GL(), 0, d, l, gl2) : B.V(v3, GL(), d)}
  +gh2 = {with.same(v1, GH(), 0, h, g2, v.other(vs, GL(), GH(), l, g2, {==}, gh)) : B.V(v2, GH(), h)}
  +kl3 = {v.other(v2, GL(), KL(), d, x, {==}, v.other(v1, GH(), KL(), h, x, {==}, v.other(vs, GL(), KL(), l, x, {==}, kl))) : B.V(v3, KL(), x)}
  +kf3 = {v.other(v2, GL(), KF(), d, y, {==}, v.other(v1, GH(), KF(), h, y, {==}, v.other(vs, GL(), KF(), l, y, {==}, kf))) : B.V(v3, KF(), y)}
  +nx3 = {v.other(v2, GL(), Ma.Next(), d, next, {==}, v.other(v1, GH(), Ma.Next(), h, next, {==}, v.other(vs, GL(), Ma.Next(), l, next, {==}, nx))) : B.V(v3, Ma.Next(), next)}
  +re3 = {rest.with(v2, vs0, GL(), d, {==}, rest.with(v1, vs0, GH(), h, {==}, rest.with(vs, vs0, GL(), l, {==}, re))) : {B.Slide.rest(v3) == B.Slide.rest(vs0) : Vs()}}
  ((v.other(v4, KF(), KL(), U32.add(y, 8), U32.add(x, 8), {==}, with.same(v3, KL(), 0, U32.add(x, 8), x, kl3)), with.same(v4, KF(), 0, U32.add(y, 8), y, v.other(v3, KL(), KF(), U32.add(x, 8), y, {==}, kf3))),
    (((d, v.other(v4, KF(), GL(), U32.add(y, 8), d, {==}, v.other(v3, KL(), GL(), U32.add(x, 8), d, {==}, gl3))),
      (h, v.other(v4, KF(), GH(), U32.add(y, 8), h, {==}, v.other(v3, KL(), GH(), U32.add(x, 8), h, {==}, v.other(v2, GL(), GH(), d, h, {==}, gh2))))),
    (v.other(v4, KF(), Ma.Next(), U32.add(y, 8), next, {==}, v.other(v3, KL(), Ma.Next(), U32.add(x, 8), next, {==}, nx3)), rest.with(v4, vs0, KF(), U32.add(y, 8), {==}, rest.with(v3, vs0, KL(), U32.add(x, 8), {==}, re3)))))

def Low(l: U32, z: Bool, +x: U32, +y: U32) -> U32:
  U32.sub(l, Span(z, x, y))

def Last.code() -> Sh.Code:
  Ma.Let(KL(), Ma.Add(V(KL()), Ma.K(8)), Ma.Let(KF(), Ma.Add(V(KF()), Ma.K(8)), Ma.End()))

def Sub.exp() -> Sh.Exp:
  Ma.Sub(V(GL()), Ma.Or0(Gr.Bulk.within(Gr.Reg(22), Gr.Reg(24)), Ma.Sub(V(KL()), V(KF()))))

def step.run(-P: R.End() -> Data, +vs0: Vs(), +vs: Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +x: U32, +y: U32, +next: U32, +l: U32, +h: U32, +to: U32, +top: U32, kn: Known(vs0, vs, x, y, next), fd: Found(m, x, l, h), rg: Regs(m, to, top),
  +mo: {U32.is_lt(x, top) == True{} : Bool}, +pu: {T.Puts(m, 1, O.Right(y, 2n), Low(l, B.Two.within(B.Two{l, h}, to, top), x, y), h) == Some{m2} : Maybe<&2, Mm.Buffers>},
  go: P(Some{Me.St{After(vs, l, h, Low(l, B.Two.within(B.Two{l, h}, to, top), x, y), x, y), m2}})) -> P(R.Run(Gr.Slide.step(), 0, 0, vs, m)):
  (k1, k2) = kn
  (+kl, +kf) = k1
  (k3, _) = k2
  (k5, k6) = k3
  (+g1, +gl) = k5
  (+g2, +gh) = k6
  (+f1, +f2) = fd
  (+r1, +r2) = rg
  +z = B.Two.within(B.Two{l, h}, to, top)
  +d = Low(l, z, x, y)
  +v1 = W(vs, GL(), l)
  +v2 = W(v1, GH(), h)
  +v3 = W(v2, GL(), d)
  +v4 = W(v3, KL(), U32.add(x, 8))
  +kl1 = {v.other(vs, GL(), KL(), l, x, {==}, kl) : B.V(v1, KL(), x)}
  +kl2 = {v.other(v1, GH(), KL(), h, x, {==}, kl1) : B.V(v2, KL(), x)}
  +kl3 = {v.other(v2, GL(), KL(), d, x, {==}, kl2) : B.V(v3, KL(), x)}
  +kf2 = {v.other(v1, GH(), KF(), h, y, {==}, v.other(vs, GL(), KF(), l, y, {==}, kf)) : B.V(v2, KF(), y)}
  +kf3 = {v.other(v2, GL(), KF(), d, y, {==}, kf2) : B.V(v3, KF(), y)}
  +gl2 = {v.other(v1, GH(), GL(), h, l, {==}, with.same(vs, GL(), 0, l, g1, gl)) : B.V(v2, GL(), l)}
  +gl3 = {with.same(v2, GL(), 0, d, l, gl2) : B.V(v3, GL(), d)}
  +gh2 = {with.same(v1, GH(), 0, h, g2, v.other(vs, GL(), GH(), l, g2, {==}, gh)) : B.V(v2, GH(), h)}
  +gh3 = {v.other(v2, GL(), GH(), d, h, {==}, gh2) : B.V(v3, GH(), h)}
  +puts = {Gr.Bulk.put(V(KF()), V(GL()), V(GH()), Last.code()) : Sh.Code}
  R.if.yes(P, Ma.Lt(V(KL()), Gr.Reg(24)), Ma.Let(GL(), Gr.Bulk.at(V(KL())), Ma.Let(GH(), Gr.Bulk.high(V(KL())), Ma.Let(GL(), Sub.exp(), puts))), Ma.End(), Ma.End(), 0, 0, vs, m, 1,
    R.bin(Sh.Bin.lt{}, V(KL()), Gr.Reg(24), vs, m, x, top, 1, kl, reg.is(24, vs, m, top, r2), R.some(Me.Bit(U32.is_lt(x, top)), 1, (%Equal.sym(Bool, U32.is_lt(x, top), True{}, mo) : {Me.Bit(_) == 1 : U32}; {==}))), {==},
    R.set(e => P(R.Then(e, Ma.End(), 0, 0)), GL(), Gr.Bulk.at(V(KL())), Ma.Let(GH(), Gr.Bulk.high(V(KL())), Ma.Let(GL(), Sub.exp(), puts)), 0, 0, vs, m, l, low.is(1, V(KL()), vs, m, x, l, kl, f1),
      R.set(e => P(R.Then(e, Ma.End(), 0, 0)), GH(), Gr.Bulk.high(V(KL())), Ma.Let(GL(), Sub.exp(), puts), 0, 0, v1, m, h, high.is(1, V(KL()), v1, m, x, h, kl1, f2),
        R.set(e => P(R.Then(e, Ma.End(), 0, 0)), GL(), Sub.exp(), puts, 0, 0, v2, m, d,
          R.bin(Sh.Bin.sub{}, V(GL()), Ma.Or0(Gr.Bulk.within(Gr.Reg(22), Gr.Reg(24)), Ma.Sub(V(KL()), V(KF()))), v2, m, l, Span(z, x, y), d, gl2,
            R.pick(Gr.Bulk.within(Gr.Reg(22), Gr.Reg(24)), Ma.Sub(V(KL()), V(KF())), Ma.K(0), v2, m, Me.Bit(z), U32.sub(x, y), 0, within.is(v2, m, Gr.Reg(22), Gr.Reg(24), l, h, to, top, gl2, gh2, reg.is(22, v2, m, to, r1), reg.is(24, v2, m, top, r2)),
              R.bin(Sh.Bin.sub{}, V(KL()), V(KF()), v2, m, x, y, U32.sub(x, y), kl2, kf2, {==}), {==}), {==}),
          T.puts(e => P(R.Then(e, Ma.End(), 0, 0)), 1, Ma.Shr(V(KF()), 2), V(GL()), Ma.Add(Ma.Shr(V(KF()), 2), Ma.K(1)), V(GH()), Last.code(), 0, 0, v3, m, O.Right(y, 2n), d, h, m2,
            place.is(V(KF()), v3, m, y, kf3), gl3, +c => place2.is(V(KF()), v3, c, y, kf3), +c => gh3, pu,
            R.set(e => P(R.Then(e, Ma.End(), 0, 0)), KL(), Ma.Add(V(KL()), Ma.K(8)), Ma.Let(KF(), Ma.Add(V(KF()), Ma.K(8)), Ma.End()), 0, 0, v3, m2, U32.add(x, 8), R.bin(Sh.Bin.add{}, V(KL()), Ma.K(8), v3, m2, x, 8, U32.add(x, 8), kl3, {==}, {==}),
              R.set(e => P(R.Then(e, Ma.End(), 0, 0)), KF(), Ma.Add(V(KF()), Ma.K(8)), Ma.End(), 0, 0, v4, m2, U32.add(y, 8),
                R.bin(Sh.Bin.add{}, V(KF()), Ma.K(8), v4, m2, y, 8, U32.add(y, 8), v.other(v3, KL(), KF(), U32.add(x, 8), y, {==}, kf3), {==}, {==}), go)))))))

# The steps of a turn
# -------------------

# past the end of the old space nothing changes
def step.stop(-P: R.End() -> Data, +vs: Vs(), +m: Mm.Buffers, +x: U32, +top: U32, kl: B.V(vs, KL(), x), r2: {Me.Read(m, 0, 24) == Some{top} : Mu()}, +mo: {U32.is_lt(x, top) == False{} : Bool}, go: P(Some{Me.St{vs, m}})) -> P(R.Run(Gr.Slide.step(), 0, 0, vs, m)):
  R.if.no(P, Ma.Lt(V(KL()), Gr.Reg(24)), Ma.Let(GL(), Gr.Bulk.at(V(KL())), Ma.Let(GH(), Gr.Bulk.high(V(KL())), Ma.Let(GL(), Sub.exp(), Gr.Bulk.put(V(KF()), V(GL()), V(GH()), Last.code())))), Ma.End(), Ma.End(), 0, 0, vs, m, 0,
    R.bin(Sh.Bin.lt{}, V(KL()), Gr.Reg(24), vs, m, x, top, 0, kl, reg.is(24, vs, m, top, r2), R.some(Me.Bit(U32.is_lt(x, top)), 0, (%Equal.sym(Bool, U32.is_lt(x, top), False{}, mo) : {Me.Bit(_) == 0 : U32}; {==}))), {==}, go)

# n steps
def Steps(n: Nat) -> Sh.Code:
  match n:
    case 0n:
      Ma.End()
    case 1n+p:
      Gr.Seq(Gr.Slide.step(), Steps(p))

def eight() -> {Gr.Each(~(_ => Gr.Slide.step()), 8n, 0) == Steps(8n) : Sh.Code}:
  {==}

# where n steps end
def Ends(+n: Nat, +vs0: Vs(), +vs: Vs(), +m: Mm.Buffers, +next: U32, s: B.Slide) -> Data:
  match s:
    case B.Slide{+m2, +x2, +y2}:
      Sigma<&2, &2, Vs(), +ws => K.P2({R.Run(Steps(n), 0, 0, vs, m) == Some{Me.St{ws, m2}} : R.End()}, Known(vs0, ws, x2, y2, next))>

# the first step, then the others
def seq(+n: Nat, +vs: Vs(), +m: Mm.Buffers, +us: Vs(), +m1: Mm.Buffers, +e: R.End(), h: {R.Run(Gr.Slide.step(), 0, 0, vs, m) == Some{Me.St{us, m1}} : R.End()}, g: {R.Run(Steps(n), 0, 0, us, m1) == e : R.End()}) -> {R.Run(Steps(1n+n), 0, 0, vs, m) == e : R.End()}:
  %Equal.sym(R.End(), R.Run(Gr.Slide.step(), 0, 0, vs, m), Some{Me.St{us, m1}}, h) : {R.Then(_, Steps(n), 0, 0) == e : R.End()}
  g

def ends.con(s: B.Slide, +n: Nat, +vs0: Vs(), +vs: Vs(), +m: Mm.Buffers, +us: Vs(), +m1: Mm.Buffers, +next: U32, +h: {R.Run(Gr.Slide.step(), 0, 0, vs, m) == Some{Me.St{us, m1}} : R.End()}, e: Ends(n, vs0, us, m1, next, s)) -> Ends(1n+n, vs0, vs, m, next, s):
  match s:
    case B.Slide{+m2, +x2, +y2}:
      (+ws, e1) = e
      (g, k) = e1
      (ws, (seq(n, vs, m, us, m1, Some{Me.St{ws, m2}}, h, g), k))

# the parts of a step of the function
def Parts(+m: Mm.Buffers, +x: U32, +y: U32, +to: U32, +top: U32, +r: B.Slide) -> Data:
  Sigma<&2, &2, U32, +l => Sigma<&2, &2, U32, +h => Sigma<&2, &2, Mm.Buffers, +n => K.P2(Found(m, x, l, h), K.P2({T.Puts(m, 1, O.Right(y, 2n), Low(l, B.Two.within(B.Two{l, h}, to, top), x, y), h) == Some{n} : Maybe<&2, Mm.Buffers>}, {B.Slide{n, U32.add(x, 8), U32.add(y, 8)} == r : B.Slide}))>>>

def parts.set(a: Maybe<&2, Mm.Buffers>, +m: Mm.Buffers, +x: U32, +y: U32, +to: U32, +top: U32, +r: B.Slide, +l: U32, +h: U32, +fd: Found(m, x, l, h), +q: {T.Puts(m, 1, O.Right(y, 2n), Low(l, B.Two.within(B.Two{l, h}, to, top), x, y), h) == a : Maybe<&2, Mm.Buffers>},
  e: {Maybe.map(&2, Mm.Buffers, B.Slide, n => B.Slide{n, U32.add(x, 8), U32.add(y, 8)}, a) == Some{r} : Maybe<&2, B.Slide>}) -> Parts(m, x, y, to, top, r):
  match a:
    case None{}:
      K.none.some(B.Slide, Parts(m, x, y, to, top, r), r, e)
    case Some{+n}:
      (l, (h, (n, (fd, (q, K.some.inj(B.Slide, B.Slide{n, U32.add(x, 8), U32.add(y, 8)}, r, e))))))

def Map.end(a: Maybe<&2, Mm.Buffers>, +x: U32, +y: U32) -> Maybe<&2, B.Slide>:
  Maybe.map(&2, Mm.Buffers, B.Slide, n => B.Slide{n, U32.add(x, 8), U32.add(y, 8)}, a)

def parts.get(a: Mu(), b: Mu(), +m: Mm.Buffers, +x: U32, +y: U32, +to: U32, +top: U32, +r: B.Slide, +p: {Me.Read(m, 1, O.Right(x, 2n)) == a : Mu()}, +q: {Me.Read(m, 1, U32.add(O.Right(x, 2n), 1)) == b : Mu()},
  e: {Maybe.bind(&2, B.Two, B.Slide, B.Two.of(a, b), +w => Map.end(B.Cell.set(m, y, B.Slide.moved(w, to, top, x, y)), x, y)) == Some{r} : Maybe<&2, B.Slide>}) -> Parts(m, x, y, to, top, r):
  match a b:
    case Some{+l} Some{+h}:
      parts.set(T.Puts(m, 1, O.Right(y, 2n), Low(l, B.Two.within(B.Two{l, h}, to, top), x, y), h), m, x, y, to, top, r, l, h, (p, q), {==},
        (%Equal.sym(B.Two, B.Two{Low(l, B.Two.within(B.Two{l, h}, to, top), x, y), h}, B.Slide.moved(B.Two{l, h}, to, top, x, y), down(l, h, to, top, x, y)) : {Map.end(B.Cell.set(m, y, _), x, y) == Some{r} : Maybe<&2, B.Slide>}; e))
    case Some{+l} None{}:
      K.none.some(B.Slide, Parts(m, x, y, to, top, r), r, e)
    case None{} Some{+h}:
      K.none.some(B.Slide, Parts(m, x, y, to, top, r), r, e)
    case None{} None{}:
      K.none.some(B.Slide, Parts(m, x, y, to, top, r), r, e)

def regs.after(+m: Mm.Buffers, +m1: Mm.Buffers, +i: U32, +l: U32, +h: U32, +to: U32, +top: U32, +p: {T.Puts(m, 1, i, l, h) == Some{m1} : Maybe<&2, Mm.Buffers>}, r: Regs(m, to, top)) -> Regs(m1, to, top):
  (r1, r2) = r
  (Equal.trans(Mu(), Me.Read(m1, 0, 22), Me.Read(m, 0, 22), Some{to}, Wr.puts.other(m, 1, i, l, h, m1, 0, 22, p, {==}, {==}), r1), Equal.trans(Mu(), Me.Read(m1, 0, 24), Me.Read(m, 0, 24), Some{top}, Wr.puts.other(m, 1, i, l, h, m1, 0, 24, p, {==}, {==}), r2))

def Next.steps(+n: Nat, +vs0: Vs(), +next: U32, +to: U32, +top: U32) -> Type:
  @+vs: Vs() -> @+m: Mm.Buffers -> @+x: U32 -> @+y: U32 -> @+s: B.Slide -> @kn: Known(vs0, vs, x, y, next) -> @rg: Regs(m, to, top) -> @e: {B.Slide.steps(n, B.Slide{m, x, y}, to, top) == Some{s} : Maybe<&2, B.Slide>} -> Ends(n, vs0, vs, m, next, s)

def go.parts(+n: Nat, +vs0: Vs(), +next: U32, +to: U32, +top: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32, +y: U32, +s: B.Slide, +r: B.Slide, +kn: Known(vs0, vs, x, y, next), +rg: Regs(m, to, top), +mo: {U32.is_lt(x, top) == True{} : Bool}, p: Parts(m, x, y, to, top, r),
  e: {B.Slide.steps(n, r, to, top) == Some{s} : Maybe<&2, B.Slide>}, ih: Next.steps(n, vs0, next, to, top)) -> Ends(1n+n, vs0, vs, m, next, s):
  (+l, p1) = p
  (+h, p2) = p1
  (+m1, p3) = p2
  (+fd, p4) = p3
  (+pu, q) = p4
  +d = Low(l, B.Two.within(B.Two{l, h}, to, top), x, y)
  +us = After(vs, l, h, d, x, y)
  ends.con(s, n, vs0, vs, m, us, m1, next, step.run(z => {z == Some{Me.St{us, m1}} : R.End()}, vs0, vs, m, m1, x, y, next, l, h, to, top, kn, fd, rg, mo, pu, {==}),
    ih(us, m1, U32.add(x, 8), U32.add(y, 8), s, known.after(vs0, vs, x, y, next, l, h, d, kn), regs.after(m, m1, O.Right(y, 2n), d, h, to, top, pu, rg), (%Equal.sym(B.Slide, B.Slide{m1, U32.add(x, 8), U32.add(y, 8)}, r, q) : {B.Slide.steps(n, _, to, top) == Some{s} : Maybe<&2, B.Slide>}; e)))

def go.step(a: Maybe<&2, B.Slide>, +n: Nat, +vs0: Vs(), +next: U32, +to: U32, +top: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32, +y: U32, +s: B.Slide, +kn: Known(vs0, vs, x, y, next), +rg: Regs(m, to, top), +mo: {U32.is_lt(x, top) == True{} : Bool}, +q: {B.Slide.step(B.Slide{m, x, y}, to, top) == a : Maybe<&2, B.Slide>},
  e: {Maybe.bind(&2, B.Slide, B.Slide, a, +r => B.Slide.steps(n, r, to, top)) == Some{s} : Maybe<&2, B.Slide>}, ih: Next.steps(n, vs0, next, to, top)) -> Ends(1n+n, vs0, vs, m, next, s):
  match a:
    case None{}:
      K.none.some(B.Slide, Ends(1n+n, vs0, vs, m, next, s), s, e)
    case Some{+r}:
      go.parts(n, vs0, next, to, top, vs, m, x, y, s, r, kn, rg, mo, parts.get(Me.Read(m, 1, O.Right(x, 2n)), Me.Read(m, 1, U32.add(O.Right(x, 2n), 1)), m, x, y, to, top, r, {==}, {==}, q), e, ih)

def first.kl(+vs0: Vs(), +vs: Vs(), +x: U32, +y: U32, +next: U32, kn: Known(vs0, vs, x, y, next)) -> B.V(vs, KL(), x):
  (k1, _) = kn
  (a, _) = k1
  a

def second.reg(+m: Mm.Buffers, +to: U32, +top: U32, r: Regs(m, to, top)) -> {Me.Read(m, 0, 24) == Some{top} : Mu()}:
  (_, a) = r
  a

def stop(n: Nat, +vs: Vs(), +m: Mm.Buffers, +x: U32, +top: U32, +kl: B.V(vs, KL(), x), +r2: {Me.Read(m, 0, 24) == Some{top} : Mu()}, +mo: {U32.is_lt(x, top) == False{} : Bool}) -> {R.Run(Steps(n), 0, 0, vs, m) == Some{Me.St{vs, m}} : R.End()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      seq(p, vs, m, vs, m, Some{Me.St{vs, m}}, step.stop(z => {z == Some{Me.St{vs, m}} : R.End()}, vs, m, x, top, kl, r2, mo, {==}), stop(p, vs, m, x, top, kl, r2, mo))

def go.if(z: Bool, +n: Nat, +vs0: Vs(), +next: U32, +to: U32, +top: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32, +y: U32, +s: B.Slide, +kn: Known(vs0, vs, x, y, next), +rg: Regs(m, to, top), +mo: {U32.is_lt(x, top) == z : Bool},
  e: {Bool.pick(Maybe<&2, B.Slide>, z, Maybe.bind(&2, B.Slide, B.Slide, B.Slide.step(B.Slide{m, x, y}, to, top), +r => B.Slide.steps(n, r, to, top)), Some{B.Slide{m, x, y}}) == Some{s} : Maybe<&2, B.Slide>}, ih: Next.steps(n, vs0, next, to, top)) -> Ends(1n+n, vs0, vs, m, next, s):
  match z:
    case True{}:
      go.step(B.Slide.step(B.Slide{m, x, y}, to, top), n, vs0, next, to, top, vs, m, x, y, s, kn, rg, mo, {==}, e, ih)
    case False{}:
      %K.some.inj(B.Slide, B.Slide{m, x, y}, s, e) : Ends(1n+n, vs0, vs, m, next, _)
      (vs, (stop(1n+n, vs, m, x, top, first.kl(vs0, vs, x, y, next, kn), second.reg(m, to, top, rg), mo), kn))

# n steps of the code are n steps of the function
def steps(n: Nat, +vs0: Vs(), +next: U32, +to: U32, +top: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32, +y: U32, +s: B.Slide, +kn: Known(vs0, vs, x, y, next), +rg: Regs(m, to, top), e: {B.Slide.steps(n, B.Slide{m, x, y}, to, top) == Some{s} : Maybe<&2, B.Slide>}) -> Ends(n, vs0, vs, m, next, s):
  match n:
    case 0n:
      %K.some.inj(B.Slide, B.Slide{m, x, y}, s, e) : Ends(0n, vs0, vs, m, next, _)
      (vs, ({==}, kn))
    case 1n+(+p):
      go.if(U32.is_lt(x, top), p, vs0, next, to, top, vs, m, x, y, s, kn, rg, {==}, e, +vs1 => +m1 => +x1 => +y1 => +s1 => kn1 => rg1 => e1 => steps(p, vs0, next, to, top, vs1, m1, x1, y1, s1, kn1, rg1, e1))

# A turn
# ------

def inc(n: Nat, +j: U32) -> U32:
  match n:
    case 0n:
      j
    case 1n+p:
      inc(p, U32.inc(j))

def Some.at(vs: Vs(), +i: U32, +j: U32) -> Data:
  Sigma<&2, &2, U32, +a => {Me.At(U32, vs, i, j) == Some{a} : Mu()}>

def there.if(z: Bool, +y: U32, +rest: Vs(), +i: U32, +j: U32, ih: Some.at(rest, i, U32.inc(j))) -> Sigma<&2, &2, U32, +a => {Bool.pick(Mu(), z, Some{y}, Me.At(U32, rest, i, U32.inc(j))) == Some{a} : Mu()}>:
  match z:
    case True{}:
      (y, {==})
    case False{}:
      ih

# a list of more than n variables has the one with the number n
def there(n: Nat, vs: Vs(), +j: U32, +h: {Nat.is_lt(n, List.length(&2, U32, vs)) == True{} : Bool}) -> Some.at(vs, inc(n, j), j):
  match n vs:
    case 0n Nil{}:
      K.ff(Some.at(Nil{}, j, j), h)
    case 0n Con{+y, +rest}:
      (y, (%Equal.sym(Bool, U32.is_eq(j, j), True{}, Q.eq.same(j)) : {Bool.pick(Mu(), _, Some{y}, Me.At(U32, rest, j, U32.inc(j))) == Some{y} : Mu()}; {==}))
    case 1n+(+p) Nil{}:
      K.ff(Some.at(Nil{}, inc(1n+p, j), j), h)
    case 1n+(+p) Con{+y, +rest}:
      there.if(U32.is_eq(j, inc(p, U32.inc(j))), y, rest, inc(p, U32.inc(j)), j, there(p, rest, U32.inc(j), h))

def var.at(+n: Nat, +vs: Vs(), +i: U32, e: {inc(n, 0) == i : U32}, le: {Nat.is_le(n, U32.to_nat(Gr.Vars())) == True{} : Bool}, h: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}) -> Some.at(vs, i, 0):
  %e : Some.at(vs, _, 0)
  there(n, vs, 0, K.le.lt.lt(n, U32.to_nat(Gr.Vars()), List.length(&2, U32, vs), le, h))

def local.is(+i: U32, +vs: Vs(), +m: Mm.Buffers, +fp: U32, h: B.V(vs, Ma.Fp(), fp)) -> R.Is(Gr.Bulk.local(i), vs, m, B.Local(fp, i)):
  R.bin(Sh.Bin.shl{}, Ma.Add(V(Ma.Fp()), Ma.K(i)), Ma.K(1), vs, m, U32.add(fp, i), 1, B.Local(fp, i), R.bin(Sh.Bin.add{}, V(Ma.Fp()), Ma.K(i), vs, m, fp, i, U32.add(fp, i), h, {==}, {==}), {==}, Wd.shl(U32.add(fp, i), 1))

# a variable that a turn does not use
def rest.at(+vs: Vs(), +i: U32, +n1: {U32.is_eq(KL(), i) == False{} : Bool}, +n2: {U32.is_eq(KF(), i) == False{} : Bool}, +n3: {U32.is_eq(GL(), i) == False{} : Bool}, +n4: {U32.is_eq(GH(), i) == False{} : Bool}, +n5: {U32.is_eq(Ma.Next(), i) == False{} : Bool}) -> {Me.At(U32, B.Slide.rest(vs), i, 0) == Me.At(U32, vs, i, 0) : Mu()}:
  +a1 = W(vs, KL(), 0)
  +a2 = W(a1, KF(), 0)
  +a3 = W(a2, GL(), 0)
  +a4 = W(a3, GH(), 0)
  Equal.trans(Mu(), Me.At(U32, W(a4, Ma.Next(), 0), i, 0), Me.At(U32, a4, i, 0), Me.At(U32, vs, i, 0), with.other(a4, Ma.Next(), i, 0, 0, n5),
    Equal.trans(Mu(), Me.At(U32, a4, i, 0), Me.At(U32, a3, i, 0), Me.At(U32, vs, i, 0), with.other(a3, GH(), i, 0, 0, n4),
      Equal.trans(Mu(), Me.At(U32, a3, i, 0), Me.At(U32, a2, i, 0), Me.At(U32, vs, i, 0), with.other(a2, GL(), i, 0, 0, n3),
        Equal.trans(Mu(), Me.At(U32, a2, i, 0), Me.At(U32, a1, i, 0), Me.At(U32, vs, i, 0), with.other(a1, KF(), i, 0, 0, n2), with.other(vs, KL(), i, 0, 0, n1)))))

def rest.same(+vs0: Vs(), +vs: Vs(), +i: U32, +a: U32, +n1: {U32.is_eq(KL(), i) == False{} : Bool}, +n2: {U32.is_eq(KF(), i) == False{} : Bool}, +n3: {U32.is_eq(GL(), i) == False{} : Bool}, +n4: {U32.is_eq(GH(), i) == False{} : Bool}, +n5: {U32.is_eq(Ma.Next(), i) == False{} : Bool},
  e: {B.Slide.rest(vs) == B.Slide.rest(vs0) : Vs()}, h: B.V(vs0, i, a)) -> B.V(vs, i, a):
  K.trans4(Mu(), Me.At(U32, vs, i, 0), Me.At(U32, B.Slide.rest(vs), i, 0), Me.At(U32, B.Slide.rest(vs0), i, 0), Me.At(U32, vs0, i, 0), Some{a}, Equal.sym(Mu(), Me.At(U32, B.Slide.rest(vs), i, 0), Me.At(U32, vs, i, 0), rest.at(vs, i, n1, n2, n3, n4, n5)),
    Equal.cong(Vs(), Mu(), z => Me.At(U32, z, i, 0), B.Slide.rest(vs), B.Slide.rest(vs0), e), rest.at(vs0, i, n1, n2, n3, n4, n5), h)

# the end of a turn: the locals, and the next instruction
def Tail() -> Sh.Code:
  Ma.Put(0, Gr.Bulk.local(0), V(KL()), Ma.Put(0, Gr.Bulk.local(1), V(KF()), Ma.Let(Ma.Next(), Ma.Pick(Ma.Lt(V(KL()), Gr.Reg(24)), V(Ma.Pc()), V(Ma.Next())), Ma.End())))

def Go(+x: U32, +top: U32, +pc: U32, +next: U32) -> U32:
  Bool.pick(U32, U32.is_lt(x, top), pc, next)

def pick.bit(b: Bool, +x: U32, +y: U32) -> {Me.Pick(Me.Bit(b), x, y) == Bool.pick(U32, b, x, y) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Turned(+vs0: Vs(), +vs: Vs(), +s: Mm.Buffers, +m2: Mm.Buffers, +x2: U32, +top: U32, +pc: U32, +next: U32) -> Data:
  Sigma<&2, &2, Vs(), +ws => K.P2({R.Run(Tail(), 0, 0, vs, s) == Some{Me.St{ws, m2}} : R.End()}, K.P2({B.Slide.rest(ws) == B.Slide.rest(vs0) : Vs()}, B.V(ws, Ma.Next(), Go(x2, top, pc, next))))>

def Two.writes(+m: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, +n => K.P2({Me.Write(m, 0, B.Local(fp, 0), x) == Some{n} : Maybe<&2, Mm.Buffers>}, {Me.Write(n, 0, B.Local(fp, 1), y) == Some{m2} : Maybe<&2, Mm.Buffers>})>

def two.of(a: Maybe<&2, Mm.Buffers>, +m: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +m2: Mm.Buffers, q: {Me.Write(m, 0, B.Local(fp, 0), x) == a : Maybe<&2, Mm.Buffers>}, e: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, a, +n => Me.Write(n, 0, B.Local(fp, 1), y)) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Two.writes(m, fp, x, y, m2):
  match a:
    case None{}:
      K.none.some(Mm.Buffers, Two.writes(m, fp, x, y, m2), m2, e)
    case Some{+n}:
      (n, (q, e))

# a free local is not the register 24
def free.top(a: Bool, b: Bool, c: Bool, h: {Bool.not(Bool.or(a, Bool.or(b, c))) == True{} : Bool}) -> {c == False{} : Bool}:
  match a b c:
    case _ _ False{}:
      {==}
    case True{} _ True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{} True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} False{} True{}:
      K.ff({True{} == False{} : Bool}, h)

def eq.flip(z: Bool, +a: U32, +b: U32, +q: {U32.is_eq(b, a) == z : Bool}, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, U32.is_eq(a, b), False{}, (%Q.eq.of(b, a, q) : {True{} == U32.is_eq(_, b) : Bool}; Equal.sym(Bool, U32.is_eq(b, b), True{}, Q.eq.same(b))), h)

def top.apart(+fp: U32, +i: U32, h: {B.Local.is_free(fp, i) == True{} : Bool}) -> {Wr.Apart(0, B.Local(fp, i), 0, 24) == True{} : Bool}:
  +w = B.Local(fp, i)
  %Equal.sym(Bool, U32.is_eq(24, w), False{}, eq.flip(U32.is_eq(24, w), w, 24, {==}, free.top(U32.is_eq(w, 20), U32.is_eq(w, 22), U32.is_eq(w, 24), h))) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}
  {==}

def tail(+vs0: Vs(), +vs: Vs(), +s: Mm.Buffers, +m2: Mm.Buffers, +fp: U32, +pc: U32, +next: U32, +x2: U32, +y2: U32, +top: U32, kn: Known(vs0, vs, x2, y2, next), +f: B.V(vs0, Ma.Fp(), fp), +p: B.V(vs0, Ma.Pc(), pc), +rt: {Me.Read(s, 0, 24) == Some{top} : Mu()},
  +free0: {B.Local.is_free(fp, 0) == True{} : Bool}, +free1: {B.Local.is_free(fp, 1) == True{} : Bool}, w: Two.writes(s, fp, x2, y2, m2)) -> Turned(vs0, vs, s, m2, x2, top, pc, next):
  (k1, k2) = kn
  (+kl, +kf) = k1
  (_, k3) = k2
  (+nx, +re) = k3
  (+n, w1) = w
  (+w2, +w3) = w1
  +fp1 = {rest.same(vs0, vs, Ma.Fp(), fp, {==}, {==}, {==}, {==}, {==}, re, f) : B.V(vs, Ma.Fp(), fp)}
  +pc1 = {rest.same(vs0, vs, Ma.Pc(), pc, {==}, {==}, {==}, {==}, {==}, re, p) : B.V(vs, Ma.Pc(), pc)}
  +top2 = {Equal.trans(Mu(), Me.Read(m2, 0, 24), Me.Read(n, 0, 24), Some{top}, Wr.other(n, 0, B.Local(fp, 1), y2, m2, 0, 24, w3, top.apart(fp, 1, free1)), Equal.trans(Mu(), Me.Read(n, 0, 24), Me.Read(s, 0, 24), Some{top}, Wr.other(s, 0, B.Local(fp, 0), x2, n, 0, 24, w2, top.apart(fp, 0, free0)), rt)) : {Me.Read(m2, 0, 24) == Some{top} : Mu()}}
  +g = Go(x2, top, pc, next)
  +ws = W(vs, Ma.Next(), g)
  (ws, (R.put(z => {z == Some{Me.St{ws, m2}} : R.End()}, 0, Gr.Bulk.local(0), V(KL()), Ma.Put(0, Gr.Bulk.local(1), V(KF()), Ma.Let(Ma.Next(), Ma.Pick(Ma.Lt(V(KL()), Gr.Reg(24)), V(Ma.Pc()), V(Ma.Next())), Ma.End())), 0, 0, vs, s, B.Local(fp, 0), x2, n, local.is(0, vs, s, fp, fp1), kl, w2,
      R.put(z => {z == Some{Me.St{ws, m2}} : R.End()}, 0, Gr.Bulk.local(1), V(KF()), Ma.Let(Ma.Next(), Ma.Pick(Ma.Lt(V(KL()), Gr.Reg(24)), V(Ma.Pc()), V(Ma.Next())), Ma.End()), 0, 0, vs, n, B.Local(fp, 1), y2, m2, local.is(1, vs, n, fp, fp1), kf, w3,
        R.set(z => {z == Some{Me.St{ws, m2}} : R.End()}, Ma.Next(), Ma.Pick(Ma.Lt(V(KL()), Gr.Reg(24)), V(Ma.Pc()), V(Ma.Next())), Ma.End(), 0, 0, vs, m2, g,
          (%pick.bit(U32.is_lt(x2, top), pc, next) : R.Is(Ma.Pick(Ma.Lt(V(KL()), Gr.Reg(24)), V(Ma.Pc()), V(Ma.Next())), vs, m2, _);
            R.pick(Ma.Lt(V(KL()), Gr.Reg(24)), V(Ma.Pc()), V(Ma.Next()), vs, m2, Me.Bit(U32.is_lt(x2, top)), pc, next, R.bin(Sh.Bin.lt{}, V(KL()), Gr.Reg(24), vs, m2, x2, top, Me.Bit(U32.is_lt(x2, top)), kl, reg.is(24, vs, m2, top, top2), {==}), pc1, nx)), {==}))),
    (rest.with(vs, vs0, Ma.Next(), g, {==}, re), with.same(vs, Ma.Next(), 0, g, next, nx))))

# the cells that the steps write are not in control
def Top.kept(s: B.Slide, +top: U32) -> Data:
  match s:
    case B.Slide{+m, _, _}:
      {Me.Read(m, 0, 24) == Some{top} : Mu()}

def kept.parts(+n: Nat, +m: Mm.Buffers, +x: U32, +y: U32, +to: U32, +top: U32, +s: B.Slide, +r: B.Slide, +rg: Regs(m, to, top), p: Parts(m, x, y, to, top, r), e: {B.Slide.steps(n, r, to, top) == Some{s} : Maybe<&2, B.Slide>},
  ih: @+m: Mm.Buffers -> @+x: U32 -> @+y: U32 -> @rg: Regs(m, to, top) -> @e: {B.Slide.steps(n, B.Slide{m, x, y}, to, top) == Some{s} : Maybe<&2, B.Slide>} -> Top.kept(s, top)) -> Top.kept(s, top):
  (+l, p1) = p
  (+h, p2) = p1
  (+m1, p3) = p2
  (_, p4) = p3
  (+pu, q) = p4
  ih(m1, U32.add(x, 8), U32.add(y, 8), regs.after(m, m1, O.Right(y, 2n), Low(l, B.Two.within(B.Two{l, h}, to, top), x, y), h, to, top, pu, rg), (%Equal.sym(B.Slide, B.Slide{m1, U32.add(x, 8), U32.add(y, 8)}, r, q) : {B.Slide.steps(n, _, to, top) == Some{s} : Maybe<&2, B.Slide>}; e))

def kept.step(a: Maybe<&2, B.Slide>, +n: Nat, +m: Mm.Buffers, +x: U32, +y: U32, +to: U32, +top: U32, +s: B.Slide, +rg: Regs(m, to, top), +q: {B.Slide.step(B.Slide{m, x, y}, to, top) == a : Maybe<&2, B.Slide>}, e: {Maybe.bind(&2, B.Slide, B.Slide, a, +r => B.Slide.steps(n, r, to, top)) == Some{s} : Maybe<&2, B.Slide>},
  ih: @+m: Mm.Buffers -> @+x: U32 -> @+y: U32 -> @rg: Regs(m, to, top) -> @e: {B.Slide.steps(n, B.Slide{m, x, y}, to, top) == Some{s} : Maybe<&2, B.Slide>} -> Top.kept(s, top)) -> Top.kept(s, top):
  match a:
    case None{}:
      K.none.some(B.Slide, Top.kept(s, top), s, e)
    case Some{+r}:
      kept.parts(n, m, x, y, to, top, s, r, rg, parts.get(Me.Read(m, 1, O.Right(x, 2n)), Me.Read(m, 1, U32.add(O.Right(x, 2n), 1)), m, x, y, to, top, r, {==}, {==}, q), e, ih)

def kept.if(z: Bool, +n: Nat, +m: Mm.Buffers, +x: U32, +y: U32, +to: U32, +top: U32, +s: B.Slide, +rg: Regs(m, to, top), e: {Bool.pick(Maybe<&2, B.Slide>, z, Maybe.bind(&2, B.Slide, B.Slide, B.Slide.step(B.Slide{m, x, y}, to, top), +r => B.Slide.steps(n, r, to, top)), Some{B.Slide{m, x, y}}) == Some{s} : Maybe<&2, B.Slide>},
  ih: @+m: Mm.Buffers -> @+x: U32 -> @+y: U32 -> @rg: Regs(m, to, top) -> @e: {B.Slide.steps(n, B.Slide{m, x, y}, to, top) == Some{s} : Maybe<&2, B.Slide>} -> Top.kept(s, top)) -> Top.kept(s, top):
  match z:
    case True{}:
      kept.step(B.Slide.step(B.Slide{m, x, y}, to, top), n, m, x, y, to, top, s, rg, {==}, e, ih)
    case False{}:
      %K.some.inj(B.Slide, B.Slide{m, x, y}, s, e) : Top.kept(_, top)
      second.reg(m, to, top, rg)

def kept(n: Nat, +m: Mm.Buffers, +x: U32, +y: U32, +to: U32, +top: U32, +s: B.Slide, +rg: Regs(m, to, top), e: {B.Slide.steps(n, B.Slide{m, x, y}, to, top) == Some{s} : Maybe<&2, B.Slide>}) -> Top.kept(s, top):
  match n:
    case 0n:
      %K.some.inj(B.Slide, B.Slide{m, x, y}, s, e) : Top.kept(_, top)
      second.reg(m, to, top, rg)
    case 1n+(+p):
      kept.if(U32.is_lt(x, top), p, m, x, y, to, top, s, rg, e, +m1 => +x1 => +y1 => rg1 => e1 => kept(p, m1, x1, y1, to, top, s, rg1, e1))

def Head() -> Sh.Code:
  Gr.Seq(Steps(8n), Tail())

def bulk.is() -> {Gr.Slide.bulk() == Ma.Let(KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Ma.Let(KF(), Sh.Exp.at{0, Gr.Bulk.local(1)}, Head())) : Sh.Code}:
  {==}

def Out(+vs0: Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +x2: U32, +top: U32, +pc: U32, +next: U32) -> Data:
  Sigma<&2, &2, Vs(), +ws => K.P2({R.Run(Gr.Slide.bulk(), 0, 0, vs0, m) == Some{Me.St{ws, m2}} : R.End()}, K.P2({B.Slide.rest(ws) == B.Slide.rest(vs0) : Vs()}, B.V(ws, Ma.Next(), Go(x2, top, pc, next))))>

# the locals are read, then come the steps, then the end
def join(+vs0: Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +s: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +x2: U32, +top: U32, +pc: U32, +next: U32, +us: Vs(), +f: B.V(vs0, Ma.Fp(), fp), +hx: {Me.Read(m, 0, B.Local(fp, 0)) == Some{x} : Mu()}, +hy: {Me.Read(m, 0, B.Local(fp, 1)) == Some{y} : Mu()},
  +g: {R.Run(Steps(8n), 0, 0, W(W(vs0, KL(), x), KF(), y), m) == Some{Me.St{us, s}} : R.End()}, t: Turned(vs0, us, s, m2, x2, top, pc, next)) -> Out(vs0, m, m2, x2, top, pc, next):
  (+ws, t1) = t
  (+r, k) = t1
  +v1 = W(vs0, KL(), x)
  +v2 = W(v1, KF(), y)
  +P = {Some{Me.St{ws, m2}} : R.End()}
  (ws, ((%Equal.sym(Sh.Code, Gr.Slide.bulk(), Ma.Let(KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Ma.Let(KF(), Sh.Exp.at{0, Gr.Bulk.local(1)}, Head())), bulk.is()) : {R.Run(_, 0, 0, vs0, m) == P : R.End()};
    R.set(z => {z == P : R.End()}, KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Ma.Let(KF(), Sh.Exp.at{0, Gr.Bulk.local(1)}, Head()), 0, 0, vs0, m, x, R.at(0, Gr.Bulk.local(0), vs0, m, B.Local(fp, 0), x, local.is(0, vs0, m, fp, f), hx),
      R.set(z => {z == P : R.End()}, KF(), Sh.Exp.at{0, Gr.Bulk.local(1)}, Head(), 0, 0, v1, m, y, R.at(0, Gr.Bulk.local(1), v1, m, B.Local(fp, 1), y, local.is(1, v1, m, fp, v.other(vs0, KL(), Ma.Fp(), x, fp, {==}, f)), hy),
        R.if.yes(z => {z == P : R.End()}, Ma.K(1), Steps(8n), Ma.End(), Tail(), 0, 0, v2, m, 1, {==}, {==},
          R.then(z => {z == P : R.End()}, R.Run(Steps(8n), 0, 0, v2, m), Tail(), 0, 0, us, s, g, r))))), k))

def known.start(+vs: Vs(), +x: U32, +y: U32, +next: U32, a: Some.at(vs, KL(), 0), b: Some.at(vs, KF(), 0), c: Some.at(vs, GL(), 0), d: Some.at(vs, GH(), 0), n: B.V(vs, Ma.Next(), next)) -> Known(vs, W(W(vs, KL(), x), KF(), y), x, y, next):
  (+a1, +a2) = a
  (+b1, +b2) = b
  (+c1, +c2) = c
  (+d1, +d2) = d
  +v1 = W(vs, KL(), x)
  ((v.other(v1, KF(), KL(), y, x, {==}, with.same(vs, KL(), 0, x, a1, a2)), with.same(v1, KF(), 0, y, b1, v.other(vs, KL(), KF(), x, b1, {==}, b2))),
    (((c1, v.other(v1, KF(), GL(), y, c1, {==}, v.other(vs, KL(), GL(), x, c1, {==}, c2))), (d1, v.other(v1, KF(), GH(), y, d1, {==}, v.other(vs, KL(), GH(), x, d1, {==}, d2)))),
      (v.other(v1, KF(), Ma.Next(), y, next, {==}, v.other(vs, KL(), Ma.Next(), x, next, {==}, n)), rest.with(v1, vs, KF(), y, {==}, rest.with(vs, vs, KL(), x, {==}, {==})))))

def turn.of(+vs: Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +s: Mm.Buffers, +fp: U32, +pc: U32, +next: U32, +x: U32, +y: U32, +x2: U32, +y2: U32, +top: U32, +free: {Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, +f: B.V(vs, Ma.Fp(), fp), +p: B.V(vs, Ma.Pc(), pc),
  +hx: {Me.Read(m, 0, B.Local(fp, 0)) == Some{x} : Mu()}, +hy: {Me.Read(m, 0, B.Local(fp, 1)) == Some{y} : Mu()}, +rt: {Me.Read(s, 0, 24) == Some{top} : Mu()}, +locals: {B.Slide.locals(s, fp, x2, y2) == Some{m2} : Maybe<&2, Mm.Buffers>}, e: Ends(8n, vs, W(W(vs, KL(), x), KF(), y), m, next, B.Slide{s, x2, y2})) -> Out(vs, m, m2, x2, top, pc, next):
  (+us, e1) = e
  (+g, kn) = e1
  join(vs, m, m2, s, fp, x, y, x2, top, pc, next, us, f, hx, hy, g, tail(vs, us, s, m2, fp, pc, next, x2, y2, top, kn, f, p, rt, K.and.l(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1), free), K.and.r(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1), free), two.of(Me.Write(s, 0, B.Local(fp, 0), x2), s, fp, x2, y2, m2, {==}, locals)))

# LAW: a turn of Slide.bulk is up to 8 steps of Rt.slide
def turn(+vs: Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +s: Mm.Buffers, +fp: U32, +pc: U32, +next: U32, +x: U32, +y: U32, +x2: U32, +y2: U32, +to: U32, +top: U32, +free: {Bool.and(B.Local.is_free(fp, 0), B.Local.is_free(fp, 1)) == True{} : Bool}, has: B.Slide.has(m, fp, x, y, to, top),
  vars: K.P2(B.V(vs, Ma.Fp(), fp), K.P2(B.V(vs, Ma.Pc(), pc), B.V(vs, Ma.Next(), next))), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool},
  +e: {B.Slide.steps(8n, B.Slide{m, x, y}, to, top) == Some{B.Slide{s, x2, y2}} : Maybe<&2, B.Slide>}, +locals: {B.Slide.locals(s, fp, x2, y2) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Out(vs, m, m2, x2, top, pc, next):
  (h1, +rg) = has
  (+hx, +hy) = h1
  (+f, v1) = vars
  (+p, +n) = v1
  turn.of(vs, m, m2, s, fp, pc, next, x, y, x2, y2, top, free, f, p, hx, hy, kept(8n, m, x, y, to, top, B.Slide{s, x2, y2}, rg, e), locals,
    steps(8n, vs, next, to, top, W(W(vs, KL(), x), KF(), y), m, x, y, B.Slide{s, x2, y2}, known.start(vs, x, y, next, var.at(41n, vs, KL(), {==}, {==}, size), var.at(43n, vs, KF(), {==}, {==}, size), var.at(44n, vs, GL(), {==}, {==}, size), var.at(45n, vs, GH(), {==}, {==}, size), n), rg, e))

def slide.turn() -> B.Slide.turn():
  +vs => +m => +m2 => +s => +fp => +pc => +next => +x => +y => +x2 => +y2 => +to => +top => free => has => vars => size => e => locals => turn(vs, m, m2, s, fp, pc, next, x, y, x2, y2, to, top, free, has, vars, size, e, locals)
