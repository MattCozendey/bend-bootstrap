# A word of control that no answer of the host changes
# ===================================================
#
# LEMMA put: an input. LEMMA grow: an answer with pages for the memory or the arrays, or without them. Only the word 4 is another one (and the word 0, where B.Served says it).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./lanes_host.bend as H
import ./lanes_follow_grant.bend as Fr
import ./lanes_done_parts.bend as Dp
import ./lanes_done_put.bend as Pt
import ./lanes_done_input.bend as In

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def Same(+i: U32, +m: Mm.Buffers, +w: Mm.Buffers) -> Data:
  {Me.Read(w, 0, i) == Me.Read(m, 0, i) : Mu()}

# An input
# --------

def read(+i: U32, +m: Mm.Buffers, +a: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +h: Yes(Pt.Out(In.Say(x), i)), o: Sigma<&2, &2, Mm.Buffer, b => K.P2({Mm.Buffers.at(Pt.Do(In.Say(x), m), 1) == Some{b} : MB()}, K.P2(Yes(Sv.Spirv.has(b, a, U32.from_nat(Dp.Len(x)))), {In.New(Pt.Do(In.Say(x), m), b, a, x) == w : Mm.Buffers}))>) -> Same(i, m, w):
  (+b, (_, (_, +e))) = o
  (%e : Same(i, m, _); Equal.trans(Mu(), Me.Read(In.New(Pt.Do(In.Say(x), m), b, a, x), 0, i), Me.Read(Pt.Do(In.Say(x), m), 0, i), Me.Read(m, 0, i), In.new.word(Pt.Do(In.Say(x), m), b, a, x, i), Pt.do.out(In.Say(x), m, i, h)))

def short(+i: U32, +m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +h: Yes(Pt.Out(In.Say(x), i)), +et: {U32.is_lt(n, U32.from_nat(Dp.Len(x))) == True{} : Bool}, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}) -> Same(i, m, w):
  +y = {Pt.Do(In.Say(x), m) : Mm.Buffers}
  %K.some.inj(Mm.Buffers, y, w, Equal.trans(MS(), Some{y}, Sv.Spirv.put(m, a, n, x), Some{w}, Equal.sym(MS(), Sv.Spirv.put(m, a, n, x), Some{y}, In.put.short(m, a, n, x, et)), e)) : Same(i, m, _)
  Pt.do.out(In.Say(x), m, i, h)

def long(+i: U32, +m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +h: Yes(Pt.Out(In.Say(x), i)), +et: {U32.is_lt(n, U32.from_nat(Dp.Len(x))) == False{} : Bool}, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}) -> Same(i, m, w):
  +y = {Pt.Do(In.Say(x), m) : Mm.Buffers}
  read(i, m, a, x, w, h, In.puts.some(Mm.Buffers.at(y, 1), y, a, x, w, {==}, Equal.trans(MS(), In.Puts(Mm.Buffers.at(y, 1), y, a, x), Sv.Spirv.put(m, a, n, x), Some{w}, Equal.sym(MS(), Sv.Spirv.put(m, a, n, x), In.Puts(Mm.Buffers.at(y, 1), y, a, x), In.put.long(m, a, n, x, et)), e)))

def put.by(t: Bool, +i: U32, +m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +h: Yes(Pt.Out(In.Say(x), i)), +et: {U32.is_lt(n, U32.from_nat(Dp.Len(x))) == t : Bool}, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}) -> Same(i, m, w):
  match t:
    case True{}:
      short(i, m, a, n, x, w, h, et, e)
    case False{}:
      long(i, m, a, n, x, w, h, et, e)

# LEMMA
def put(+i: U32, +h: {U32.is_eq(i, 4) == False{} : Bool}, +m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}) -> Same(i, m, w):
  put.by(U32.is_lt(n, U32.from_nat(Dp.Len(x))), i, m, a, n, x, w, (%Equal.sym(Bool, U32.is_eq(i, 4), False{}, h) : Yes(Bool.not(_) && True{}); {==}), {==}, e)

# Pages
# -----

def with(+i: U32, +h: {U32.is_eq(i, 4) == False{} : Bool}, +m: Mm.Buffers, +a: U32, +a0: {U32.is_eq(0, a) == False{} : Bool}, +d: Mm.Buffer, +q: U32) -> Same(i, m, Sv.Spirv.with_pages(m, a, d, q)):
  %Equal.sym(Mm.Buffers, Sv.Spirv.with_pages(m, a, d, q), Sv.Spirv.with_control(Fr.Given(m, a, q, d), 4, q), Fr.grow.made(d, m, a, q)) : Same(i, m, _)
  Equal.trans(Mu(), Me.Read(Sv.Spirv.with_control(Fr.Given(m, a, q, d), 4, q), 0, i), Me.Read(Fr.Given(m, a, q, d), 0, i), Me.Read(m, 0, i), H.put.other(Fr.Given(m, a, q, d), 4, q, i, h),
    Equal.cong(MB(), Mu(), x => W.Read.at(x, i), Mm.Buffers.at(Fr.Given(m, a, q, d), 0), Mm.Buffers.at(m, 0), Fr.given.other(d, m, a, q, 0, a0)))

def grow.at(b: MB(), +i: U32, +h: {U32.is_eq(i, 4) == False{} : Bool}, +m: Mm.Buffers, +a: U32, +a0: {U32.is_eq(0, a) == False{} : Bool}, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +w: Mm.Buffers, e: {Maybe.map(&2, Mm.Buffer, Mm.Buffers, +c => Sv.Spirv.with_pages(m, a, c, Sv.Spirv.grown(x, Sv.Spirv.pages(c), n, most)), b) == Some{w} : MS()}) -> Same(i, m, w):
  match b:
    case None{}:
      K.none.some(Mm.Buffers, Same(i, m, w), w, e)
    case Some{+d}:
      %K.some.inj(Mm.Buffers, Sv.Spirv.with_pages(m, a, d, Sv.Spirv.grown(x, Sv.Spirv.pages(d), n, most)), w, e) : Same(i, m, _)
      with(i, h, m, a, a0, d, Sv.Spirv.grown(x, Sv.Spirv.pages(d), n, most))

# LEMMA
def grow(+i: U32, +h: {U32.is_eq(i, 4) == False{} : Bool}, +m: Mm.Buffers, +a: U32, +a3: Yes(U32.is_lt(a, 3)), +a0: {U32.is_eq(0, a) == False{} : Bool}, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +w: Mm.Buffers, +e: {Sv.Spirv.grow(m, a, n, x, most) == Some{w} : MS()}) -> Same(i, m, w):
  grow.at(Mm.Buffers.at(m, a), i, h, m, a, a0, n, x, most, w,
    (%a3 : {Bool.pick(MS(), _, Maybe.map(&2, Mm.Buffer, Mm.Buffers, +c => Sv.Spirv.with_pages(m, a, c, Sv.Spirv.grown(x, Sv.Spirv.pages(c), n, most)), Mm.Buffers.at(m, a)), None{}) == Some{w} : MS()}; e))
