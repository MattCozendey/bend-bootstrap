# The size of control
# ===================
#
# What goes beside a way of the first module: control keeps its size in a turn, and in each answer of the host that gives no pages for control. LEMMAs turn, put, grow and served

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/fresh.bend as Hf
import ../../Machine/proofs/sizes_kept.bend as Sk
import ./lanes_follow_grant.bend as Fr
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ../../Machine/proofs/group.bend as Sl
import ./lanes_done_word.bend as Wd
import ./lanes_done_served.bend as Se
import ./lanes_solo_first.bend as Fi
import ./lanes_done_parts.bend as Dp
import ./lanes_state.bend as S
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

def Size(+m: Mm.Buffers, +w: Mm.Buffers) -> Data:
  B.Same.size(m, w, 0)

# LEMMA
def turn(+c: Sh.Code, +vs: List<&2, U32>, +u: Mm.Buffers, +ws: List<&2, U32>, +w: Mm.Buffers, +h: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}) -> Size(u, w):
  Fi.size.like(u, w, 0, Sk.code(c, 0, vs, u, Me.St{ws, w}, h))

# LEMMA
def served(+w: Mm.Buffers) -> Size(w, B.Served(w)):
  Hf.size(w, 0, 0)

# the same buffer
def same(+m: Mm.Buffers, +w: Mm.Buffers, e: {Mm.Buffers.at(w, 0) == Mm.Buffers.at(m, 0) : MB()}) -> Size(m, w):
  Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(w, 0), Mm.Buffers.at(m, 0), e)

# An input
# --------

def puts(ps: Pt.Puts(), +m: Mm.Buffers) -> Size(m, Pt.Do(ps, m)):
  match ps:
    case Nil{}:
      {==}
    case Con{Pt.Put{+i, +x}, +rest}:
      B.size.back(m, Pt.Do(rest, m), Sv.Spirv.with_control(Pt.Do(rest, m), i, x), 0, puts(rest, m), Hf.size(Pt.Do(rest, m), i, x))

def read(+m: Mm.Buffers, +a: U32, +x: Dp.Bytes(), +w: Mm.Buffers, o: Sigma<&2, &2, Mm.Buffer, b => K.P2({Mm.Buffers.at(Pt.Do(In.Say(x), m), 1) == Some{b} : MB()}, K.P2(Yes(Sv.Spirv.has(b, a, U32.from_nat(Dp.Len(x)))), {In.New(Pt.Do(In.Say(x), m), b, a, x) == w : Mm.Buffers}))>) -> Size(m, w):
  (+b, (_, (_, +e))) = o
  (%e : Size(m, _); B.size.back(m, Pt.Do(In.Say(x), m), In.New(Pt.Do(In.Say(x), m), b, a, x), 0, puts(In.Say(x), m), same(Pt.Do(In.Say(x), m), In.New(Pt.Do(In.Say(x), m), b, a, x), In.new.as(Pt.Do(In.Say(x), m), b, a, x, 0, {==}))))

def put.by(t: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +et: {U32.is_lt(n, U32.from_nat(Dp.Len(x))) == t : Bool}, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}) -> Size(m, w):
  match t:
    case True{}:
      +y = {Pt.Do(In.Say(x), m) : Mm.Buffers}
      %K.some.inj(Mm.Buffers, y, w, Equal.trans(MS(), Some{y}, Sv.Spirv.put(m, a, n, x), Some{w}, Equal.sym(MS(), Sv.Spirv.put(m, a, n, x), Some{y}, In.put.short(m, a, n, x, et)), e)) : Size(m, _)
      puts(In.Say(x), m)
    case False{}:
      +y = {Pt.Do(In.Say(x), m) : Mm.Buffers}
      read(m, a, x, w, In.puts.some(Mm.Buffers.at(y, 1), y, a, x, w, {==}, Equal.trans(MS(), In.Puts(Mm.Buffers.at(y, 1), y, a, x), Sv.Spirv.put(m, a, n, x), Some{w}, Equal.sym(MS(), Sv.Spirv.put(m, a, n, x), In.Puts(Mm.Buffers.at(y, 1), y, a, x), In.put.long(m, a, n, x, et)), e)))

# LEMMA
def put(+m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}) -> Size(m, w):
  put.by(U32.is_lt(n, U32.from_nat(Dp.Len(x))), m, a, n, x, w, {==}, e)

# Pages
# -----

def with(+m: Mm.Buffers, +a: U32, +a0: {U32.is_eq(0, a) == False{} : Bool}, +d: Mm.Buffer, +q: U32) -> Size(m, Sv.Spirv.with_pages(m, a, d, q)):
  %Equal.sym(Mm.Buffers, Sv.Spirv.with_pages(m, a, d, q), Sv.Spirv.with_control(Fr.Given(m, a, q, d), 4, q), Fr.grow.made(d, m, a, q)) : Size(m, _)
  B.size.back(m, Fr.Given(m, a, q, d), Sv.Spirv.with_control(Fr.Given(m, a, q, d), 4, q), 0, same(m, Fr.Given(m, a, q, d), Fr.given.other(d, m, a, q, 0, a0)), Hf.size(Fr.Given(m, a, q, d), 4, q))

def grow.at(b: MB(), +m: Mm.Buffers, +a: U32, +a0: {U32.is_eq(0, a) == False{} : Bool}, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +w: Mm.Buffers, e: {Maybe.map(&2, Mm.Buffer, Mm.Buffers, +c => Sv.Spirv.with_pages(m, a, c, Sv.Spirv.grown(x, Sv.Spirv.pages(c), n, most)), b) == Some{w} : MS()}) -> Size(m, w):
  match b:
    case None{}:
      K.none.some(Mm.Buffers, Size(m, w), w, e)
    case Some{+d}:
      %K.some.inj(Mm.Buffers, Sv.Spirv.with_pages(m, a, d, Sv.Spirv.grown(x, Sv.Spirv.pages(d), n, most)), w, e) : Size(m, _)
      with(m, a, a0, d, Sv.Spirv.grown(x, Sv.Spirv.pages(d), n, most))

# LEMMA
def grow(+m: Mm.Buffers, +a: U32, +a3: Yes(U32.is_lt(a, 3)), +a0: {U32.is_eq(0, a) == False{} : Bool}, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +w: Mm.Buffers, +e: {Sv.Spirv.grow(m, a, n, x, most) == Some{w} : MS()}) -> Size(m, w):
  grow.at(Mm.Buffers.at(m, a), m, a, a0, n, x, most, w,
    (%a3 : {Bool.pick(MS(), _, Maybe.map(&2, Mm.Buffer, Mm.Buffers, +c => Sv.Spirv.with_pages(m, a, c, Sv.Spirv.grown(x, Sv.Spirv.pages(c), n, most)), Mm.Buffers.at(m, a)), None{}) == Some{w} : MS()}; e))

# Both facts
# ----------

# what stays from v on: the size of control, and its word 52 (Wait.wide)
def Kept(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Size(v, w), Wd.Same(52, v, w))

def kept.back(+v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, a: Kept(v, u), b: Kept(u, w)) -> Kept(v, w):
  (sa, wa) = a
  (sb, wb) = b
  (B.size.back(v, u, w, 0, sa, sb), Equal.trans(Mu(), Me.Read(w, 0, 52), Me.Read(u, 0, 52), Me.Read(v, 0, 52), wb, wa))

def kept.same(+v: Mm.Buffers) -> Kept(v, v):
  ({==}, {==})

# LEMMA: the start of a dispatch leaves them
def kept.near(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, n: So.Near(keep, two, v, u)) -> Kept(v, u):
  ((_, sz), (_, ((_, (_, (_, +r))), _))) = n
  (sz, Equal.sym(Mu(), Me.Read(v, 0, 52), Me.Read(u, 0, 52), Bh.both.at(Nat.sub(Sl.Slice.links(two), 50n), 2n, v, 0, 50n, u, {==}, r)))

def kept.served(+v: Mm.Buffers, +w: Mm.Buffers, h: Kept(v, w)) -> Kept(v, B.Served(w)):
  kept.back(v, w, B.Served(w), h, (served(w), Pt.do.out(Se.Zero(), w, 52, {==})))

def kept.put(+m: Mm.Buffers, +a: U32, +n: U32, +x: Dp.Bytes(), +w: Mm.Buffers, +e: {Sv.Spirv.put(m, a, n, x) == Some{w} : MS()}) -> Kept(m, w):
  (put(m, a, n, x, w, e), Wd.put(52, {==}, m, a, n, x, w, e))

def kept.grow(+m: Mm.Buffers, +a: U32, +a3: Yes(U32.is_lt(a, 3)), +a0: {U32.is_eq(0, a) == False{} : Bool}, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +w: Mm.Buffers, +e: {Sv.Spirv.grow(m, a, n, x, most) == Some{w} : MS()}) -> Kept(m, w):
  (grow(m, a, a3, a0, n, x, most, w, e), Wd.grow(52, {==}, m, a, a3, a0, n, x, most, w, e))
