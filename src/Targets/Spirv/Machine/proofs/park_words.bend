# The first lane parks its place: one word, and eight
# ===================================================
#
# Park.pass of ../group.bend on the slice of a lane. two: the words of 64 bits of the two frames; a: where the parked place is, in such words. Copies says which words go where; what a pass does is
# Copies of at most 8 words (out: to the parked place, in: back).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vals() -> Data:
  List<&2, U32>

# Words that are there
# --------------------

# the buffer b has the first top words
def Room(+v: Mm.Buffers, +b: U32, +top: Nat) -> Data:
  Sigma<&2, &2, U32, n => K.P2({W.Size(v, b) == Some{n} : Maybe<&2, U32>}, K.P2(Yes(U32.is_le(Gr.U(top), n)), K.P2(Yes(U32.is_le(Gr.U(top), 1073741824)), Pc.Fits(top))))>

def below(+i: Nat, +top: Nat, +f: Pc.Fits(top), lt: Li.Le(1n+i, top)) -> Yes(U32.is_lt(Gr.U(i), Gr.U(top))):
  +l = K.le.lt(i, top, lt)
  %Equal.sym(Cmp, U32.cmp(Gr.U(i), Gr.U(top)), Nat.cmp(i, top), Q.cmp(Nu.n32(), i, top, N.fits.le(Nu.n32(), i, top, K.lt.weak(i, top, l), f), f)) : Yes(Cmp.is_lt(_))
  l

def room.in(+v: Mm.Buffers, +b: U32, +top: Nat, r: Room(v, b, top), +i: Nat, +lt: Li.Le(1n+i, top)) -> W.In(v, b, Gr.U(i)):
  (+n, (e, (a, (c, +f)))) = r
  +l = below(i, top, f, lt)
  (n, (e, K.and.i(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), n), Q.lt.le.trans(Gr.U(i), Gr.U(top), 1073741824, l, c), Q.lt.le.trans(Gr.U(i), Gr.U(top), n, l, a))))

# the word, or 0 when it is not there
def Val(m: Maybe<&2, U32>) -> U32:
  match m:
    case None{}:
      0
    case Some{x}:
      x

def read.of(+d: Mm.Buffer, +i: U32, h: {Me.Has(d, i) == True{} : Bool}) -> {Me.Read.of(d, i) == Some{Val(Me.Read.of(d, i))} : Maybe<&2, U32>}:
  %Equal.sym(Bool, Me.Has(d, i), True{}, h) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{Val(Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(d, i)}}, None{}))} : Maybe<&2, U32>}
  {==}

def read.at(+v: Mm.Buffers, +b: U32, +i: U32, h: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(v, b) == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>) -> {Me.Read(v, b, i) == Some{Val(Me.Read(v, b, i))} : Maybe<&2, U32>}:
  (+d, (e, g)) = h
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, b), Some{d}, e) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{Val(Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)))} : Maybe<&2, U32>}
  read.of(d, i, g)

def read.some(+v: Mm.Buffers, +b: U32, +i: U32, h: W.In(v, b, i)) -> {Me.Read(v, b, i) == Some{Val(Me.Read(v, b, i))} : Maybe<&2, U32>}:
  (+n, (e, l)) = h
  read.at(v, b, i, W.in.of(Mm.Buffers.at(v, b), i, n, e, l))

def room.do(+v: Mm.Buffers, +c: U32, +j: U32, +x: U32, +b: U32, +top: Nat, r: Room(v, b, top), h: W.In(v, c, j)) -> Room(St.Do(v, c, j, x), b, top):
  (+n, (e, t)) = r
  (n, (Equal.trans(Maybe<&2, U32>, W.Size(St.Do(v, c, j, x), b), W.Size(v, b), Some{n}, St.do.size(v, c, j, x, b, h), e), t))

# Copies
# ------

# n words of the buffer b from the word i on, to the buffer c from the word j on
def Copies(n: Nat, +b: U32, +i: Nat, +c: U32, +j: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  match n:
    case 0n:
      v
    case 1n+p:
      Copies(p, b, 1n+i, c, 1n+j, St.Do(v, c, Gr.U(j), Val(Me.Read(v, b, Gr.U(i)))))

# Code
# ----

def way.end(b: Bool, +a: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vals(), +m: Mm.Buffers) -> {Le.End(Bool.pick(Maybe<&2, Me.St>, b, Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m))) == Me.Code.run(Ps.Arm(b, a, d), n, 0, 0, vs, m) : Maybe<&2, Me.St>}:
  match b:
    case True{}:
      Le.end(Me.Code.run(a, n, 0, 0, vs, m))
    case False{}:
      Le.end(Me.Code.run(d, n, 0, 0, vs, m))

# the code goes this way
def way(+t: Sh.Exp, +a: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vals(), +m: Mm.Buffers, +x: U32, +b: Bool, e: {Me.Exp.eval(t, n, vs, m) == Some{x} : Maybe<&2, U32>}, eb: {U32.is_ne(x, 0) == b : Bool}) ->
  {Me.Code.run(Sh.Code.if{t, a, d, Sh.Code.end{}}, n, 0, 0, vs, m) == Me.Code.run(Ps.Arm(b, a, d), n, 0, 0, vs, m) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, m), Some{x}, e) : {Maybe.bind(&2, U32, Me.St, _, y => Le.End(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m)))) == Me.Code.run(Ps.Arm(b, a, d), n, 0, 0, vs, m) : Maybe<&2, Me.St>}
  %Equal.sym(Bool, U32.is_ne(x, 0), b, eb) : {Le.End(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m))) == Me.Code.run(Ps.Arm(b, a, d), n, 0, 0, vs, m) : Maybe<&2, Me.St>}
  way.end(b, a, d, n, vs, m)

# one word
def move(+b: U32, +s: Sh.Exp, +c: U32, +d: Sh.Exp, +n: U32, +vs: Vals(), +m: Mm.Buffers, +i: U32, +j: U32, hs: {Me.Exp.eval(s, n, vs, m) == Some{i} : Maybe<&2, U32>}, hd: {Me.Exp.eval(d, n, vs, m) == Some{j} : Maybe<&2, U32>}, ri: W.In(m, b, i), wj: W.In(m, c, j)) ->
  {Me.Code.run(Sh.Code.put{c, d, Sh.Exp.at{b, s}, Sh.Code.end{}}, n, 0, 0, vs, m) == Some{Me.St{vs, St.Do(m, c, j, Val(Me.Read(m, b, i)))}} : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(d, n, vs, m), Some{j}, hd) : {Maybe.bind(&2, U32, Me.St, _, +y => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(Sh.Exp.at{b, s}, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, c, y, x), cs => Some{Me.St{vs, cs}}))) ==
    Some{Me.St{vs, St.Do(m, c, j, Val(Me.Read(m, b, i)))}} : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(s, n, vs, m), Some{i}, hs) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, k => Me.Read(m, b, k)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, c, j, x), cs => Some{Me.St{vs, cs}})) ==
    Some{Me.St{vs, St.Do(m, c, j, Val(Me.Read(m, b, i)))}} : Maybe<&2, Me.St>}
  +w = Val(Me.Read(m, b, i))
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, b, i), Some{w}, read.some(m, b, i, ri)) : {Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, c, j, x), cs => Some{Me.St{vs, cs}})) == Some{Me.St{vs, St.Do(m, c, j, w)}} : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, c, j, w), Some{St.Do(m, c, j, w)}, St.do.is(m, c, j, w, wj)) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => Some{Me.St{vs, cs}}) == Some{Me.St{vs, St.Do(m, c, j, w)}} : Maybe<&2, Me.St>}
  {==}

# The places
# ----------

# the first word of the two frames, and of the parked place
def Frame0(+two: Nat) -> Nat:
  Nat.add(128n, Ps.Two(two))

def Note0(+a: Nat) -> Nat:
  Nat.mul(2n, a)

def op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +n: U32, +vs: Vals(), +m: Mm.Buffers, +a: U32, +b: U32, +z: U32, hx: {Me.Exp.eval(x, n, vs, m) == Some{a} : Maybe<&2, U32>}, hy: {Me.Exp.eval(y, n, vs, m) == Some{b} : Maybe<&2, U32>}, hz: {Me.Bin.eval(o, a, b) == Some{z} : Maybe<&2, U32>}) ->
  {Me.Exp.eval(Sh.Exp.op{o, x, y}, n, vs, m) == Some{z} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(x, n, vs, m), Some{a}, hx) : {Maybe.bind(&2, U32, U32, _, +u => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), w => Me.Bin.eval(o, u, w))) == Some{z} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, m), Some{b}, hy) : {Maybe.bind(&2, U32, U32, _, w => Me.Bin.eval(o, a, w)) == Some{z} : Maybe<&2, U32>}
  hz

def sum(+x: Nat, +y: Nat) -> {Me.Bin.eval(Sh.Bin.add{}, Gr.U(x), Gr.U(y)) == Some{Gr.U(Nat.add(x, y))} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(Gr.U(x), Gr.U(y)), Gr.U(Nat.add(x, y)), Gr.add.nat(x, y))

def half.double(n: Nat) -> {Q.half(Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, z => 1n+z, Q.half(Nat.double(p)), p, half.double(p))

def quarter.of(+a: Nat) -> {Q.halved(2n, Nat.mul(8n, a)) == Note0(a) : Nat}:
  +e = {Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}} : Li.E}
  %Equal.sym(Nat, Nat.mul(8n, a), Nat.double(Nat.double(Nat.double(a))), Equal.sym(Nat, Nat.double(Nat.double(Nat.double(a))), Nat.mul(8n, a), (%Li.ev.ex(e, [a]) : {_ == Nat.mul(8n, a) : Nat}; Li.lineq([a], Li.E.ex(e), Li.Ex.mul{8n, Li.Ex.v{0n}}, {==})))) : {Q.halved(2n, _) == Note0(a) : Nat}
  %Equal.sym(Nat, Q.half(Nat.double(Nat.double(Nat.double(a)))), Nat.double(Nat.double(a)), half.double(Nat.double(Nat.double(a)))) : {Q.half(_) == Note0(a) : Nat}
  %Equal.sym(Nat, Q.half(Nat.double(Nat.double(a))), Nat.double(a), half.double(Nat.double(a))) : {_ == Note0(a) : Nat}
  Pc.two.is(a)

# the address of the place in bytes, as the number of a word
def quarter(+a: Nat, +f: Pc.Fits(Nat.mul(8n, a))) -> {Me.Bin.eval(Sh.Bin.shr{}, Gr.U(Nat.mul(8n, a)), 2) == Some{Gr.U(Note0(a))} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shr{}, Gr.U(Nat.mul(8n, a)), 2), Some{O.Right(Gr.U(Nat.mul(8n, a)), 2n)}, Some{Gr.U(Note0(a))}, Wo.shr(Gr.U(Nat.mul(8n, a)), 2),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, O.Right(Gr.U(Nat.mul(8n, a)), 2n), Gr.U(Note0(a)), Equal.trans(U32, O.Right(Gr.U(Nat.mul(8n, a)), 2n), Gr.U(Q.halved(2n, Nat.mul(8n, a))), Gr.U(Note0(a)), Fn.right(2n, Nat.mul(8n, a), f), Equal.cong(Nat, U32, z => Gr.U(z), Q.halved(2n, Nat.mul(8n, a)), Note0(a), quarter.of(a)))))

def twice(+x: Nat) -> {Me.Bin.eval(Sh.Bin.shl{}, Gr.U(x), 1) == Some{Gr.U(Ps.Two(x))} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, Gr.U(x), 1), Some{O.Left(Gr.U(x), 1n)}, Some{Gr.U(Ps.Two(x))}, Wo.shl(Gr.U(x), 1),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, O.Left(Gr.U(x), 1n), Gr.U(Ps.Two(x)), Equal.trans(U32, O.Left(Gr.U(x), 1n), Gr.U(Q.times2(1n, x)), Gr.U(Ps.Two(x)), Fn.left(1n, x), Equal.cong(Nat, U32, z => Gr.U(z), Q.times2(1n, x), Ps.Two(x), Pc.two.is(x)))))

# what a pass knows: the size of the frames, where the words behind the machine start, how far it came, and the word At.park
def Env(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +c: Nat) -> Data:
  K.P2(K.P2(Ps.Held(vs, Ma.Two(), Gr.U(two)), Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))), K.P2(Ps.Held(vs, G.CH(), Gr.U(c)), {Me.Read(v, 0, Gr.U(Nat.add(Sl.Slice.links(two), 119n))) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}))

def note.at(+vs: Vals(), +v: Mm.Buffers, +n: U32, +two: Nat, +a: Nat, +c: Nat, e: Env(vs, v, two, a, c), +i: Nat, +k: Nat, +f: Pc.Fits(Nat.mul(8n, a)), +ek: {k == Nat.add(c, i) : Nat}) -> {Me.Exp.eval(G.Park.word(Gr.U(i)), n, vs, v) == Some{Gr.U(Nat.add(Note0(a), k))} : Maybe<&2, U32>}:
  ((_, +hr), (+hc, +hp)) = e
  +l = Sl.Slice.links(two)
  +at = {op(Sh.Bin.add{}, G.V(G.Rel()), G.K(119), n, vs, v, Gr.U(l), Gr.U(119n), Gr.U(Nat.add(l, 119n)), hr, {==}, sum(l, 119n)) : {Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(119)), n, vs, v) == Some{Gr.U(Nat.add(l, 119n))} : Maybe<&2, U32>}}
  +w = {(%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(119)), n, vs, v), Some{Gr.U(Nat.add(l, 119n))}, at) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(v, 0, j)) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}; hp) : {Me.Exp.eval(G.M(G.K(119)), n, vs, v) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}}
  %Equal.sym(Nat, k, Nat.add(c, i), ek) : {Me.Exp.eval(G.Park.word(Gr.U(i)), n, vs, v) == Some{Gr.U(Nat.add(Note0(a), _))} : Maybe<&2, U32>}
  %K.add.assoc(Note0(a), c, i) : {Me.Exp.eval(G.Park.word(Gr.U(i)), n, vs, v) == Some{Gr.U(_)} : Maybe<&2, U32>}
  op(Sh.Bin.add{}, Ma.Add(Ma.Shr(G.M(G.K(119)), 2), G.V(G.CH())), G.K(Gr.U(i)), n, vs, v, Gr.U(Nat.add(Note0(a), c)), Gr.U(i), Gr.U(Nat.add(Nat.add(Note0(a), c), i)),
    op(Sh.Bin.add{}, Ma.Shr(G.M(G.K(119)), 2), G.V(G.CH()), n, vs, v, Gr.U(Note0(a)), Gr.U(c), Gr.U(Nat.add(Note0(a), c)), op(Sh.Bin.shr{}, G.M(G.K(119)), G.K(2), n, vs, v, Gr.U(Nat.mul(8n, a)), 2, Gr.U(Note0(a)), w, {==}, quarter(a, f)), hc, sum(Note0(a), c)), {==}, sum(Nat.add(Note0(a), c), i))

def deep.is(+two: Nat) -> {Ps.Two(Nat.add(64n, Nat.mul(1n, two))) == Frame0(two) : Nat}:
  Li.lineq([two], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{64n}, Li.Ex.mul{1n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==})

def frame.at(+vs: Vals(), +v: Mm.Buffers, +n: U32, +two: Nat, +a: Nat, +c: Nat, e: Env(vs, v, two, a, c), +i: Nat, +k: Nat, +ek: {k == Nat.add(c, i) : Nat}) -> {Me.Exp.eval(G.Park.local(Gr.U(i)), n, vs, v) == Some{Gr.U(Nat.add(Frame0(two), k))} : Maybe<&2, U32>}:
  ((+ht, _), (+hc, _)) = e
  +d1 = Nat.mul(1n, two)
  +dd = Nat.add(64n, d1)
  +mu = {op(Sh.Bin.mul{}, G.K(1), G.V(Ma.Two()), n, vs, v, Gr.U(1n), Gr.U(two), Gr.U(d1), {==}, ht, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.mul(Gr.U(1n), Gr.U(two)), Gr.U(d1), Fm.u32.mul(1n, two, {==}))) : {Me.Exp.eval(Ma.Mul(G.K(1), G.V(Ma.Two())), n, vs, v) == Some{Gr.U(d1)} : Maybe<&2, U32>}}
  +de = {op(Sh.Bin.add{}, G.K(64), Ma.Mul(G.K(1), G.V(Ma.Two())), n, vs, v, Gr.U(64n), Gr.U(d1), Gr.U(dd), {==}, mu, sum(64n, d1)) : {Me.Exp.eval(Ma.Deep(G.K(1)), n, vs, v) == Some{Gr.U(dd)} : Maybe<&2, U32>}}
  +f0 = {(%deep.is(two) : {Me.Exp.eval(Ma.Shl(Ma.Deep(G.K(1)), 1), n, vs, v) == Some{Gr.U(_)} : Maybe<&2, U32>}; op(Sh.Bin.shl{}, Ma.Deep(G.K(1)), G.K(1), n, vs, v, Gr.U(dd), 1, Gr.U(Ps.Two(dd)), de, {==}, twice(dd))) : {Me.Exp.eval(Ma.Shl(Ma.Deep(G.K(1)), 1), n, vs, v) == Some{Gr.U(Frame0(two))} : Maybe<&2, U32>}}
  %Equal.sym(Nat, k, Nat.add(c, i), ek) : {Me.Exp.eval(G.Park.local(Gr.U(i)), n, vs, v) == Some{Gr.U(Nat.add(Frame0(two), _))} : Maybe<&2, U32>}
  %K.add.assoc(Frame0(two), c, i) : {Me.Exp.eval(G.Park.local(Gr.U(i)), n, vs, v) == Some{Gr.U(_)} : Maybe<&2, U32>}
  op(Sh.Bin.add{}, Ma.Add(Ma.Shl(Ma.Deep(G.K(1)), 1), G.V(G.CH())), G.K(Gr.U(i)), n, vs, v, Gr.U(Nat.add(Frame0(two), c)), Gr.U(i), Gr.U(Nat.add(Nat.add(Frame0(two), c), i)),
    op(Sh.Bin.add{}, Ma.Shl(Ma.Deep(G.K(1)), 1), G.V(G.CH()), n, vs, v, Gr.U(Frame0(two)), Gr.U(c), Gr.U(Nat.add(Frame0(two), c)), f0, hc, sum(Frame0(two), c)), {==}, sum(Nat.add(Frame0(two), c), i))

# whether there is a word k of the frames
def inside(+vs: Vals(), +v: Mm.Buffers, +n: U32, +two: Nat, +a: Nat, +c: Nat, e: Env(vs, v, two, a, c), +i: Nat, +k: Nat, +ek: {k == Nat.add(c, i) : Nat}, +fk: Pc.Fits(k), +ft: Pc.Fits(Ps.Two(two))) ->
  {Me.Exp.eval(Ma.Lt(Ma.Add(G.V(G.CH()), G.K(Gr.U(i))), G.Park.frames()), n, vs, v) == Some{Me.Bit(Nat.is_lt(k, Ps.Two(two)))} : Maybe<&2, U32>}:
  ((+ht, _), (+hc, _)) = e
  op(Sh.Bin.lt{}, Ma.Add(G.V(G.CH()), G.K(Gr.U(i))), G.Park.frames(), n, vs, v, Gr.U(k), Gr.U(Ps.Two(two)), Me.Bit(Nat.is_lt(k, Ps.Two(two))),
    (%Equal.sym(Nat, k, Nat.add(c, i), ek) : {Me.Exp.eval(Ma.Add(G.V(G.CH()), G.K(Gr.U(i))), n, vs, v) == Some{Gr.U(_)} : Maybe<&2, U32>}; op(Sh.Bin.add{}, G.V(G.CH()), G.K(Gr.U(i)), n, vs, v, Gr.U(c), Gr.U(i), Gr.U(Nat.add(c, i)), hc, {==}, sum(c, i))),
    Pc.frames.eval(vs, n, v, two, ht), Equal.cong(Cmp, Maybe<&2, U32>, z => Some{Me.Bit(Cmp.is_lt(z))}, U32.cmp(Gr.U(k), Gr.U(Ps.Two(two))), Nat.cmp(k, Ps.Two(two)), Q.cmp(Nu.n32(), k, Ps.Two(two), fk, ft)))
