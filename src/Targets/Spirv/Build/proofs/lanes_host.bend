# The host between two dispatches of the lanes
# ============================================
#
# After the status 0 or 3 the host starts the next dispatch with the same buffers, but for the words 0 and 2 of control. After 4 one buffer may have got longer too, and the word 4 says how
# many pages it has. To is what the next dispatch starts with. LAW puts: that is Host.puts of lanes_now.bend, a step that N.Steps allows. LAW whole: the buffers keep whole pages.
# LAW said: the word 4 answers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Model/proofs/up.bend as Up
import ../../Model/proofs/pages.bend as Pg
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice_view.bend as Sv0
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What the host does
# ------------------

# more: the buffer a has k pages now
type Act is Data:
  Act.idle{}
  Act.more{a: U32, k: U32}

def Long(k: U32, d: Mm.Buffer) -> Mm.Buffer:
  match d:
    case Mm.Buffer{_, ws, cs}:
      Mm.Buffer{U32.mul(k, 16384), ws, cs}

def Grown(+v: Mm.Buffers, +a: U32, +k: U32) -> Mm.Buffers:
  Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, d => Mm.Buffers.with(v, a, Long(k, d)), Mm.Buffers.at(v, a)), v)

def Done(+v: Mm.Buffers, x: Act) -> Mm.Buffers:
  match x:
    case Act.idle{}:
      v
    case Act.more{+a, +k}:
      Sv.Spirv.with_control(Grown(v, a, k), 4, k)

# t: the turns of the next dispatch, less 1
def To(+v: Mm.Buffers, x: Act, t: Nat) -> Mm.Buffers:
  Sv.Spirv.with_control(Sv.Spirv.with_control(Done(v, x), 0, 0), 2, U32.from_nat(t))

# the memory or the arrays
def Place(+a: U32) -> Data:
  Gc.Alt({a == 1 : U32}, {a == 2 : U32})

# the buffer b has whole pages, fewer than 65536
def Whole(+v: Mm.Buffers, +b: U32) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(v, b) == Some{n} : Maybe<&2, U32>}, Up.Paged(n)))

# a buffer that got more pages is one of these two, and is not shorter than before
def Fine(+v: Mm.Buffers, x: Act) -> Data:
  match x:
    case Act.idle{}:
      Unit
    case Act.more{+a, +k}:
      Gc.And(Place(a), Gc.And(Up.Paged(U32.mul(k, 16384)), Hp.Ex(U32, n => Gc.And({W.Size(v, a) == Some{n} : Maybe<&2, U32>}, Gc.Le(U32.to_nat(n), U32.to_nat(U32.mul(k, 16384)))))))

def place.zero(+a: U32, h: Place(a)) -> No(U32.is_eq(0, a)):
  match h:
    case Inl{e}:
      %Equal.sym(U32, a, 1, e) : {U32.is_eq(0, _) == False{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(U32, a, 2, e) : {U32.is_eq(0, _) == False{} : Bool}
      {==}

def place.code(+a: U32, h: Place(a)) -> No(U32.is_eq(3, a)):
  match h:
    case Inl{e}:
      %Equal.sym(U32, a, 1, e) : {U32.is_eq(3, _) == False{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(U32, a, 2, e) : {U32.is_eq(3, _) == False{} : Bool}
      {==}

def place.back(+a: U32, h: Place(a)) -> No(U32.is_eq(a, 0)):
  Q.eq.sym(0, a, False{}, place.zero(a, h))

# A word of control
# -----------------

def Put(+bs: Mm.Buffers, +i: U32, +x: U32, m: MB()) -> Mm.Buffers:
  Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(bs, 0, Sv.Spirv.with_word(b, i, x)), m), bs)

def put.at.of(m: MB(), +bs: Mm.Buffers, +i: U32, +x: U32, +b: U32, h: No(U32.is_eq(b, 0))) -> {Mm.Buffers.at(Put(bs, i, x, m), b) == Mm.Buffers.at(bs, b) : MB()}:
  match m:
    case None{}:
      {==}
    case Some{+d}:
      W.with.other(bs, 0, Sv.Spirv.with_word(d, i, x), b, h)

# the other buffers stay
def put.at(+bs: Mm.Buffers, +i: U32, +x: U32, +b: U32, h: No(U32.is_eq(b, 0))) -> {Mm.Buffers.at(Sv.Spirv.with_control(bs, i, x), b) == Mm.Buffers.at(bs, b) : MB()}:
  put.at.of(Mm.Buffers.at(bs, 0), bs, i, x, b, h)

def Worded(+i: U32, +x: U32, m: MB()) -> MB():
  Maybe.map(&2, Mm.Buffer, Mm.Buffer, b => Sv.Spirv.with_word(b, i, x), m)

def put.zero.of(m: MB(), +bs: Mm.Buffers, +i: U32, +x: U32, e: {Mm.Buffers.at(bs, 0) == m : MB()}) -> {Mm.Buffers.at(Put(bs, i, x, m), 0) == Worded(i, x, m) : MB()}:
  match m:
    case None{}:
      e
    case Some{+d}:
      W.with.same(bs, 0, Sv.Spirv.with_word(d, i, x))

def put.zero(+bs: Mm.Buffers, +i: U32, +x: U32) -> {Mm.Buffers.at(Sv.Spirv.with_control(bs, i, x), 0) == Worded(i, x, Mm.Buffers.at(bs, 0)) : MB()}:
  put.zero.of(Mm.Buffers.at(bs, 0), bs, i, x, {==})

def Look(m: MB(), +j: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, j))

def worded.other(m: MB(), +i: U32, x: U32, +j: U32, h: No(U32.is_eq(j, i))) -> {Look(Worded(i, x, m), j) == Look(m, j) : Maybe<&2, U32>}:
  match m x:
    case None{} _:
      {==}
    case Some{+d} U32{+w}:
      W.word.other(d, i, U32{w}, j, h)

# the other words of control stay
def put.other(+bs: Mm.Buffers, +i: U32, +x: U32, +j: U32, h: No(U32.is_eq(j, i))) -> {Me.Read(Sv.Spirv.with_control(bs, i, x), 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}:
  %Equal.sym(MB(), Mm.Buffers.at(Sv.Spirv.with_control(bs, i, x), 0), Worded(i, x, Mm.Buffers.at(bs, 0)), put.zero(bs, i, x)) : {Look(_, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}
  worded.other(Mm.Buffers.at(bs, 0), i, x, j, h)

# whether control has the word i
def Has(+v: Mm.Buffers, +i: U32) -> Data:
  Hp.Ex(Mm.Buffer, d => Gc.And({Mm.Buffers.at(v, 0) == Some{d} : MB()}, Yes(Me.Has(d, i))))

def worded.has(d: Mm.Buffer, +i: U32, x: U32, +j: U32) -> {Me.Has(Sv.Spirv.with_word(d, i, x), j) == Me.Has(d, j) : Bool}:
  match d x:
    case Mm.Buffer{_, _, _} U32{_}:
      {==}

def worded.same(+d: Mm.Buffer, +i: U32, x: U32, h: Yes(Me.Has(d, i))) -> {Me.Read.of(Sv.Spirv.with_word(d, i, x), i) == Some{x} : Maybe<&2, U32>}:
  match x:
    case U32{+w}:
      W.word.same(d, i, U32{w}, h)

def put.has(+bs: Mm.Buffers, +i: U32, +x: U32, +j: U32, h: Has(bs, j)) -> Has(Sv.Spirv.with_control(bs, i, x), j):
  (+d, (+e, +y)) = h
  (Sv.Spirv.with_word(d, i, x),
    ((%e : {Mm.Buffers.at(Sv.Spirv.with_control(bs, i, x), 0) == Worded(i, x, _) : MB()}; put.zero(bs, i, x)),
      Equal.trans(Bool, Me.Has(Sv.Spirv.with_word(d, i, x), j), Me.Has(d, j), True{}, worded.has(d, i, x, j), y)))

# the word that was put is there
def put.there(+bs: Mm.Buffers, +i: U32, +x: U32, h: Has(bs, i)) -> {Me.Read(Sv.Spirv.with_control(bs, i, x), 0, i) == Some{x} : Maybe<&2, U32>}:
  (+d, (+e, y)) = h
  %Equal.sym(MB(), Mm.Buffers.at(Sv.Spirv.with_control(bs, i, x), 0), Worded(i, x, Mm.Buffers.at(bs, 0)), put.zero(bs, i, x)) : {Look(_, i) == Some{x} : Maybe<&2, U32>}
  %Equal.sym(MB(), Mm.Buffers.at(bs, 0), Some{d}, e) : {Look(Worded(i, x, _), i) == Some{x} : Maybe<&2, U32>}
  worded.same(d, i, x, y)

# A longer buffer
# ---------------

def Grow.of(+v: Mm.Buffers, +a: U32, +k: U32, m: MB()) -> Mm.Buffers:
  Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, d => Mm.Buffers.with(v, a, Long(k, d)), m), v)

def grown.other.of(m: MB(), +v: Mm.Buffers, +a: U32, +k: U32, +b: U32, h: No(U32.is_eq(b, a))) -> {Mm.Buffers.at(Grow.of(v, a, k, m), b) == Mm.Buffers.at(v, b) : MB()}:
  match m:
    case None{}:
      {==}
    case Some{+d}:
      W.with.other(v, a, Long(k, d), b, h)

def grown.other(+v: Mm.Buffers, +a: U32, +k: U32, +b: U32, h: No(U32.is_eq(b, a))) -> {Mm.Buffers.at(Grown(v, a, k), b) == Mm.Buffers.at(v, b) : MB()}:
  grown.other.of(Mm.Buffers.at(v, a), v, a, k, b, h)

def grown.same(+v: Mm.Buffers, +a: U32, +k: U32, +d: Mm.Buffer, e: {Mm.Buffers.at(v, a) == Some{d} : MB()}) -> {Mm.Buffers.at(Grown(v, a, k), a) == Some{Long(k, d)} : MB()}:
  %Equal.sym(MB(), Mm.Buffers.at(v, a), Some{d}, e) : {Mm.Buffers.at(Grow.of(v, a, k, _), a) == Some{Long(k, d)} : MB()}
  W.with.same(v, a, Long(k, d))

# The next buffers
# ----------------

# two words of control more change no other buffer
def to.at(+v: Mm.Buffers, +x: Act, +t: Nat, +b: U32, +h: No(U32.is_eq(b, 0))) -> {Mm.Buffers.at(To(v, x, t), b) == Mm.Buffers.at(Done(v, x), b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(To(v, x, t), b), Mm.Buffers.at(Sv.Spirv.with_control(Done(v, x), 0, 0), b), Mm.Buffers.at(Done(v, x), b),
    put.at(Sv.Spirv.with_control(Done(v, x), 0, 0), 2, U32.from_nat(t), b, h), put.at(Done(v, x), 0, 0, b, h))

def done.word(+v: Mm.Buffers, x: Act, +j: U32, h: No(U32.is_eq(j, 4)), f: Fine(v, x)) -> {Me.Read(Done(v, x), 0, j) == Me.Read(v, 0, j) : Maybe<&2, U32>}:
  match x f:
    case Act.idle{} _:
      {==}
    case Act.more{+a, +k} Tuple{+p, _}:
      Equal.trans(Maybe<&2, U32>, Me.Read(Sv.Spirv.with_control(Grown(v, a, k), 4, k), 0, j), Me.Read(Grown(v, a, k), 0, j), Me.Read(v, 0, j),
        put.other(Grown(v, a, k), 4, k, j, h), Equal.cong(MB(), Maybe<&2, U32>, m => Look(m, j), Mm.Buffers.at(Grown(v, a, k), 0), Mm.Buffers.at(v, 0), grown.other(v, a, k, 0, place.zero(a, p))))

# j is none of the words that the host writes
def Far(+j: U32) -> Data:
  Gc.And(No(U32.is_eq(j, 0)), Gc.And(No(U32.is_eq(j, 2)), No(U32.is_eq(j, 4))))

def to.word(+v: Mm.Buffers, +x: Act, +t: Nat, +j: U32, h: Far(j), f: Fine(v, x)) -> {Me.Read(To(v, x, t), 0, j) == Me.Read(v, 0, j) : Maybe<&2, U32>}:
  (h0, (h2, h4)) = h
  +d = {Done(v, x) : Mm.Buffers}
  +c = {Sv.Spirv.with_control(d, 0, 0) : Mm.Buffers}
  Equal.trans(Maybe<&2, U32>, Me.Read(To(v, x, t), 0, j), Me.Read(c, 0, j), Me.Read(v, 0, j), put.other(c, 2, U32.from_nat(t), j, h2),
    Equal.trans(Maybe<&2, U32>, Me.Read(c, 0, j), Me.Read(d, 0, j), Me.Read(v, 0, j), put.other(d, 0, 0, j, h0), done.word(v, x, j, h4, f)))

def done.code(+v: Mm.Buffers, x: Act, f: Fine(v, x)) -> {Mm.Buffers.at(Done(v, x), 3) == Mm.Buffers.at(v, 3) : MB()}:
  match x f:
    case Act.idle{} _:
      {==}
    case Act.more{+a, +k} Tuple{+p, _}:
      Equal.trans(MB(), Mm.Buffers.at(Sv.Spirv.with_control(Grown(v, a, k), 4, k), 3), Mm.Buffers.at(Grown(v, a, k), 3), Mm.Buffers.at(v, 3), put.at(Grown(v, a, k), 4, k, 3, {==}), grown.other(v, a, k, 3, place.code(a, p)))

# The words of a slice
# --------------------

def far.one(+c: Nat, +j: Nat, +fc: Yes(Nu.fits(Nm.n32(), c)), +fj: Yes(Nu.fits(Nm.n32(), j)), h: Yes(Nat.is_lt(c, j))) -> No(U32.is_eq(Gr.U(j), Gr.U(c))):
  Q.eq.sym(Gr.U(c), Gr.U(j), False{}, Sv0.u.ne.if(U32.is_eq(Gr.U(c), Gr.U(j)), c, j, fc, fj, h, {==}))

def far(+j: Nat, +fj: Yes(Nu.fits(Nm.n32(), j)), +h: Yes(Nat.is_lt(4n, j))) -> Far(Gr.U(j)):
  (far.one(0n, j, {==}, fj, K.le.lt.lt(0n, 4n, j, {==}, h)), (far.one(2n, j, {==}, fj, K.le.lt.lt(2n, 4n, j, {==}, h)), far.one(4n, j, {==}, fj, h)))

def words(n: Nat, +i: Nat, +v: Mm.Buffers, +x: Act, +t: Nat, +hi: Yes(Nat.is_lt(4n, i)), +fits: Yes(Nu.fits(Nm.n32(), Nat.add(i, n))), +f: Fine(v, x)) -> S.Words.both(n, v, 0, i, To(v, x, t), 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +fp = {Nu.fits.le(Nm.n32(), Nat.add(i, p), Nat.add(i, 1n+p), K.le.mono(i, p, 1n+p, K.le.succ(p, p, K.le.refl(p))), fits) : Yes(Nu.fits(Nm.n32(), Nat.add(i, p)))}
      (Equal.sym(Maybe<&2, U32>, Me.Read(To(v, x, t), 0, Gr.U(Nat.add(i, p))), Me.Read(v, 0, Gr.U(Nat.add(i, p))),
        to.word(v, x, t, Gr.U(Nat.add(i, p)), far(Nat.add(i, p), fp, K.lt.add(4n, i, p, hi)), f)), words(p, i, v, x, t, hi, fp, f))

# The memory and the arrays
# -------------------------

def long.read(+d: Mm.Buffer, +k: U32, +i: U32, h: Yes(U32.is_lt(i, Mm.Buffer.size(d))), g: Yes(U32.is_lt(i, U32.mul(k, 16384)))) -> {Me.Read.of(d, i) == Me.Read.of(Long(k, d), i) : Maybe<&2, U32>}:
  match d h:
    case Mm.Buffer{+s, +ws, +cs} h:
      %Equal.sym(Bool, U32.is_lt(i, s), True{}, h) : {Bool.pick(Maybe<&2, U32>, U32.is_lt(i, 1073741824) && _, Some{U32{Mm.Buffer.word(Mm.Buffer{s, ws, cs}, i)}}, None{}) == Me.Read.of(Mm.Buffer{U32.mul(k, 16384), ws, cs}, i) : Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_lt(i, U32.mul(k, 16384)), True{}, g) : {Bool.pick(Maybe<&2, U32>, U32.is_lt(i, 1073741824) && True{}, Some{U32{Mm.Buffer.word(Mm.Buffer{s, ws, cs}, i)}}, None{}) ==
        Bool.pick(Maybe<&2, U32>, U32.is_lt(i, 1073741824) && _, Some{U32{Mm.Buffer.word(Mm.Buffer{U32.mul(k, 16384), ws, cs}, i)}}, None{}) : Maybe<&2, U32>}
      {==}

# p is less than the number s
def under(+p: Nat, +s: U32, +h: Yes(Nat.is_lt(p, U32.to_nat(s)))) -> Yes(U32.is_lt(Gr.U(p), s)):
  +fs = {Na.to.fits(s) : Yes(Nu.fits(Nm.n32(), U32.to_nat(s)))}
  +fp = {Nu.fits.le(Nm.n32(), p, U32.to_nat(s), K.lt.weak(p, U32.to_nat(s), h), fs) : Yes(Nu.fits(Nm.n32(), p))}
  Equal.trans(Bool, U32.is_lt(Gr.U(p), s), Nat.is_lt(U32.to_nat(Gr.U(p)), U32.to_nat(s)), True{}, Na.lt.to(Gr.U(p), s),
    (%Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, Nu.fits.eq(Nm.n32(), p, fp)) : {Nat.is_lt(_, U32.to_nat(s)) == True{} : Bool}; h))

# the first n words of two buffers of which the second one is longer
def longs(n: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +d: Mm.Buffer, +k: U32, +e1: {Mm.Buffers.at(v, b) == Some{d} : MB()}, +e2: {Mm.Buffers.at(w, b) == Some{Long(k, d)} : MB()},
  +h: Gc.Le(n, U32.to_nat(Mm.Buffer.size(d))), +g: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(k, 16384)))) -> S.Words.both(n, v, b, 0n, w, b, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +s = {Mm.Buffer.size(d) : U32}
      +l = {K.le.lt(p, U32.to_nat(s), h) : Yes(Nat.is_lt(p, U32.to_nat(s)))}
      +l2 = {K.lt.le.lt(p, U32.to_nat(s), U32.to_nat(U32.mul(k, 16384)), l, g) : Yes(Nat.is_lt(p, U32.to_nat(U32.mul(k, 16384))))}
      ((%Equal.sym(MB(), Mm.Buffers.at(v, b), Some{d}, e1) : {Look(_, Gr.U(p)) == Me.Read(w, b, Gr.U(p)) : Maybe<&2, U32>};
        %Equal.sym(MB(), Mm.Buffers.at(w, b), Some{Long(k, d)}, e2) : {Me.Read.of(d, Gr.U(p)) == Look(_, Gr.U(p)) : Maybe<&2, U32>};
        long.read(d, k, Gr.U(p), under(p, s, l), under(p, U32.mul(k, 16384), l2))), longs(p, v, w, b, d, k, e1, e2, K.le.trans(p, 1n+p, U32.to_nat(s), K.le.succ(p, p, K.le.refl(p)), h), g))

# the same buffer
def sames(n: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : MB()}) -> S.Words.both(n, v, b, 0n, w, b, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Equal.cong(MB(), Maybe<&2, U32>, m => Look(m, Gr.U(p)), Mm.Buffers.at(v, b), Mm.Buffers.at(w, b), Equal.sym(MB(), Mm.Buffers.at(w, b), Mm.Buffers.at(v, b), e)), sames(p, v, w, b, e))

# the buffer whose size is n
def Sized(+v: Mm.Buffers, +b: U32, +n: U32) -> Data:
  Hp.Ex(Mm.Buffer, d => Gc.And({Mm.Buffers.at(v, b) == Some{d} : MB()}, {Mm.Buffer.size(d) == n : U32}))

def sized.of(m: MB(), +v: Mm.Buffers, +b: U32, +n: U32, +e: {Mm.Buffers.at(v, b) == m : MB()}, h: {Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), m) == Some{n} : Maybe<&2, U32>}) -> Sized(v, b, n):
  match m:
    case None{}:
      K.none.some(U32, Sized(v, b, n), n, h)
    case Some{+d}:
      (d, (e, K.some.inj(U32, Mm.Buffer.size(d), n, h)))

def sized(+v: Mm.Buffers, +b: U32, +n: U32, h: {W.Size(v, b) == Some{n} : Maybe<&2, U32>}) -> Sized(v, b, n):
  sized.of(Mm.Buffers.at(v, b), v, b, n, {==}, h)

def long.size(d: Mm.Buffer, +k: U32) -> {Mm.Buffer.size(Long(k, d)) == U32.mul(k, 16384) : U32}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def size.of(+v: Mm.Buffers, +b: U32, +d: Mm.Buffer, e: {Mm.Buffers.at(v, b) == Some{d} : MB()}) -> {W.Size(v, b) == Some{Mm.Buffer.size(d)} : Maybe<&2, U32>}:
  %Equal.sym(MB(), Mm.Buffers.at(v, b), Some{d}, e) : {Maybe.map(&2, Mm.Buffer, U32, z => Mm.Buffer.size(z), _) == Some{Mm.Buffer.size(d)} : Maybe<&2, U32>}
  {==}

# what is known of the buffer b after the host
def Kept(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32) -> Data:
  Gc.And(N.Longer(v, w, b), Whole(w, b))

def kept.same(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : MB()}, h: Whole(v, b)) -> Kept(v, w, b):
  (+n, (+s, p)) = h
  ((n, (s, sames(U32.to_nat(n), v, w, b, e))), (n, ((%Equal.sym(MB(), Mm.Buffers.at(w, b), Mm.Buffers.at(v, b), e) : {Maybe.map(&2, Mm.Buffer, U32, z => Mm.Buffer.size(z), _) == Some{n} : Maybe<&2, U32>}; s), p)))

def kept.long.at(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +k: U32, +d: Mm.Buffer, +e1: {Mm.Buffers.at(v, b) == Some{d} : MB()}, +e2: {Mm.Buffers.at(w, b) == Some{Long(k, d)} : MB()},
  +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(k, 16384))), p: Up.Paged(U32.mul(k, 16384))) -> Kept(v, w, b):
  ((Mm.Buffer.size(d), (size.of(v, b, d, e1), longs(U32.to_nat(Mm.Buffer.size(d)), v, w, b, d, k, e1, e2, K.le.refl(U32.to_nat(Mm.Buffer.size(d))), le))),
    (U32.mul(k, 16384), ((%long.size(d, k) : {W.Size(w, b) == Some{_} : Maybe<&2, U32>}; size.of(w, b, Long(k, d), e2)), p)))

def kept.long(+v: Mm.Buffers, +t: Nat, +b: U32, +k: U32, +n: U32, +h0: No(U32.is_eq(b, 0)), +le: Gc.Le(U32.to_nat(n), U32.to_nat(U32.mul(k, 16384))), +p: Up.Paged(U32.mul(k, 16384)), z: Sized(v, b, n)) ->
  Kept(v, To(v, Act.more{b, k}, t), b):
  (+d, (+e, +s)) = z
  kept.long.at(v, To(v, Act.more{b, k}, t), b, k, d, e,
    Equal.trans(MB(), Mm.Buffers.at(To(v, Act.more{b, k}, t), b), Mm.Buffers.at(Done(v, Act.more{b, k}), b), Some{Long(k, d)}, to.at(v, Act.more{b, k}, t, b, h0),
      Equal.trans(MB(), Mm.Buffers.at(Done(v, Act.more{b, k}), b), Mm.Buffers.at(Grown(v, b, k), b), Some{Long(k, d)}, put.at(Grown(v, b, k), 4, k, b, h0), grown.same(v, b, k, d, e))),
    (%Equal.sym(U32, Mm.Buffer.size(d), n, s) : Gc.Le(U32.to_nat(_), U32.to_nat(U32.mul(k, 16384))); le), p)

def kept.more.if(q: Bool, +v: Mm.Buffers, +t: Nat, +a: U32, +k: U32, +b: U32, +pb: Place(b), +e: {U32.is_eq(b, a) == q : Bool}, f: Fine(v, Act.more{a, k}), h: Whole(v, b)) -> Kept(v, To(v, Act.more{a, k}, t), b):
  match q f:
    case True{} Tuple{+pa, Tuple{+p, Tuple{+n, Tuple{+s, +le}}}}:
      %Equal.sym(U32, b, a, Q.eq.of(b, a, e)) : Kept(v, To(v, Act.more{a, k}, t), _)
      kept.long(v, t, a, k, n, place.back(a, pa), le, p, sized(v, a, n, s))
    case False{} _:
      kept.same(v, To(v, Act.more{a, k}, t), b,
        Equal.trans(MB(), Mm.Buffers.at(To(v, Act.more{a, k}, t), b), Mm.Buffers.at(Done(v, Act.more{a, k}), b), Mm.Buffers.at(v, b), to.at(v, Act.more{a, k}, t, b, place.back(b, pb)),
          Equal.trans(MB(), Mm.Buffers.at(Done(v, Act.more{a, k}), b), Mm.Buffers.at(Grown(v, a, k), b), Mm.Buffers.at(v, b), put.at(Grown(v, a, k), 4, k, b, place.back(b, pb)), grown.other(v, a, k, b, e))), h)

def kept(+v: Mm.Buffers, x: Act, +t: Nat, +b: U32, +pb: Place(b), f: Fine(v, x), h: Whole(v, b)) -> Kept(v, To(v, x, t), b):
  match x:
    case Act.idle{}:
      kept.same(v, To(v, Act.idle{}, t), b, to.at(v, Act.idle{}, t, b, place.back(b, pb)), h)
    case Act.more{+a, +k}:
      kept.more.if(U32.is_eq(b, a), v, t, a, k, b, pb, {==}, f, h)

def long.all(d: Mm.Buffer, +k: U32) -> {N.Buffer.all(Some{Long(k, d)}) == N.Buffer.all(Some{d}) : Maybe<&2, Mt.Tree<Word(Nm.n32())>>}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def grown.all.at(+v: Mm.Buffers, +a: U32, +k: U32, h: Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(v, a) == Some{d} : MB()})) -> {N.Buffer.all(Mm.Buffers.at(Grown(v, a, k), a)) == N.Buffer.all(Mm.Buffers.at(v, a)) : Maybe<&2, Mt.Tree<Word(Nm.n32())>>}:
  (+d, +e) = h
  Equal.trans(Maybe<&2, Mt.Tree<Word(Nm.n32())>>, N.Buffer.all(Mm.Buffers.at(Grown(v, a, k), a)), N.Buffer.all(Some{Long(k, d)}), N.Buffer.all(Mm.Buffers.at(v, a)), Equal.cong(MB(), Maybe<&2, Mt.Tree<Word(Nm.n32())>>, m => N.Buffer.all(m), Mm.Buffers.at(Grown(v, a, k), a), Some{Long(k, d)}, grown.same(v, a, k, d, e)),
    Equal.trans(Maybe<&2, Mt.Tree<Word(Nm.n32())>>, N.Buffer.all(Some{Long(k, d)}), N.Buffer.all(Some{d}), N.Buffer.all(Mm.Buffers.at(v, a)), long.all(d, k), Equal.cong(MB(), Maybe<&2, Mt.Tree<Word(Nm.n32())>>, m => N.Buffer.all(m), Some{d}, Mm.Buffers.at(v, a), Equal.sym(MB(), Mm.Buffers.at(v, a), Some{d}, e))))

def grown.all(q: Bool, +v: Mm.Buffers, +a: U32, +k: U32, +e: {U32.is_eq(2, a) == q : Bool}, h: Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(v, a) == Some{d} : MB()})) -> {N.Buffer.all(Mm.Buffers.at(Grown(v, a, k), 2)) == N.Buffer.all(Mm.Buffers.at(v, 2)) : Maybe<&2, Mt.Tree<Word(Nm.n32())>>}:
  match q:
    case True{}:
      %Equal.sym(U32, 2, a, Q.eq.of(2, a, e)) : {N.Buffer.all(Mm.Buffers.at(Grown(v, a, k), _)) == N.Buffer.all(Mm.Buffers.at(v, _)) : Maybe<&2, Mt.Tree<Word(Nm.n32())>>}
      grown.all.at(v, a, k, h)
    case False{}:
      Equal.cong(MB(), Maybe<&2, Mt.Tree<Word(Nm.n32())>>, m => N.Buffer.all(m), Mm.Buffers.at(Grown(v, a, k), 2), Mm.Buffers.at(v, 2), grown.other(v, a, k, 2, e))

def has.one(+v: Mm.Buffers, +a: U32, +n: U32, h: Sized(v, a, n)) -> Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(v, a) == Some{d} : MB()}):
  (d, (e, _)) = h
  (d, e)

def done.all(+v: Mm.Buffers, x: Act, f: Fine(v, x)) -> {N.Buffer.all(Mm.Buffers.at(Done(v, x), 2)) == N.Buffer.all(Mm.Buffers.at(v, 2)) : Maybe<&2, Mt.Tree<Word(Nm.n32())>>}:
  match x f:
    case Act.idle{} _:
      {==}
    case Act.more{+a, +k} Tuple{_, Tuple{_, Tuple{+n, Tuple{+s, _}}}}:
      Equal.trans(Maybe<&2, Mt.Tree<Word(Nm.n32())>>, N.Buffer.all(Mm.Buffers.at(Done(v, Act.more{a, k}), 2)), N.Buffer.all(Mm.Buffers.at(Grown(v, a, k), 2)), N.Buffer.all(Mm.Buffers.at(v, 2)),
        Equal.cong(MB(), Maybe<&2, Mt.Tree<Word(Nm.n32())>>, m => N.Buffer.all(m), Mm.Buffers.at(Done(v, Act.more{a, k}), 2), Mm.Buffers.at(Grown(v, a, k), 2), put.at(Grown(v, a, k), 4, k, 2, {==})), grown.all(U32.is_eq(2, a), v, a, k, {==}, has.one(v, a, n, sized(v, a, n, s))))

# The laws
# --------

# the host was asked for nothing, or for pages
def Quiet(+v: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, 0, 0), S.Control.is(v, 0, 4))

# LAW: the step of the host is one that the state of the lanes allows
def puts(+v: Mm.Buffers, +x: Act, +t: Nat, +two: Nat, +small: Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +f: Fine(v, x), qu: Quiet(v), h1: Whole(v, 1), h2: Whole(v, 2)) -> N.Host.puts(v, To(v, x, t), two):
  ((words(28n, 6n, v, x, t, {==}, {==}, f), (qu, (words(3n, 35n, v, x, t, {==}, {==}, f), (words(Nat.sub(Sl.Slice.size(two), 39n), 39n, v, x, t, {==}, small, f),
    (Inl{to.word(v, x, t, 34, ({==}, ({==}, {==})), f)}, (Inl{to.word(v, x, t, 38, ({==}, ({==}, {==})), f)},
      (K.p2.fst(N.Longer(v, To(v, x, t), 1), Whole(To(v, x, t), 1), kept(v, x, t, 1, Inl{{==}}, f, h1)), (K.p2.fst(N.Longer(v, To(v, x, t), 2), Whole(To(v, x, t), 2), kept(v, x, t, 2, Inr{{==}}, f, h2)),
        Equal.trans(MB(), Mm.Buffers.at(To(v, x, t), 3), Mm.Buffers.at(Done(v, x), 3), Mm.Buffers.at(v, 3), to.at(v, x, t, 3, {==}), done.code(v, x, f)))))))))),
    Equal.trans(Maybe<&2, Mt.Tree<Word(Nm.n32())>>, N.Buffer.all(Mm.Buffers.at(To(v, x, t), 2)), N.Buffer.all(Mm.Buffers.at(Done(v, x), 2)), N.Buffer.all(Mm.Buffers.at(v, 2)), Equal.cong(MB(), Maybe<&2, Mt.Tree<Word(Nm.n32())>>, m => N.Buffer.all(m), Mm.Buffers.at(To(v, x, t), 2), Mm.Buffers.at(Done(v, x), 2), to.at(v, x, t, 2, {==})), done.all(v, x, f)))

# LAW: the memory and the arrays keep whole pages
def whole(+v: Mm.Buffers, +x: Act, +t: Nat, +b: U32, +pb: Place(b), f: Fine(v, x), h: Whole(v, b)) -> Whole(To(v, x, t), b):
  K.p2.snd(N.Longer(v, To(v, x, t), b), Whole(To(v, x, t), b), kept(v, x, t, b, pb, f, h))

def grown.has(+v: Mm.Buffers, +a: U32, +k: U32, +pa: Place(a), +j: U32, h: Has(v, j)) -> Has(Grown(v, a, k), j):
  (+d, (+e, y)) = h
  (d, (Equal.trans(MB(), Mm.Buffers.at(Grown(v, a, k), 0), Mm.Buffers.at(v, 0), Some{d}, grown.other(v, a, k, 0, place.zero(a, pa)), e), y))

def said.at(+v: Mm.Buffers, +a: U32, +k: U32, +t: Nat, +pa: Place(a), +h: Has(v, 4), z: Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(v, a) == Some{d} : MB()})) -> N.Pages.said(To(v, Act.more{a, k}, t), a):
  (+d, +e) = z
  +g = {Grown(v, a, k) : Mm.Buffers}
  +c4 = {Sv.Spirv.with_control(g, 4, k) : Mm.Buffers}
  +c0 = {Sv.Spirv.with_control(c4, 0, 0) : Mm.Buffers}
  +w = {To(v, Act.more{a, k}, t) : Mm.Buffers}
  +b0 = {place.back(a, pa) : No(U32.is_eq(a, 0))}
  (k, (Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 4), Me.Read(c0, 0, 4), Some{k}, put.other(c0, 2, U32.from_nat(t), 4, {==}),
    Equal.trans(Maybe<&2, U32>, Me.Read(c0, 0, 4), Me.Read(c4, 0, 4), Some{k}, put.other(c4, 0, 0, 4, {==}), put.there(g, 4, k, grown.has(v, a, k, pa, 4, h)))),
    (%long.size(d, k) : {W.Size(w, a) == Some{_} : Maybe<&2, U32>};
      size.of(w, a, Long(k, d), Equal.trans(MB(), Mm.Buffers.at(w, a), Mm.Buffers.at(c4, a), Some{Long(k, d)}, to.at(v, Act.more{a, k}, t, a, b0),
        Equal.trans(MB(), Mm.Buffers.at(c4, a), Mm.Buffers.at(g, a), Some{Long(k, d)}, put.at(g, 4, k, a, b0), grown.same(v, a, k, d, e)))))))

# LAW: after more pages, or a refusal, the word 4 says how many there are
def said(+v: Mm.Buffers, +a: U32, +k: U32, +t: Nat, f: Fine(v, Act.more{a, k}), +h: Has(v, 4)) -> N.Pages.said(To(v, Act.more{a, k}, t), a):
  (+pa, (_, (+n, (s, _)))) = f
  said.at(v, a, k, t, pa, h, has.one(v, a, n, sized(v, a, n, s)))

# LAW: no question is open
def open(+v: Mm.Buffers, +t: Nat, +x: Act, h: Has(Done(v, x), 0)) -> S.Control.is(To(v, x, t), 0, 0):
  +d = {Done(v, x) : Mm.Buffers}
  Equal.trans(Maybe<&2, U32>, Me.Read(To(v, x, t), 0, 0), Me.Read(Sv.Spirv.with_control(d, 0, 0), 0, 0), Some{0}, put.other(Sv.Spirv.with_control(d, 0, 0), 2, U32.from_nat(t), 0, {==}), put.there(d, 0, 0, h))

# The model
# ---------

# what the host makes of a request for n pages is such an act
def Acts(+v: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32) -> Data:
  Hp.Ex(U32, k => Gc.And({Sv.Spirv.grow(v, a, n, x, most) == Some{Done(v, Act.more{a, k})} : Maybe<&2, Mm.Buffers>}, Fine(v, Act.more{a, k})))

def Given(+v: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, m: MB()) -> Maybe<&2, Mm.Buffers>:
  Maybe.map(&2, Mm.Buffer, Mm.Buffers, +b => Sv.Spirv.with_pages(v, a, b, Sv.Spirv.grown(x, Sv.Spirv.pages(b), n, most)), m)

def given(+v: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, d: Mm.Buffer, +k: U32, +ek: {Sv.Spirv.grown(x, Sv.Spirv.pages(d), n, most) == k : U32}) ->
  {Given(v, a, n, x, most, Some{d}) == Some{Sv.Spirv.with_control(Grow.of(v, a, k, Some{d}), 4, k)} : Maybe<&2, Mm.Buffers>}:
  match d:
    case Mm.Buffer{+s, +ws, +cs}:
      %ek : {Some{Sv.Spirv.with_pages(v, a, Mm.Buffer{s, ws, cs}, Sv.Spirv.grown(x, Sv.Spirv.pages(Mm.Buffer{s, ws, cs}), n, most))} == Some{Sv.Spirv.with_control(Grow.of(v, a, _, Some{Mm.Buffer{s, ws, cs}}), 4, _)} : Maybe<&2, Mm.Buffers>}
      {==}

def acts.pick(+v: Mm.Buffers, +a: U32, pa: Place(a), +y: Maybe<&2, Mm.Buffers>) -> {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(a, 3), y, None{}) == y : Maybe<&2, Mm.Buffers>}:
  match pa:
    case Inl{e}:
      %Equal.sym(U32, a, 1, e) : {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(_, 3), y, None{}) == y : Maybe<&2, Mm.Buffers>}
      {==}
    case Inr{e}:
      %Equal.sym(U32, a, 2, e) : {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(_, 3), y, None{}) == y : Maybe<&2, Mm.Buffers>}
      {==}

def acts.of(+v: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +pa: Place(a), +u: U32, +es: {W.Size(v, a) == Some{u} : Maybe<&2, U32>}, +p: Up.Paged(u), +hm: Pg.Low(most), z: Sized(v, a, u)) -> Acts(v, a, n, x, most):
  (+d, (+e, +s)) = z
  +k = {Sv.Spirv.grown(x, U32.div(u, 16384), n, most) : U32}
  +g = {Pg.grown(x, u, n, most, p, hm) : K.P2({Nat.is_le(U32.to_nat(u), U32.to_nat(U32.mul(k, 16384))) == True{} : Bool}, Up.Paged(U32.mul(k, 16384)))}
  (k, (Equal.trans(Maybe<&2, Mm.Buffers>, Sv.Spirv.grow(v, a, n, x, most), Given(v, a, n, x, most, Mm.Buffers.at(v, a)), Some{Done(v, Act.more{a, k})}, acts.pick(v, a, pa, Given(v, a, n, x, most, Mm.Buffers.at(v, a))),
    (%Equal.sym(MB(), Mm.Buffers.at(v, a), Some{d}, e) : {Given(v, a, n, x, most, _) == Some{Sv.Spirv.with_control(Grow.of(v, a, k, _), 4, k)} : Maybe<&2, Mm.Buffers>};
      given(v, a, n, x, most, d, k, Equal.cong(U32, U32, q => Sv.Spirv.grown(x, U32.div(q, 16384), n, most), Mm.Buffer.size(d), u, s)))),
    (pa, (K.p2.snd({Nat.is_le(U32.to_nat(u), U32.to_nat(U32.mul(k, 16384))) == True{} : Bool}, Up.Paged(U32.mul(k, 16384)), g),
      (u, (es, K.p2.fst({Nat.is_le(U32.to_nat(u), U32.to_nat(U32.mul(k, 16384))) == True{} : Bool}, Up.Paged(U32.mul(k, 16384)), g)))))))

# LAW: a request for pages of a buffer with whole pages, granted or refused. most: the most pages of the host (Pg.most)
def acts(+v: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +pa: Place(a), h: Whole(v, a), +hm: Pg.Low(most)) -> Acts(v, a, n, x, most):
  (+u, (+es, +p)) = h
  acts.of(v, a, n, x, most, pa, u, es, p, hm, sized(v, a, u, es))

# What was asked
# --------------

def has.word(b: Bool, +d: Mm.Buffer, +j: U32, +y: U32, +e: {Me.Has(d, j) == b : Bool}, h: {Bool.pick(Maybe<&2, U32>, b, Some{U32{Mm.Buffer.word(d, j)}}, None{}) == Some{y} : Maybe<&2, U32>}) -> Yes(Me.Has(d, j)):
  match b:
    case True{}:
      e
    case False{}:
      K.none.some(U32, Yes(Me.Has(d, j)), y, h)

def has.of(m: MB(), +v: Mm.Buffers, +j: U32, +y: U32, +e: {Mm.Buffers.at(v, 0) == m : MB()}, h: {Look(m, j) == Some{y} : Maybe<&2, U32>}) -> Has(v, j):
  match m:
    case None{}:
      K.none.some(U32, Has(v, j), y, h)
    case Some{+d}:
      (d, (e, has.word(Me.Has(d, j), d, j, y, {==}, h)))

# a word that is read is there
def has(+v: Mm.Buffers, +j: U32, +y: U32, h: S.Control.is(v, j, y)) -> Has(v, j):
  has.of(Mm.Buffers.at(v, 0), v, j, y, {==}, h)

def has.less(+v: Mm.Buffers, h: Has(v, 5)) -> Has(v, 4):
  (+d, (+e, y)) = h
  +l = {K.and.r(U32.is_lt(5, 1073741824), U32.is_lt(5, Mm.Buffer.size(d)), y) : Yes(U32.is_lt(5, Mm.Buffer.size(d)))}
  (d, (e, Equal.trans(Bool, U32.is_lt(4, Mm.Buffer.size(d)), Nat.is_lt(4n, U32.to_nat(Mm.Buffer.size(d))), True{}, Na.lt.to(4, Mm.Buffer.size(d)),
    K.lt.pred(4n, U32.to_nat(Mm.Buffer.size(d)), Q.lt.nat(5, Mm.Buffer.size(d), l)))))

def done.has(+v: Mm.Buffers, x: Act, +j: U32, f: Fine(v, x), h: Has(v, j)) -> Has(Done(v, x), j):
  match x f:
    case Act.idle{} _:
      h
    case Act.more{+a, +k} Tuple{+p, _}:
      put.has(Grown(v, a, k), 4, k, j, grown.has(v, a, k, p, j, h))

# a word behind the machine of the first lane, i of them after its start
def link(+v: Mm.Buffers, +x: Act, +t: Nat, +two: Nat, +i: Nat, +y: U32, +hi: Gc.Le(i, 128n), +small: Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), f: Fine(v, x), h: S.Link.is(v, two, Gr.U(i), y)) -> S.Link.is(To(v, x, t), two, Gr.U(i), y):
  +l = {Sl.Slice.links(two) : Nat}
  +j = {Nat.add(l, i) : Nat}
  +le = {(%K.add.comm(i, l) : Gc.Le(_, Sl.Slice.size(two)); Bi.le.add2(i, l, 128n, l, hi, K.le.refl(l))) : Gc.Le(j, Sl.Slice.size(two))}
  +fj = {Nu.fits.le(Nm.n32(), j, Sl.Slice.size(two), le, small) : Yes(Nu.fits(Nm.n32(), j))}
  +ej = {Gr.nat(l, i) : {Gr.U(j) == U32.add(Gr.U(l), Gr.U(i)) : U32}}
  %ej : {Me.Read(To(v, x, t), 0, _) == Some{y} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(To(v, x, t), 0, Gr.U(j)), Me.Read(v, 0, Gr.U(j)), Some{y}, to.word(v, x, t, Gr.U(j), far(j, fj, {==}), f),
    (%Equal.sym(U32, Gr.U(j), U32.add(Gr.U(l), Gr.U(i)), ej) : {Me.Read(v, 0, _) == Some{y} : Maybe<&2, U32>}; h))

def few(+v: Mm.Buffers, +x: Act, +t: Nat, +two: Nat, +small: Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), f: Fine(v, x), h: M.Few(two, v)) -> M.Few(two, To(v, x, t)):
  (+e, (+l, y)) = h
  (e, (link(v, x, t, two, U32.to_nat(G.At.epoch()), e, {==}, small, f, l), y))

# the act of the host for the status s and the buffer b
def Answers(+v: Mm.Buffers, x: Act, +s: U32, +b: U32) -> Data:
  match x:
    case Act.idle{}:
      {s == 0 : U32}
    case Act.more{+a, _}:
      Gc.And({s == 4 : U32}, {a == b : U32})

def said.act(+v: Mm.Buffers, x: Act, +t: Nat, +b: U32, +f: Fine(v, x), an: Answers(v, x, 4, b), +h: Has(v, 4)) -> N.Pages.said(To(v, x, t), b):
  match x an:
    case Act.idle{} e:
      K.ff(N.Pages.said(To(v, Act.idle{}, t), b), Equal.cong(U32, Bool, z => U32.is_eq(z, 0), 4, 0, e))
    case Act.more{+a, +k} Tuple{_, +e}:
      %e : N.Pages.said(To(v, Act.more{a, k}, t), _)
      said(v, a, k, t, f, h)

# the host did what the words 0 and 3 say
def Acted(+v: Mm.Buffers, +x: Act) -> Data:
  Hp.Ex(U32, s => Hp.Ex(U32, b => Gc.And(S.Control.is(v, 0, s), Gc.And(S.Control.is(v, 3, b), Answers(v, x, s, b)))))

def one(+v: Mm.Buffers, +i: U32, +a: U32, +b: U32, h: S.Control.is(v, i, a), g: S.Control.is(v, i, b)) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, Me.Read(v, 0, i), Some{b}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, i), Some{a}, h), g))

# the host answered the request for pages of the buffer b
def told(+v: Mm.Buffers, +x: Act, +t: Nat, +b: U32, f: Fine(v, x), hs: S.Control.is(v, 0, 4), hb: S.Control.is(v, 3, b), h5: Gc.Alt({4 == 0 : U32}, S.Control.is(v, 5, 0)), ac: Acted(v, x)) -> N.Pages.said(To(v, x, t), b):
  match h5:
    case Inl{e}:
      K.ff(N.Pages.said(To(v, x, t), b), Equal.cong(U32, Bool, z => U32.is_eq(z, 0), 4, 0, e))
    case Inr{e5}:
      (+s, (+c, (s0, (c0, an)))) = ac
      said.act(v, x, t, b, f, (%one(v, 3, c, b, c0, hb) : Answers(v, x, 4, _); %one(v, 0, s, 4, s0, hs) : Answers(v, x, _, c); an), has.less(v, has(v, 5, 0, e5)))

def Told(+v: Mm.Buffers, +x: Act, +t: Nat, +two: Nat) -> Data:
  Gc.And(S.Control.is(To(v, x, t), 0, 0), M.Few(two, To(v, x, t)))

# the three cases of N.Question.now
def Cases(+s: U32, +b: U32, +a: U32, +p: U32, +m: U32) -> Data:
  Gc.Alt(Gc.And(No(U32.is_eq(s, 4)), Gc.And({a == 0 : U32}, Gc.And(No(U32.is_eq(p, 2)), No(U32.is_eq(m, G.Mode.asked()))))),
    Gc.Alt(Gc.And({s == 4 : U32}, Gc.And({b == 1 : U32}, Gc.And({a == 0 : U32}, Gc.Alt(Gc.And({m == G.Mode.asked() : U32}, No(U32.is_eq(p, 2))), Gc.And(No(U32.is_eq(m, G.Mode.asked())), {p == 2 : U32}))))),
      Gc.And({s == 4 : U32}, Gc.And(Gc.And({b == a : U32}, Gc.Alt({a == 1 : U32}, {a == 2 : U32})), Gc.And(No(U32.is_eq(p, 2)), No(U32.is_eq(m, G.Mode.asked())))))))

# it asks for one thing only
def alone(+p: U32, +m: U32, h: Gc.Alt(Gc.And({m == G.Mode.asked() : U32}, No(U32.is_eq(p, 2))), Gc.And(No(U32.is_eq(m, G.Mode.asked())), {p == 2 : U32}))) -> Gc.Alt(No(U32.is_eq(m, G.Mode.asked())), No(U32.is_eq(p, 2))):
  match h:
    case Inl{Tuple{_, e}}:
      Inr{e}
    case Inr{Tuple{e, _}}:
      Inl{e}

def answered.of(+v: Mm.Buffers, +x: Act, +t: Nat, +two: Nat, +f: Fine(v, x), ac: Acted(v, x), old: Told(v, x, t, two), +s: U32, +b: U32, +a: U32, +p: U32, +m: U32,
  hs: S.Control.is(v, 0, s), hb: S.Control.is(v, 3, b), wa: S.Link.is(To(v, x, t), two, G.At.asks(), a), wp: S.Link.is(To(v, x, t), two, G.At.short(), p), wm: S.Link.is(To(v, x, t), two, G.At.mode(), m),
  h5: Gc.Alt({s == 0 : U32}, S.Control.is(v, 5, 0)), q: Cases(s, b, a, p, m)) -> M.Answered(two, To(v, x, t)):
  match q:
    case Inl{Tuple{_, Tuple{ea, Tuple{np, nm}}}}:
      (old, ((m, (p, (wm, (wp, Inl{(nm, np)})))), (a, (wa, Inl{ea}))))
    case Inr{Inl{Tuple{+es, Tuple{+eb, Tuple{ea, +one}}}}}:
      (old, ((m, (p, (wm, (wp, Inr{(alone(p, m, one), told(v, x, t, 1, f, (%es : S.Control.is(v, 0, _); hs), (%eb : S.Control.is(v, 3, _); hb), (%es : Gc.Alt({_ == 0 : U32}, S.Control.is(v, 5, 0)); h5), ac))})))), (a, (wa, Inl{ea}))))
    case Inr{Inr{Tuple{+es, Tuple{Tuple{+eb, _}, Tuple{np, nm}}}}}:
      (old, ((m, (p, (wm, (wp, Inl{(nm, np)})))), (a, (wa, Inr{told(v, x, t, a, f, (%es : S.Control.is(v, 0, _); hs), (%eb : S.Control.is(v, 3, _); hb), (%es : Gc.Alt({_ == 0 : U32}, S.Control.is(v, 5, 0)); h5), ac)}))))

# LAW: after the answer of the host no question is open: Answered of lanes_main.bend, from what was asked
def answered(+v: Mm.Buffers, +x: Act, +t: Nat, +two: Nat, +small: Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +f: Fine(v, x), ac: Acted(v, x), few0: M.Few(two, v), q: N.Question.now(v, two)) -> M.Answered(two, To(v, x, t)):
  (+s, (+b, (+a, (+p, (+m, ((+hs, (hb, (la, (lp, lm)))), (c, (h5, _)))))))) = q
  answered.of(v, x, t, two, f, ac, (open(v, t, x, done.has(v, x, 0, f, has(v, 0, s, hs))), few(v, x, t, two, small, f, few0)), s, b, a, p, m, hs, hb, link(v, x, t, two, U32.to_nat(G.At.asks()), a, {==}, small, f, la),
    link(v, x, t, two, U32.to_nat(G.At.short()), p, {==}, small, f, lp), link(v, x, t, two, U32.to_nat(G.At.mode()), m, {==}, small, f, lm), h5, c)
