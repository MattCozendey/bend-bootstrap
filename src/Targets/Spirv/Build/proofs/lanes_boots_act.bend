# What the host does between two dispatches changes nothing for the lanes without work
# ====================================================================================
#
# Host.law of lanes_boots.bend, the part of the other lanes. The host writes one of the first five words of control, or puts another buffer in the place of the memory or the arrays: an Act. Each lane but the first
# one has the same words after it, and the words behind the machine of the first lane are the same too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sw
import ../../Machine/proofs/wait_host.bend as Wh
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_fresh_code.bend as Fc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B

type Act is Data:
  # the word i of control gets the value x
  Act.word{i: U32, x: U32}
  # the buffer b is d now
  Act.buffer{b: U32, d: Mm.Buffer}

def Act.do(a: Act, +bs: Mm.Buffers) -> Mm.Buffers:
  match a:
    case Act.word{i, x}:
      Sv.Spirv.with_control(bs, i, x)
    case Act.buffer{b, d}:
      Mm.Buffers.with(bs, b, d)

def Act.fine(a: Act, +bs: Mm.Buffers) -> Data:
  match a:
    case Act.word{+i, _}:
      Gc.And(S.Yes(U32.is_lt(i, 5)), W.In(bs, 0, i))
    case Act.buffer{b, _}:
      {U32.is_eq(0, b) == False{} : Bool}

def far.ne(b: Bool, +j: U32, +i: U32, +e: {U32.is_eq(j, i) == b : Bool}, l: S.Yes(U32.is_lt(i, 5)), h: {U32.is_lt(j, 5) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Sc.no(U32.is_lt(i, 5), {True{} == False{} : Bool}, l, (%Q.eq.of(j, i, e) : {U32.is_lt(_, 5) == False{} : Bool}; h))

# a word of control from the fifth one on is the same
def same(a: Act, +bs: Mm.Buffers, +j: U32, f: Act.fine(a, bs), h: {U32.is_lt(j, 5) == False{} : Bool}) -> {Me.Read(Act.do(a, bs), 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}:
  match a f:
    case Act.word{+i, +x} Tuple{+l, +at}:
      Wh.kept(bs, i, x, j, at, far.ne(U32.is_eq(j, i), j, i, {==}, l, h))
    case Act.buffer{+b, +d} +n:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, j)), Mm.Buffers.at(Mm.Buffers.with(bs, b, d), 0), Mm.Buffers.at(bs, 0), W.with.other(bs, b, d, 0, n))

# The view of another lane
# ------------------------

def le.times(a: Nat, b: Nat, +s: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, s), Nat.mul(b, s)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.mul(b0, s))
    case 1n++p 0n:
      K.ff(Gc.Le(Nat.mul(1n+p, s), Nat.mul(0n, s)), h)
    case 1n++p 1n++q:
      K.le.mono(s, Nat.mul(p, s), Nat.mul(q, s), le.times(p, q, s, h))

# the word p of the slice of the lane l is in the slices
def inside(+l: Nat, +p: Nat, +s: Nat, +hl: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, s)) -> Gc.Le(1n+Nat.add(Nat.mul(l, s), p), Nat.mul(64n, s)):
  K.le.trans(1n+Nat.add(Nat.mul(l, s), p), Nat.mul(1n+l, s), Nat.mul(64n, s),
    (%K.add.succ(Nat.mul(l, s), p) : Gc.Le(_, Nat.mul(1n+l, s));
     %Equal.sym(Nat, Nat.add(s, Nat.mul(l, s)), Nat.add(Nat.mul(l, s), s), K.add.comm(s, Nat.mul(l, s))) : Gc.Le(Nat.add(Nat.mul(l, s), 1n+p), _);
     K.le.mono(Nat.mul(l, s), 1n+p, s, hp)), le.times(1n+l, 64n, s, hl))

def num.far(+n: Nat, +f: S.Yes(Nm.fits(Nu.n32(), n)), h: Gc.Le(5n, n)) -> {U32.is_lt(Gr.U(n), 5) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(n), Gr.U(5n)), Nat.is_lt(n, 5n), False{},
    Equal.trans(Bool, U32.is_lt(Gr.U(n), Gr.U(5n)), Cmp.is_lt(Nat.cmp(n, 5n)), Nat.is_lt(n, 5n), Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Gr.U(n), Gr.U(5n)), Nat.cmp(n, 5n), Q.cmp(Nu.n32(), n, 5n, f, {==})), K.lt.cmp(n, 5n)),
    U321.lt.no(n, 5n, h))

def Fits(+two: Nat) -> Data:
  S.Yes(Nm.fits(Nu.n30(), Nat.mul(N.Lanes.most(), Sl.Slice.size(two))))

# LEMMA: the word p of the slice of the lane 1 + l is far
def slice.far(+l: Nat, +p: Nat, +two: Nat, +f: Fits(two), +hl: Gc.Le(2n+l, 64n), +hp: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}) ->
  {U32.is_lt(U32.add(Gr.U(Nat.mul(1n+l, Sl.Slice.size(two))), Gr.U(p)), 5) == False{} : Bool}:
  +s = Sl.Slice.size(two)
  +i = Nat.add(Nat.mul(1n+l, s), p)
  %Equal.sym(U32, U32.add(Gr.U(Nat.mul(1n+l, s)), Gr.U(p)), Gr.U(i), Gr.add.nat(Nat.mul(1n+l, s), p)) : {U32.is_lt(_, 5) == False{} : Bool}
  num.far(i, Nm.fits.more(Nu.n30(), 2n, i, Nm.fits.le(Nu.n30(), i, Nat.mul(64n, s), K.lt.weak(i, Nat.mul(64n, s), K.le.lt(i, Nat.mul(64n, s), inside(1n+l, p, s, hl, K.lt.le(p, s, hp)))), f)), {==})

def read.at(+v: Mm.Buffers, +u: Mm.Buffers, e: {Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>}, +j: U32) -> {Me.Read(u, 0, j) == Me.Read(v, 0, j) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, j)), Mm.Buffers.at(u, 0), Mm.Buffers.at(v, 0), e)

def view.words(n: Nat, +a: Act, +bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +fine: Act.fine(a, bs), +f: Fits(two), +hl: Gc.Le(2n+l, 64n), +hn: Gc.Le(n, Sl.Slice.size(two)), +e: {Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>},
  w: Sc.Words.same(n, v, bs, Gr.U(Nat.mul(1n+l, Sl.Slice.size(two))))) -> Sc.Words.same(n, u, Act.do(a, bs), Gr.U(Nat.mul(1n+l, Sl.Slice.size(two)))):
  match n w:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, rest}:
      +q = U32.add(Gr.U(Nat.mul(1n+l, Sl.Slice.size(two))), Gr.U(p))
      +lt = K.le.lt(p, Sl.Slice.size(two), hn)
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(Act.do(a, bs), 0, q), read.at(v, u, e, Gr.U(p)),
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, q), Me.Read(Act.do(a, bs), 0, q), x, Equal.sym(Maybe<&2, U32>, Me.Read(Act.do(a, bs), 0, q), Me.Read(bs, 0, q), same(a, bs, q, fine, slice.far(l, p, two, f, hl, lt))))),
        view.words(p, a, bs, l, two, v, u, fine, f, hl, K.lt.weak(p, Sl.Slice.size(two), lt), e, rest))

# u has the control of v
def Alike(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>}

def link.at(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +i: U32, +x: U32, e: Alike(v, u), h: S.Link.is(v, two, i, x)) -> S.Link.is(u, two, i, x):
  Equal.trans(Maybe<&2, U32>, S.Link(u, two, i), S.Link(v, two, i), Some{x}, read.at(v, u, e, U32.add(Gr.U(Sl.Slice.links(two)), i)), h)

def View.new(+a: Act, +bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u => Gc.And(S.View.of(Act.do(a, bs), 1n+l, two, u), Alike(v, u))>

def view.of(m: Maybe<&2, Mm.Buffer>, +a: Act, +bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +em: {Mm.Buffers.at(v, 0) == m : Maybe<&2, Mm.Buffer>}, +fine: Act.fine(a, bs), +f: Fits(two), +hl: Gc.Le(2n+l, 64n), w: Sc.Words.same(Sl.Slice.size(two), v, bs, Gr.U(Nat.mul(1n+l, Sl.Slice.size(two)))),
  +z: {W.Size.of(m) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> View.new(a, bs, l, two, v):
  match m em:
    case None{} _:
      K.none.some(U32, View.new(a, bs, l, two, v), Gr.U(Sl.Slice.size(two)), z)
    case Some{+d} +ed:
      +cs = Act.do(a, bs)
      +u = Mm.Buffers.with(cs, 0, d)
      +e : Alike(v, u) = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 0), Some{d}, Mm.Buffers.at(v, 0), W.with.same(cs, 0, d), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 0), Some{d}, ed))
      (u, ((view.words(Sl.Slice.size(two), a, bs, l, two, v, u, fine, f, hl, K.le.refl(Sl.Slice.size(two)), e, w),
        ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 0), Some{d}, W.with.same(cs, 0, d)) : {W.Size.of(_) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}; z),
          (W.with.other(cs, 0, d, 1, {==}), (W.with.other(cs, 0, d, 2, {==}), W.with.other(cs, 0, d, 3, {==}))))), e))

# LEMMA: another lane has a view after it, with the same control
def view(+a: Act, +bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +fine: Act.fine(a, bs), +f: Fits(two), +hl: Gc.Le(2n+l, 64n), h: S.View.of(bs, 1n+l, two, v)) -> View.new(a, bs, l, two, v):
  match h:
    case Tuple{w, Tuple{z, _}}:
      view.of(Mm.Buffers.at(v, 0), a, bs, l, two, v, {==}, fine, f, hl, w, z)

def link.in(+n: Nat, +two: Nat, h: S.Yes(Nat.is_lt(n, 128n))) -> Gc.Le(Nat.add(Sl.Slice.links(two), n), Sl.Slice.size(two)):
  %Equal.sym(Nat, Sl.Slice.size(two), Nat.add(Sl.Slice.links(two), 128n), K.add.comm(128n, Sl.Slice.links(two))) : Gc.Le(Nat.add(Sl.Slice.links(two), n), _)
  K.le.mono(Sl.Slice.links(two), n, 128n, K.lt.weak(n, 128n, h))

def link.all(+two: Nat) -> Gc.Le(Sl.Slice.links(two), Sl.Slice.size(two)):
  %K.add.comm(Sl.Slice.links(two), 128n) : Gc.Le(Sl.Slice.links(two), _)
  K.le.add(Sl.Slice.links(two), 128n)

def link.fits(+n: Nat, +two: Nat, +f: Fits(two), h: S.Yes(Nat.is_lt(n, 128n))) -> S.Yes(Nm.fits(Nu.n32(), Nat.add(Sl.Slice.links(two), n))):
  Nm.fits.more(Nu.n30(), 2n, Nat.add(Sl.Slice.links(two), n), Nm.fits.le(Nu.n30(), Nat.add(Sl.Slice.links(two), n), Nat.mul(64n, Sl.Slice.size(two)),
    K.le.trans(Nat.add(Sl.Slice.links(two), n), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), link.in(n, two, h), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two)))), f))

def link.five(+n: Nat, +two: Nat) -> Gc.Le(5n, Nat.add(Sl.Slice.links(two), n)):
  {==}

def link.far(+i: U32, +two: Nat, +f: Fits(two), +j: S.Yes(Nat.is_lt(U32.to_nat(i), 128n))) -> {U32.is_lt(U32.add(Gr.U(Sl.Slice.links(two)), i), 5) == False{} : Bool}:
  %Na.from.to(i) : {U32.is_lt(U32.add(Gr.U(Sl.Slice.links(two)), _), 5) == False{} : Bool}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(i)), Gr.U(U32.to_nat(i)), Nm.u32.from(U32.to_nat(i))) : {U32.is_lt(U32.add(Gr.U(Sl.Slice.links(two)), _), 5) == False{} : Bool}
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(U32.to_nat(i))), Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i))), Gr.add.nat(Sl.Slice.links(two), U32.to_nat(i))) : {U32.is_lt(_, 5) == False{} : Bool}
  num.far(Nat.add(Sl.Slice.links(two), U32.to_nat(i)), link.fits(U32.to_nat(i), two, f, j), link.five(U32.to_nat(i), two))

# a word behind the machine of the first lane
def root(+a: Act, +bs: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +fine: Act.fine(a, bs), +f: Fits(two), +j: S.Yes(Nat.is_lt(U32.to_nat(i), 128n)), h: S.Link.is(bs, two, i, x)) -> S.Link.is(Act.do(a, bs), two, i, x):
  Equal.trans(Maybe<&2, U32>, S.Link(Act.do(a, bs), two, i), S.Link(bs, two, i), Some{x}, same(a, bs, U32.add(Gr.U(Sl.Slice.links(two)), i), fine, link.far(i, two, f, j)), h)

# The other lanes
# ---------------

def None.cells() -> S.Cells:
  S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}

# it has no work, and no entry
def Free(+v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(S.Link.is(v, two, 17, 0), Gc.And(S.Link.is(v, two, 44, 0), S.Link.is(v, two, 45, 0)))

# what N.Lane.has says of a lane without work: it has nothing to say, it waits for nothing, it did not use its piece in this epoch, and its word full is 0 or 1
def Rests(+v: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  Gc.And(N.Full.right(two, v), Gc.And(S.Link.is(v, two, G.At.echo(), 0), Gc.And(Free(v, two), Sigma<&2, &2, U32, x => Gc.And(S.Link.is(v, two, G.At.made(), x), S.Yes(U32.is_lt(x, U32.inc(e))))>)))

def rests.echo(+t: N.Turn, +o: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, h: N.Echo.now(t, o, two, v, bs, Nil{}, Nil{}, Nil{})) -> S.Link.is(v, two, G.At.echo(), 0):
  match h:
    case Inl{z}:
      z
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{_, Tuple{_, Tuple{_, Tuple{no, _}}}}}}}}:
      Empty.absurd(S.Link.is(v, two, G.At.echo(), 0), no)

def rests.free(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +l: Nat, h: Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(Nil{}), l)), N.Lane.free(two, v, bs, Nil{}, Nil{}, Nil{}, Nil{}))) -> Free(v, two):
  match h:
    case Inl{no}:
      K.ff(Free(v, two), no)
    case Inr{Inl{z}}:
      z
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{+id, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{no, _}}}}}}}}}}:
      Empty.absurd(Free(v, two), no)

def Made(+v: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  Sigma<&2, &2, U32, x => Gc.And(S.Link.is(v, two, G.At.made(), x), S.Yes(U32.is_lt(x, U32.inc(e))))>

def rests.piece(+g: N.Prog, +e: U32, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +b: Bool, h: N.Piece.now(g, e, l, None.cells(), bs, v, 0, 0, 0, b)) -> Made(v, N.Prog.two(g), e):
  match h:
    case Inl{Tuple{_, Tuple{+s, Tuple{no, _}}}}:
      K.none.some(S.Space, Made(v, N.Prog.two(g), e), s, no)
    case Inr{Tuple{m, _}}:
      m

def rests.of(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, h: N.Lane.has(t, g, e, o, Nil{}, Nil{}, None.cells(), bs, v, 0, 0, 0, l)) -> Rests(v, N.Prog.two(g), e):
  (f, (a, (b, c))) = h
  (f, (rests.echo(t, o, v, bs, N.Prog.two(g), a), (rests.free(v, bs, N.Prog.two(g), 1n+l, b), rests.piece(g, e, l, bs, v, False{}, c))))

def rests.to(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, h: Rests(v, N.Prog.two(g), e)) -> N.Lane.has(t, g, e, o, Nil{}, Nil{}, None.cells(), bs, v, 0, 0, 0, l):
  (f, (a, (b, c))) = h
  (f, (Inl{a}, (Inr{Inl{b}}, Inr{(c, ({==}, Inl{K.le.of_zero(l)}))})))

# the words of a slice that no lane without work writes: the high halves of its registers are among them
def Halves() -> List<&2, Nat>:
  [30n, 31n, 44n, 45n, 17n, 19n, 21n, 23n, 25n, 27n, 29n, 41n, 43n, 51n, 55n, 57n, 64n, 65n, 32n, 33n, 34n, 35n, 36n, 37n, 38n, 39n]

# these words of v are those of u
def Alikes(ps: List<&2, Nat>, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And({Me.Read(u, 0, U32.from_nat(i)) == Me.Read(v, 0, U32.from_nat(i)) : Maybe<&2, U32>}, Alikes(rest, v, u))

def alikes(ps: List<&2, Nat>, +v: Mm.Buffers, +u: Mm.Buffers, +a: Alike(v, u)) -> Alikes(ps, v, u):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+i, rest}:
      (read.at(v, u, a, U32.from_nat(i)), alikes(rest, v, u, a))

def Blank(+n: Lr.Nums, +v: Mm.Buffers) -> Data:
  Fc.Helper(n, v)

def carry(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, e: {Me.Read(u, 0, i) == Me.Read(v, 0, i) : Maybe<&2, U32>}, h: {Me.Read(v, 0, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(u, 0, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, i), Me.Read(v, 0, i), Some{x}, e, h)

def blank(+n: Lr.Nums, +v: Mm.Buffers, +u: Mm.Buffers, a: Alikes(Halves(), v, u), h: Blank(n, v)) -> Blank(n, u):
  (e30, (e31, (e44, (e45, (e17, (e19, (e21, (e23, (e25, (e27, (e29, (e41, (e43, (e51, (e55, (e57, (e64, (e65, (e32, (e33, (e34, (e35, (e36, (e37, (e38, (e39, _)))))))))))))))))))))))))) = a
  (((+lo, (+hi, (rp, (p, q)))), ((+lo2, (+hi2, (rp2, (p2, q2)))), ((h17, (h19, (h21, (h23, (h25, h27))))), (h29, (h41, (h43, (h51, h55))))))), (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10))))))))))) = h
  (((lo, (hi, (rp, (carry(v, u, 30, lo, e30, p), carry(v, u, 31, hi, e31, q))))), ((lo2, (hi2, (rp2, (carry(v, u, 44, lo2, e44, p2), carry(v, u, 45, hi2, e45, q2))))),
    ((carry(v, u, 17, 0, e17, h17), (carry(v, u, 19, 0, e19, h19), (carry(v, u, 21, 0, e21, h21), (carry(v, u, 23, 0, e23, h23), (carry(v, u, 25, 0, e25, h25), carry(v, u, 27, 0, e27, h27)))))),
      (carry(v, u, 29, 0, e29, h29), (carry(v, u, 41, 0, e41, h41), (carry(v, u, 43, 0, e43, h43), (carry(v, u, 51, 0, e51, h51), carry(v, u, 55, 0, e55, h55)))))))),
    (carry(v, u, 57, 0, e57, k0), (carry(v, u, 64, 0, e64, k1), (carry(v, u, 65, 0, e65, k2), (carry(v, u, 32, 0, e32, k3), (carry(v, u, 33, 0, e33, k4), (carry(v, u, 34, 0, e34, k5), (carry(v, u, 35, 0, e35, k6), (carry(v, u, 36, 0, e36, k7), (carry(v, u, 37, 0, e37, k8), (carry(v, u, 38, 0, e38, k9), carry(v, u, 39, 0, e39, k10))))))))))))

def Zeros(ps: List<&2, Nat>, +v: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And({Me.Read(v, 0, U32.from_nat(p)) == Some{0} : Maybe<&2, U32>}, Zeros(rest, v))

# a slice as the host makes it
def zero.word(n: Lr.Nums) -> Lr.Is(n, Nt.Wd.num{0n}, 0, 0):
  match n:
    case Lr.Nums{_, _, _}:
      (({==}, Unit{}), ({==}, {==}))

def blank.zero(+n: Lr.Nums, +v: Mm.Buffers, h: Zeros(Halves(), v)) -> Blank(n, v):
  (n0, (n1, (g0, (g1, (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, (h9, (ha, (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, (k10, _)))))))))))))))))))))))))) = h
  (((0, (0, (Unit{}, (n0, n1)))), ((0, (0, (zero.word(n), (g0, g1)))), ((h0, (h1, (h2, (h3, (h4, h5))))), (h6, (h7, (h8, (h9, ha))))))), (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10)))))))))))

# what N.Lanes.now says of each lane, with work or without
def Sound(+n: Lr.Nums, +v: Mm.Buffers) -> Data:
  Gc.And(N.Status.right(v), Blank(n, v))

# each lane from 1 to k has a slice, and has an older epoch or no work
def Quiet(k: Nat, +n: Lr.Nums, +two: Nat, +e: U32, +bs: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++l:
      Gc.And(Sigma<&2, &2, Mm.Buffers, v => Gc.And(Gc.And(S.View.of(bs, 1n+l, two, v), Sound(n, v)), Gc.Alt(Gc.And(Sigma<&2, &2, U32, x => Gc.And(S.Link.is(v, two, G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))>, Made(v, two, e)), Gc.And(S.Link.is(v, two, G.At.epoch(), e), Rests(v, two, e))))>, Quiet(l, n, two, e, bs))

def quiet.of(k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +bs: Mm.Buffers, h: N.Lanes.now(k, t, g, e, o, Nil{}, Nil{}, None.cells(), bs, 0, 0, 0)) -> Quiet(k, N.Prog.nums(g), N.Prog.two(g), e, bs):
  match k h:
    case 0n _:
      Unit{}
    case 1n++l Tuple{Tuple{+v, Tuple{+w, Inl{Tuple{x, Tuple{m, _}}}}}, rest}:
      ((v, (w, Inl{(x, m)})), quiet.of(l, t, g, e, o, bs, rest))
    case 1n++l Tuple{Tuple{+v, Tuple{+w, Inr{Tuple{+z, has}}}}, rest}:
      ((v, (w, Inr{(z, rests.of(t, g, e, o, l, bs, v, has))})), quiet.of(l, t, g, e, o, bs, rest))

def quiet.to(k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +bs: Mm.Buffers, h: Quiet(k, N.Prog.nums(g), N.Prog.two(g), e, bs)) -> N.Lanes.now(k, t, g, e, o, Nil{}, Nil{}, None.cells(), bs, 0, 0, 0):
  match k h:
    case 0n _:
      Unit{}
    case 1n++l Tuple{Tuple{+v, Tuple{+w, Inl{Tuple{x, m}}}}, rest}:
      ((v, (w, Inl{(x, (m, ({==}, Inl{K.le.of_zero(l)})))})), quiet.to(l, t, g, e, o, bs, rest))
    case 1n++l Tuple{Tuple{+v, Tuple{+w, Inr{Tuple{+z, has}}}}, rest}:
      ((v, (w, Inr{(z, rests.to(t, g, e, o, l, bs, v, has))})), quiet.to(l, t, g, e, o, bs, rest))

def made.at(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +e: U32, +a: Alike(v, u), h: Made(v, two, e)) -> Made(u, two, e):
  (+x, (m, n)) = h
  (x, (link.at(v, u, two, G.At.made(), x, a, m), n))

def free.at(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +a: Alike(v, u), h: Free(v, two)) -> Free(u, two):
  (p, (q, r)) = h
  (link.at(v, u, two, 17, 0, a, p), (link.at(v, u, two, 44, 0, a, q), link.at(v, u, two, 45, 0, a, r)))

def full.at(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +a: Alike(v, u), h: N.Full.right(two, v)) -> N.Full.right(two, u):
  match h:
    case Inl{x}:
      Inl{link.at(v, u, two, G.At.full(), 0, a, x)}
    case Inr{x}:
      Inr{link.at(v, u, two, G.At.full(), 1, a, x)}

def rests.at(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +e: U32, +a: Alike(v, u), h: Rests(v, two, e)) -> Rests(u, two, e):
  (f, (p, (q, r))) = h
  (full.at(v, u, two, a, f), (link.at(v, u, two, G.At.echo(), 0, a, p), (free.at(v, u, two, a, q), made.at(v, u, two, e, a, r))))

def Ages(+v: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  Gc.Alt(Gc.And(Sigma<&2, &2, U32, x => Gc.And(S.Link.is(v, two, G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))>, Made(v, two, e)), Gc.And(S.Link.is(v, two, G.At.epoch(), e), Rests(v, two, e)))

def ages.at(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +e: U32, +a: Alike(v, u), h: Ages(v, two, e)) -> Ages(u, two, e):
  match h:
    case Inl{Tuple{Tuple{+x, Tuple{m, n}}, d}}:
      Inl{((x, (link.at(v, u, two, G.At.epoch(), x, a, m), n)), made.at(v, u, two, e, a, d))}
    case Inr{Tuple{m, r}}:
      Inr{(link.at(v, u, two, G.At.epoch(), e, a, m), rests.at(v, u, two, e, a, r))}

def right.at(+v: Mm.Buffers, +u: Mm.Buffers, +a: Alike(v, u), h: N.Status.right(v)) -> N.Status.right(u):
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{0}, read.at(v, u, a, 0), h)

def sound.at(+n: Lr.Nums, +v: Mm.Buffers, +u: Mm.Buffers, +a: Alike(v, u), h: Sound(n, v)) -> Sound(n, u):
  (r, b) = h
  (right.at(v, u, a, r), blank(n, v, u, alikes(Halves(), v, u, a), b))

def quiet.lane(+a: Act, +n: Lr.Nums, +bs: Mm.Buffers, +l: Nat, +two: Nat, +e: U32, +v: Mm.Buffers, h: Ages(v, two, e), c: Sound(n, v), nw: View.new(a, bs, l, two, v)) -> Sigma<&2, &2, Mm.Buffers, u => Gc.And(Gc.And(S.View.of(Act.do(a, bs), 1n+l, two, u), Sound(n, u)), Ages(u, two, e))>:
  (+u, (w, +s)) = nw
  (u, ((w, sound.at(n, v, u, s, c)), ages.at(v, u, two, e, s, h)))

def below(+l: Nat, h: Gc.Le(2n+l, 64n)) -> Gc.Le(1n+l, 64n):
  K.le.trans(1n+l, 2n+l, 64n, K.lt.weak(1n+l, 2n+l, K.le.lt(1n+l, 2n+l, K.le.refl(2n+l))), h)

# LEMMA: the lanes from 1 to k are as they were
def quiet(k: Nat, +a: Act, +n: Lr.Nums, +bs: Mm.Buffers, +two: Nat, +e: U32, +fine: Act.fine(a, bs), +f: Fits(two), +hk: Gc.Le(1n+k, 64n), h: Quiet(k, n, two, e, bs)) -> Quiet(k, n, two, e, Act.do(a, bs)):
  match k h:
    case 0n _:
      Unit{}
    case 1n++l Tuple{Tuple{+v, Tuple{Tuple{+w, c}, x}}, rest}:
      (quiet.lane(a, n, bs, l, two, e, v, x, c, view(a, bs, l, two, v, fine, f, hk, w)), quiet(l, a, n, bs, two, e, fine, f, below(l, hk), rest))

# The first lane
# --------------

def Size() -> Data:
  Maybe<&2, U32>

def zero.add(+i: U32) -> {U32.add(Gr.U(0n), i) == i : U32}:
  %Na.from.to(i) : {U32.add(Gr.U(0n), _) == _ : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(i)), Gr.U(U32.to_nat(i)), Nm.u32.from(U32.to_nat(i))) : {U32.add(Gr.U(0n), _) == _ : U32}
  Gr.add.nat(0n, U32.to_nat(i))

def first.word(+bs: Mm.Buffers, +v: Mm.Buffers, +size: Nat, +i: U32, +x: U32, +gv: Wh.Puts(v, i, x), +gb: Wh.Puts(bs, i, x), h: Sc.View(v, bs, Gr.U(0n), size)) -> Sc.View(Sv.Spirv.with_control(v, i, x), Sv.Spirv.with_control(bs, i, x), Gr.U(0n), size):
  (ws, (s, (s1, (s2, s3)))) = h
  +v2 = Sv.Spirv.with_control(v, i, x)
  +cs = Sv.Spirv.with_control(bs, i, x)
  (Sc.words.write(size, v, bs, Gr.U(0n), i, x, v2, cs, gv, (%Equal.sym(U32, U32.add(Gr.U(0n), i), i, zero.add(i)) : {Me.Write(bs, 0, _, x) == Some{cs} : Maybe<&2, Mm.Buffers>}; gb), ws),
    (Equal.trans(Size(), W.Size(v2, 0), W.Size(v, 0), Some{Gr.U(size)}, W.size(v, 0, i, x, v2, 0, gv), s), (
      Sc.same.both(v, bs, v2, cs, 1, Sc.buffer.keep(v, 0, i, x, v2, 1, {==}, gv), s1, Sc.buffer.keep(bs, 0, i, x, cs, 1, {==}, gb)), (
      Sc.same.both(v, bs, v2, cs, 2, Sc.buffer.keep(v, 0, i, x, v2, 2, {==}, gv), s2, Sc.buffer.keep(bs, 0, i, x, cs, 2, {==}, gb)),
      Sc.same.both(v, bs, v2, cs, 3, Sc.buffer.keep(v, 0, i, x, v2, 3, {==}, gv), s3, Sc.buffer.keep(bs, 0, i, x, cs, 3, {==}, gb))))))

def buffer.words(n: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +b: U32, +d: Mm.Buffer, +o: {U32.is_eq(0, b) == False{} : Bool}, h: Sc.Words.same(n, v, bs, Gr.U(0n))) -> Sc.Words.same(n, Mm.Buffers.with(v, b, d), Mm.Buffers.with(bs, b, d), Gr.U(0n)):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, rest}:
      +q = U32.add(Gr.U(0n), Gr.U(p))
      (Equal.trans(Size(), Me.Read(Mm.Buffers.with(v, b, d), 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(Mm.Buffers.with(bs, b, d), 0, q), read.at(v, Mm.Buffers.with(v, b, d), W.with.other(v, b, d, 0, o), Gr.U(p)),
        Equal.trans(Size(), Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, q), Me.Read(Mm.Buffers.with(bs, b, d), 0, q), x,
          Equal.sym(Size(), Me.Read(Mm.Buffers.with(bs, b, d), 0, q), Me.Read(bs, 0, q), read.at(bs, Mm.Buffers.with(bs, b, d), W.with.other(bs, b, d, 0, o), q)))), buffer.words(p, bs, v, b, d, o, rest))

def first.buffer(+bs: Mm.Buffers, +v: Mm.Buffers, +size: Nat, +b: U32, +d: Mm.Buffer, +o: {U32.is_eq(0, b) == False{} : Bool}, h: Sc.View(v, bs, Gr.U(0n), size)) -> Sc.View(Mm.Buffers.with(v, b, d), Mm.Buffers.with(bs, b, d), Gr.U(0n), size):
  (ws, (s, (s1, (s2, s3)))) = h
  (buffer.words(size, bs, v, b, d, o, ws), (Equal.trans(Size(), W.Size(Mm.Buffers.with(v, b, d), 0), W.Size(v, 0), Some{Gr.U(size)}, Equal.cong(Maybe<&2, Mm.Buffer>, Size(), m => W.Size.of(m), Mm.Buffers.at(Mm.Buffers.with(v, b, d), 0), Mm.Buffers.at(v, 0), W.with.other(v, b, d, 0, o)), s),
    (Sc.buffer.put(U32.is_eq(1, b), v, bs, b, d, 1, {==}, s1), (Sc.buffer.put(U32.is_eq(2, b), v, bs, b, d, 2, {==}, s2), Sc.buffer.put(U32.is_eq(3, b), v, bs, b, d, 3, {==}, s3)))))

# LEMMA: what the host does on control it does on the view of the first lane
def first(a: Act, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, fb: Act.fine(a, bs), fv: Act.fine(a, v), h: S.View.of(bs, 0n, two, v)) -> S.View.of(Act.do(a, bs), 0n, two, Act.do(a, v)):
  match a fb fv:
    case Act.word{+i, +x} Tuple{_, +ib} Tuple{_, +iv}:
      first.word(bs, v, Sl.Slice.size(two), i, x, Wh.puts(v, i, x, iv), Wh.puts(bs, i, x, ib), h)
    case Act.buffer{+b, +d} +o _:
      first.buffer(bs, v, Sl.Slice.size(two), b, d, o, h)

def size.fits(+two: Nat, +f: Fits(two)) -> S.Yes(Nm.fits(Nu.n32(), Sl.Slice.size(two))):
  Nm.fits.more(Nu.n30(), 2n, Sl.Slice.size(two), Nm.fits.le(Nu.n30(), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), f))

def five.size(+two: Nat, +f: Fits(two)) -> {U32.is_lt(5, Gr.U(Sl.Slice.size(two))) == True{} : Bool}:
  Sw.u.lt(5n, Sl.Slice.size(two), {==}, size.fits(two, f), {==})

# a word of the first five is in the view, when it is in control
def in.view(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +i: U32, +l: S.Yes(U32.is_lt(i, 5)), +f: Fits(two), h: S.View.of(bs, 0n, two, v)) -> W.In(v, 0, i):
  (_, (s, _)) = h
  (Gr.U(Sl.Slice.size(two)), (s, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, Gr.U(Sl.Slice.size(two))), Q.lt.trans(i, 5, 1073741824, l, {==}), Q.lt.trans(i, 5, Gr.U(Sl.Slice.size(two)), l, five.size(two, f)))))

def in.some(m: Maybe<&2, Mm.Buffer>, +i: U32, +x: U32, r: {Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}) -> Sigma<&2, &2, U32, n => K.P2({W.Size.of(m) == Some{n} : Maybe<&2, U32>}, {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, n)) == True{} : Bool})>:
  match m r:
    case None{} e:
      K.none.some(U32, Sigma<&2, &2, U32, n => K.P2({W.Size.of(None{}) == Some{n} : Maybe<&2, U32>}, {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, n)) == True{} : Bool})>, x, e)
    case Some{+c} e:
      (Mm.Buffer.size(c), ({==}, Sc.picked(Me.Has(c, i), U32{Mm.Buffer.word(c, i)}, x, e)))

def some.in(m: Maybe<&2, Mm.Buffer>, +i: U32, h: Sigma<&2, &2, U32, n => K.P2({W.Size.of(m) == Some{n} : Maybe<&2, U32>}, {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, n)) == True{} : Bool})>) ->
  Sigma<&2, &2, U32, x => {Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}>:
  match m h:
    case None{} Tuple{+n, Tuple{e, _}}:
      K.none.some(U32, Sigma<&2, &2, U32, x => {None{} == Some{x} : Maybe<&2, U32>}>, n, e)
    case Some{+c} Tuple{+n, Tuple{+e, +l}}:
      (U32{Mm.Buffer.word(c, i)}, (%Equal.sym(Bool, Me.Has(c, i), True{}, (%Equal.sym(U32, Mm.Buffer.size(c), n, K.some.inj(U32, Mm.Buffer.size(c), n, e)) : {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, _)) == True{} : Bool}; l)) :
        {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(c, i)}}, None{}) == Some{U32{Mm.Buffer.word(c, i)}} : Maybe<&2, U32>}; {==}))

# the word i of the view is the word i of control
def view.read(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +f: Fits(two), h: S.View.of(bs, 0n, two, v), r: {Me.Read(v, 0, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, 0, i) == Some{x} : Maybe<&2, U32>}:
  %zero.add(i) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  Sc.read.zero(v, bs, Gr.U(0n), Sl.Slice.size(two), i, x, size.fits(two, f), h, r)

def in.root.of(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +i: U32, +f: Fits(two), h: S.View.of(bs, 0n, two, v), y: Sigma<&2, &2, U32, x => {Me.Read(v, 0, i) == Some{x} : Maybe<&2, U32>}>) -> W.In(bs, 0, i):
  (+x, r) = y
  in.some(Mm.Buffers.at(bs, 0), i, x, view.read(v, bs, two, i, x, f, h, r))

# and it is in control
def in.root(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +i: U32, +l: S.Yes(U32.is_lt(i, 5)), +f: Fits(two), +h: S.View.of(bs, 0n, two, v)) -> W.In(bs, 0, i):
  in.root.of(v, bs, two, i, f, h, some.in(Mm.Buffers.at(v, 0), i, in.view(v, bs, two, i, l, f, h)))

# The boards and the banks
# ------------------------

def bit.nat(n: Nat, -P: U32 -> Data, h: {Nat.is_lt(n, 2n) == True{} : Bool}, a: P(0), b: P(1)) -> P(U32.from_nat(n)):
  match n:
    case 0n:
      a
    case 1n:
      b
    case 2n++p:
      K.lt.zero(P(U32.from_nat(2n+p)), p, h)

# r is 0 or 1
def bit(+r: U32, -P: U32 -> Data, h: S.Yes(U32.is_lt(r, 2)), a: P(0), b: P(1)) -> P(r):
  %Na.from.to(r) : P(_)
  bit.nat(U32.to_nat(r), P, Q.lt.nat(r, 2, h), a, b)

def Near.link(+i: U32) -> Data:
  S.Yes(Nat.is_lt(U32.to_nat(i), 128n))

def near.width(+r: U32, h: S.Yes(U32.is_lt(r, 2))) -> Near.link(U32.add(G.At.width(), r)):
  bit(r, r => Near.link(U32.add(G.At.width(), r)), h, {==}, {==})

def near.epochs(+r: U32, h: S.Yes(U32.is_lt(r, 2))) -> Near.link(U32.add(G.At.epochs(), r)):
  bit(r, r => Near.link(U32.add(G.At.epochs(), r)), h, {==}, {==})

def near.pieces(+r: U32, h: S.Yes(U32.is_lt(r, 2))) -> Near.link(U32.add(G.At.pieces(), r)):
  bit(r, r => Near.link(U32.add(G.At.pieces(), r)), h, {==}, {==})

def near.board(+r: U32, h: S.Yes(U32.is_lt(r, 2))) -> Near.link(U32.add(109, U32.mul(5, r))):
  bit(r, r => Near.link(U32.add(109, U32.mul(5, r))), h, {==}, {==})

def Shows.none(+v: Mm.Buffers, +two: Nat, +r: U32, +e: U32) -> Data:
  Sigma<&2, &2, U32, w => Gc.And(S.Link.is(v, two, U32.add(109, U32.mul(5, r)), w), Gc.Alt(Gc.And(N.Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), Gc.And(N.Board.epoch(w, e), {U32.and(w, 29) == 0 : U32})))>

def board.lane(+a: Act, +bs: Mm.Buffers, +l: Nat, +two: Nat, +r: U32, +e: U32, +v: Mm.Buffers, h: Shows.none(v, two, r, e), n: View.new(a, bs, l, two, v)) -> N.Board.quiet(Act.do(a, bs), two, r, e, 1n+l):
  (+w, (x, y)) = h
  (+u, (z, +s)) = n
  (u, (z, (w, (link.at(v, u, two, U32.add(109, U32.mul(5, r)), w, s, x), y))))

def board.first(+a: Act, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +v: Mm.Buffers, +fb: Act.fine(a, bs), +fv: Act.fine(a, v), +f: Fits(two), +hr: S.Yes(U32.is_lt(r, 2)), h: Shows.none(v, two, r, e), z: S.View.of(bs, 0n, two, v)) -> N.Board.quiet(Act.do(a, bs), two, r, e, 0n):
  (+w, (x, y)) = h
  (Act.do(a, v), (first(a, bs, v, two, fb, fv, z), (w, (root(a, v, two, U32.add(109, U32.mul(5, r)), w, fv, f, near.board(r, hr), x), y))))

# whether the act is one on this view too
def fine.view(a: Act, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +f: Fits(two), h: S.View.of(bs, 0n, two, v), x: Act.fine(a, bs)) -> Act.fine(a, v):
  match a x:
    case Act.word{+i, _} Tuple{+l, _}:
      (l, in.view(v, bs, two, i, l, f, h))
    case Act.buffer{_, _} o:
      o

# LEMMA: the first k boards are as they were
def boards(k: Nat, +a: Act, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +fine: Act.fine(a, bs), +f: Fits(two), +hr: S.Yes(U32.is_lt(r, 2)), +hk: Gc.Le(k, 64n), h: N.Boards.quiet(k, bs, two, r, e)) -> N.Boards.quiet(k, Act.do(a, bs), two, r, e):
  match k h:
    case 0n _:
      Unit{}
    case 1n Tuple{Tuple{+v, Tuple{+w, x}}, _}:
      (board.first(a, bs, two, r, e, v, fine, fine.view(a, bs, v, two, f, w, fine), f, hr, x, w), Unit{})
    case 2n++l Tuple{Tuple{+v, Tuple{+w, x}}, rest}:
      (board.lane(a, bs, l, two, r, e, v, x, view(a, bs, l, two, v, fine, f, hk, w)), boards(1n+l, a, bs, two, r, e, fine, f, hr, below(l, hk), rest))

def Classes(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++p:
      Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))), 128n) && Classes(p)

def bank.lane(+a: Act, +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: U32, +v: Mm.Buffers, +fine: Act.fine(a, bs), +f: Fits(two), +c: Near.link(U32.add(G.At.away(), S.Class(1n+l))),
  h: Sigma<&2, &2, U32, x => Sigma<&2, &2, U32, y => Gc.And(S.Link.is(v, two, G.At.parity(), x), Gc.And(S.Link.is(bs, two, U32.add(G.At.away(), S.Class(1n+l)), y), {U32.xor(x, y) == b : U32}))>>, n: View.new(a, bs, l, two, v)) -> S.Bank.of(Act.do(a, bs), two, b, 1n+l):
  (+x, (+y, (p, (q, z)))) = h
  (+u, (w, +s)) = n
  (u, (w, (x, (y, (link.at(v, u, two, G.At.parity(), x, s, p), (root(a, bs, two, U32.add(G.At.away(), S.Class(1n+l)), y, fine, f, c, q), z))))))

# LEMMA: and so are the banks
def banks.next(k: Nat, +a: Act, +bs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat, +fine: Act.fine(a, bs), +f: Fits(two), +hk: Gc.Le(1n+k, 64n), +hc: S.Yes(Classes(k)), h: N.Banks.next(k, bs, two, r, o, w)) -> N.Banks.next(k, Act.do(a, bs), two, r, o, w):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Tuple{+v, Tuple{+z, x}}, rest}:
      +small = Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))), 128n)
      (bank.lane(a, bs, p, two, N.Bank.next(r, o, w, 1n+p), v, fine, f, K.and.l(small, Classes(p), hc), x, view(a, bs, p, two, v, fine, f, hk, z)), banks.next(p, a, bs, two, r, o, w, fine, f, below(p, hk), K.and.r(small, Classes(p), hc), rest))

def banks(+a: Act, +bs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat, +fine: Act.fine(a, bs), +f: Fits(two), h: N.Banks.now(bs, two, r, o, w)) -> N.Banks.now(Act.do(a, bs), two, r, o, w):
  (lt, (p, n)) = h
  (lt, (root(a, bs, two, G.At.parity(), N.Bank.next(r, o, w, 0n), fine, f, {==}, p), banks.next(63n, a, bs, two, r, o, w, fine, f, {==}, {==}, n)))

# LEMMA: what the first lane says to all, with the mode none
def First.width(+bs: Mm.Buffers, +two: Nat, +r: U32, +w: Nat) -> Data:
  Gc.Alt(Gc.And({U32.is_eq(0, G.Mode.many()) == False{} : Bool}, Sigma<&2, &2, U32, x => Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), r), x), Gc.Le(U32.to_nat(x), w))>), S.Link.is(bs, two, U32.add(G.At.width(), r), Gr.U(w)))

def first.width(+a: Act, +bs: Mm.Buffers, +two: Nat, +r: U32, +w: Nat, +fine: Act.fine(a, bs), +f: Fits(two), +hr: S.Yes(U32.is_lt(r, 2)), h: First.width(bs, two, r, w)) -> First.width(Act.do(a, bs), two, r, w):
  match h:
    case Inl{Tuple{m, Tuple{+x, Tuple{l, n}}}}:
      Inl{(m, (x, (root(a, bs, two, U32.add(G.At.width(), r), x, fine, f, near.width(r, hr), l), n)))}
    case Inr{l}:
      Inr{root(a, bs, two, U32.add(G.At.width(), r), Gr.U(w), fine, f, near.width(r, hr), l)}

def firsts(+a: Act, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +w: Nat, +fine: Act.fine(a, bs), +f: Fits(two), +hr: S.Yes(U32.is_lt(r, 2)), h: N.Firsts(bs, two, r, e, w, 0, 0, 0, 0)) -> N.Firsts(Act.do(a, bs), two, r, e, w, 0, 0, 0, 0):
  (x, (y, z)) = h
  (root(a, bs, two, U32.add(G.At.epochs(), r), e, fine, f, near.epochs(r, hr), x), (first.width(a, bs, two, r, w, fine, f, hr, y), root(a, bs, two, U32.add(G.At.pieces(), r), N.Pieces.word(0, 0, 0, 0), fine, f, near.pieces(r, hr), z)))

# All of this at once
# -------------------

def Rest(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.And(Fits(N.Prog.two(g)), Gc.Le(w, N.Lanes.most())), Gc.And(Quiet(63n, N.Prog.nums(g), N.Prog.two(g), e, bs), N.Boards.quiet(w, bs, N.Prog.two(g), r, e))), Gc.And(N.Firsts(bs, N.Prog.two(g), r, e, w, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), r, w, w)))

# the same in the words of Boots, for any turn t
def Told(+t: N.Turn, +g: N.Prog, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(B.Others(t, g, r, e, w, bs), Gc.And(N.Firsts(bs, N.Prog.two(g), r, e, w, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), r, w, w)))

def rest.of(+t: N.Turn, +g: N.Prog, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, h: Told(t, g, r, e, w, bs)) -> Rest(g, r, e, w, bs):
  ((a, (ls, b)), c) = h
  ((a, (quiet.of(63n, t, g, e, w, bs, ls), b)), c)

def rest.to(+t: N.Turn, +g: N.Prog, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, h: Rest(g, r, e, w, bs)) -> Told(t, g, r, e, w, bs):
  ((a, (ls, b)), c) = h
  ((a, (quiet.to(63n, t, g, e, w, bs, ls), b)), c)


# LEMMA: an act keeps all that Boots says of the other lanes
def rest(+a: Act, +g: N.Prog, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +fine: Act.fine(a, bs), h: Rest(g, r, e, w, bs)) -> Rest(g, r, e, w, Act.do(a, bs)):
  (((+f, +hw), (ls, b)), (fs, (+lt, ks))) = h
  +two = N.Prog.two(g)
  (((f, hw), (quiet(63n, a, N.Prog.nums(g), bs, two, e, fine, f, {==}, ls), boards(w, a, bs, two, r, e, fine, f, lt, hw, b))), (firsts(a, bs, two, r, e, w, fine, f, lt, fs), banks(a, bs, two, r, w, w, fine, f, (lt, ks))))
