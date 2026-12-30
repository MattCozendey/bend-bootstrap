import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./lanes.bend as La
import ./floats/numbers.bend as Fn
import ./operand.bend as O
import ./words.bend as W

# The slices of the lanes of ../group.bend stay apart
# ===================================================
#
# A slice has the words of one machine, then 128 words for the links. two: the qwords of a frame.

def Slice.links(two: Nat) -> Nat:
  Nat.add(128n, Nat.mul(32n, two))

def Slice.size(+two: Nat) -> Nat:
  Nat.add(128n, Slice.links(two))

# the machine of lane 0 ends where the links start
def links.start(+two: Nat) -> {Nat.mul(2n, Ma.Frames.qwords(1n, two)) == Slice.links(two) : Nat}:
  %Equal.sym(Nat, Ma.Frames.qwords(1n, two), Nat.add(64n, Nat.mul(16n, two)), La.lane0.qwords(two)) : {Nat.mul(2n, _) == Slice.links(two) : Nat}
  Li.lineq([two], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{64n}, Li.Ex.mul{16n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==})

# a half of the qword i of the machine is before the links
def machine.word(+two: Nat, +i: Nat, +half: Nat, slot: Li.Le(1n+i, Ma.Frames.qwords(1n, two)), bit: Li.Le(1n+half, 2n)) ->
    Li.Le(1n+Nat.add(Nat.mul(2n, i), half), Slice.links(two)):
  %links.start(two) : Li.Le(1n+Nat.add(Nat.mul(2n, i), half), _)
  %Li.mul.flip(i, 2n) : Li.Le(1n+Nat.add(_, half), Nat.mul(2n, Ma.Frames.qwords(1n, two)))
  %Li.mul.flip(Ma.Frames.qwords(1n, two), 2n) : Li.Le(1n+Nat.add(Nat.mul(i, 2n), half), _)
  La.slice.before(i, Ma.Frames.qwords(1n, two), 2n, half, slot, bit)

# a word of the links is in the slice
def link.word(+two: Nat, +k: Nat, h: Li.Le(1n+k, 128n)) -> Li.Le(1n+Nat.add(Slice.links(two), k), Slice.size(two)):
  Li.lin([Slice.links(two), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{128n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, {==}, (h, {==}))

# each word of a lane is before each word of a later lane
def lanes.apart(+l: Nat, +m: Nat, +two: Nat, +i: Nat, +j: Nat, later: Li.Le(1n+l, m), local: Li.Le(1n+i, Slice.size(two))) ->
    Li.Le(1n+Nat.add(Nat.mul(l, Slice.size(two)), i), Nat.add(Nat.mul(m, Slice.size(two)), j)):
  +e = Nat.mul(m, Slice.size(two))
  K.le.trans(1n+Nat.add(Nat.mul(l, Slice.size(two)), i), e, Nat.add(e, j), La.slice.before(l, m, Slice.size(two), i, later, local),
    Li.lin([e, j], [], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}))

# each word of a lane is in control, which has room words
def lanes.inside(+l: Nat, +lanes: Nat, +two: Nat, +i: Nat, +room: Nat, order: Li.Le(1n+l, lanes), local: Li.Le(1n+i, Slice.size(two)),
    fits: Li.Le(Nat.mul(lanes, Slice.size(two)), room)) -> Li.Le(1n+Nat.add(Nat.mul(l, Slice.size(two)), i), room):
  K.le.trans(1n+Nat.add(Nat.mul(l, Slice.size(two)), i), Nat.mul(lanes, Slice.size(two)), room, La.slice.before(l, lanes, Slice.size(two), i, order, local), fits)

# the shader finds the start of its slice, with the qwords of a frame in the code
def group.offset(+l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: U32, got: {Me.Read(bs, 3, 4) == Some{two} : Maybe<&2, U32>}) ->
    {Me.Exp.eval(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), l, vs, bs) == Some{U32.mul(l, U32.add(256, O.Left(two, 5n)))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 3, 4), Some{two}, got) :
    {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Me.Bin.eval(Sh.Bin.shl{}, a, 5)), b => Me.Bin.eval(Sh.Bin.add{}, 256, b)), b => Me.Bin.eval(Sh.Bin.mul{}, l, b)) ==
      Some{U32.mul(l, U32.add(256, O.Left(two, 5n)))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, two, 5), Some{O.Left(two, 5n)}, W.shl(two, 5)) :
    {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.add{}, 256, b)), b => Me.Bin.eval(Sh.Bin.mul{}, l, b)) ==
      Some{U32.mul(l, U32.add(256, O.Left(two, 5n)))} : Maybe<&2, U32>}
  {==}

# an access of the machine to the word i of control is one to the word i of the slice
def group.index(+l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +e: Sh.Exp, +i: U32,
    base: {Me.At(U32, vs, G.Base(), 0) == Some{start} : Maybe<&2, U32>}, at: {Me.Exp.eval(e, l, vs, bs) == Some{i} : Maybe<&2, U32>}) ->
    {Me.Exp.eval(G.Group.index(0, e), l, vs, bs) == Some{U32.add(start, i)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Base(), 0), Some{start}, base) :
    {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(e, l, vs, bs), b => Me.Bin.eval(Sh.Bin.add{}, a, b))) == Some{U32.add(start, i)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, l, vs, bs), Some{i}, at) :
    {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.add{}, start, b)) == Some{U32.add(start, i)} : Maybe<&2, U32>}
  {==}

# doubled five times
def size.nat(+two: Nat) -> {Nat.add(256n, Nu.times2(5n, two)) == Slice.size(two) : Nat}:
  +e = {Li.E.a{Li.E.k{256n}, Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}}}} : Li.E}
  %Li.ev.ex(e, [two]) : {_ == Slice.size(two) : Nat}
  Li.lineq([two], Li.E.ex(e), Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==})

# the size that the shader counts is Slice.size
def size.word(+two: Nat) -> {U32.add(256, O.Left(Gr.U(two), 5n)) == Gr.U(Slice.size(two)) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(two), 5n), Gr.U(Nu.times2(5n, two)), Fn.left(5n, two)) : {U32.add(256, _) == Gr.U(Slice.size(two)) : U32}
  %Equal.sym(U32, U32.add(Gr.U(256n), Gr.U(Nu.times2(5n, two))), Gr.U(Nat.add(256n, Nu.times2(5n, two))), Gr.add.nat(256n, Nu.times2(5n, two))) : {_ == Gr.U(Slice.size(two)) : U32}
  Equal.cong(Nat, U32, n => Gr.U(n), Nat.add(256n, Nu.times2(5n, two)), Slice.size(two), size.nat(two))
