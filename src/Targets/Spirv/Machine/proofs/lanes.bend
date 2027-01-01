import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../../../../Shared/proofs/nums.bend as Nu

# Per-lane SPIR-V machine stack invariants
# ========================================
#
# The packed layout counts 64-bit slots. Each slice of the batch shader
# uses lane zero's layout, in words of 32 bits with padding to a page.

def lane0.base(two: Nat) -> {Ma.Lane.base(0n, two) == 0n : Nat}:
  {==}

def lane0.call(two: Nat, sp: Nat) -> {Ma.Lane.call_at(0n, two, sp) == Nat.add(Nu.n32(), sp) : Nat}:
  {==}

def lane0.frame(two: Nat, d: Nat) -> {Ma.Lane.deep(0n, two, d) == Nat.add(Nu.n64(), Nat.mul(d, two)) : Nat}:
  {==}

def lane0.qwords(two: Nat) -> {Ma.Frames.qwords(1n, two) == Nat.add(Nu.n64(), Nat.mul(Nu.n16(), two)) : Nat}:
  %Equal.sym(Nat, Nat.add(Ma.Lane.stride(two), 0n), Ma.Lane.stride(two), K.add.zero(Ma.Lane.stride(two))) : {Nat.add(Nu.n28(), _) == Nat.add(Nu.n64(), Nat.mul(Nu.n16(), two)) : Nat}
  {==}

def u32.mul1(+x: U32) -> {U32.mul(1, x) == x : U32}:
  match x:
    case U32{+w}:
      %Q.inc.to(Nu.n32(), w) : {U32{Word.mul(Nu.n32(), N.from(Nu.n32(), 1n), _)} == U32{_} : U32}
      %Equal.sym(Word(Nu.n32()), Word.mul(Nu.n32(), N.from(Nu.n32(), 1n), N.from(Nu.n32(), N.to(Nu.n32(), w))), N.from(Nu.n32(), Nat.mul(1n, N.to(Nu.n32(), w))), Su.mul(Nu.n32(), 1n, N.to(Nu.n32(), w), {==})) :
        {U32{_} == U32{N.from(Nu.n32(), N.to(Nu.n32(), w))} : U32}
      %Equal.sym(Nat, Nat.mul(1n, N.to(Nu.n32(), w)), N.to(Nu.n32(), w), K.add.zero(N.to(Nu.n32(), w))) : {U32{N.from(Nu.n32(), _)} == U32{N.from(Nu.n32(), N.to(Nu.n32(), w))} : U32}
      {==}

def u32.add27(+x: U32) -> {U32.add(27, U32.add(36, x)) == U32.add(63, x) : U32}:
  Equal.sym(U32, U32.add(63, x), U32.add(27, U32.add(36, x)), Gr.assoc(27, 36, x))

def lane0.pages(+n: U32) -> {Ma.Frames.pages.lanes(1, n) == U32.inc(U32.shrn(U32.add(63, U32.mul(32, n)), 13n)) : U32}:
  %Equal.sym(U32, U32.mul(1, U32.add(36, U32.mul(32, n))), U32.add(36, U32.mul(32, n)), u32.mul1(U32.add(36, U32.mul(32, n)))) :
    {U32.inc(U32.shrn(U32.add(27, _), 13n)) == U32.inc(U32.shrn(U32.add(63, U32.mul(32, n)), 13n)) : U32}
  %Equal.sym(U32, U32.add(27, U32.add(36, U32.mul(32, n))), U32.add(63, U32.mul(32, n)), u32.add27(U32.mul(32, n))) :
    {U32.inc(U32.shrn(_, 13n)) == U32.inc(U32.shrn(U32.add(63, U32.mul(32, n)), 13n)) : U32}
  {==}

# Zero-gap packing: end of lane l equals start of lane l + 1
def lane.end.eq(+l: Nat, +two: Nat) -> {Nat.add(Nu.n64(), Nat.add(Ma.Lane.base(l, two), Nat.mul(Nu.n16(), two))) == Ma.Lane.saved_q(1n+l, two) : Nat}:
  %K.add.comm(Nat.mul(Nu.n16(), two), Ma.Lane.base(l, two)) : {Nat.add(Nu.n64(), _) == Ma.Lane.saved_q(1n+l, two) : Nat}
  {==}

# Within-lane disjointness: saved < call < frames
def lane.saved_lt_call(+l: Nat, +two: Nat, +k: Nat, +sp: Nat, hk: Li.Le(1n+k, 4n)) -> Li.Le(1n+Nat.add(Ma.Lane.saved_q(l, two), k), Ma.Lane.call_at(l, two, sp)):
  +b = Ma.Lane.base(l, two)
  Li.lin([b, k, sp], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{4n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}},
    Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (hk, {==}))

def lane.call_lt_frame(+l: Nat, +two: Nat, +sp: Nat, +d: Nat, hsp: Li.Le(1n+sp, Nu.n32())) -> Li.Le(1n+Ma.Lane.call_at(l, two, sp), Ma.Lane.deep(l, two, d)):
  +b = Ma.Lane.base(l, two)
  Li.lin([b, sp, Nat.mul(d, two)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{Nu.n32()}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}},
    Li.Ex.add{Li.Ex.k{Nu.n64()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (hsp, {==}))

def slice.before(+l: Nat, +next: Nat, +pitch: Nat, +i: Nat,
    order: Li.Le(1n+l, next), local: Li.Le(1n+i, pitch)) ->
    Li.Le(1n+Nat.add(Nat.mul(l, pitch), i), Nat.mul(next, pitch)):
  +b = Nat.mul(l, pitch)
  +inside : Li.Le(1n+Nat.add(b, i), Nat.mul(1n+l, pitch)) =
    %K.add.succ(b, i) : Li.Le(_, Nat.add(pitch, b))
    %K.add.comm(b, pitch) : Li.Le(Nat.add(b, 1n+i), _)
    K.le.mono(b, 1n+i, pitch, local)
  K.le.trans(1n+Nat.add(b, i), Nat.mul(1n+l, pitch), Nat.mul(next, pitch), inside,
    Li.le.of(Nat.mul(1n+l, pitch), Nat.mul(next, pitch), Li.d.mul(1n+l, next, pitch, Li.d.of(1n+l, next, order))))

# Frame element stays below lane l + 1's saved regs
def lane.frame_lt_next(+l: Nat, +two: Nat, +d: Nat, +off: Nat, hd: Li.Le(1n+d, Nu.n16()), hoff: Li.Le(1n+off, two)) ->
    Li.Le(1n+Nat.add(Ma.Lane.deep(l, two, d), off), Ma.Lane.saved_q(1n+l, two)):
  +b = Ma.Lane.base(l, two)
  +hinner = slice.before(d, Nu.n16(), two, off, hd, hoff)
  %lane.end.eq(l, two) : Li.Le(1n+Nat.add(Ma.Lane.deep(l, two, d), off), _)
  Li.lin([b, Nat.mul(d, two), off, Nat.mul(Nu.n16(), two)],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n64()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}},
    Li.Ex.add{Li.Ex.k{Nu.n64()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, {==}, (hinner, {==}))

# Monotonicity of lane start and cross-lane disjointness (l1 < l2)
def lane.saved.mono(+l1: Nat, +l2: Nat, +two: Nat, hl: Li.Le(l1, l2)) -> Li.Le(Ma.Lane.saved_q(l1, two), Ma.Lane.saved_q(l2, two)):
  Li.le.of(Ma.Lane.saved_q(l1, two), Ma.Lane.saved_q(l2, two),
    Li.d.add(Nu.n28(), Nu.n28(), Ma.Lane.base(l1, two), Ma.Lane.base(l2, two),
      Li.d.of(Nu.n28(), Nu.n28(), Li.eq.le(Nu.n28(), Nu.n28(), {==})),
      Li.d.mul(l1, l2, Ma.Lane.stride(two), Li.d.of(l1, l2, hl))))

def lanes.disjoint(+l1: Nat, +l2: Nat, +two: Nat, +d: Nat, +off: Nat, hl: Li.Le(1n+l1, l2), hd: Li.Le(1n+d, Nu.n16()), hoff: Li.Le(1n+off, two)) ->
    Li.Le(1n+Nat.add(Ma.Lane.deep(l1, two, d), off), Ma.Lane.saved_q(l2, two)):
  K.le.trans(1n+Nat.add(Ma.Lane.deep(l1, two, d), off), Ma.Lane.saved_q(1n+l1, two), Ma.Lane.saved_q(l2, two),
    lane.frame_lt_next(l1, two, d, off, hd, hoff), lane.saved.mono(1n+l1, l2, two, hl))

# In-bounds: any frame address of lane l < lanes fits strictly below Frames.qwords(lanes, two)
def lanes.bounds.frame(+l: Nat, +lanes: Nat, +two: Nat, +d: Nat, +off: Nat, hl: Li.Le(1n+l, lanes), hd: Li.Le(1n+d, Nu.n16()), hoff: Li.Le(1n+off, two)) ->
    Li.Le(1n+Nat.add(Ma.Lane.deep(l, two, d), off), Ma.Frames.qwords(lanes, two)):
  lanes.disjoint(l, lanes, two, d, off, hl, hd, hoff)

# In-bounds: any call-stack entry of lane l < lanes fits strictly below Frames.qwords(lanes, two)
def lanes.bounds.call(+l: Nat, +lanes: Nat, +two: Nat, +sp: Nat, hl: Li.Le(1n+l, lanes), hsp: Li.Le(1n+sp, Nu.n32())) ->
    Li.Le(1n+Ma.Lane.call_at(l, two, sp), Ma.Frames.qwords(lanes, two)):
  +h1 : Li.Le(1n+Ma.Lane.call_at(l, two, sp), Ma.Lane.saved_q(1n+l, two)) =
    %lane.end.eq(l, two) : Li.Le(1n+Ma.Lane.call_at(l, two, sp), _)
    lane.call_lt_frame(l, two, sp, Nu.n16(), hsp)
  K.le.trans(1n+Ma.Lane.call_at(l, two, sp), Ma.Lane.saved_q(1n+l, two), Ma.Frames.qwords(lanes, two),
    h1, lane.saved.mono(1n+l, lanes, two, hl))

# Active-lane gate at lanes = 1: l < 1 iff l == 0
def lanes.gate(l: Nat) -> {Nat.is_lt(l, 1n) == Nat.is_eq(l, 0n) : Bool}:
  match l:
    case 0n: {==}
    case 1n+p:
      match p:
        case 0n: {==}
        case 1n+_: {==}

# A batch places a private copy of lane zero in every slice. The offsets
# here are 32-bit word indices, including both halves of each stack slot.
def slice.word(+l: Nat, +next: Nat, +pitch: Nat, +two: Nat, +i: Nat, +half: Nat,
    order: Li.Le(1n+l, next), slot: Li.Le(1n+i, Ma.Frames.qwords(1n, two)),
    bit: Li.Le(1n+half, 2n), room: Li.Le(Nat.mul(2n, Ma.Frames.qwords(1n, two)), pitch)) ->
    Li.Le(1n+Nat.add(Nat.mul(l, pitch), Nat.add(Nat.mul(2n, i), half)), Nat.mul(next, pitch)):
  +size = Ma.Frames.qwords(1n, two)
  +inside : Li.Le(1n+Nat.add(Nat.mul(2n, i), half), Nat.mul(2n, size)) =
    %Li.mul.flip(i, 2n) : Li.Le(1n+Nat.add(_, half), Nat.mul(2n, size))
    %Li.mul.flip(size, 2n) : Li.Le(1n+Nat.add(Nat.mul(i, 2n), half), _)
    slice.before(i, size, 2n, half, slot, bit)
  slice.before(l, next, pitch, Nat.add(Nat.mul(2n, i), half), order,
    K.le.trans(1n+Nat.add(Nat.mul(2n, i), half), Nat.mul(2n, size), pitch, inside, room))

def slice.offset(+l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +pitch: U32,
    got: {Me.Read(bs, 0, Ma.Lane.pitch()) == Some{pitch} : Maybe<&2, U32>}) ->
    {Me.Exp.eval(Ma.Lane.offset(), l, vs, bs) == Some{U32.mul(l, pitch)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, Ma.Lane.pitch()), Some{pitch}, got) :
    {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.mul{}, l, b)) == Some{U32.mul(l, pitch)} : Maybe<&2, U32>}
  {==}

def slice.index(+l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +pitch: U32, +e: Sh.Exp, +i: U32,
    base: {Me.At(U32, vs, Ma.Lane.base_var(), 0) == Some{U32.mul(l, pitch)} : Maybe<&2, U32>},
    at: {Me.Exp.eval(e, l, vs, bs) == Some{i} : Maybe<&2, U32>}) ->
    {Me.Exp.eval(Ma.Lane.index(0, e), l, vs, bs) == Some{U32.add(U32.mul(l, pitch), i)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Lane.base_var(), 0), Some{U32.mul(l, pitch)}, base) :
    {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(e, l, vs, bs), b => Me.Bin.eval(Sh.Bin.add{}, a, b))) == Some{U32.add(U32.mul(l, pitch), i)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, l, vs, bs), Some{i}, at) :
    {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.add{}, U32.mul(l, pitch), b)) == Some{U32.add(U32.mul(l, pitch), i)} : Maybe<&2, U32>}
  {==}

def slice.exact(+l: Nat, +lanes: Nat, +pitch: Nat, +i: Nat, +order: Li.Le(1n+l, lanes),
    +local: Li.Le(1n+i, pitch), +lane: {N.fits(Nu.n32(), l) == True{} : Bool},
    +room: {N.fits(Nu.n32(), Nat.mul(lanes, pitch)) == True{} : Bool}) ->
    {U32.to_nat(U32.add(U32.mul(Gr.U(l), Gr.U(pitch)), Gr.U(i))) == Nat.add(Nat.mul(l, pitch), i) : Nat}:
  +b = Nat.mul(l, pitch)
  +j = Nat.add(b, i)
  +end = Nat.mul(lanes, pitch)
  +fits = N.fits.le(Nu.n32(), j, end, K.lt.weak(j, end, K.le.lt(j, end, slice.before(l, lanes, pitch, i, order, local))), room)
  +mul = Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.mul(Nu.n32(), N.from(Nu.n32(), l), N.from(Nu.n32(), pitch)), N.from(Nu.n32(), b), Su.mul(Nu.n32(), l, pitch, lane))
  %Equal.sym(U32, U32.mul(Gr.U(l), Gr.U(pitch)), Gr.U(b), mul) : {U32.to_nat(U32.add(_, Gr.U(i))) == j : Nat}
  %Equal.sym(U32, U32.add(Gr.U(b), Gr.U(i)), Gr.U(j), Gr.add.nat(b, i)) : {U32.to_nat(_) == j : Nat}
  N.fits.eq(Nu.n32(), j, fits)
