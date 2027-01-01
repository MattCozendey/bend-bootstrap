import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./group.bend as Sl
import ./operand.bend as O
import ./floats/numbers.bend as Fn
import ./board_text.bend as Bt
import ./search.bend as S

# Where the words of a slice are
# ==============================

def Size(+two: Nat) -> U32:
  U32.add(256, O.Left(Gr.U(two), 5n))

def At(+l: Nat, +two: Nat, +i: Nat) -> U32:
  Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)))

def mul(+a: Nat, +b: Nat, h: S.Small(a)) -> {U32.mul(Gr.U(a), Gr.U(b)) == Gr.U(Nat.mul(a, b)) : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.mul(Nu.n32(), N.from(Nu.n32(), a), N.from(Nu.n32(), b)), N.from(Nu.n32(), Nat.mul(a, b)), Su.mul(Nu.n32(), a, b, S.small.fits(a, h)))

# the start of the slice of the lane j
def start(+j: Nat, +two: Nat, h: S.Small(j)) -> {U32.mul(Gr.U(j), Size(two)) == Gr.U(Nat.mul(j, Sl.Slice.size(two))) : U32}:
  %Equal.sym(U32, Size(two), Gr.U(Sl.Slice.size(two)), Sl.size.word(two)) : {U32.mul(Gr.U(j), _) == Gr.U(Nat.mul(j, Sl.Slice.size(two))) : U32}
  mul(j, Sl.Slice.size(two), h)

# a word of the own slice
def own(+l: Nat, +two: Nat, +i: Nat) -> {U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i))) == At(l, two, i) : U32}:
  %Gr.nat(Sl.Slice.links(two), i) : {U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), _) == At(l, two, i) : U32}
  Equal.sym(U32, At(l, two, i), U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(Nat.add(Sl.Slice.links(two), i))), Gr.nat(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)))

# the start of the own slice does not count
def away(+base: U32, +rel: U32, +x: U32, +p: U32) -> {U32.add(base, U32.add(rel, U32.sub(U32.add(x, p), base))) == U32.add(x, U32.add(rel, p)) : U32}:
  Gr.eq(Nil{}, [base, rel, x, p], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.s{Gr.G.a{Gr.G.v{2n}, Gr.G.v{3n}}, Gr.G.v{0n}}}}, Gr.G.a{Gr.G.v{2n}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{3n}}}, {==})

def bank(b: Bool, +w: Nat) -> {U32.add(U32.add(U32.mul(Me.Bit(b), 5), 109), Gr.U(w)) == Gr.U(Bt.Place(b, w)) : U32}:
  match b:
    case False{}:
      Equal.sym(U32, Gr.U(Nat.add(109n, w)), U32.add(Gr.U(109n), Gr.U(w)), Gr.nat(109n, w))
    case True{}:
      Equal.sym(U32, Gr.U(Nat.add(114n, w)), U32.add(Gr.U(114n), Gr.U(w)), Gr.nat(114n, w))

# the place of the word w of the board of the lane j, as any lane with the start base finds it
def Board(+base: U32, +j: U32, +two: Nat, +b: Bool, +w: U32) -> U32:
  U32.add(base, U32.add(Gr.U(Sl.Slice.links(two)), U32.sub(U32.add(U32.mul(j, Size(two)), U32.add(U32.add(U32.mul(Me.Bit(b), 5), 109), w)), base)))

def board(+base: U32, +j: Nat, +two: Nat, +b: Bool, +w: Nat, h: S.Small(j)) -> {Board(base, Gr.U(j), two, b, Gr.U(w)) == At(j, two, Bt.Place(b, w)) : U32}:
  %Equal.sym(U32, U32.add(U32.add(U32.mul(Me.Bit(b), 5), 109), Gr.U(w)), Gr.U(Bt.Place(b, w)), bank(b, w)) :
    {U32.add(base, U32.add(Gr.U(Sl.Slice.links(two)), U32.sub(U32.add(U32.mul(Gr.U(j), Size(two)), _), base))) == At(j, two, Bt.Place(b, w)) : U32}
  %Equal.sym(U32, U32.mul(Gr.U(j), Size(two)), Gr.U(Nat.mul(j, Sl.Slice.size(two))), start(j, two, h)) :
    {U32.add(base, U32.add(Gr.U(Sl.Slice.links(two)), U32.sub(U32.add(_, Gr.U(Bt.Place(b, w))), base))) == At(j, two, Bt.Place(b, w)) : U32}
  Equal.trans(U32, U32.add(base, U32.add(Gr.U(Sl.Slice.links(two)), U32.sub(U32.add(Gr.U(Nat.mul(j, Sl.Slice.size(two))), Gr.U(Bt.Place(b, w))), base))),
    U32.add(Gr.U(Nat.mul(j, Sl.Slice.size(two))), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(Bt.Place(b, w)))), At(j, two, Bt.Place(b, w)),
    away(base, Gr.U(Sl.Slice.links(two)), Gr.U(Nat.mul(j, Sl.Slice.size(two))), Gr.U(Bt.Place(b, w))), own(j, two, Bt.Place(b, w)))

# a word of the slice of the first lane
def First(+base: U32, +two: Nat, +i: U32) -> U32:
  U32.add(base, U32.add(Gr.U(Sl.Slice.links(two)), U32.sub(i, base)))

def first(+base: U32, +two: Nat, +i: Nat) -> {First(base, two, Gr.U(i)) == At(0n, two, i) : U32}:
  Equal.trans(U32, First(base, two, Gr.U(i)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), At(0n, two, i),
    Gr.eq(Nil{}, [base, Gr.U(Sl.Slice.links(two)), Gr.U(i)], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.s{Gr.G.v{2n}, Gr.G.v{0n}}}}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}, {==}),
    Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), i)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.nat(Sl.Slice.links(two), i)))

# the word i of an entry's pair
def twice(+k: Nat, +f: Nat) -> {U32.add(Gr.U(k), O.Left(Gr.U(f), 1n)) == Gr.U(Nat.add(k, Nat.double(f))) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(f), 1n), Gr.U(Nat.double(f)), Fn.left(1n, f)) : {U32.add(Gr.U(k), _) == Gr.U(Nat.add(k, Nat.double(f))) : U32}
  Equal.sym(U32, Gr.U(Nat.add(k, Nat.double(f))), U32.add(Gr.U(k), Gr.U(Nat.double(f))), Gr.nat(k, Nat.double(f)))

def read.at(+bs: Mm.Buffers, +i: U32, +j: U32, +x: U32, +e: {i == j : U32}, h: {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, 0, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(U32, i, j, e) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  h
