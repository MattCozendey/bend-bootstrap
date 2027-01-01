# The numbers behind the symbols of a lane without work
# =====================================================
#
# ./idle_known.bend gives names to the words that count. Here are their values, and the proof that its rules hold.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./group.bend as Sl
import ./operand.bend as O
import ./places.bend as Pl
import ./words.bend as Wo
import ./words_board.bend as Wb
import ../../../../Shared/proofs/amount.bend as Am
import ./start_all.bend as Sa
import ./passes_count.bend as Pc
import ./known.bend as Kn
import ./known_apart.bend as Ka
import ./idle_known.bend as Ik
import ./idle_fair.bend as If

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# where the slice of the lane l starts
def Base(+two: Nat, +l: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(two)))

def Rel(+two: Nat) -> U32:
  Gr.U(Sl.Slice.links(two))

# where the board of a bank is
def Row(b: Bool) -> U32:
  Bool.pick(U32, b, 114, 109)

# qs: where the slices of the 8 lanes of a pass start, in a pass
def Syms(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +qs: Us()) -> Us():
  List.append(&2, U32, [0, Base(two, l), Rel(two), Gr.U(l), U32.sub(0, Base(two, l)), Gr.U(two), Me.Bit(b), Row(b), Gr.U(Nat.mul(64n, Sl.Slice.size(two))), Me.Bit(Bool.not(b)), Row(Bool.not(b)), e, ep, y, pa, ck, U32.and(Gr.U(l), 31), br, Bool.pick(U32, asks, U32.and(br, 29), 1), 0], qs)

# what the state says of them
def Fit(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32) -> Data:
  K.P2(K.P2(Li.Le(1n, l), Li.Le(1n+l, 64n)), K.P2(Pc.Fits(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)), K.P2({U32.xor(pa, ck) == Me.Bit(b) : U32}, K.P2({U32.is_ne(e, ep) == new : Bool}, K.P2({U32.is_ne(U32.and(br, 29), 0) == asks : Bool}, {U32.is_eq(y, 6) == False{} : Bool})))))

# One rule
# --------

def Gives(o: Sh.Bin, x: U32, y: U32, z: U32) -> Data:
  {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>}

def rule(+o: Sh.Bin, +x: U32, +y: U32, +z: U32, +x1: U32, +y1: U32, +z1: U32, +ex: {x == x1 : U32}, +ey: {y == y1 : U32}, +ez: {z == z1 : U32}, h: Gives(o, x, y, z)) -> Gives(o, x1, y1, z1):
  %ex : Gives(o, _, y1, z1)
  %ey : Gives(o, x, _, z1)
  %ez : Gives(o, x, y, _)
  h

def zero.if(q: Bool, +x: U32, +e: {U32.is_eq(x, 0) == q : Bool}, h: {Bool.not(q) == False{} : Bool}) -> {x == 0 : U32}:
  match q:
    case True{}:
      Q.eq.of(x, 0, e)
    case False{}:
      K.ff({x == 0 : U32}, Equal.sym(Bool, True{}, False{}, h))

def zero.of(+x: U32, +h: {U32.is_ne(x, 0) == False{} : Bool}) -> {x == 0 : U32}:
  zero.if(U32.is_eq(x, 0), x, {==}, h)

# a symbol alone
def sym(+x: U32) -> {x == U32.add(U32.add(x, 0), 0) : U32}:
  Gr.eq(Nil{}, [x], Gr.G.v{0n}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.k{0}}, {==})

def sym.by(+x: U32, +d: U32) -> {U32.add(x, d) == U32.add(U32.add(x, 0), d) : U32}:
  Gr.eq(Nil{}, [x, d], Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.v{1n}}, {==})

# minus the start of the slice, behind none, one and two symbols
def sub.none(+s: U32, +d: U32) -> Gives(Sh.Bin.sub{}, U32.add(0, d), U32.add(U32.add(s, 0), 0), U32.add(U32.add(U32.sub(0, s), 0), d)):
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.sub(U32.add(0, d), U32.add(U32.add(s, 0), 0)), U32.add(U32.add(U32.sub(0, s), 0), d),
    Gr.eq(Nil{}, [s, d], Gr.G.s{Gr.G.a{Gr.G.k{0}, Gr.G.v{1n}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.k{0}}}, Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.k{0}}, Gr.G.v{1n}}, {==}))

def sub.one(+s: U32, +x: U32, +d: U32) -> Gives(Sh.Bin.sub{}, U32.add(U32.add(x, 0), d), U32.add(U32.add(s, 0), 0), U32.add(U32.add(x, U32.add(U32.sub(0, s), 0)), d)):
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.sub(U32.add(U32.add(x, 0), d), U32.add(U32.add(s, 0), 0)), U32.add(U32.add(x, U32.add(U32.sub(0, s), 0)), d),
    Gr.eq(Nil{}, [s, d, x], Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.v{2n}, Gr.G.k{0}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.k{0}}}, Gr.G.a{Gr.G.a{Gr.G.v{2n}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.k{0}}}, Gr.G.v{1n}}, {==}))

def sub.two(+s: U32, +x: U32, +z: U32, +d: U32) -> Gives(Sh.Bin.sub{}, U32.add(U32.add(x, U32.add(z, 0)), d), U32.add(U32.add(s, 0), 0), U32.add(U32.add(x, U32.add(z, U32.add(U32.sub(0, s), 0))), d)):
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.sub(U32.add(U32.add(x, U32.add(z, 0)), d), U32.add(U32.add(s, 0), 0)), U32.add(U32.add(x, U32.add(z, U32.add(U32.sub(0, s), 0))), d),
    Gr.eq(Nil{}, [s, d, x, z], Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.v{2n}, Gr.G.a{Gr.G.v{3n}, Gr.G.k{0}}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.k{0}}}, Gr.G.a{Gr.G.a{Gr.G.v{2n}, Gr.G.a{Gr.G.v{3n}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.k{0}}}}, Gr.G.v{1n}}, {==}))

# 32 times the size of the program
def times(+two: Nat) -> Gives(Sh.Bin.shl{}, U32.add(U32.add(Gr.U(two), 0), 0), U32.add(0, 5), U32.add(U32.add(Rel(two), 0), 4294967168)):
  rule(Sh.Bin.shl{}, Gr.U(two), 5, O.Left(Gr.U(two), 5n), U32.add(U32.add(Gr.U(two), 0), 0), U32.add(0, 5), U32.add(U32.add(Rel(two), 0), 4294967168), sym(Gr.U(two)), {==},
    (%Sa.rel.word(two) : {O.Left(Gr.U(two), 5n) == U32.add(U32.add(_, 0), 4294967168) : U32};
      Gr.eq(Nil{}, [O.Left(Gr.U(two), 5n)], Gr.G.v{0n}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.k{128}, Gr.G.v{0n}}, Gr.G.k{0}}, Gr.G.k{4294967168}}, {==})),
    Wo.shl(Gr.U(two), 5))

def size(+two: Nat) -> {Gr.U(Sl.Slice.size(two)) == U32.add(U32.add(Rel(two), 0), 128) : U32}:
  Gr.eq([Sl.Slice.links(two)], Nil{}, Gr.G.n{Li.E.a{Li.E.k{128n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}, Gr.G.k{128}}, {==})

# a product with the size of a slice
def product(+a: Nat, +two: Nat, +x: U32, +h: Li.Le(a, 448n), +ex: {Gr.U(a) == x : U32}) -> Gives(Sh.Bin.mul{}, x, U32.add(U32.add(Rel(two), 0), 128), U32.add(U32.add(Gr.U(Nat.mul(a, Sl.Slice.size(two))), 0), 0)):
  rule(Sh.Bin.mul{}, Gr.U(a), Gr.U(Sl.Slice.size(two)), Gr.U(Nat.mul(a, Sl.Slice.size(two))), x, U32.add(U32.add(Rel(two), 0), 128), U32.add(U32.add(Gr.U(Nat.mul(a, Sl.Slice.size(two))), 0), 0), ex, size(two), sym(Gr.U(Nat.mul(a, Sl.Slice.size(two)))),
    Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(Gr.U(a), Gr.U(Sl.Slice.size(two))), Gr.U(Nat.mul(a, Sl.Slice.size(two))), Pl.mul(a, Sl.Slice.size(two), h)))

def same(+o: Sh.Bin, +x: U32, +d: U32, +z: U32, +z1: U32, +ez: {z == z1 : U32}, h: Gives(o, x, d, z)) -> Gives(o, U32.add(U32.add(x, 0), 0), d, z1):
  rule(o, x, d, z, U32.add(U32.add(x, 0), 0), d, z1, sym(x), {==}, ez, h)

# The rules, and the words of the program
# ---------------------------------------

def none(+d: U32) -> {d == U32.add(0, d) : U32}:
  Equal.sym(U32, U32.add(0, d), d, Gr.zero.l(d))

# x and d are y, or 1 when it is 0
def bits(q: Bool, +br: U32, +h: {U32.is_ne(U32.and(br, 29), 0) == q : Bool}) -> Gives(Sh.Bin.and{}, U32.add(U32.add(br, 0), 0), U32.add(0, 29), U32.add(Kn.Sum(Bool.pick(Us(), q, [18], Nil{}), [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Bool.pick(U32, q, U32.and(br, 29), 1)]), 0)):
  match q:
    case True{}:
      same(Sh.Bin.and{}, br, 29, U32.and(br, 29), U32.add(U32.add(U32.and(br, 29), 0), 0), sym(U32.and(br, 29)), {==})
    case False{}:
      same(Sh.Bin.and{}, br, 29, U32.and(br, 29), 0, zero.of(U32.and(br, 29), h), {==})

def not.zero(+x: U32, h: {U32.is_ne(x, 0) == True{} : Bool}) -> Yes(U32.is_ne(U32.add(U32.add(x, 0), 0), 0)):
  %sym(x) : Yes(U32.is_ne(_, 0))
  h

def asked(q: Bool, +br: U32, +h: {U32.is_ne(U32.and(br, 29), 0) == q : Bool}) -> Yes(U32.is_ne(U32.add(U32.add(Bool.pick(U32, q, U32.and(br, 29), 1), 0), 0), 0)):
  match q:
    case True{}:
      not.zero(U32.and(br, 29), h)
    case False{}:
      {==}

def epochs(new: Bool, +e: U32, +ep: U32, +h: {U32.is_ne(e, ep) == new : Bool}) -> Gives(Sh.Bin.ne{}, U32.add(Kn.Sum(Bool.pick(Us(), new, [0], Nil{}), [e, ep]), Bool.pick(U32, new, 0, 1)), U32.add(Kn.Sum(Bool.pick(Us(), new, [1], Nil{}), [e, ep]), 0), 1):
  match new:
    case True{}:
      rule(Sh.Bin.ne{}, e, ep, 1, U32.add(U32.add(e, 0), 0), U32.add(U32.add(ep, 0), 0), 1, sym(e), sym(ep), {==}, Equal.cong(Bool, Maybe<&2, U32>, q => Some{Me.Bit(q)}, U32.is_ne(e, ep), True{}, h))
    case False{}:
      {==}

def row(b: Bool) -> Gives(Sh.Bin.mul{}, U32.add(U32.add(Me.Bit(b), 0), 0), U32.add(0, 5), U32.add(U32.add(Row(b), 0), 4294967187)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def other(b: Bool) -> Gives(Sh.Bin.xor{}, U32.add(U32.add(Me.Bit(b), 0), 0), U32.add(0, 1), U32.add(U32.add(Me.Bit(Bool.not(b)), 0), 0)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a shift of 0
def gone(+x: U32) -> Gives(Sh.Bin.shr{}, 0, U32.add(U32.add(U32.and(x, 31), 0), 0), 0):
  rule(Sh.Bin.shr{}, 0, U32.and(x, 31), O.Right(0, Wo.Bits(x)), 0, U32.add(U32.add(U32.and(x, 31), 0), 0), 0, {==}, sym(U32.and(x, 31)), Equal.trans(U32, O.Right(0, Wo.Bits(x)), U32.shrn(0, Wo.Bits(x)), 0, Wb.right(Wo.Bits(x), 0), Am.shrn.zero(Wo.Bits(x))), Wo.shr(0, x))

# WHAT IS KNOWN OF THE NUMBERS HOLDS. c: the class
def places(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +qs: Us(), +l6: Li.Le(l, 448n)) -> Kn.Rules.hold(Ik.Place.rules(), Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)):
  +s = Base(two, l)
  (times(two), (row(b), (other(b), (row(Bool.not(b)), (product(l, two, U32.add(U32.add(Gr.U(l), 0), 0), l6, sym(Gr.U(l))), (product(64n, two, U32.add(0, 64), {==}, {==}), (sub.one(s, Me.Bit(b), 50), (sub.one(s, Me.Bit(b), 52), (sub.one(s, Me.Bit(b), 82), (sub.one(s, Me.Bit(b), 107), (sub.two(s, s, Row(b), 0), (sub.two(s, Gr.U(Nat.mul(64n, Sl.Slice.size(two))), Gr.U(l), 0), Unit{}))))))))))))

def lanes(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +qs: Us(), +r: K.P2(Kn.Rules.hold(Ik.Place.rules(), Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)), Unit)) -> Kn.Rules.hold(List.append(&2, Kn.Rule, Ik.Lane.rules(), Ik.Place.rules()), Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)):
  +m = Gr.U(l)
  (same(Sh.Bin.or{}, m, 0, U32.or(m, 0), U32.add(U32.add(m, 0), 0), Equal.trans(U32, U32.or(m, 0), m, U32.add(U32.add(m, 0), 0), H.u32.or.zero(m), sym(m)), {==}), (same(Sh.Bin.and{}, m, 31, U32.and(m, 31), U32.add(U32.add(U32.and(m, 31), 0), 0), sym(U32.and(m, 31)), {==}), (gone(m), K.p2.fst(Kn.Rules.hold(Ik.Place.rules(), Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)), Unit, r))))

def append(rs: List<&2, Kn.Rule>, +xs: List<&2, Kn.Rule>, +ss: Us(), h: Kn.Rules.hold(rs, ss), g: Kn.Rules.hold(xs, ss)) -> Kn.Rules.hold(List.append(&2, Kn.Rule, rs, xs), ss):
  match rs h:
    case Nil{} _:
      g
    case Con{Kn.Rule{+n, +ks, +d, +js, +e, +zs, +z}, +rest} Tuple{a, more}:
      (a, append(rest, xs, ss, more, g))

def lanes.with(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +qs: Us(), +xs: List<&2, Kn.Rule>, r: Kn.Rules.hold(Ik.Place.rules(), Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)), q: Kn.Rules.hold(xs, Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs))) -> Kn.Rules.hold(List.append(&2, Kn.Rule, Ik.Lane.rules(), List.append(&2, Kn.Rule, Ik.Place.rules(), xs)), Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)):
  +m = Gr.U(l)
  (same(Sh.Bin.or{}, m, 0, U32.or(m, 0), U32.add(U32.add(m, 0), 0), Equal.trans(U32, U32.or(m, 0), m, U32.add(U32.add(m, 0), 0), H.u32.or.zero(m), sym(m)), {==}), (same(Sh.Bin.and{}, m, 31, U32.and(m, 31), U32.add(U32.add(U32.and(m, 31), 0), 0), sym(U32.and(m, 31)), {==}), (gone(m), append(Ik.Place.rules(), xs, Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs), r, q))))

def status(+y: U32, +h: {U32.is_eq(y, 6) == False{} : Bool}) -> Gives(Sh.Bin.eq{}, U32.add(U32.add(y, 0), 0), 6, 0):
  same(Sh.Bin.eq{}, y, 6, 0, 0, {==}, Equal.cong(Bool, Maybe<&2, U32>, q => Some{Me.Bit(q)}, U32.is_eq(y, 6), False{}, h))

def ask.of(asks: Bool, +two: Nat, +l: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +qs: Us(), +ha: {U32.is_ne(U32.and(br, 29), 0) == asks : Bool}) -> Gives(Sh.Bin.and{}, U32.add(U32.add(br, 0), 0), U32.add(0, 29), U32.add(Kn.Sum(Bool.pick(Us(), asks, [18], Nil{}), Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)), 0)):
  match asks:
    case True{}:
      bits(True{}, br, ha)
    case False{}:
      bits(False{}, br, ha)

def epoch.of(new: Bool, +two: Nat, +l: Nat, +b: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +qs: Us(), +hn: {U32.is_ne(e, ep) == new : Bool}) -> Gives(Sh.Bin.ne{}, U32.add(Kn.Sum(Bool.pick(Us(), new, [11], Nil{}), Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)), Bool.pick(U32, new, 0, 1)), U32.add(Kn.Sum(Bool.pick(Us(), new, [12], Nil{}), Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)), 0), 1):
  match new:
    case True{}:
      epochs(True{}, e, ep, hn)
    case False{}:
      epochs(False{}, e, ep, hn)

# all of them
def side(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +c: U32, +qs: Us(), +m: Mm.Buffers, +g: {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +l0: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, h: Fit(two, l, b, new, asks, e, ep, y, pa, ck, br)) -> Kn.Side.holds(Ik.Side(c, asks, new), m, Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)):
  match h:
    case Tuple{Tuple{+l1, +lt}, Tuple{+fi, Tuple{+hx, Tuple{+hn, Tuple{+ha, +hy}}}}}:
      +l6 = K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), lt), {==})
      +ss = Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)
      ((not.zero(Gr.U(l), l0), (asked(asks, br, ha), Unit{})), ((sub.none(Base(two, l), U32.add(90, c)), (ask.of(asks, two, l, b, new, e, ep, y, pa, ck, br, qs, ha), (status(y, hy),
        (rule(Sh.Bin.xor{}, pa, ck, U32.xor(pa, ck), U32.add(U32.add(pa, 0), 0), U32.add(U32.add(ck, 0), 0), U32.add(U32.add(Me.Bit(b), 0), 0), sym(pa), sym(ck), Equal.trans(U32, U32.xor(pa, ck), Me.Bit(b), U32.add(U32.add(Me.Bit(b), 0), 0), hx, sym(Me.Bit(b))), {==}), (epoch.of(new, two, l, b, asks, e, ep, y, pa, ck, br, qs, hn), lanes(two, l, b, new, asks, e, ep, y, pa, ck, br, qs, (places(two, l, b, new, asks, e, ep, y, pa, ck, br, qs, l6), Unit{}))))))), ((Gr.U(two), (g, Inl{sym(Gr.U(two))})), Unit{})))

# the pass s + 1
def Starts(k: Nat, +two: Nat, +a: Nat) -> Us():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Gr.U(Nat.mul(a, Sl.Slice.size(two))), Starts(p, two, 1n+a)}
