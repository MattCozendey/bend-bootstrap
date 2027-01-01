# A lane without work: the words that are apart, and the numbers of a look at the boards of 8 lanes
# ==============================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./group.bend as Sl
import ../../../../Shared/proofs/count_states.bend as Cs
import ./passes_count.bend as Pc
import ./park_pass.bend as Pp
import ./known.bend as Kn
import ./known_apart.bend as Ka
import ./idle_known.bend as Ik
import ./idle_symbols.bend as Is

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# A range behind another one
# --------------------------

def differ(x: Nat, y: Nat, h: Li.Le(1n+x, y)) -> {Nat.is_eq(x, y) == False{} : Bool}:
  match x y h:
    case 0n 0n h:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_ _:
      {==}
    case 1n+p 0n h:
      K.ff({Nat.is_eq(1n+p, 0n) == False{} : Bool}, h)
    case 1n+p 1n+q h:
      differ(p, q, h)

def row(k: Nat, +q: Nat, +p: Nat, +n: Nat, +d: Nat, +hn: Li.Le(1n+d, n), +h: Li.Le(Nat.add(p, k), q), +f: Pc.Fits(Nat.add(q, n))) -> Yes(Kn.Apart.row(U32.add(Gr.U(q), 0), U32.add(Gr.U(p), 0), U32.from_nat(d), k)):
  match k:
    case 0n:
      {==}
    case 1n+(+e):
      +x = Nat.add(q, d)
      +y = Nat.add(p, e)
      +fx = Ka.fits.less(x, Nat.add(q, n), f, Li.le([q, d, n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (hn, Unit{}), {==}))
      +l = {Li.le([p, d, q, e], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{3n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{3n}}}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (h, Unit{}), {==}) : Li.Le(1n+y, x)}
      %Equal.sym(U32, U32.add(U32.add(Gr.U(p), 0), U32.from_nat(e)), Gr.U(y), Ka.sum(p, e)) : Yes(Bool.and(Bool.not(U32.is_eq(_, U32.add(U32.add(Gr.U(q), 0), U32.from_nat(d)))), Kn.Apart.row(U32.add(Gr.U(q), 0), U32.add(Gr.U(p), 0), U32.from_nat(d), e)))
      %Equal.sym(U32, U32.add(U32.add(Gr.U(q), 0), U32.from_nat(d)), Gr.U(x), Ka.sum(q, d)) : Yes(Bool.and(Bool.not(U32.is_eq(Gr.U(y), _)), Kn.Apart.row(U32.add(Gr.U(q), 0), U32.add(Gr.U(p), 0), U32.from_nat(d), e)))
      %Equal.sym(Bool, U32.is_eq(Gr.U(y), Gr.U(x)), False{}, Pp.other.word(y, x, Ka.fits.less(y, x, fx, Li.le([y, x], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (l, Unit{}), {==})), fx, differ(y, x, l))) :
        Yes(Bool.and(Bool.not(_), Kn.Apart.row(U32.add(Gr.U(q), 0), U32.add(Gr.U(p), 0), U32.from_nat(d), e)))
      row(e, q, p, n, d, hn, Li.le([p, e, q], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}, (h, Unit{}), {==}), f)

def rows(m: Nat, +k: Nat, +q: Nat, +p: Nat, +n: Nat, +hm: Li.Le(m, n), +h: Li.Le(Nat.add(p, k), q), +f: Pc.Fits(Nat.add(q, n))) -> Yes(Kn.Apart.all(U32.add(Gr.U(q), 0), U32.add(Gr.U(p), 0), m, k)):
  match m:
    case 0n:
      {==}
    case 1n+(+d):
      %Equal.sym(Bool, Kn.Apart.row(U32.add(Gr.U(q), 0), U32.add(Gr.U(p), 0), U32.from_nat(d), k), True{}, row(k, q, p, n, d, hm, h, f)) : Yes(Bool.and(_, Kn.Apart.all(U32.add(Gr.U(q), 0), U32.add(Gr.U(p), 0), d, k)))
      rows(d, k, q, p, n, Li.le([d, n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hm, Unit{}), {==}), h, f)

# LEMMA: n words from q on are behind the k words from p on
def behind(+n: Nat, +k: Nat, +q: Nat, +p: Nat, +h: Li.Le(Nat.add(p, k), q), +f: Pc.Fits(Nat.add(q, n))) -> Yes(Kn.Apart.all(U32.add(Gr.U(q), 0), U32.add(Gr.U(p), 0), n, k)):
  rows(n, k, q, p, n, Li.le([n], Nil{}, Li.E.v{0n}, Li.E.v{0n}, Unit{}, {==}), h, f)

# The words of the lane
# ---------------------

def Board.at(b: Bool) -> Nat:
  Bool.pick(Nat, b, 114n, 109n)

def board.low(b: Bool) -> Li.Le(105n, Board.at(b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def board.high(b: Bool) -> Li.Le(Board.at(b), 114n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def board.row(b: Bool) -> {Is.Row(b) == Gr.U(Board.at(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the links of a lane, as one number
def Links(+two: Nat, +l: Nat) -> Nat:
  Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two))

def links(+two: Nat, +l: Nat) -> {U32.add(Gr.U(Links(two, l)), 0) == U32.add(Is.Base(two, l), U32.add(Is.Rel(two), 0)) : U32}:
  Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, Gr.G.a{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.k{0}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{0}}}, {==})

def own(+two: Nat, +l: Nat, +r: Nat) -> {U32.add(Gr.U(Nat.add(Links(two, l), r)), 0) == U32.add(Is.Base(two, l), U32.add(Is.Rel(two), U32.add(Is.Base(two, l), U32.add(Gr.U(r), U32.add(U32.sub(0, Is.Base(two, l)), 0))))) : U32}:
  +s = {Gr.G.n{Li.E.v{0n}} : Gr.G}
  Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two), r], Nil{}, Gr.G.a{Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}}, Gr.G.k{0}},
    Gr.G.a{s, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{s, Gr.G.a{Gr.G.n{Li.E.v{2n}}, Gr.G.a{Gr.G.s{Gr.G.k{0}, s}, Gr.G.k{0}}}}}}, {==})

# a lane below 64 ends where the counts start, or before
def inside(l: Nat, k: Nat, +z: Nat, h: Li.Le(1n+l, k)) -> Li.Le(Nat.add(z, Nat.mul(l, z)), Nat.mul(k, z)):
  Cs.mul.le(1n+l, k, z, h)

def room.le(+a: Nat, +x: Nat, +z: Nat, +g: Li.Le(Nat.add(Nat.add(128n, z), x), a)) -> Li.Le(Nat.add(Nat.add(x, z), 128n), Nat.add(a, 64n)):
  Li.le([a, x, z], [Li.Two{Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{2n}}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.k{128n}}, Li.E.a{Li.E.v{0n}, Li.E.k{64n}}, (g, Unit{}), {==})

def room(+two: Nat, +l: Nat, +fi: Pc.Fits(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)), +lt: Li.Le(1n+l, 64n)) -> Pc.Fits(Nat.add(Links(two, l), 128n)):
  +z = Sl.Slice.links(two)
  +g = {inside(l, 64n, Sl.Slice.size(two), lt) : Li.Le(Nat.add(Nat.add(128n, z), Nat.mul(l, Sl.Slice.size(two))), Nat.mul(64n, Sl.Slice.size(two)))}
  Ka.fits.less(Nat.add(Links(two, l), 128n), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), fi, room.le(Nat.mul(64n, Sl.Slice.size(two)), Nat.mul(l, Sl.Slice.size(two)), z, g))

def fars.own(+two: Nat, +l: Nat, +f: Pc.Fits(Nat.add(Links(two, l), 128n))) -> Yes(Kn.Apart.all(U32.add(Is.Base(two, l), U32.add(Is.Rel(two), 0)), U32.add(Is.Base(two, l), 0), 128n, 128n)):
  %links(two, l) : Yes(Kn.Apart.all(_, U32.add(Is.Base(two, l), 0), 128n, 128n))
  behind(128n, 128n, Links(two, l), Nat.mul(l, Sl.Slice.size(two)), Li.le([Nat.mul(l, Sl.Slice.size(two)), Nat.mul(32n, two)], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.k{128n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Unit{}, {==}), f)

def fars.board(+two: Nat, +l: Nat, +b: Bool, +f: Pc.Fits(Nat.add(Links(two, l), 128n))) ->
    Yes(Kn.Apart.all(U32.add(Is.Base(two, l), U32.add(Is.Rel(two), 0)), U32.add(Is.Base(two, l), U32.add(Is.Rel(two), U32.add(Is.Base(two, l), U32.add(Is.Row(b), U32.add(U32.sub(0, Is.Base(two, l)), 0))))), 105n, 1n)):
  +m = Links(two, l)
  +r = Board.at(b)
  %Equal.sym(U32, Is.Row(b), Gr.U(r), board.row(b)) : Yes(Kn.Apart.all(U32.add(Is.Base(two, l), U32.add(Is.Rel(two), 0)), U32.add(Is.Base(two, l), U32.add(Is.Rel(two), U32.add(Is.Base(two, l), U32.add(_, U32.add(U32.sub(0, Is.Base(two, l)), 0))))), 105n, 1n))
  %links(two, l) : Yes(Kn.Apart.all(_, U32.add(Is.Base(two, l), U32.add(Is.Rel(two), U32.add(Is.Base(two, l), U32.add(Gr.U(r), U32.add(U32.sub(0, Is.Base(two, l)), 0))))), 105n, 1n))
  %own(two, l, r) : Yes(Kn.Apart.all(U32.add(Gr.U(m), 0), _, 105n, 1n))
  Ka.apart(105n, 1n, m, Nat.add(m, r), Li.le([m, r], [Li.Two{Li.E.k{105n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{105n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (board.low(b), Unit{}), {==}),
    Ka.fits.less(Nat.add(Nat.add(m, r), 1n), Nat.add(m, 128n), f, Li.le([m, r], [Li.Two{Li.E.v{1n}, Li.E.k{114n}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{1n}}, Li.E.a{Li.E.v{0n}, Li.E.k{128n}}, (board.high(b), Unit{}), {==})))

# THE WORDS ARE APART
def fars(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +qs: Us(), h: Is.Fit(two, l, b, new, asks, e, ep, y, pa, ck, br)) -> Kn.Fars.hold(Ik.Fars(), Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)):
  match h:
    case Tuple{Tuple{+l1, +lt}, Tuple{+fi, more}}:
      +m = Links(two, l)
      +r = Board.at(b)
      +f = room(two, l, fi, lt)
      (fars.own(two, l, f), (fars.board(two, l, b, f), Unit{}))

# One look
# --------

# where the slices of the 8 lanes start that the pass s + 1 looks at
def Starts(k: Nat, +two: Nat, +a: Nat) -> Us():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Gr.U(Nat.mul(a, Sl.Slice.size(two))), Starts(p, two, 1n+a)}

# the 8 lanes of the pass s + 1
def looks(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, s: Nat, +hs: Yes(Nat.is_lt(s, 8n))) -> Kn.Rules.hold(Ik.Looks(8n, Gr.U(s), 0), Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, Starts(8n, two, Nat.mul(8n, s)))):
  match s:
    case 0n:
      (Is.product(0n, two, 0, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(0n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(1n, two, 1, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(1n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(2n, two, 2, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(2n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(3n, two, 3, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(3n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(4n, two, 4, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(4n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(5n, two, 5, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(5n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(6n, two, 6, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(6n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(7n, two, 7, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(7n, Sl.Slice.size(two))), Is.Row(b), 0), Unit{}))))))))))))))))
    case 1n:
      (Is.product(8n, two, 8, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(8n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(9n, two, 9, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(9n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(10n, two, 10, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(10n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(11n, two, 11, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(11n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(12n, two, 12, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(12n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(13n, two, 13, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(13n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(14n, two, 14, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(14n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(15n, two, 15, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(15n, Sl.Slice.size(two))), Is.Row(b), 0), Unit{}))))))))))))))))
    case 2n:
      (Is.product(16n, two, 16, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(16n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(17n, two, 17, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(17n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(18n, two, 18, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(18n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(19n, two, 19, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(19n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(20n, two, 20, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(20n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(21n, two, 21, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(21n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(22n, two, 22, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(22n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(23n, two, 23, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(23n, Sl.Slice.size(two))), Is.Row(b), 0), Unit{}))))))))))))))))
    case 3n:
      (Is.product(24n, two, 24, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(24n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(25n, two, 25, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(25n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(26n, two, 26, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(26n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(27n, two, 27, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(27n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(28n, two, 28, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(28n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(29n, two, 29, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(29n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(30n, two, 30, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(30n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(31n, two, 31, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(31n, Sl.Slice.size(two))), Is.Row(b), 0), Unit{}))))))))))))))))
    case 4n:
      (Is.product(32n, two, 32, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(32n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(33n, two, 33, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(33n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(34n, two, 34, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(34n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(35n, two, 35, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(35n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(36n, two, 36, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(36n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(37n, two, 37, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(37n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(38n, two, 38, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(38n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(39n, two, 39, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(39n, Sl.Slice.size(two))), Is.Row(b), 0), Unit{}))))))))))))))))
    case 5n:
      (Is.product(40n, two, 40, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(40n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(41n, two, 41, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(41n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(42n, two, 42, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(42n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(43n, two, 43, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(43n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(44n, two, 44, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(44n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(45n, two, 45, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(45n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(46n, two, 46, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(46n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(47n, two, 47, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(47n, Sl.Slice.size(two))), Is.Row(b), 0), Unit{}))))))))))))))))
    case 6n:
      (Is.product(48n, two, 48, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(48n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(49n, two, 49, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(49n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(50n, two, 50, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(50n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(51n, two, 51, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(51n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(52n, two, 52, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(52n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(53n, two, 53, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(53n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(54n, two, 54, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(54n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(55n, two, 55, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(55n, Sl.Slice.size(two))), Is.Row(b), 0), Unit{}))))))))))))))))
    case 7n:
      (Is.product(56n, two, 56, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(56n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(57n, two, 57, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(57n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(58n, two, 58, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(58n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(59n, two, 59, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(59n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(60n, two, 60, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(60n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(61n, two, 61, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(61n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(62n, two, 62, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(62n, Sl.Slice.size(two))), Is.Row(b), 0), (Is.product(63n, two, 63, {==}, {==}), (Is.sub.two(Is.Base(two, l), Gr.U(Nat.mul(63n, Sl.Slice.size(two))), Is.Row(b), 0), Unit{}))))))))))))))))
    case 8n++p:
      K.lt.zero(Kn.Rules.hold(Ik.Looks(8n, Gr.U(8n+p), 0), Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, Starts(8n, two, Nat.mul(8n, 8n+p)))), p, hs)

def joined(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +s: Nat, +qs: Us(), p: Kn.Rules.hold(Ik.Place.rules(), Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)), q: Kn.Rules.hold(Ik.Looks(8n, Gr.U(s), 0), Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs))) ->
    Kn.Rules.hold(List.append(&2, Kn.Rule, Ik.Lane.rules(), List.append(&2, Kn.Rule, Ik.Place.rules(), Ik.Looks(8n, Gr.U(s), 0))), Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)):
  +ss = Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, qs)
  Is.lanes.with(two, l, b, new, asks, e, ep, y, pa, ck, br, qs, Ik.Looks(8n, Gr.U(s), 0), p, q)

def side(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +s: Nat, +m: Mm.Buffers, +g: {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +l0: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +hs: Yes(Nat.is_lt(s, 8n)), h: Is.Fit(two, l, b, new, asks, e, ep, y, pa, ck, br)) -> Kn.Side.holds(Ik.Look.side(Gr.U(s)), m, Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, Starts(8n, two, Nat.mul(8n, s)))):
  match h:
    case Tuple{Tuple{+l1, +lt}, Tuple{+fi, Tuple{+hx, Tuple{+hn, Tuple{+ha, +hy}}}}}:
      +qs = Starts(8n, two, Nat.mul(8n, s))
      +l6 = K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), lt), {==})
      ((Is.not.zero(Gr.U(l), l0), (Is.asked(asks, br, ha), Unit{})), (joined(two, l, b, new, asks, e, ep, y, pa, ck, br, s, qs, Is.places(two, l, b, new, asks, e, ep, y, pa, ck, br, qs, l6), looks(two, l, b, new, asks, e, ep, y, pa, ck, br, s, hs)), ((Gr.U(two), (g, Inl{Is.sym(Gr.U(two))})), Unit{})))
