# The zones of a lane without work are in what the deal gives it
# ============================================================
#
# ./idle_known.bend names the zones by symbols. Here each of them is a part of control that the lane has, or one that nobody writes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Shader/proofs/meaning.bend as Me
import ./together.bend as T
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./control_text.bend as Ct
import ./control_own.bend as Co
import ./control_sites.bend as Cs
import ./flow_places.bend as Pl
import ./flow_rest.bend as Fr
import ./dispatch_deal.bend as Dd
import ./known.bend as Kn
import ./known_zones.bend as Kz
import ./passes_count.bend as Pc
import ./known_law.bend as Kl
import ./known_apart.bend as Ka
import ./idle_known.bend as Ik
import ./idle_symbols.bend as Is
import ./idle_apart.bend as Ia

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Each number of a range
# ----------------------

# what a number of a range must be
type Ask is Data:
  Ask.reg{}
  Ask.link{b: Bool}
  Ask.other{b: Bool}
  Ask.board{b: Bool}
  Ask.first{b: Bool}
  Ask.is{e: U32}

def Ask.says(q: Ask, +d: U32) -> Bool:
  match q:
    case Ask.reg{}:
      Ct.Reg.own(d)
    case Ask.link{+b}:
      Pl.Owned(1n, b, U32.to_nat(d))
    case Ask.other{+b}:
      Pl.Owned(1n, b, U32.to_nat(U32.add(Is.Row(Bool.not(b)), d)))
    case Ask.board{+b}:
      Pl.Unowned(1n, b, U32.to_nat(U32.add(Is.Row(b), d))) && Pl.Unowned(0n, b, U32.to_nat(U32.add(Is.Row(b), d)))
    case Ask.first{+b}:
      Pl.Unowned(0n, b, U32.to_nat(U32.add(Me.Bit(b), d)))
    case Ask.is{e}:
      U32.is_eq(d, e)

def All(n: Nat, +lo: U32, +q: Ask) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(Ask.says(q, U32.add(Gr.U(p), lo)), All(p, lo, q))

def all.or(+p: Nat, +lo: U32, +q: Ask, +k: Nat, o: Either<&2, &2, {k == p : Nat}, Yes(Nat.is_lt(k, p))>, +a: Yes(Ask.says(q, U32.add(Gr.U(p), lo))), go: @+g: Yes(Nat.is_lt(k, p)) -> Yes(Ask.says(q, U32.add(Gr.U(k), lo)))) -> Yes(Ask.says(q, U32.add(Gr.U(k), lo))):
  match o:
    case Inl{e}:
      %Equal.sym(Nat, k, p, e) : Yes(Ask.says(q, U32.add(Gr.U(_), lo)))
      a
    case Inr{+l}:
      go(l)

def all.at(n: Nat, +lo: U32, +q: Ask, +k: Nat, +h: Yes(All(n, lo, q)), +l: Yes(Nat.is_lt(k, n))) -> Yes(Ask.says(q, U32.add(Gr.U(k), lo))):
  match n:
    case 0n:
      K.lt.zero(Yes(Ask.says(q, U32.add(Gr.U(k), lo))), k, l)
    case 1n+(+p):
      all.or(p, lo, q, k, Kl.nat.lt.or(k, p, l), K.and.l(Ask.says(q, U32.add(Gr.U(p), lo)), All(p, lo, q), h), g => all.at(p, lo, q, k, K.and.r(Ask.says(q, U32.add(Gr.U(p), lo)), All(p, lo, q), h), g))

def of(+n: U32, +lo: U32, +q: Ask, +d: U32, +h: Yes(All(U32.to_nat(n), lo, q)), +l: Yes(U32.is_lt(U32.sub(d, lo), n))) -> Yes(Ask.says(q, d)):
  %Gr.back(d, lo) : Yes(Ask.says(q, _))
  %Cs.is.u(U32.sub(d, lo)) : Yes(Ask.says(q, U32.add(_, lo)))
  all.at(U32.to_nat(n), lo, q, U32.to_nat(U32.sub(d, lo)), h, Q.lt.nat(U32.sub(d, lo), n, l))

# One touch
# ---------

def Cond(+two: Nat, +p: Nat, +k: Nat, +w: U32) -> Data:
  K.P2(Cs.Fits(two), K.P2(Yes(Nat.is_lt(1n+p, 64n)), K.P2(Yes(Nat.is_lt(k, 6n)), Yes(U32.is_lt(U32.shln(1, k), w)))))

def Good(+two: Nat, +p: Nat, +b: Bool, +w: U32, +t: Bool, +i: U32) -> Data:
  Cs.Zoned(1n+p, two, b, w, T.Touch{t, 0, i})

def At(+two: Nat, +m: Nat, +c: U32) -> U32:
  U32.add(Gr.U(Nat.mul(m, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), c))

def no.write(t: Bool, +i: U32, +two: Nat, +p: Nat, +b: Bool, +w: U32, h: Yes(Kz.Can(t, False{})), g: Good(two, p, b, w, False{}, i)) -> Good(two, p, b, w, t, i):
  match t:
    case True{}:
      K.ff(Good(two, p, b, w, True{}, i), h)
    case False{}:
      g

def may.own(+l: Nat, +t: Bool) -> Yes(C.May(1n+l, l, t)):
  Pl.may.own(l, t)

def may.read(+l: Nat) -> Yes(C.May(0n, l, False{})):
  {==}

# the word d of the own slice
def reg(+two: Nat, +p: Nat, +b: Bool, +w: U32, +t: Bool, +d: U32, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Ct.Reg.own(d)), +e: {i == U32.add(U32.add(Gr.U(Nat.mul(1n+p, C.Size(two))), 0), d) : U32}) -> Good(two, p, b, w, t, i):
  +s = Gr.U(Nat.mul(1n+p, C.Size(two)))
  Cs.reg.at(1n+p, two, b, w, t, d, i, f, o, h, Equal.trans(U32, U32.add(s, d), U32.add(U32.add(s, 0), d), i, Is.sym.by(s, d), Equal.sym(U32, i, U32.add(U32.add(s, 0), d), e)))

# an own link
def link(+two: Nat, +p: Nat, +b: Bool, +w: U32, +t: Bool, +c: U32, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Pl.Owned(1n, b, U32.to_nat(c))), +e: {At(two, 1n+p, c) == i : U32}) -> Good(two, p, b, w, t, i):
  Pl.link(1n+p, 1n+p, two, b, w, 2n+p, c, t, i, f, o, Pl.own(1n+p, b, w, U32.to_nat(c), h), may.own(1n+p, t), e)

# a link that nobody writes
def read(+two: Nat, +m: Nat, +p: Nat, +b: Bool, +w: U32, +c: U32, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(m, 64n)), +h: Co.Has(C.Links(m, b, w), U32.to_nat(c), 0n), +e: {At(two, m, c) == i : U32}) -> Good(two, p, b, w, False{}, i):
  Pl.link(m, 1n+p, two, b, w, 0n, c, False{}, i, f, o, h, may.read(1n+p), e)

def like(m: Nat, +b: Bool, +j: Nat, +h: Yes(Pl.Unowned(1n, b, j) && Pl.Unowned(0n, b, j))) -> Yes(Pl.Unowned(Pl.Like(m), b, j)):
  match m:
    case 0n:
      K.and.r(Pl.Unowned(1n, b, j), Pl.Unowned(0n, b, j), h)
    case 1n+p:
      K.and.l(Pl.Unowned(1n, b, j), Pl.Unowned(0n, b, j), h)

def sum(+two: Nat, +m: Nat, +c: U32, +i: U32, +v: U32, +e: {i == v : U32}, +g: {At(two, m, c) == v : U32}) -> {At(two, m, c) == i : U32}:
  Equal.trans(U32, At(two, m, c), v, i, g, Equal.sym(U32, i, v, e))

# the sums of the symbols
def sum.link(+s: U32, +r: U32, +d: U32) -> {U32.add(s, U32.add(r, d)) == U32.add(U32.add(s, U32.add(r, 0)), d) : U32}:
  Gr.eq(Nil{}, [s, r, d], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.k{0}}}, Gr.G.v{2n}}, {==})

def sum.row(+s: U32, +r: U32, +x: U32, +d: U32) -> {U32.add(s, U32.add(r, U32.add(x, d))) == U32.add(U32.add(s, U32.add(r, U32.add(x, 0))), d) : U32}:
  Gr.eq(Nil{}, [s, r, x, d], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.a{Gr.G.v{2n}, Gr.G.v{3n}}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.a{Gr.G.v{2n}, Gr.G.k{0}}}}, Gr.G.v{3n}}, {==})

def sum.far(+s: U32, +r: U32, +y: U32, +x: U32, +d: U32) -> {U32.add(y, U32.add(r, U32.add(x, d))) == U32.add(U32.add(s, U32.add(r, U32.add(y, U32.add(x, U32.add(U32.sub(0, s), 0))))), d) : U32}:
  Gr.eq(Nil{}, [s, r, y, x, d], Gr.G.a{Gr.G.v{2n}, Gr.G.a{Gr.G.v{1n}, Gr.G.a{Gr.G.v{3n}, Gr.G.v{4n}}}},
    Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.a{Gr.G.v{2n}, Gr.G.a{Gr.G.v{3n}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.k{0}}}}}}, Gr.G.v{4n}}, {==})

def sum.first(+s: U32, +r: U32, +x: U32, +d: U32) -> {U32.add(0, U32.add(r, U32.add(x, d))) == U32.add(U32.add(s, U32.add(r, U32.add(x, U32.add(U32.sub(0, s), 0)))), d) : U32}:
  Gr.eq(Nil{}, [s, r, x, d], Gr.G.a{Gr.G.k{0}, Gr.G.a{Gr.G.v{1n}, Gr.G.a{Gr.G.v{2n}, Gr.G.v{3n}}}},
    Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.a{Gr.G.v{2n}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.k{0}}}}}, Gr.G.v{3n}}, {==})

def sum.class(+s: U32, +r: U32, +d: U32) -> {U32.add(0, U32.add(r, d)) == U32.add(U32.add(s, U32.add(r, U32.add(U32.sub(0, s), 0))), d) : U32}:
  Gr.eq(Nil{}, [s, r, d], Gr.G.a{Gr.G.k{0}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.k{0}}}}, Gr.G.v{2n}}, {==})

# the sums of numbers of each range
def own.links(b: Bool) -> K.P2(Yes(All(109n, 0, Ask.link{b})), K.P2(Yes(All(9n, 119, Ask.link{b})), Yes(All(5n, 0, Ask.other{b})))):
  match b:
    case True{}:
      ({==}, ({==}, {==}))
    case False{}:
      ({==}, ({==}, {==}))

def read.links(b: Bool) -> K.P2(Yes(All(5n, 0, Ask.board{b})), K.P2(Yes(All(1n, 50, Ask.first{b})), K.P2(Yes(All(1n, 52, Ask.first{b})), K.P2(Yes(All(1n, 82, Ask.first{b})), Yes(All(1n, 107, Ask.first{b})))))):
  match b:
    case True{}:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case False{}:
      ({==}, ({==}, ({==}, ({==}, {==}))))

def regs() -> K.P2(Yes(All(1n, 0, Ask.reg{})), Yes(All(125n, 3, Ask.reg{}))):
  ({==}, {==})

# a word of the first lane that is there for each bank
def first(+two: Nat, +p: Nat, +b: Bool, +w: U32, +t: Bool, +d: U32, +i: U32, +s: U32, +lo: U32, +f: Cs.Fits(two), +a: Yes(All(1n, lo, Ask.first{b})), +l: Yes(U32.is_lt(U32.sub(d, lo), 1)), +c: Yes(Kz.Can(t, False{})),
  +e: {i == U32.add(U32.add(s, U32.add(Gr.U(Co.Rel(two)), U32.add(Me.Bit(b), U32.add(U32.sub(0, s), 0)))), d) : U32}) -> Good(two, p, b, w, t, i):
  no.write(t, i, two, p, b, w, c, read(two, 0n, p, b, w, U32.add(Me.Bit(b), d), i, f, {==}, Pl.unowned(0n, b, w, U32.to_nat(U32.add(Me.Bit(b), d)), of(1, lo, Ask.first{b}, d, a, l)), sum(two, 0n, U32.add(Me.Bit(b), d), i, U32.add(U32.add(s, U32.add(Gr.U(Co.Rel(two)), U32.add(Me.Bit(b), U32.add(U32.sub(0, s), 0)))), d), e, sum.first(s, Gr.U(Co.Rel(two)), Me.Bit(b), d))))

def class.lo(k: Nat, +h: Yes(Nat.is_lt(k, 6n))) -> K.P2(Yes(All(1n, U32.add(90, Gr.U(k)), Ask.is{U32.add(90, Gr.U(k))})), {U32.to_nat(U32.add(90, Gr.U(k))) == Nat.add(90n, k) : Nat}):
  match k:
    case 0n:
      ({==}, {==})
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n:
      ({==}, {==})
    case 6n++q:
      K.lt.zero(K.P2(Yes(All(1n, U32.add(90, Gr.U(6n+q)), Ask.is{U32.add(90, Gr.U(6n+q))})), {U32.to_nat(U32.add(90, Gr.U(6n+q))) == Nat.add(90n, 6n+q) : Nat}), q, h)

def parity.has(+b: Bool, +k: Nat, +w: U32, +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w))) -> Co.Has(C.Links(0n, b, w), Nat.add(90n, k), 0n):
  %g : Co.Has(C.Links(0n, b, w), Nat.add(90n, k), Bool.pick(Nat, _, 0n, 1n))
  Fr.parity(b, k, w, h)

def class.at(+two: Nat, +b: Bool, +w: U32, +k: Nat, +d: U32, +lo: U32, +q: {d == lo : U32}, +n: {U32.to_nat(lo) == Nat.add(90n, k) : Nat}, +h: Co.Has(C.Links(0n, b, w), Nat.add(90n, k), 0n)) -> Co.Has(C.Links(0n, b, w), U32.to_nat(d), 0n):
  %Equal.sym(U32, d, lo, q) : Co.Has(C.Links(0n, b, w), U32.to_nat(_), 0n)
  %Equal.sym(Nat, U32.to_nat(lo), Nat.add(90n, k), n) : Co.Has(C.Links(0n, b, w), _, 0n)
  h

def class(+two: Nat, +p: Nat, +b: Bool, +w: U32, +t: Bool, +d: U32, +i: U32, +s: U32, +k: Nat, +f: Cs.Fits(two), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), +l: Yes(U32.is_lt(U32.sub(d, U32.add(90, Gr.U(k))), 1)), +c: Yes(Kz.Can(t, False{})),
  +e: {i == U32.add(U32.add(s, U32.add(Gr.U(Co.Rel(two)), U32.add(U32.sub(0, s), 0))), d) : U32}) -> Good(two, p, b, w, t, i):
  +lo = U32.add(90, Gr.U(k))
  +q = {Q.eq.of(d, lo, of(1, lo, Ask.is{lo}, d, K.p2.fst(Yes(All(1n, lo, Ask.is{lo})), {U32.to_nat(lo) == Nat.add(90n, k) : Nat}, class.lo(k, h)), l)) : {d == lo : U32}}
  +n = {K.p2.snd(Yes(All(1n, lo, Ask.is{lo})), {U32.to_nat(lo) == Nat.add(90n, k) : Nat}, class.lo(k, h)) : {U32.to_nat(lo) == Nat.add(90n, k) : Nat}}
  no.write(t, i, two, p, b, w, c, read(two, 0n, p, b, w, d, i, f, {==}, class.at(two, b, w, k, d, lo, q, n, parity.has(b, k, w, h, g)), sum(two, 0n, d, i, U32.add(U32.add(s, U32.add(Gr.U(Co.Rel(two)), U32.add(U32.sub(0, s), 0))), d), e, sum.class(s, Gr.U(Co.Rel(two)), d))))

# a board that is read
def board.all(b: Bool) -> Yes(All(5n, 0, Ask.board{b})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def board(+two: Nat, +m: Nat, +p: Nat, +b: Bool, +w: U32, +t: Bool, +d: U32, +i: U32, +s: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(m, 64n)), +l: Yes(U32.is_lt(U32.sub(d, 0), 5)), +c: Yes(Kz.Can(t, False{})),
  +e: {i == U32.add(U32.add(s, U32.add(Gr.U(Co.Rel(two)), U32.add(Gr.U(Nat.mul(m, C.Size(two))), U32.add(Is.Row(b), U32.add(U32.sub(0, s), 0))))), d) : U32}) -> Good(two, p, b, w, t, i):
  +y = Gr.U(Nat.mul(m, C.Size(two)))
  +x = U32.add(Is.Row(b), d)
  no.write(t, i, two, p, b, w, c, read(two, m, p, b, w, x, i, f, o, Pl.unowned(m, b, w, U32.to_nat(x), like(m, b, U32.to_nat(x), of(5, 0, Ask.board{b}, d, board.all(b), l))), sum(two, m, x, i, U32.add(U32.add(s, U32.add(Gr.U(Co.Rel(two)), U32.add(y, U32.add(Is.Row(b), U32.add(U32.sub(0, s), 0))))), d), e, sum.far(s, Gr.U(Co.Rel(two)), y, Is.Row(b), d))))

# the count of the lane
def count.sum(+a: Nat, +l: Nat, +s: U32, +d: U32, +i: U32, +z: {d == 0 : U32}, +e: {i == U32.add(U32.add(s, U32.add(Gr.U(a), U32.add(Gr.U(l), U32.add(U32.sub(0, s), 0)))), d) : U32}) -> {i == Gr.U(Nat.add(a, l)) : U32}:
  Equal.trans(U32, i, U32.add(U32.add(s, U32.add(Gr.U(a), U32.add(Gr.U(l), U32.add(U32.sub(0, s), 0)))), d), Gr.U(Nat.add(a, l)), e, (%Equal.sym(U32, d, 0, z) : {U32.add(U32.add(s, U32.add(Gr.U(a), U32.add(Gr.U(l), U32.add(U32.sub(0, s), 0)))), _) == Gr.U(Nat.add(a, l)) : U32};
    Gr.eq([a, l], [s], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.k{0}}}}}, Gr.G.k{0}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, {==})))

def count(+two: Nat, +p: Nat, +b: Bool, +w: U32, +t: Bool, +d: U32, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +l: Yes(U32.is_lt(U32.sub(d, 0), 1)),
  +e: {i == U32.add(U32.add(Gr.U(Nat.mul(1n+p, C.Size(two))), U32.add(Gr.U(Nat.mul(64n, C.Size(two))), U32.add(Gr.U(1n+p), U32.add(U32.sub(0, Gr.U(Nat.mul(1n+p, C.Size(two)))), 0)))), d) : U32}) -> Good(two, p, b, w, t, i):
  +n = Nat.add(Nat.mul(64n, C.Size(two)), 1n+p)
  +z = {Q.eq.of(d, 0, of(1, 0, Ask.is{0}, d, {==}, l)) : {d == 0 : U32}}
  +j = {count.sum(Nat.mul(64n, C.Size(two)), 1n+p, Gr.U(Nat.mul(1n+p, C.Size(two))), d, i, z, e) : {i == Gr.U(n) : U32}}
  Fr.count.zoned(1n+p, two, b, w, t, i, (%Equal.sym(U32, i, Gr.U(n), j) : {U32.to_nat(_) == n : Nat}; Pc.to.u(n, Ka.fits.less(n, Nat.add(Nat.mul(64n, C.Size(two)), 64n), f, Li.le([Nat.mul(64n, C.Size(two)), p], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.k{64n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.k{64n}}, (K.lt.le(1n+p, 64n, o), Unit{}), {==})))), o)

def first.a(b: Bool) -> Yes(All(1n, 50, Ask.first{b})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def first.b(b: Bool) -> Yes(All(1n, 52, Ask.first{b})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def first.c(b: Bool) -> Yes(All(1n, 82, Ask.first{b})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def first.d(b: Bool) -> Yes(All(1n, 107, Ask.first{b})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# THE ZONES of the lane 1 + p of the class k, for all touches of it
# -----------------------------------------------------------------

def place.l(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      board(two, 1n+p, p, b, w, t, d, i, Is.Base(two, 1n+p), f, o, l, c, e)
    case Inr{rest}:
      Empty.absurd(Good(two, p, b, w, t, i), rest)

def place.k(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      class(two, p, b, w, t, d, i, Is.Base(two, 1n+p), k, f, h, g, l, c, e)
    case Inr{rest}:
      place.l(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def place.j(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 6, 4], 107, 1}, Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      first(two, p, b, w, t, d, i, Is.Base(two, 1n+p), 107, f, first.d(b), l, c, e)
    case Inr{rest}:
      place.k(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def place.i(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 6, 4], 82, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 107, 1}, Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      first(two, p, b, w, t, d, i, Is.Base(two, 1n+p), 82, f, first.c(b), l, c, e)
    case Inr{rest}:
      place.j(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def place.h(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 6, 4], 52, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 82, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 107, 1}, Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      first(two, p, b, w, t, d, i, Is.Base(two, 1n+p), 52, f, first.b(b), l, c, e)
    case Inr{rest}:
      place.i(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def place.g(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 6, 4], 50, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 52, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 82, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 107, 1}, Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      first(two, p, b, w, t, d, i, Is.Base(two, 1n+p), 50, f, first.a(b), l, c, e)
    case Inr{rest}:
      place.h(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def place.f(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{True{}, [1, 8, 3, 4], 0, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 50, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 52, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 82, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 107, 1}, Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      count(two, p, b, w, t, d, i, f, o, l, e)
    case Inr{rest}:
      place.g(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def place.e(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{True{}, [1, 2, 10], 0, 5}, Kz.Zone{True{}, [1, 8, 3, 4], 0, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 50, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 52, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 82, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 107, 1}, Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      link(two, p, b, w, t, U32.add(Is.Row(Bool.not(b)), d), i, f, o, of(5, 0, Ask.other{b}, d, K.p2.snd(Yes(All(9n, 119, Ask.link{b})), Yes(All(5n, 0, Ask.other{b})), K.p2.snd(Yes(All(109n, 0, Ask.link{b})), K.P2(Yes(All(9n, 119, Ask.link{b})), Yes(All(5n, 0, Ask.other{b}))), own.links(b))), l), sum(two, 1n+p, U32.add(Is.Row(Bool.not(b)), d), i, U32.add(U32.add(Is.Base(two, 1n+p), U32.add(Is.Rel(two), U32.add(Is.Row(Bool.not(b)), 0))), d), e, sum.row(Is.Base(two, 1n+p), Is.Rel(two), Is.Row(Bool.not(b)), d)))
    case Inr{rest}:
      place.f(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def place.d(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{True{}, [1, 2], 119, 9}, Kz.Zone{True{}, [1, 2, 10], 0, 5}, Kz.Zone{True{}, [1, 8, 3, 4], 0, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 50, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 52, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 82, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 107, 1}, Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      link(two, p, b, w, t, d, i, f, o, of(9, 119, Ask.link{b}, d, K.p2.fst(Yes(All(9n, 119, Ask.link{b})), Yes(All(5n, 0, Ask.other{b})), K.p2.snd(Yes(All(109n, 0, Ask.link{b})), K.P2(Yes(All(9n, 119, Ask.link{b})), Yes(All(5n, 0, Ask.other{b}))), own.links(b))), l), sum(two, 1n+p, d, i, U32.add(U32.add(Is.Base(two, 1n+p), U32.add(Is.Rel(two), 0)), d), e, sum.link(Is.Base(two, 1n+p), Is.Rel(two), d)))
    case Inr{rest}:
      place.e(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def place.c(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{True{}, [1, 2], 0, 109}, Kz.Zone{True{}, [1, 2], 119, 9}, Kz.Zone{True{}, [1, 2, 10], 0, 5}, Kz.Zone{True{}, [1, 8, 3, 4], 0, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 50, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 52, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 82, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 107, 1}, Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      link(two, p, b, w, t, d, i, f, o, of(109, 0, Ask.link{b}, d, K.p2.fst(Yes(All(109n, 0, Ask.link{b})), K.P2(Yes(All(9n, 119, Ask.link{b})), Yes(All(5n, 0, Ask.other{b}))), own.links(b)), l), sum(two, 1n+p, d, i, U32.add(U32.add(Is.Base(two, 1n+p), U32.add(Is.Rel(two), 0)), d), e, sum.link(Is.Base(two, 1n+p), Is.Rel(two), d)))
    case Inr{rest}:
      place.d(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def place.b(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{True{}, [1], 3, 125}, Kz.Zone{True{}, [1, 2], 0, 109}, Kz.Zone{True{}, [1, 2], 119, 9}, Kz.Zone{True{}, [1, 2, 10], 0, 5}, Kz.Zone{True{}, [1, 8, 3, 4], 0, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 50, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 52, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 82, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 107, 1}, Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      reg(two, p, b, w, t, d, i, f, o, of(125, 3, Ask.reg{}, d, {==}, l), e)
    case Inr{rest}:
      place.c(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def place.a(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +h: Yes(Nat.is_lt(k, 6n)), +g: Yes(U32.is_lt(U32.shln(1, k), w)), z: Kz.Placed([Kz.Zone{True{}, [1], 0, 1}, Kz.Zone{True{}, [1], 3, 125}, Kz.Zone{True{}, [1, 2], 0, 109}, Kz.Zone{True{}, [1, 2], 119, 9}, Kz.Zone{True{}, [1, 2, 10], 0, 5}, Kz.Zone{True{}, [1, 8, 3, 4], 0, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 50, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 52, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 82, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 107, 1}, Kz.Zone{False{}, [1, 2, 4], U32.add(90, Gr.U(k)), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      reg(two, p, b, w, t, d, i, f, o, of(1, 0, Ask.reg{}, d, {==}, l), e)
    case Inr{rest}:
      place.b(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o, h, g, rest)

def seven(b: Bool) -> Yes(All(1n, 47, Ask.link{b})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def less(+a: Nat, +i: Nat, +h: Yes(Nat.is_lt(a, 57n)), +g: Yes(Nat.is_le(i, 7n))) -> Yes(Nat.is_lt(Nat.add(i, a), 64n)):
  K.le.lt(Nat.add(i, a), 64n, Li.le([a, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{57n}}, Li.Two{Li.E.v{1n}, Li.E.k{7n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.k{64n}, (K.lt.le(a, 57n, h), (g, Unit{})), {==}))

def look.i(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      board(two, 7n+Nat.mul(8n, s), p, b, w, t, d, i, Is.Base(two, 1n+p), f, less(Nat.mul(8n, s), 7n, hs, {==}), l, c, e)
    case Inr{rest}:
      Empty.absurd(Good(two, p, b, w, t, i), rest)

def look.h(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      board(two, 6n+Nat.mul(8n, s), p, b, w, t, d, i, Is.Base(two, 1n+p), f, less(Nat.mul(8n, s), 6n, hs, {==}), l, c, e)
    case Inr{rest}:
      look.i(two, b, new, asks, e, ep, y, pa, ck, br, p, w, s, t, i, f, o, hs, rest)

def look.g(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      board(two, 5n+Nat.mul(8n, s), p, b, w, t, d, i, Is.Base(two, 1n+p), f, less(Nat.mul(8n, s), 5n, hs, {==}), l, c, e)
    case Inr{rest}:
      look.h(two, b, new, asks, e, ep, y, pa, ck, br, p, w, s, t, i, f, o, hs, rest)

def look.f(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      board(two, 4n+Nat.mul(8n, s), p, b, w, t, d, i, Is.Base(two, 1n+p), f, less(Nat.mul(8n, s), 4n, hs, {==}), l, c, e)
    case Inr{rest}:
      look.g(two, b, new, asks, e, ep, y, pa, ck, br, p, w, s, t, i, f, o, hs, rest)

def look.e(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 23, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      board(two, 3n+Nat.mul(8n, s), p, b, w, t, d, i, Is.Base(two, 1n+p), f, less(Nat.mul(8n, s), 3n, hs, {==}), l, c, e)
    case Inr{rest}:
      look.f(two, b, new, asks, e, ep, y, pa, ck, br, p, w, s, t, i, f, o, hs, rest)

def look.d(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 22, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 23, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      board(two, 2n+Nat.mul(8n, s), p, b, w, t, d, i, Is.Base(two, 1n+p), f, less(Nat.mul(8n, s), 2n, hs, {==}), l, c, e)
    case Inr{rest}:
      look.e(two, b, new, asks, e, ep, y, pa, ck, br, p, w, s, t, i, f, o, hs, rest)

def look.c(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 21, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 22, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 23, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      board(two, 1n+Nat.mul(8n, s), p, b, w, t, d, i, Is.Base(two, 1n+p), f, less(Nat.mul(8n, s), 1n, hs, {==}), l, c, e)
    case Inr{rest}:
      look.d(two, b, new, asks, e, ep, y, pa, ck, br, p, w, s, t, i, f, o, hs, rest)

def look.b(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2, 20, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 21, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 22, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 23, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      board(two, Nat.mul(8n, s), p, b, w, t, d, i, Is.Base(two, 1n+p), f, less(Nat.mul(8n, s), 0n, hs, {==}), l, c, e)
    case Inr{rest}:
      look.c(two, b, new, asks, e, ep, y, pa, ck, br, p, w, s, t, i, f, o, hs, rest)

def look.a(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +w: U32, +s: Nat, +t: Bool, +i: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +hs: Yes(Nat.is_lt(Nat.mul(8n, s), 57n)), z: Kz.Placed([Kz.Zone{False{}, [1, 2], 47, 1}, Kz.Zone{False{}, [1, 2, 20, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 21, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 22, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 23, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 24, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 25, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 26, 7, 4], 0, 5}, Kz.Zone{False{}, [1, 2, 27, 7, 4], 0, 5}], t, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))), i)) -> Good(two, p, b, w, t, i):
  match z:
    case Inl{Tuple{+c, Tuple{+d, Tuple{+l, +e}}}}:
      no.write(t, i, two, p, b, w, c, link(two, p, b, w, False{}, d, i, f, o, of(1, 47, Ask.link{b}, d, seven(b), l), sum(two, 1n+p, d, i, U32.add(U32.add(Is.Base(two, 1n+p), U32.add(Is.Rel(two), 0)), d), e, sum.link(Is.Base(two, 1n+p), Is.Rel(two), d))))
    case Inr{rest}:
      look.b(two, b, new, asks, e, ep, y, pa, ck, br, p, w, s, t, i, f, o, hs, rest)

