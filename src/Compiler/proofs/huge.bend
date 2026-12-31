# compiler: books that are too large
# ==================================
#
# A book of 2^26 bytes or more, and one whose plain code makes no module, asks for more memory
# (Session.need) than a module can have. Bend can not count to these numbers: they are sums of
# U32 numbers here, and only the counts of big.bend count. As few as two of them do: there is
# a module for a program of up to 2^26 - 2^17 nodes, not only for one of the law's 2^26 - 2^18.

import Base
import ../../Shared/proofs/max.bend as Mx
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Naive/proofs/kit.bend as K
import ../../Shared/proofs/kit.bend as Wk
import ../../Shared/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../../Shared/proofs/half.bend as H
import ../Runtime/proofs/gc_num.bend as Nm
import ./arith.bend as Ar
import ./big.bend as Bg
import ./memory.bend as Me
import ./room.bend as Roo
import ../../Shared/proofs/nums.bend as Nu

def cancel.of(+a: Nat, +b: Nat, +h: Li.Le(Nat.mul(Nu.n32(), a), Nat.mul(Nu.n32(), b)), t: Li.Le(a, b) | Li.Le(1n+b, a)) -> Li.Le(a, b):
  match t:
    case Inl{e}:
      e
    case Inr{+e}:
      Ar.no.less(Nat.mul(Nu.n32(), b), Li.Le(a, b),
        Li.lin([a, b], [Li.Hy{1n, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}, Li.Ex.mul{Nu.n32(), Li.Ex.v{1n}}}, Li.Hy{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.v{1n}}, {==}, (h, (e, {==}))))

# s: the size of the program; l: the largest term; b: 2^24, which has t times 32; v: the pages
# of the memory, times 2048
def fewer(+s: Nat, +l: Nat, +b: Nat, +t: Nat, +v: Nat, +h: Li.Le(Nat.add(Nat.mul(Nu.n64(), Nat.add(s, l)), b), Nat.mul(Nu.n32(), v)), +g: Li.Le(Nat.mul(Nu.n32(), t), b)) -> Li.Le(Nat.add(Nat.mul(2n, Nat.add(s, l)), t), v):
  +x = Nat.add(Nat.mul(2n, Nat.add(s, l)), t)
  cancel.of(x, v, Li.lin([s, l, b, t, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{Nu.n64(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.mul{Nu.n32(), Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.mul{Nu.n32(), Li.Ex.v{3n}}, Li.Ex.v{2n}}],
    Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.v{4n}}, {==}, (h, (g, {==}))), Ar.total(x, v))

# 511 times w: 7 times 73 times w
def Most(+w: Nat) -> Nat:
  Nat.mul(7n, Nat.add(w, Nat.mul(8n, Nat.mul(9n, w))))

# w: 2^17; y: the pages; q: the bytes of one
def over(+s: Nat, +l: Nat, +b: Nat, +w: Nat, +t: Nat, +y: Nat, +q: Nat, +e: {Nat.mul(Nu.n32(), Nu.n2048()) == q : Nat}, +h: Li.Le(Nat.add(Nat.mul(Nu.n64(), Nat.add(s, l)), b), Nat.mul(q, y)), +pages: Li.Le(Nat.mul(2n, y), w), +size: Li.Le(Most(w), s), +g: Li.Le(Nat.mul(Nu.n32(), t), b), +few: Li.Le(1n+Nat.mul(2n, w), t)) -> Empty:
  +v = Nat.mul(Nu.n2048(), y)
  +f = {fewer(s, l, b, t, v, (%Equal.sym(Nat, Nat.mul(Nu.n32(), Nat.mul(Nu.n2048(), y)), Nat.mul(Nat.mul(Nu.n32(), Nu.n2048()), y), Li.mul.mul(Nu.n32(), Nu.n2048(), y)) : Li.Le(Nat.add(Nat.mul(Nu.n64(), Nat.add(s, l)), b), _); %Equal.sym(Nat, Nat.mul(Nu.n32(), Nu.n2048()), q, e) : Li.Le(Nat.add(Nat.mul(Nu.n64(), Nat.add(s, l)), b), Nat.mul(_, y)); h : Li.Le(Nat.add(Nat.mul(Nu.n64(), Nat.add(s, l)), b), Nat.mul(Nu.n32(), Nat.mul(Nu.n2048(), y)))), g) : Li.Le(Nat.add(Nat.mul(2n, Nat.add(s, l)), t), Nat.mul(Nu.n2048(), y))}
  Ar.no.less(Nat.mul(Nu.n1024(), w), Empty, Li.lin([s, l, w, t, y],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, Li.Ex.mul{Nu.n2048(), Li.Ex.v{4n}}}, Li.Hy{Nu.n1024(), Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}},
      Li.Hy{2n, Li.Ex.mul{7n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{8n, Li.Ex.mul{9n, Li.Ex.v{2n}}}}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{Nu.n1024(), Li.Ex.v{2n}}}, Li.Ex.mul{Nu.n1024(), Li.Ex.v{2n}}, {==}, (f, (pages, (size, (few, {==}))))))

# Counting
# --------

# c has n times 32 units, when k and l times 32 leave d and e, and n is their sum
def parts(+k: Nat, +l: Nat, +c: Nat, +d: Nat, +e: Nat, +n: Nat, hk: {Bg.Drop(k, c) == d : Nat}, hl: {Bg.Drop(l, d) == e : Nat}, pd: {Bg.is_more(d) == True{} : Bool}, pe: {Bg.is_more(e) == True{} : Bool}, s: {Nat.add(k, l) == n : Nat}) -> Li.Le(Nat.mul(Nu.n32(), n), c):
  %s : Li.Le(Nat.mul(Nu.n32(), _), c)
  Li.lin([k, l, c, d, e], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{Nu.n32(), Li.Ex.v{1n}}, Li.Ex.v{4n}}, Li.Ex.v{3n}}],
    Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (Bg.drop.at(k, c, d, hk, pd), (Bg.drop.at(l, d, e, hl, pe), {==})))

def counted() -> Li.Le(Nat.mul(Nu.n32(), U32.to_nat(262656)), Nu.n16777216()):
  parts(U32.to_nat(131328), U32.to_nat(131328), Nu.n16777216(), Nu.n12574720(), Nu.n8372224(), U32.to_nat(262656), Bg.first(), Bg.second(), {==}, {==}, Bg.sum.one(131328, 131328, 262656, U32.to_nat(131328), {==}, {==}, {==}))

# U32 numbers
# -----------
#
# The lemmas are for all numbers: Bend would count to compare two forms of a large one.

def after.one(+n: Nat) -> {Nat.add(U32.to_nat(1), n) == 1n+n : Nat}:
  {==}

# one more than a
def next(+a: U32, +b: U32, f: {H.carry(1, a) == False{} : Bool}, e: {U32.add(1, a) == b : U32}) -> {1n+U32.to_nat(a) == U32.to_nat(b) : Nat}:
  %e : {1n+U32.to_nat(a) == U32.to_nat(_) : Nat}
  %after.one(U32.to_nat(a)) : {_ == U32.to_nat(U32.add(1, a)) : Nat}
  Nm.lit.add(1, a, f)

def few.of(+a: U32, +b: U32, +c: U32, f: {Nm.Times.fits(2n, a) == True{} : Bool}, g: {H.carry(1, Nm.Times(2n, a)) == False{} : Bool}, e: {U32.add(1, Nm.Times(2n, a)) == b : U32}, le: {U32.is_le(b, c) == True{} : Bool}) -> Li.Le(1n+Nat.mul(2n, U32.to_nat(a)), U32.to_nat(c)):
  %Equal.sym(Nat, Nat.mul(2n, U32.to_nat(a)), U32.to_nat(Nm.Times(2n, a)), Nm.lit.mul(2n, a, f)) : Li.Le(1n+_, U32.to_nat(c))
  %Equal.sym(Nat, 1n+U32.to_nat(Nm.Times(2n, a)), U32.to_nat(b), next(Nm.Times(2n, a), b, g, e)) : Li.Le(_, U32.to_nat(c))
  Nm.lit.le(b, c, le)

def few() -> Li.Le(1n+Nat.mul(2n, U32.to_nat(131072)), U32.to_nat(262656)):
  few.of(131072, 262145, 262656, {==}, {==}, {==}, {==})

def times.one(+n: Nat, +a: U32, +b: U32, f: {Nm.Times.fits(n, a) == True{} : Bool}, e: {Nm.Times(n, a) == b : U32}) -> {Nat.mul(n, U32.to_nat(a)) == U32.to_nat(b) : Nat}:
  %e : {Nat.mul(n, U32.to_nat(a)) == U32.to_nat(_) : Nat}
  Nm.lit.mul(n, a, f)

def times(+a: U32, +b: U32, +c: U32, +d: U32, +r: U32, f9: {Nm.Times.fits(9n, a) == True{} : Bool}, e9: {Nm.Times(9n, a) == b : U32}, f8: {Nm.Times.fits(8n, b) == True{} : Bool}, e8: {Nm.Times(8n, b) == c : U32}, f1: {H.carry(a, c) == False{} : Bool}, e1: {U32.add(a, c) == d : U32},
  f7: {Nm.Times.fits(7n, d) == True{} : Bool}, e7: {Nm.Times(7n, d) == r : U32}) -> {Most(U32.to_nat(a)) == U32.to_nat(r) : Nat}:
  %Equal.sym(Nat, Nat.mul(9n, U32.to_nat(a)), U32.to_nat(b), times.one(9n, a, b, f9, e9)) : {Nat.mul(7n, Nat.add(U32.to_nat(a), Nat.mul(8n, _))) == U32.to_nat(r) : Nat}
  %Equal.sym(Nat, Nat.mul(8n, U32.to_nat(b)), U32.to_nat(c), times.one(8n, b, c, f8, e8)) : {Nat.mul(7n, Nat.add(U32.to_nat(a), _)) == U32.to_nat(r) : Nat}
  %Equal.sym(Nat, Nat.add(U32.to_nat(a), U32.to_nat(c)), U32.to_nat(d), Bg.sum.one(a, c, d, U32.to_nat(c), {==}, f1, e1)) : {Nat.mul(7n, _) == U32.to_nat(r) : Nat}
  times.one(7n, d, r, f7, e7)

def many() -> {Most(U32.to_nat(131072)) == U32.to_nat(66977792) : Nat}:
  times(131072, 1179648, 9437184, 9568256, 66977792, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# Books
# -----

def lit.le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> Li.Le(U32.to_nat(a), U32.to_nat(b)):
  Nm.lit.le(a, b, h)

def two() -> Li.Le(Nat.mul(2n, Nu.n65536()), U32.to_nat(131072)):
  %Wk.most.number() : Li.Le(Nat.mul(2n, _), U32.to_nat(131072))
  %Equal.sym(Nat, Nat.mul(2n, U32.to_nat(65536)), U32.to_nat(Nm.Times(2n, 65536)), Nm.lit.mul(2n, 65536, {==})) : Li.Le(_, U32.to_nat(131072))
  lit.le(Nm.Times(2n, 65536), 131072, {==})

def page() -> {Nat.mul(Nu.n32(), Nu.n2048()) == Nu.n65536() : Nat}:
  {==}

def pages.of(+x: Nat, +u: Nat, +w: Nat, +h: Li.Le(Nat.min(x, u), u), +g: Li.Le(Nat.mul(2n, u), w)) -> Li.Le(Nat.mul(2n, Nat.min(x, u)), w):
  Li.lin([Nat.min(x, u), u, w], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (h, (g, {==})))

# s: the size of a program. a: the largest one that is sure to have a module
def size.of(+a: U32, +b: U32, +w: Nat, +s: Nat, +e: {Most(w) == U32.to_nat(b) : Nat}, +n: {1n+U32.to_nat(a) == U32.to_nat(b) : Nat}, h: Li.Le(1n+U32.to_nat(a), s)) -> Li.Le(Most(w), s):
  %Equal.sym(Nat, Most(w), U32.to_nat(b), e) : Li.Le(_, s)
  %n : Li.Le(_, s)
  h

# no memory is enough for a program of 2^26 - 2^17 nodes
def none.fits(+ds: List<&2, Bk.Def>, +l: Nat, +m: Word(Nu.n64()), +size: Li.Le(1n+U32.to_nat(66977791), Pg.Form.size.defs(ds)),
  +big: {Nat.is_le(Nat.add(Nat.mul(Nu.n64(), Nat.add(Pg.Program.size.of(Some{ds}), l)), Nu.n16777216()), Pg.Program.memory(m)) == True{} : Bool}) -> Empty:
  over(Pg.Form.size.defs(ds), l, Nu.n16777216(), U32.to_nat(131072), U32.to_nat(262656), Nat.min(Word.to_nat(Nu.n64(), m), Nu.n65536()), Nu.n65536(), page(), Roo.big.to(ds, l, m, big),
    pages.of(Word.to_nat(Nu.n64(), m), Nu.n65536(), U32.to_nat(131072), Me.le.of(Nat.min(Word.to_nat(Nu.n64(), m), Nu.n65536()), Nu.n65536(), Mx.min.r(Word.to_nat(Nu.n64(), m), Nu.n65536())), two()),
    size.of(66977791, 66977792, U32.to_nat(131072), Pg.Form.size.defs(ds), many(), next(66977791, 66977792, {==}, {==}), size), counted(), few())
