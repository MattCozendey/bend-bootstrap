# compiler: books that are too large
# ==================================
#
# A book of 2^26 bytes or more, and one whose plain code makes no module, asks for more memory
# (Program.need) than a module can have. Bend can not count to these numbers: they are sums of
# U32 numbers here, and only fourth counts, as in big.bend.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Naive/proofs/kit.bend as K
import ../Naive/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../shared/wasm/half.bend as H
import ../Runtime/proofs/gc_num.bend as Nm
import ./arith.bend as Ar
import ./big.bend as Bg
import ./core.bend as Co
import ./memory.bend as Me
import ./modules.bend as Mo

def cancel.of(+a: Nat, +b: Nat, +h: Li.Le(Nat.mul(32n, a), Nat.mul(32n, b)), t: Li.Le(a, b) | Li.Le(1n+b, a)) -> Li.Le(a, b):
  match t:
    case Inl{e}:
      e
    case Inr{+e}:
      Ar.no.less(Nat.mul(32n, b), Li.Le(a, b),
        Li.lin([a, b], [Li.Hy{1n, Li.Ex.mul{32n, Li.Ex.v{0n}}, Li.Ex.mul{32n, Li.Ex.v{1n}}}, Li.Hy{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}, Li.Ex.mul{32n, Li.Ex.v{1n}}, {==}, (h, (e, {==}))))

# s: the size of the program; l: the largest term; b: 2^24, which has t times 32; v: the pages
# of the memory, times 2048
def fewer(+s: Nat, +l: Nat, +b: Nat, +t: Nat, +v: Nat, +h: Li.Le(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(32n, v)), +g: Li.Le(Nat.mul(32n, t), b)) -> Li.Le(Nat.add(Nat.mul(2n, Nat.add(s, l)), t), v):
  +x = Nat.add(Nat.mul(2n, Nat.add(s, l)), t)
  cancel.of(x, v, Li.lin([s, l, b, t, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.mul{32n, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.mul{32n, Li.Ex.v{3n}}, Li.Ex.v{2n}}],
    Li.Ex.mul{32n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}}}, Li.Ex.mul{32n, Li.Ex.v{4n}}, {==}, (h, (g, {==}))), Ar.total(x, v))

# w: 2^18; y: the pages; q: the bytes of one
def over(+s: Nat, +l: Nat, +b: Nat, +w: Nat, +t: Nat, +y: Nat, +q: Nat, +e: {Nat.mul(32n, 2048n) == q : Nat}, +h: Li.Le(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(q, y)), +pages: Li.Le(Nat.mul(4n, y), w), +size: Li.Le(1n+Nat.mul(Nat.mul(17n, 15n), w), s), +g: Li.Le(Nat.mul(32n, t), b), +few: Li.Le(Nat.mul(2n, w), 1n+t)) -> Empty:
  +v = Nat.mul(2048n, y)
  +f = {fewer(s, l, b, t, v, (%Equal.sym(Nat, Nat.mul(32n, Nat.mul(2048n, y)), Nat.mul(Nat.mul(32n, 2048n), y), Li.mul.mul(32n, 2048n, y)) : Li.Le(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), _); %Equal.sym(Nat, Nat.mul(32n, 2048n), q, e) : Li.Le(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(_, y)); h : Li.Le(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(32n, Nat.mul(2048n, y)))), g) : Li.Le(Nat.add(Nat.mul(2n, Nat.add(s, l)), t), Nat.mul(2048n, y))}
  Ar.no.less(Nat.mul(512n, w), Empty, Li.lin([s, l, w, t, y],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}}, Li.Ex.mul{2048n, Li.Ex.v{4n}}}, Li.Hy{512n, Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.v{2n}},
      Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{255n, Li.Ex.v{2n}}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{512n, Li.Ex.v{2n}}}, Li.Ex.mul{512n, Li.Ex.v{2n}}, {==}, (f, (pages, (size, (few, {==}))))))

# Counting
# --------

def fourth() -> {Bg.Drop(U32.to_nat(130431), 4173824n) == 32n : Nat}:
  {==}

# c has n times 32 units, when k, l, m and o times 32 leave d, e, f and g, and n is their sum
def parts(+k: Nat, +l: Nat, +m: Nat, +o: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +n: Nat, hk: {Bg.Drop(k, c) == d : Nat}, hl: {Bg.Drop(l, d) == e : Nat}, hm: {Bg.Drop(m, e) == f : Nat}, ho: {Bg.Drop(o, f) == g : Nat},
  pd: {Bg.is_more(d) == True{} : Bool}, pe: {Bg.is_more(e) == True{} : Bool}, pf: {Bg.is_more(f) == True{} : Bool}, pg: {Bg.is_more(g) == True{} : Bool}, s: {Nat.add(k, Nat.add(l, Nat.add(m, o))) == n : Nat}) -> Li.Le(Nat.mul(32n, n), c):
  %s : Li.Le(Nat.mul(32n, _), c)
  Li.lin([k, l, m, o, c, d, e, f, g], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{1n}}, Li.Ex.v{6n}}, Li.Ex.v{5n}},
      Li.Hy{1n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{2n}}, Li.Ex.v{7n}}, Li.Ex.v{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{32n, Li.Ex.v{3n}}, Li.Ex.v{8n}}, Li.Ex.v{7n}}],
    Li.Ex.mul{32n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}, {==}, (Bg.drop.at(k, c, d, hk, pd), (Bg.drop.at(l, d, e, hl, pe), (Bg.drop.at(m, e, f, hm, pf), (Bg.drop.at(o, f, g, ho, pg), {==})))))

def counted() -> Li.Le(Nat.mul(32n, U32.to_nat(524287)), 16777216n):
  parts(U32.to_nat(131328), U32.to_nat(131328), U32.to_nat(131200), U32.to_nat(130431), 16777216n, 12574720n, 8372224n, 4173824n, 32n, U32.to_nat(524287), Bg.first(), Bg.second(), Bg.third(), fourth(), {==}, {==}, {==}, {==},
    Bg.sum.one(131328, 392959, 524287, Nat.add(U32.to_nat(131328), Nat.add(U32.to_nat(131200), U32.to_nat(130431))),
      Bg.sum.one(131328, 261631, 392959, Nat.add(U32.to_nat(131200), U32.to_nat(130431)), Bg.sum.one(131200, 130431, 261631, U32.to_nat(130431), {==}, {==}, {==}), {==}, {==}), {==}, {==}))

# U32 numbers
# -----------
#
# The lemmas are for all numbers: Bend would count to compare two forms of a large one.

def after.one(+n: Nat) -> {Nat.add(U32.to_nat(1), n) == 1n+n : Nat}:
  {==}

def few.of(+a: U32, +c: U32, f: {Nm.Times.fits(2n, a) == True{} : Bool}, g: {H.carry(1, c) == False{} : Bool}, le: {U32.is_le(Nm.Times(2n, a), U32.add(1, c)) == True{} : Bool}) -> Li.Le(Nat.mul(2n, U32.to_nat(a)), 1n+U32.to_nat(c)):
  %Equal.sym(Nat, Nat.mul(2n, U32.to_nat(a)), U32.to_nat(Nm.Times(2n, a)), Nm.lit.mul(2n, a, f)) : Li.Le(_, 1n+U32.to_nat(c))
  %after.one(U32.to_nat(c)) : Li.Le(U32.to_nat(Nm.Times(2n, a)), _)
  %Equal.sym(Nat, Nat.add(U32.to_nat(1), U32.to_nat(c)), U32.to_nat(U32.add(1, c)), Nm.lit.add(1, c, g)) : Li.Le(U32.to_nat(Nm.Times(2n, a)), _)
  Nm.lit.le(Nm.Times(2n, a), U32.add(1, c), le)

def few() -> Li.Le(Nat.mul(2n, U32.to_nat(262144)), 1n+U32.to_nat(524287)):
  few.of(262144, 524287, {==}, {==}, {==})

# 17 times 15 times a
def times(+a: U32, +b: U32, +c: U32, f: {Nm.Times.fits(15n, a) == True{} : Bool}, g: {Nm.Times.fits(17n, b) == True{} : Bool}, e: {Nm.Times(15n, a) == b : U32}, h: {Nm.Times(17n, b) == c : U32}) -> {Nat.mul(Nat.mul(17n, 15n), U32.to_nat(a)) == U32.to_nat(c) : Nat}:
  %Li.mul.mul(17n, 15n, U32.to_nat(a)) : {_ == U32.to_nat(c) : Nat}
  %Equal.sym(Nat, Nat.mul(15n, U32.to_nat(a)), U32.to_nat(Nm.Times(15n, a)), Nm.lit.mul(15n, a, f)) : {Nat.mul(17n, _) == U32.to_nat(c) : Nat}
  %Equal.sym(U32, Nm.Times(15n, a), b, e) : {Nat.mul(17n, U32.to_nat(_)) == U32.to_nat(c) : Nat}
  %h : {Nat.mul(17n, U32.to_nat(b)) == U32.to_nat(_) : Nat}
  Nm.lit.mul(17n, b, g)

def many() -> {Nat.mul(Nat.mul(17n, 15n), U32.to_nat(262144)) == U32.to_nat(66846720) : Nat}:
  times(262144, 3932160, 66846720, {==}, {==}, {==}, {==})

# Books
# -----

def lit.le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> Li.Le(U32.to_nat(a), U32.to_nat(b)):
  Nm.lit.le(a, b, h)

def most() -> {U32.to_nat(65536) == 65536n : Nat}:
  {==}

def four() -> Li.Le(Nat.mul(4n, 65536n), U32.to_nat(262144)):
  %most() : Li.Le(Nat.mul(4n, _), U32.to_nat(262144))
  %Equal.sym(Nat, Nat.mul(4n, U32.to_nat(65536)), U32.to_nat(Nm.Times(4n, 65536)), Nm.lit.mul(4n, 65536, {==})) : Li.Le(_, U32.to_nat(262144))
  lit.le(Nm.Times(4n, 65536), 262144, {==})

def page() -> {Nat.mul(32n, 2048n) == 65536n : Nat}:
  {==}

def pages.of(+x: Nat, +u: Nat, +w: Nat, +h: Li.Le(Nat.min(x, u), u), +g: Li.Le(Nat.mul(4n, u), w)) -> Li.Le(Nat.mul(4n, Nat.min(x, u)), w):
  Li.lin([Nat.min(x, u), u, w], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (h, (g, {==})))

# s: the size of a program. a: the largest one that every module can have
def size.of(+a: Nat, +w: Nat, +s: Nat, +e: {Nat.mul(Nat.mul(17n, 15n), w) == a : Nat}, h: Li.Le(1n+a, s)) -> Li.Le(1n+Nat.mul(Nat.mul(17n, 15n), w), s):
  %Equal.sym(Nat, Nat.mul(Nat.mul(17n, 15n), w), a, e) : Li.Le(1n+_, s)
  h

# no memory is enough for a program of more than 2^26 - 2^18 nodes
def none.fits(+ds: List<&2, Bk.Def>, +l: Nat, +m: Word(64n), +size: Li.Le(1n+U32.to_nat(66846720), Pg.Form.size.defs(ds)),
  +big: {Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Some{ds}), l)), 16777216n), Pg.Program.memory(m)) == True{} : Bool}) -> Empty:
  over(Pg.Form.size.defs(ds), l, 16777216n, U32.to_nat(262144), U32.to_nat(524287), Nat.min(Word.to_nat(64n, m), 65536n), 65536n, page(), Mo.big.to(ds, l, m, big),
    pages.of(Word.to_nat(64n, m), 65536n, U32.to_nat(262144), Me.le.of(Nat.min(Word.to_nat(64n, m), 65536n), 65536n, Co.min.le(Word.to_nat(64n, m), 65536n)), four()),
    size.of(U32.to_nat(66846720), U32.to_nat(262144), Pg.Form.size.defs(ds), many(), size), counted(), few())
