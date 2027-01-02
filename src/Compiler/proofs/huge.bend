# compiler: books that are too large
# ==================================
#
# A book of 2^26 bytes or more, and one whose plain code makes no module, asks for more memory
# (Program.need) than a module can have. Bend can not count to these numbers: they are sums of
# U32 numbers here, and only the counts of big.bend count. As few as two of them do: there is
# a module for a program of up to 2^26 - 2^17 nodes, not only for one of the law's 2^26 - 2^18.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Naive/proofs/kit.bend as K
import ../../Shared/proofs/kit.bend as Wk
import ../../Shared/proofs/lin.bend as L
import ../Naive/proofs/size.bend as Si
import ../../Shared/proofs/half.bend as H
import ../Runtime/proofs/gc_num.bend as Nm
import ./arith.bend as Ar
import ./big.bend as Bg
import ./core.bend as Co
import ./memory.bend as Me
import ./room.bend as Roo

def cancel.of(+a: Nat, +b: Nat, +h: L.Le(Nat.mul(32n, a), Nat.mul(32n, b)), t: L.Le(a, b) | L.Le(1n+b, a)) -> L.Le(a, b):
  match t:
    case Inl{e}:
      e
    case Inr{+e}:
      Ar.no.less(Nat.mul(32n, b), L.Le(a, b),
        L.le([a, b], [L.F{L.M{32n, L.V{0n}}, L.M{32n, L.V{1n}}}, L.W{32n, L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], L.P{L.C{1n}, L.M{32n, L.V{1n}}}, L.M{32n, L.V{1n}}, (h, (e, {==}))))

# 511 times w: 7 times 73 times w
def Most(+w: Nat) -> Nat:
  Nat.mul(7n, Nat.add(w, Nat.mul(8n, Nat.mul(9n, w))))

# one more than a
def next(+a: U32, +b: U32, f: {H.carry(1, a) == False{} : Bool}, e: {U32.add(1, a) == b : U32}) -> {1n+U32.to_nat(a) == U32.to_nat(b) : Nat}:
  %e : {1n+U32.to_nat(a) == U32.to_nat(_) : Nat}
  %{{==} : {Nat.add(U32.to_nat(1), U32.to_nat(a)) == 1n+U32.to_nat(a) : Nat}} : {_ == U32.to_nat(U32.add(1, a)) : Nat}
  Nm.lit.add(1, a, f)

def few() -> L.Le(1n+Nat.mul(2n, U32.to_nat(131072)), U32.to_nat(262656)):
  %Equal.sym(Nat, Nat.mul(2n, U32.to_nat(131072)), U32.to_nat(Nm.Times(2n, 131072)), Nm.lit.mul(2n, 131072, {==})) : L.Le(1n+_, U32.to_nat(262656))
  %Equal.sym(Nat, 1n+U32.to_nat(Nm.Times(2n, 131072)), U32.to_nat(262145), next(Nm.Times(2n, 131072), 262145, {==}, {==})) : L.Le(_, U32.to_nat(262656))
  Nm.lit.le(262145, 262656, {==})

# w: 2^17; y: the pages; q: the bytes of one
def over(+s: Nat, +l: Nat, +b: Nat, +w: Nat, +t: Nat, +y: Nat, +q: Nat, +e: {Nat.mul(32n, 2048n) == q : Nat}, +h: L.Le(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(q, y)), +pages: L.Le(Nat.mul(2n, y), w), +size: L.Le(Most(w), s), +g: L.Le(Nat.mul(32n, t), b), +few: L.Le(1n+Nat.mul(2n, w), t)) -> Empty:
  +v = Nat.mul(2048n, y)
  +f = {(+x = Nat.add(Nat.mul(2n, Nat.add(s, l)), t); cancel.of(x, v, L.le([s, l, b, t, v], [L.F{L.P{L.M{64n, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.M{32n, L.V{4n}}}, L.F{L.M{32n, L.V{3n}}, L.V{2n}}], L.M{32n, L.P{L.M{2n, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}}, L.M{32n, L.V{4n}}, ((%Equal.sym(Nat, Nat.mul(32n, Nat.mul(2048n, y)), Nat.mul(Nat.mul(32n, 2048n), y), L.mul.mul(32n, 2048n, y)) : L.Le(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), _); %Equal.sym(Nat, Nat.mul(32n, 2048n), q, e) : L.Le(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(_, y)); h : L.Le(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(32n, Nat.mul(2048n, y)))), (g, {==}))), Ar.total(x, v))) : L.Le(Nat.add(Nat.mul(2n, Nat.add(s, l)), t), Nat.mul(2048n, y))}
  Ar.no.less(Nat.mul(1024n, w), Empty, L.le([s, l, w, t, y], [L.F{L.P{L.M{2n, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}, L.M{2048n, L.V{4n}}}, L.W{1024n, L.M{2n, L.V{4n}}, L.V{2n}},
      L.W{2n, L.M{7n, L.P{L.V{2n}, L.M{8n, L.M{9n, L.V{2n}}}}}, L.V{0n}}, L.F{L.P{L.C{1n}, L.M{2n, L.V{2n}}}, L.V{3n}}], L.P{L.C{1n}, L.M{1024n, L.V{2n}}}, L.M{1024n, L.V{2n}}, (f, (pages, (size, (few, {==}))))))

def counted() -> L.Le(Nat.mul(32n, U32.to_nat(262656)), 16777216n):
  %Bg.sum.one(131328, 131328, 262656, U32.to_nat(131328), {==}, {==}, {==}) : L.Le(Nat.mul(32n, _), 16777216n)
  L.le([U32.to_nat(131328), U32.to_nat(131328), 16777216n, 12574720n, 8372224n], [L.F{L.P{L.M{32n, L.V{0n}}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.M{32n, L.V{1n}}, L.V{4n}}, L.V{3n}}], L.M{32n, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, (Bg.drop.at(U32.to_nat(131328), 16777216n, 12574720n, Bg.first(), {==}), (Bg.drop.at(U32.to_nat(131328), 12574720n, 8372224n, Bg.second(), {==}), {==})))

def times.one(+n: Nat, +a: U32, +b: U32, f: {Nm.Times.fits(n, a) == True{} : Bool}, e: {Nm.Times(n, a) == b : U32}) -> {Nat.mul(n, U32.to_nat(a)) == U32.to_nat(b) : Nat}:
  %e : {Nat.mul(n, U32.to_nat(a)) == U32.to_nat(_) : Nat}
  Nm.lit.mul(n, a, f)

def times(+a: U32, +b: U32, +c: U32, +d: U32, +r: U32, f9: {Nm.Times.fits(9n, a) == True{} : Bool}, e9: {Nm.Times(9n, a) == b : U32}, f8: {Nm.Times.fits(8n, b) == True{} : Bool}, e8: {Nm.Times(8n, b) == c : U32}, f1: {H.carry(a, c) == False{} : Bool}, e1: {U32.add(a, c) == d : U32},
  f7: {Nm.Times.fits(7n, d) == True{} : Bool}, e7: {Nm.Times(7n, d) == r : U32}) -> {Most(U32.to_nat(a)) == U32.to_nat(r) : Nat}:
  %Equal.sym(Nat, Nat.mul(9n, U32.to_nat(a)), U32.to_nat(b), times.one(9n, a, b, f9, e9)) : {Nat.mul(7n, Nat.add(U32.to_nat(a), Nat.mul(8n, _))) == U32.to_nat(r) : Nat}
  %Equal.sym(Nat, Nat.mul(8n, U32.to_nat(b)), U32.to_nat(c), times.one(8n, b, c, f8, e8)) : {Nat.mul(7n, Nat.add(U32.to_nat(a), _)) == U32.to_nat(r) : Nat}
  %Equal.sym(Nat, Nat.add(U32.to_nat(a), U32.to_nat(c)), U32.to_nat(d), Bg.sum.one(a, c, d, U32.to_nat(c), {==}, f1, e1)) : {Nat.mul(7n, _) == U32.to_nat(r) : Nat}
  times.one(7n, d, r, f7, e7)

def two() -> L.Le(Nat.mul(2n, 65536n), U32.to_nat(131072)):
  %Wk.most.number() : L.Le(Nat.mul(2n, _), U32.to_nat(131072))
  %Equal.sym(Nat, Nat.mul(2n, U32.to_nat(65536)), U32.to_nat(Nm.Times(2n, 65536)), Nm.lit.mul(2n, 65536, {==})) : L.Le(_, U32.to_nat(131072))
  Nm.lit.le(Nm.Times(2n, 65536), 131072, {==})

def page() -> {Nat.mul(32n, 2048n) == 65536n : Nat}:
  {==}

# no memory is enough for a program of 2^26 - 2^17 nodes
def none.fits(+ds: List<&2, Bk.Def>, +l: Nat, +m: Word(64n), +size: L.Le(1n+U32.to_nat(66977791), Pg.Form.size.defs(ds)),
  +big: {Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Some{ds}), l)), 16777216n), Pg.Program.memory(m)) == True{} : Bool}) -> Empty:
  over(Pg.Form.size.defs(ds), l, 16777216n, U32.to_nat(131072), U32.to_nat(262656), Nat.min(Word.to_nat(64n, m), 65536n), 65536n, page(), Roo.big.to(ds, l, m, big),
    L.le([Nat.min(Word.to_nat(64n, m), 65536n), 65536n, U32.to_nat(131072)], [L.W{2n, L.V{0n}, L.V{1n}}, L.F{L.M{2n, L.V{1n}}, L.V{2n}}], L.M{2n, L.V{0n}}, L.V{2n}, (Me.le.of(Nat.min(Word.to_nat(64n, m), 65536n), 65536n, Co.min.le(Word.to_nat(64n, m), 65536n)), (two(), {==}))),
    (%Equal.sym(Nat, Most(U32.to_nat(131072)), U32.to_nat(66977792), times(131072, 1179648, 9437184, 9568256, 66977792, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) : L.Le(_, Pg.Form.size.defs(ds)); %next(66977791, 66977792, {==}, {==}) : L.Le(_, Pg.Form.size.defs(ds)); size), counted(), few())
