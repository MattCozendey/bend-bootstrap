# flat: the bytes of a code that is put together from pieces
# ==========================================================
#
# What Emit writes for an instruction is a list of pieces (Pc). Put.all gives the code, and
# Cost.all counts its bytes as a linear expression, which Shared/proofs/lin.bend can compare. all:
# the code has no more bytes than that.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../Select/impl.bend as Sl
import ../../Link/impl.bend as Lk
import ../../../../Shared/proofs/lin.bend as L
import ../../Build/proofs/status_code.bend as Sc
import ../../Build/proofs/status_most.bend as Sm
import ../../../Flat/proofs/bytes.bend as By
import ../../../../Shared/proofs/split.bend as Sz
import ../../../Spirv/Link/proofs/terms.bend as Te

def Is() -> Data:
  List<&2, Em.Instr>

def Z(xs: Is()) -> Nat:
  Sc.Code.size(xs)

def absurd.Z(-e: Nt.Exp, -at: Em.At, -x: List<&2, Em.Instr>, -n: Nat, h: Empty) -> K.Yes(Nat.is_le(Z(Em.Exp.put(e, at, x)), Nat.add(n, Z(x)))):
  Empty.absurd(K.Yes(Nat.is_le(Z(Em.Exp.put(e, at, x)), Nat.add(n, Z(x)))), h)


# Where a code is
# ---------------

# the register hp: in its global, or in the local h, less the bytes of the new cells
type Reg is Data:
  Reg.global{}
  Reg.local{h: U32}

def Reg.hp(w: Reg, p: Nat) -> Em.Hp:
  match w:
    case Reg.global{}:
      Em.Hp.global{}
    case Reg.local{h}:
      Em.Hp.local{h, U32.from_nat(p)}

# t: the local for a word that is used twice; p: the bytes of the new cells
def Here(t: U32, w: Reg, p: Nat) -> Em.At:
  Em.At{t, Reg.hp(w, p)}

def put.Here(i: Nt.Ins, l: Nat, t: U32, w: Reg) -> List<&2, Em.Instr>:
  Em.Ins.put(i, U32.from_nat(1n+l), Here(t, w, 0n))


def Reg.ok(w: Reg, r: Nat) -> Data:
  match w:
    case Reg.global{}:
      Unit
    case Reg.local{h}:
      K.Yes(Nat.is_le(Lk.Uleb.room(h), r))

# late: there may be new cells, and before a call the code pays By.Late for their p bytes
def Some(late: Bool, p: Nat) -> Data:
  match late:
    case False{}:
      {p == 0n : Nat}
    case True{}:
      Unit

# o bytes are enough for p, as a constant and as an offset, and for the offsets of the next words
def Pend(+o: Nat, +p: Nat) -> Data:
  -t1 = U32.from_nat(p)
  K.P2(K.Yes(Nat.is_le(2n, o)), K.P2(K.Yes(Nat.is_le(Sc.Sleb.room(10n, 0, t1), o)),
    K.P2(K.Yes(Nat.is_le(Lk.Uleb.room(t1), o)), K.P2(K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(t1, 8)), o)), K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(U32.add(t1, 8), 8)), o))))))

# Words that are cheap to push
# ----------------------------

# the bytes of the index j
def Idx(j: Nat) -> Nat:
  Lk.Uleb.room(U32.from_nat(j))

# x is a local, and it takes at most n bytes to push its array as a tree
def Tree.cheap(x: Nt.Exp, +n: Nat) -> Data:
  match x:
    case Nt.Exp.loc{j}:
      K.Yes(Nat.is_le(100n+Nat.mul(3n, Idx(j)), n))
    case _:
      Empty

# it takes at most n bytes to push e
def Cheap(e: Nt.Exp, +n: Nat) -> Data:
  match e:
    case Nt.Exp.loc{j}:
      K.Yes(Nat.is_le(1n+Idx(j), n))
    case Nt.Exp.load{Nt.Exp.loc{j}, i}:
      K.P2(K.Yes(Nat.is_lt(i, 16n)), K.Yes(Nat.is_le(5n+Idx(j), n)))
    case Nt.Exp.imm{v}:
      K.Yes(Nat.is_le(Z(Em.Wd.put(v, Nil{})), n))
    case Nt.Exp.if{_, +x, _, _, _}:
      K.P2({e == Sl.Exp.tree(x) : Nt.Exp}, Tree.cheap(x, n))
    case _:
      Empty

# Sums
# ----

# a code of a bytes before x
def lead(+a: Nat, +b: Nat, +x: Nat, +c: Nat, +z: Nat, h: K.Yes(Nat.is_le(a, b)), g: K.Yes.of5(x, c, z)) -> K.Yes(Nat.is_le(Nat.add(a, x), Nat.add(Nat.add(b, c), z))):
  L.le([a, b, x, c, z], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.V{1n}, L.V{3n}}, L.V{4n}}, (h, (g, {==})))

# n bytes are enough for a before nothing: so they are before x
def tail(+a: Nat, +n: Nat, +x: Nat, h: K.Yes(Nat.is_le(Nat.add(a, 0n), n))) -> K.Yes(Nat.is_le(Nat.add(a, x), Nat.add(n, x))):
  L.le([a, n, x], [L.F{L.P{L.V{0n}, L.C{0n}}, L.V{1n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{2n}}, (h, {==}))

# Words
# -----

def ref.put(+hi: U32, f: Nt.Fn, +x: Is(), +n: Nat, h: K.Yes(Nat.is_le(Z(Em.Ref.put(hi, f, Nil{})), n))) -> K.Yes(Nat.is_le(Z(Em.Ref.put(hi, f, x)), Nat.add(n, Z(x)))):
  match f:
    case Nt.Fn.def{_, _, _}:
      tail(5n+Sc.High.size(hi), n, Z(x), h)
    case Nt.Fn.rt{+u}:
      tail(1n+Sc.Sleb.room(10n, hi, U32.from_nat(u)), n, Z(x), h)

def const.put(+hi: U32, +lo: U32, +x: Is(), +n: Nat, h: K.Yes(Nat.is_le(Z(Em.I64(hi, lo, Nil{})), n))) -> K.Yes(Nat.is_le(Z(Em.I64(hi, lo, x)), Nat.add(n, Z(x)))):
  tail(1n+Sc.Sleb.room(10n, hi, lo), n, Z(x), h)

# a word that is a constant. Bend finds the first instruction of the word, and then the same text
def wd.const(-u: Is(), -v: Is(), +hi: U32, +lo: U32, +x: Is(), +n: Nat, eu: {Em.I64(hi, lo, Nil{}) == u : List<&2, Em.Instr>}, ev: {Em.I64(hi, lo, x) == v : List<&2, Em.Instr>}, h: K.Yes(Nat.is_le(Z(u), n))) -> K.Yes(Nat.is_le(Z(v), Nat.add(n, Z(x)))):
  %ev : K.Yes(Nat.is_le(Z(_), Nat.add(n, Z(x))))
  const.put(hi, lo, x, n, (%Equal.sym(List<&2, Em.Instr>, Em.I64(hi, lo, Nil{}), u, eu) : K.Yes(Nat.is_le(Z(_), n)); h))

# a word that has n bytes before nothing
def wd.put(v: Nt.Wd, +x: Is(), +n: Nat, h: K.Yes(Nat.is_le(Z(Em.Wd.put(v, Nil{})), n))) -> K.Yes(Nat.is_le(Z(Em.Wd.put(v, x)), Nat.add(n, Z(x)))):
  match v:
    case Nt.Wd.ptr{+c, +d, +a, +uw15}:
      match c:
        case Nt.Cell.ctor{_, _}:
          match uw15:
            case False{}:
              tail(11n, n, Z(x), h)
            case True{}:
              tail(11n, n, Z(x), h)
        case Nt.Cell.pair{+q}:
          match uw15:
            case False{}:
              const.put(Em.Hi(Em.Kind.pair(q), Em.Wd.ptr.flags(d, 2n)), Em.Eight(a), x, n, h)
            case True{}:
              const.put(Em.Hi(Em.Kind.pair(q), U32.or(64, Em.Wd.ptr.flags(d, 2n))), Em.Eight(a), x, n, h)
        case Nt.Cell.con{}:
          match uw15:
            case False{}:
              const.put(Em.Hi(Em.Kind.con(), Em.Wd.ptr.flags(d, 2n)), Em.Eight(a), x, n, h)
            case True{}:
              const.put(Em.Hi(Em.Kind.con(), U32.or(64, Em.Wd.ptr.flags(d, 2n))), Em.Eight(a), x, n, h)
        case Nt.Cell.fun{}:
          match uw15:
            case False{}:
              const.put(Em.Hi(Em.Kind.fun(), Em.Wd.ptr.flags(d, 0n)), Em.Eight(a), x, n, h)
            case True{}:
              const.put(Em.Hi(Em.Kind.fun(), U32.or(64, Em.Wd.ptr.flags(d, 0n))), Em.Eight(a), x, n, h)
        case Nt.Cell.exp{}:
          match uw15:
            case False{}:
              const.put(Em.Hi(Em.Kind.exp(), Em.Wd.ptr.flags(d, 0n)), Em.Eight(a), x, n, h)
            case True{}:
              const.put(Em.Hi(Em.Kind.exp(), U32.or(64, Em.Wd.ptr.flags(d, 0n))), Em.Eight(a), x, n, h)
        case Nt.Cell.frame{}:
          match uw15:
            case False{}:
              const.put(Em.Hi(Em.Kind.frame(), Em.Wd.ptr.flags(d, 0n)), Em.Eight(a), x, n, h)
            case True{}:
              const.put(Em.Hi(Em.Kind.frame(), U32.or(64, Em.Wd.ptr.flags(d, 0n))), Em.Eight(a), x, n, h)
    case Nt.Wd.ctor{_}:
      tail(11n, n, Z(x), h)
    case Nt.Wd.odd{_}:
      tail(11n, n, Z(x), h)
    case Nt.Wd.lab{_}:
      tail(5n+Sc.size.Hi(), n, Z(x), h)
    case Nt.Wd.rfl{}:
      +t1 = Em.Hi(Em.Kind.rfl(), Em.Flag.data())
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), t1, 0, x, n, K.heads.eq(Em.Instr, Em.I64(t1, 0, Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(t1, 0, x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.opq{}:
      +t2 = Em.Hi(Em.Kind.opq(), 0)
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), t2, 0, x, n, K.heads.eq(Em.Instr, Em.I64(t2, 0, Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(t2, 0, x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.nil{}:
      +t3 = Em.Hi(Em.Kind.nil(), 0)
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), t3, 0, x, n, K.heads.eq(Em.Instr, Em.I64(t3, 0, Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(t3, 0, x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.nat{+m}:
      +t4 = Em.Hi(Em.Kind.nat(), Em.Flag.data())
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), t4, U32.from_nat(m), x, n, K.heads.eq(Em.Instr, Em.I64(t4, U32.from_nat(m), Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(t4, U32.from_nat(m), x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.word{+m, +y}:
      +t6 = Sd.Word.resize(m, 32n, y)
      +t5 = Em.Hi(Em.Kind.word(m), Em.Flag.data())
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), t5, U32{t6}, x, n, K.heads.eq(Em.Instr, Em.I64(t5, U32{t6}, Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(t5, U32{t6}, x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.u32{+y}:
      +t7 = Em.Hi(Em.Kind.u32(), Em.Flag.data())
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), t7, U32{y}, x, n, K.heads.eq(Em.Instr, Em.I64(t7, U32{y}, Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(t7, U32{y}, x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.fun{+f}:
      ref.put(Em.Hi(Em.Kind.fun(), 0), f, x, n, h)
    case Nt.Wd.exp{+f}:
      ref.put(Em.Hi(Em.Kind.exp(), 0), f, x, n, h)
    case Nt.Wd.none{}:
      tail(2n, n, Z(x), h)
    case Nt.Wd.hdr{+m, +f}:
      ref.put(Em.Hi(Em.Kind.hdr(m), 0), f, x, n, h)
    case Nt.Wd.fwd{+a}:
      +t8 = Em.Hi(Em.Kind.fwd(), 0)
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), t8, Em.Eight(a), x, n, K.heads.eq(Em.Instr, Em.I64(t8, Em.Eight(a), Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(t8, Em.Eight(a), x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.adr{+a}:
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), Te.shrn.of2(a), U32.shln(U32.from_nat(a), 3n), x, n, K.heads.eq(Em.Instr, Em.I64(Te.shrn.of2(a), U32.shln(U32.from_nat(a), 3n), Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(Te.shrn.of2(a), U32.shln(U32.from_nat(a), 3n), x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.num{+m}:
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), 0, U32.from_nat(m), x, n, K.heads.eq(Em.Instr, Em.I64(0, U32.from_nat(m), Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(0, U32.from_nat(m), x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.slot{+a, +m}:
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), U32.from_nat(m), Em.Eight(a), x, n, K.heads.eq(Em.Instr, Em.I64(U32.from_nat(m), Em.Eight(a), Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(U32.from_nat(m), Em.Eight(a), x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.raw{+z}:
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), 0, 0, x, n, K.heads.eq(Em.Instr, Em.I64(0, 0, Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(0, 0, x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.flat{+y, +z}:
      wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), 0, 0, x, n, K.heads.eq(Em.Instr, Em.I64(0, 0, Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(0, 0, x), Em.Wd.put(v, x), {==}), h)
    case Nt.Wd.arr{+ax, +sx, +kx, uw16}:
      match uw16:
        case False{}:
          +t9 = Em.Hi(Em.Flat.kind(sx, kx), Em.Flag.data())
          wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), t9, Em.Eight(ax), x, n, K.heads.eq(Em.Instr, Em.I64(t9, Em.Eight(ax), Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(t9, Em.Eight(ax), x), Em.Wd.put(v, x), {==}), h)
        case True{}:
          +t10 = Em.Hi(Em.Flat.kind(sx, kx), U32.or(64, Em.Flag.data()))
          wd.const(Em.Wd.put(v, Nil{}), Em.Wd.put(v, x), t10, Em.Eight(ax), x, n, K.heads.eq(Em.Instr, Em.I64(t10, Em.Eight(ax), Nil{}), Em.Wd.put(v, Nil{}), {==}), K.heads.eq(Em.Instr, Em.I64(t10, Em.Eight(ax), x), Em.Wd.put(v, x), {==}), h)

# the offset of one of the first 16 words of a cell
def near(i: Nat, h: K.Yes(Nat.is_lt(i, 16n))) -> K.Yes(Nat.is_le(Lk.Uleb.room(Em.Eight(i)), 1n)):
  match i:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n++j:
      K.lt.zero(K.Yes(Nat.is_le(Lk.Uleb.room(Em.Eight(16n+j)), 1n)), j, h)

def tree.put(x: Nt.Exp, +n: Nat, at: Em.At, +c: Is(), h: Tree.cheap(x, n)) -> K.Yes(Nat.is_le(Z(Em.Exp.put(Sl.Exp.tree(x), at, c)), Nat.add(n, Z(c)))):
  match x at:
    case Nt.Exp.loc{+j} Em.At{+t, _}:
      +i = Idx(j)
      +u = Lk.Uleb.room(t)
      L.le([i, u, Z(c), n], [L.W{4n, L.V{1n}, L.C{5n}}, L.F{L.P{L.C{100n}, L.M{3n, L.V{0n}}}, L.V{3n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{3n}, L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.C{5n}, L.P{L.C{0n}, L.P{L.C{0n}, L.P{L.C{1n+Sc.Sleb.room(10n, Em.Hi(Em.Kind.u32(), Em.Flag.data()), 0)}, L.P{L.C{1n}, L.P{L.C{1n+Sc.Sleb.room(10n, Em.Hi(Em.Kind.u32(), Em.Flag.data()), 1)}, L.P{L.C{1n}, L.P{L.C{2n}, L.P{L.C{11n}, L.P{L.C{1n}, L.P{L.C{11n}, L.C{1n}}}}}}}}}}}}}}}}}}}}}, L.P{L.C{1n}, L.P{L.p.C5(), L.P{L.C{1n}, L.V{2n}}}}}}}}}, L.P{L.V{3n}, L.V{2n}}, (Sm.room.le(5n, t), (h, {==})))
    case Nt.Exp.imm{_} _:
      match h:
    case Nt.Exp.reg{_} _:
      match h:
    case Nt.Exp.load{_, _} _:
      match h:
    case Nt.Exp.field{_, _, _} _:
      match h:
    case Nt.Exp.byte{_, _} _:
      match h:
    case Nt.Exp.op{_, _, _} _:
      match h:
    case Nt.Exp.if{_, _, _, _, _} _:
      match h:

# a cheap word
def exp.put(e: Nt.Exp, +n: Nat, +at: Em.At, +x: Is(), h: Cheap(e, n)) -> K.Yes(Nat.is_le(Z(Em.Exp.put(e, at, x)), Nat.add(n, Z(x)))):
  match e:
    case Nt.Exp.loc{+j}:
      L.le([Idx(j), n, Z(x)], [L.f.P()], L.p.C12(), L.P{L.V{1n}, L.V{2n}}, (h, {==}))
    case Nt.Exp.imm{+v}:
      wd.put(v, x, n, h)
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i}:
      (k, g) = h
      L.le([Idx(j), Lk.Uleb.room(Em.Eight(i)), n, Z(x)], [L.F{L.V{1n}, L.C{1n}}, L.F{L.P{L.C{5n}, L.V{0n}}, L.V{2n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{3n}}}}}, L.P{L.V{2n}, L.V{3n}}, (near(i, k), (g, {==})))
    case Nt.Exp.load{Nt.Exp.imm{+v}, +i}:
      absurd.Z(e, at, x, n, h)
    case Nt.Exp.load{Nt.Exp.reg{+v}, +i}:
      absurd.Z(e, at, x, n, h)
    case Nt.Exp.load{Nt.Exp.load{+y, +j}, +i}:
      absurd.Z(e, at, x, n, h)
    case Nt.Exp.load{Nt.Exp.field{+k, +y, +j}, +i}:
      Empty.absurd(K.Yes(Nat.is_le(Z(Em.Exp.put(Nt.Exp.load{Nt.Exp.field{k, y, j}, i}, at, x)), Nat.add(n, Z(x)))), h)
    case Nt.Exp.load{Nt.Exp.byte{+y, +z}, +i}:
      absurd.Z(e, at, x, n, h)
    case Nt.Exp.load{Nt.Exp.op{+o, +y, +z}, +i}:
      absurd.Z(e, at, x, n, h)
    case Nt.Exp.load{Nt.Exp.if{+o, +y, +z, +a, +b}, +i}:
      absurd.Z(e, at, x, n, h)
    case Nt.Exp.reg{+v}:
      absurd.Z(e, at, x, n, h)
    case Nt.Exp.field{+k, +y, +j}:
      Empty.absurd(K.Yes(Nat.is_le(Z(Em.Exp.put(Nt.Exp.field{k, y, j}, at, x)), Nat.add(n, Z(x)))), h)
    case Nt.Exp.byte{+y, +z}:
      absurd.Z(e, at, x, n, h)
    case Nt.Exp.op{+o, +y, +z}:
      absurd.Z(e, at, x, n, h)
    case Nt.Exp.if{+o, +y, +z, +a, +b}:
      (+e2, g) = h
      %Equal.sym(Nt.Exp, e, Sl.Exp.tree(y), e2) : K.Yes(Nat.is_le(Z(Em.Exp.put(_, at, x)), Nat.add(n, Z(x))))
      tree.put(y, n, at, x, g)

def save.put(w: Reg, +r: Nat, +o: Nat, late: Bool, +p: Nat, +x: Is(), reg: Reg.ok(w, r), some: Some(late, p), pend: Pend(o, p)) -> K.Yes(Nat.is_le(Z(Em.Hp.save(Reg.hp(w, p), x)), Nat.add(By.Late(late, r, o), Z(x)))):
  match w late:
    case Reg.global{} +c:
      L.le.up(By.Late(c, r, o), Z(x))
    case Reg.local{_} False{}:
      %Equal.sym(Nat, p, 0n, some) : K.Yes(Nat.is_le(Z(Em.Hp.save(Reg.hp(w, _), x)), Z(x)))
      K.le.refl(Z(x))
    case Reg.local{+h} True{}:
      (_, q) = pend
      (g, _) = q
      Sz.bool(U32.is_zero(U32.from_nat(p)), b => K.Yes(Nat.is_le(Z(Em.Hp.save.if(b, h, U32.from_nat(p), x)), Nat.add(5n+Nat.add(r, o), Z(x)))), L.le.up(5n+Nat.add(r, o), Z(x)), L.le([Lk.Uleb.room(h), r, Sc.Sleb.room(10n, 0, U32.from_nat(p)), o, Z(x)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.C{3n}, L.V{4n}}}}}}, L.P{L.P{L.C{5n}, L.P{L.V{1n}, L.V{3n}}}, L.V{4n}}, (reg, (g, {==}))))

def back.put(w: Reg, +r: Nat, -p: Nat, +x: Is(), reg: Reg.ok(w, r)) -> K.Yes(Nat.is_le(Z(Em.Hp.load(Reg.hp(w, p), x)), Nat.add(3n+r, Z(x)))):
  match w:
    case Reg.global{}:
      L.le.up(3n+r, Z(x))
    case Reg.local{+h}:
      L.le([Lk.Uleb.room(h), r, Z(x)], [L.F{L.V{0n}, L.V{1n}}], L.P{L.C{3n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{2n}}, (reg, {==}))

def fill.put(w: Reg, +x: Is()) -> K.Yes(Nat.is_le(Z(Em.Hp.fill(Reg.hp(w, 0n), x)), Z(x))):
  match w:
    case Reg.global{}:
      K.le.refl(Z(x))
    case Reg.local{_}:
      K.le.refl(Z(x))

# All pieces
# ----------

# Pieces
# ------

type Pc is Data:
  Pc.op{o: Em.Opcode}
  Pc.i32{x: U32}
  # a constant that Bend can count, and one of at most n bytes
  Pc.i64{hi: U32, lo: U32}
  Pc.num{hi: U32, lo: U32, n: Nat}
  Pc.mask{m: Em.Mask}
  Pc.ctor{k: List<&2, Word(8n)>, flags: U32, lo: U32}
  Pc.kind{k: List<&2, Word(8n)>}
  # the word w, of at most n bytes
  Pc.word{w: Nt.Wd, n: Nat}
  Pc.get{i: U32}
  Pc.tee{i: U32}
  # set the next local l: the number v says the bytes of its index
  Pc.bind{l: Nat, v: Nat}
  Pc.reg{i: U32}
  Pc.reg_set{i: U32}
  # the offset a has at most n bytes; as many as an offset has
  Pc.load{a: U32, n: Nat}
  Pc.store{a: U32}
  Pc.call{u: U32}
  Pc.jump{f: Nt.Fn, n: Nat}
  Pc.goto{t: U32}
  Pc.if{a: List<&2, Pc>, b: List<&2, Pc>}
  Pc.when{a: List<&2, Pc>}
  # the word e, of at most as many bytes as the number v says
  Pc.exp{e: Nt.Exp, v: Nat}
  # the code xs to the end
  Pc.code{xs: List<&2, Em.Instr>, v: Nat}
  # before a call, and after it
  Pc.save{}
  Pc.back{}
  # all of hp in its local, where there are no new cells
  Pc.fill{}

# the code of the pieces, then x
def Put.all(ps: List<&2, Pc>, +t: U32, +w: Reg, +p: Nat, x: Is()) -> Is():
  match ps:
    case Nil{}:
      x
    case Con{Pc.op{o}, rest}:
      Con{Em.Instr.op{o}, Put.all(rest, t, w, p, x)}
    case Con{Pc.i32{y}, rest}:
      Con{Em.Instr.i32{y}, Put.all(rest, t, w, p, x)}
    case Con{Pc.i64{hi, lo}, rest}:
      Con{Em.Instr.i64{hi, lo}, Put.all(rest, t, w, p, x)}
    case Con{Pc.num{hi, lo, _}, rest}:
      Con{Em.Instr.i64{hi, lo}, Put.all(rest, t, w, p, x)}
    case Con{Pc.mask{m}, rest}:
      Con{Em.Instr.mask{m}, Put.all(rest, t, w, p, x)}
    case Con{Pc.ctor{k, flags, lo}, rest}:
      Con{Em.Instr.ctor{k, flags, lo}, Put.all(rest, t, w, p, x)}
    case Con{Pc.kind{k}, rest}:
      Con{Em.Instr.kind{k}, Put.all(rest, t, w, p, x)}
    case Con{Pc.word{v, _}, rest}:
      Em.Wd.put(v, Put.all(rest, t, w, p, x))
    case Con{Pc.get{i}, rest}:
      Con{Em.Instr.get{i}, Put.all(rest, t, w, p, x)}
    case Con{Pc.tee{i}, rest}:
      Con{Em.Instr.tee{i}, Put.all(rest, t, w, p, x)}
    case Con{Pc.bind{k, _}, rest}:
      Con{Em.Instr.set{U32.from_nat(k)}, Put.all(rest, t, w, p, x)}
    case Con{Pc.reg{i}, rest}:
      Con{Em.Instr.reg{i}, Put.all(rest, t, w, p, x)}
    case Con{Pc.reg_set{i}, rest}:
      Con{Em.Instr.reg_set{i}, Put.all(rest, t, w, p, x)}
    case Con{Pc.load{a, _}, rest}:
      Con{Em.Instr.load{a}, Put.all(rest, t, w, p, x)}
    case Con{Pc.store{a}, rest}:
      Con{Em.Instr.store{a}, Put.all(rest, t, w, p, x)}
    case Con{Pc.call{u}, rest}:
      Con{Em.Instr.call{u}, Put.all(rest, t, w, p, x)}
    case Con{Pc.jump{f, _}, rest}:
      Con{Em.Instr.jump{f}, Put.all(rest, t, w, p, x)}
    case Con{Pc.goto{y}, rest}:
      Con{Em.Instr.goto{y}, Put.all(rest, t, w, p, x)}
    case Con{Pc.if{a, b}, rest}:
      Con{Em.Instr.if{Put.all(a, t, w, p, Nil{}), Put.all(b, t, w, p, Nil{})}, Put.all(rest, t, w, p, x)}
    case Con{Pc.when{a}, rest}:
      Con{Em.Instr.when{Put.all(a, t, w, p, Nil{})}, Put.all(rest, t, w, p, x)}
    case Con{Pc.exp{e, _}, rest}:
      Em.Exp.put(e, Here(t, w, p), Put.all(rest, t, w, p, x))
    case Con{Pc.code{xs, _}, _}:
      xs
    case Con{Pc.save{}, rest}:
      Em.Hp.save(Reg.hp(w, p), Put.all(rest, t, w, p, x))
    case Con{Pc.back{}, rest}:
      Em.Hp.load(Reg.hp(w, p), Put.all(rest, t, w, p, x))
    case Con{Pc.fill{}, rest}:
      Em.Hp.fill(Reg.hp(w, 0n), Put.all(rest, t, w, p, x))

# their bytes. The numbers 0, 1 and 2 are Late, r and o
def Cost.all(ps: List<&2, Pc>) -> L.E:
  match ps:
    case Nil{}:
      L.C{0n}
    case Con{Pc.op{_}, rest}:
      L.P{L.C{1n}, Cost.all(rest)}
    case Con{Pc.i32{_}, rest}:
      L.P{L.C{2n}, Cost.all(rest)}
    case Con{Pc.i64{hi, lo}, rest}:
      L.P{L.C{1n+Sc.Sleb.room(10n, hi, lo)}, Cost.all(rest)}
    case Con{Pc.num{_, _, n}, rest}:
      L.P{L.C{1n+n}, Cost.all(rest)}
    case Con{Pc.mask{m}, rest}:
      L.P{L.C{1n+Sc.Mask.size(m)}, Cost.all(rest)}
    case Con{Pc.ctor{_, _, _}, rest}:
      L.P{L.C{11n}, Cost.all(rest)}
    case Con{Pc.kind{_}, rest}:
      L.P{L.C{5n}, Cost.all(rest)}
    case Con{Pc.word{_, n}, rest}:
      L.P{L.C{n}, Cost.all(rest)}
    case Con{Pc.get{_}, rest}:
      L.P{L.P{L.C{1n}, L.V{1n}}, Cost.all(rest)}
    case Con{Pc.tee{_}, rest}:
      L.P{L.P{L.C{1n}, L.V{1n}}, Cost.all(rest)}
    case Con{Pc.bind{_, v}, rest}:
      L.P{L.P{L.C{1n}, L.V{v}}, Cost.all(rest)}
    case Con{Pc.reg{_}, rest}:
      L.P{L.C{2n}, Cost.all(rest)}
    case Con{Pc.reg_set{_}, rest}:
      L.P{L.C{2n}, Cost.all(rest)}
    case Con{Pc.load{_, n}, rest}:
      L.P{L.C{2n+n}, Cost.all(rest)}
    case Con{Pc.store{_}, rest}:
      L.P{L.P{L.C{2n}, L.V{2n}}, Cost.all(rest)}
    case Con{Pc.call{u}, rest}:
      L.P{L.C{1n+Lk.Uleb.room(u)}, Cost.all(rest)}
    case Con{Pc.jump{_, n}, rest}:
      L.P{L.C{1n+n}, Cost.all(rest)}
    case Con{Pc.goto{y}, rest}:
      L.P{L.C{2n+Lk.Uleb.room(y)}, Cost.all(rest)}
    case Con{Pc.if{a, b}, rest}:
      L.P{L.P{L.C{4n}, L.P{Cost.all(a), Cost.all(b)}}, Cost.all(rest)}
    case Con{Pc.when{a}, rest}:
      L.P{L.P{L.C{3n}, Cost.all(a)}, Cost.all(rest)}
    case Con{Pc.exp{_, v}, rest}:
      L.P{L.V{v}, Cost.all(rest)}
    case Con{Pc.code{_, v}, rest}:
      L.P{L.V{v}, Cost.all(rest)}
    case Con{Pc.save{}, rest}:
      L.P{L.V{0n}, Cost.all(rest)}
    case Con{Pc.back{}, rest}:
      L.P{L.P{L.C{3n}, L.V{1n}}, Cost.all(rest)}
    case Con{Pc.fill{}, rest}:
      L.P{L.C{0n}, Cost.all(rest)}

def ev.all(ps: List<&2, Pc>, late: Bool, +r: Nat, +o: Nat, vs: List<&2, Nat>) -> Nat:
  L.Ev(Cost.all(ps), Con{By.Late(late, r, o), Con{r, Con{o, vs}}})


# what the pieces say of their numbers. env: the numbers; r: the bytes of the index of a local
def All.ok(ps: List<&2, Pc>, +r: Nat, +o: Nat, +env: List<&2, Nat>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Pc.num{hi, lo, n}, rest}:
      K.P2(K.Yes(Nat.is_le(Sc.Sleb.room(10n, hi, lo), n)), All.ok(rest, r, o, env))
    case Con{Pc.word{v, n}, rest}:
      K.P2(K.Yes(Nat.is_le(Z(Em.Wd.put(v, Nil{})), n)), All.ok(rest, r, o, env))
    case Con{Pc.get{i}, rest}:
      K.P2(K.Yes(Nat.is_le(Lk.Uleb.room(i), r)), All.ok(rest, r, o, env))
    case Con{Pc.tee{i}, rest}:
      K.P2(K.Yes(Nat.is_le(Lk.Uleb.room(i), r)), All.ok(rest, r, o, env))
    case Con{Pc.bind{k, v}, rest}:
      K.P2({Lk.Uleb.room(U32.from_nat(k)) == L.Nth(v, env) : Nat}, All.ok(rest, r, o, env))
    case Con{Pc.load{a, n}, rest}:
      K.P2(K.Yes(Nat.is_le(Lk.Uleb.room(a), n)), All.ok(rest, r, o, env))
    case Con{Pc.store{a}, rest}:
      K.P2(K.Yes(Nat.is_le(Lk.Uleb.room(a), o)), All.ok(rest, r, o, env))
    case Con{Pc.jump{f, n}, rest}:
      K.P2(K.Yes(Nat.is_le(Sc.Fn.size(f), n)), All.ok(rest, r, o, env))
    case Con{Pc.if{a, b}, rest}:
      K.P2(All.ok(a, r, o, env), K.P2(All.ok(b, r, o, env), All.ok(rest, r, o, env)))
    case Con{Pc.when{a}, rest}:
      K.P2(All.ok(a, r, o, env), All.ok(rest, r, o, env))
    case Con{Pc.exp{e, v}, rest}:
      K.P2(Cheap(e, L.Nth(v, env)), All.ok(rest, r, o, env))
    case Con{Pc.code{xs, v}, _}:
      K.Yes(Nat.is_le(Z(xs), L.Nth(v, env)))
    case Con{_, rest}:
      All.ok(rest, r, o, env)

# FACT: the code of the pieces has at most the bytes that they cost
def all(ps: List<&2, Pc>, +r: Nat, +o: Nat, +late: Bool, +t: U32, +w: Reg, +p: Nat, +vs: List<&2, Nat>, +reg: Reg.ok(w, r), +some: Some(late, p), +pend: Pend(o, p), +x: Is(), ok: All.ok(ps, r, o, Con{By.Late(late, r, o), Con{r, Con{o, vs}}})) ->
  K.Yes(Nat.is_le(Z(Put.all(ps, t, w, p, x)), Nat.add(ev.all(ps, late, r, o, vs), Z(x)))):
  match ps:
    case Nil{}:
      K.le.refl(Z(x))
    case Con{Pc.op{_}, +rest}:
      lead(1n, 1n, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.i32{_}, +rest}:
      lead(2n, 2n, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.i64{+hi, +lo}, +rest}:
      lead(1n+Sc.Sleb.room(10n, hi, lo), 1n+Sc.Sleb.room(10n, hi, lo), Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), K.le.refl(1n+Sc.Sleb.room(10n, hi, lo)), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.num{+hi, +lo, +n}, +rest}:
      (g, ok2) = ok
      lead(1n+Sc.Sleb.room(10n, hi, lo), 1n+n, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.mask{+m}, +rest}:
      lead(1n+Sc.Mask.size(m), 1n+Sc.Mask.size(m), Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), K.le.refl(1n+Sc.Mask.size(m)), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.ctor{_, _, _}, +rest}:
      lead(11n, 11n, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.kind{_}, +rest}:
      lead(5n, 5n, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.word{+v, +n}, +rest}:
      (g, ok2) = ok
      +t1 = Put.all(rest, t, w, p, x)
      K.step.le(Z(Em.Wd.put(v, t1)), n, Z(t1), ev.all(rest, late, r, o, vs), Z(x), wd.put(v, t1, n, g), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.get{+i}, +rest}:
      (g, ok2) = ok
      lead(1n+Lk.Uleb.room(i), 1n+r, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.tee{+i}, +rest}:
      (g, ok2) = ok
      lead(1n+Lk.Uleb.room(i), 1n+r, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.bind{+k, +v}, +rest}:
      (g, ok2) = ok
      lead(1n+Lk.Uleb.room(U32.from_nat(k)), 1n+L.Nth(v, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), L.eq.le(Lk.Uleb.room(U32.from_nat(k)), L.Nth(v, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), g), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.reg{_}, +rest}:
      lead(2n, 2n, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.reg_set{_}, +rest}:
      lead(2n, 2n, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), {==}, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.load{+a, +n}, +rest}:
      (g, ok2) = ok
      lead(2n+Lk.Uleb.room(a), 2n+n, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.store{+a}, +rest}:
      (g, ok2) = ok
      lead(2n+Lk.Uleb.room(a), 2n+o, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.call{+u}, +rest}:
      lead(1n+Lk.Uleb.room(u), 1n+Lk.Uleb.room(u), Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), K.le.refl(1n+Lk.Uleb.room(u)), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.jump{+f, +n}, +rest}:
      (g, ok2) = ok
      lead(1n+Sc.Fn.size(f), 1n+n, Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x), g, all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.goto{+y}, +rest}:
      L.le([Lk.Uleb.room(y), Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x)], [L.f.V6()], L.P{L.C{1n}, L.p.P()}, L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.V{2n}}, L.V{3n}}, (all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok), {==}))
    case Con{Pc.if{+a, +b}, +rest}:
      (g, ok2) = ok
      (i, ok3) = ok2
      L.le([Z(Put.all(a, t, w, p, Nil{})), ev.all(a, late, r, o, vs), Z(Put.all(b, t, w, p, Nil{})), ev.all(b, late, r, o, vs), Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x)], [L.F{L.V{0n}, L.P{L.V{1n}, L.C{0n}}}, L.F{L.V{2n}, L.P{L.V{3n}, L.C{0n}}}, L.F{L.V{4n}, L.P{L.V{5n}, L.V{6n}}}], L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.C{1n}, L.V{4n}}}}}}, L.P{L.P{L.P{L.C{4n}, L.P{L.V{1n}, L.V{3n}}}, L.V{5n}}, L.V{6n}}, (all(a, r, o, late, t, w, p, vs, reg, some, pend, Nil{}, g), (all(b, r, o, late, t, w, p, vs, reg, some, pend, Nil{}, i), (all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok3), {==}))))
    case Con{Pc.when{+a}, +rest}:
      (g, ok2) = ok
      L.le([Z(Put.all(a, t, w, p, Nil{})), ev.all(a, late, r, o, vs), Z(Put.all(rest, t, w, p, x)), ev.all(rest, late, r, o, vs), Z(x)], [L.F{L.V{0n}, L.P{L.V{1n}, L.C{0n}}}, L.F{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}], L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{2n}}}}, L.P{L.P{L.P{L.C{3n}, L.V{1n}}, L.V{3n}}, L.V{4n}}, (all(a, r, o, late, t, w, p, vs, reg, some, pend, Nil{}, g), (all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2), {==})))
    case Con{Pc.exp{+e, +v}, +rest}:
      (g, ok2) = ok
      +t2 = Put.all(rest, t, w, p, x)
      K.step.le(Z(Em.Exp.put(e, Here(t, w, p), t2)), L.Nth(v, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Z(t2), ev.all(rest, late, r, o, vs), Z(x), exp.put(e, L.Nth(v, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), Here(t, w, p), t2, g), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok2))
    case Con{Pc.code{+xs, +v}, +rest}:
      L.le([Z(xs), L.Nth(v, Con{By.Late(late, r, o), Con{r, Con{o, vs}}}), ev.all(rest, late, r, o, vs), Z(x)], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.p.P15(), (ok, {==}))
    case Con{Pc.save{}, +rest}:
      +t3 = Put.all(rest, t, w, p, x)
      K.step.le(Z(Em.Hp.save(Reg.hp(w, p), t3)), By.Late(late, r, o), Z(t3), ev.all(rest, late, r, o, vs), Z(x), save.put(w, r, o, late, p, t3, reg, some, pend), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.back{}, +rest}:
      +t4 = Put.all(rest, t, w, p, x)
      K.step.le(Z(Em.Hp.load(Reg.hp(w, p), t4)), 3n+r, Z(t4), ev.all(rest, late, r, o, vs), Z(x), back.put(w, r, p, t4, reg), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))
    case Con{Pc.fill{}, +rest}:
      +t5 = Put.all(rest, t, w, p, x)
      K.step.le(Z(Em.Hp.fill(Reg.hp(w, 0n), t5)), 0n, Z(t5), ev.all(rest, late, r, o, vs), Z(x), fill.put(w, t5), all(rest, r, o, late, t, w, p, vs, reg, some, pend, x, ok))

# The bytes of the constants that are long: each is counted here only

def big.label() -> K.Yes(Nat.is_le(Sc.Sleb.room(10n, Em.Hi(Em.Kind.label(), 0), 0), 7n)):
  {==}

def big.bool() -> K.Yes(Nat.is_le(Sc.Sleb.room(10n, Em.Hi(33, 0), 0), 7n)):
  {==}

def big.low() -> K.Yes(Nat.is_le(Sc.Sleb.room(10n, 0, 4294967295), 5n)):
  {==}

def wd.nil() -> K.Yes(Nat.is_le(Z(Em.Wd.put(Nt.Wd.nil{}, Nil{})), 8n)):
  {==}
