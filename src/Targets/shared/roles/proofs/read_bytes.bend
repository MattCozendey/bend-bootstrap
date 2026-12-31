# roles: the halves of a word of a row, as Native code reads them
# ===============================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../codec.bend as Cd
import ./block_spec.bend as S
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/word.bend as Wo
import ./field_value.bend as V
import ./field_num.bend as D
import ./block_known.bend as Kn

# A product with a power of two
# -----------------------------

def pow(k: Nat, +a: Nat) -> {Nat.mul(Q.times2(k, 1n), a) == Q.times2(k, a) : Nat}:
  match k:
    case 0n: K.add.zero(a)
    case 1n+(+j):
      %Q.times2.out(j, 1n) : {Nat.mul(_, a) == Q.times2(1n+j, a) : Nat}
      %Q.times2.out(j, a) : {Nat.mul(Nat.double(Q.times2(j, 1n)), a) == _ : Nat}
      %Kn.twice(Q.times2(j, 1n), a) : {_ == Nat.double(Q.times2(j, a)) : Nat}
      Equal.cong(Nat, Nat, n => Nat.double(n), Nat.mul(Q.times2(j, 1n), a), Q.times2(j, a), pow(j, a))

def shl.u(+k: Nat, +n: Nat) -> {U32.shln(V.U(n), k) == V.U(Q.times2(k, n)) : U32}:
  %N.u32.from(n) : {U32.shln(_, k) == V.U(Q.times2(k, n)) : U32}
  %N.u32.from(Q.times2(k, n)) : {U32.shln(U32.from_nat(n), k) == _ : U32}
  Q.u32.shl(k, n)

def to.fits(+x: U32) -> {N.fits(32n, U32.to_nat(x)) == True{} : Bool}:
  %Equal.sym(U32, V.U(U32.to_nat(x)), x, V.u.to(x)) : {Nat.is_eq(U32.to_nat(_), U32.to_nat(x)) == True{} : Bool}
  Kn.nat.same(U32.to_nat(x))

def mul.pow(+x: U32, +k: Nat) -> {U32.mul(x, U32.shln(1, k)) == U32.shln(x, k) : U32}:
  +a = U32.to_nat(x)
  %V.u.to(x) : {U32.mul(_, U32.shln(1, k)) == U32.shln(_, k) : U32}
  %Equal.sym(U32, U32.shln(V.U(a), k), V.U(Q.times2(k, a)), shl.u(k, a)) : {U32.mul(V.U(a), U32.shln(1, k)) == _ : U32}
  %Equal.sym(U32, U32.shln(V.U(1n), k), V.U(Q.times2(k, 1n)), shl.u(k, 1n)) : {U32.mul(V.U(a), _) == V.U(Q.times2(k, a)) : U32}
  Equal.trans(U32, U32.mul(V.U(a), V.U(Q.times2(k, 1n))), V.U(Nat.mul(a, Q.times2(k, 1n))), V.U(Q.times2(k, a)), V.mul(a, Q.times2(k, 1n), to.fits(x)),
    V.u.cong(Nat.mul(a, Q.times2(k, 1n)), Q.times2(k, a), Equal.trans(Nat, Nat.mul(a, Q.times2(k, 1n)), Nat.mul(Q.times2(k, 1n), a), Q.times2(k, a), Li.mul.flip(a, Q.times2(k, 1n)), pow(k, a))))

# The bytes of a row
# ------------------

def at.plus(pre: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, +i: Nat) -> {By.at(List.append(&2, Word(8n), pre, ys), Nat.add(i, By.len(pre))) == By.at(ys, i) : Maybe<&2, Word(8n)>}:
  match pre:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : {By.at(ys, _) == By.at(ys, i) : Maybe<&2, Word(8n)>}
      {==}
    case Con{+p, +rest}:
      %Equal.sym(Nat, Nat.add(i, 1n+By.len(rest)), 1n+Nat.add(i, By.len(rest)), K.add.succ(i, By.len(rest))) : {By.at(Con{p, List.append(&2, Word(8n), rest, ys)}, _) == By.at(ys, i) : Maybe<&2, Word(8n)>}
      at.plus(rest, ys, i)

# the bytes all are in the memory from a on
def There(+all: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +g: Hp.Eng, +end: Nat, +a: Nat) -> Data:
  Gc.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Gc.And(Gc.Le(Nat.add(Nt.Byte.words(By.len(all)), a), end), By.words(all, m, a)))

def Is(+s: Nt.State, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}

def num.of(b: Word(8n)) -> {D.Num(b) == Sd.Byte.to_u32(b) : U32}:
  match b:
    case WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7, WNil{}}}}}}}}}: {==}

def byte.of(-p: Maybe<&2, Nt.Wd>, -x: Maybe<&2, Nt.Wd>, +a: Nat, +i: Nat, +b: Word(8n), +m: List<&2, Nt.Wd>, +pages: Nat, hp: {p == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, hx: {x == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>},
  h: {Nt.Mem.byte(m, pages, Nt.Place.of(i, a)) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.word_u32{8n}}, Nt.Exp.byte.run(m, pages, p, x), Some{Nt.Wd.none{}}) == Some{S.Wd.u32(Sd.Byte.to_u32(b))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, p, Some{Nt.Wd.adr{a}}, hp) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.word_u32{8n}}, Nt.Exp.byte.run(m, pages, _, x), Some{Nt.Wd.none{}}) == Some{S.Wd.u32(Sd.Byte.to_u32(b))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.num{i}}, hx) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.word_u32{8n}}, Nt.Exp.byte.run(m, pages, Some{Nt.Wd.adr{a}}, _), Some{Nt.Wd.none{}}) == Some{S.Wd.u32(Sd.Byte.to_u32(b))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.byte(m, pages, Nt.Place.of(i, a)), Some{Nt.Wd.word{8n, b}}, h) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.word_u32{8n}}, _, Some{Nt.Wd.none{}}) == Some{S.Wd.u32(Sd.Byte.to_u32(b))} : Maybe<&2, Nt.Wd>}
  %num.of(b) : {Some{S.Wd.u32(D.Num(b))} == Some{S.Wd.u32(_)} : Maybe<&2, Nt.Wd>}
  {==}

# FACT: the code for the byte i of all
def byte(+all: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +a: Nat, +there: There(all, m, g, end, a), +pe: Nt.Exp, +xe: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Nat, +b: Word(8n),
  hp: Is(Hp.State.of(m, r, g), pe, ls, Nt.Wd.adr{a}), hx: Is(Hp.State.of(m, r, g), xe, ls, Nt.Wd.num{i}), h: {By.at(all, i) == Some{b} : Maybe<&2, Word(8n)>}) -> Is(Hp.State.of(m, r, g), Cd.Byte.get(pe, xe), ls, S.Wd.u32(Sd.Byte.to_u32(b))):
  (+e, (+le, +w)) = there
  byte.of(Nt.State.exp(Hp.State.of(m, r, g), pe, ls), Nt.State.exp(Hp.State.of(m, r, g), xe, ls), a, i, b, m, Hp.Eng.pages(g), hp, hx, By.byte.at(i, all, b, m, Hp.Eng.pages(g), end, a, e, le, h, w))

def or.op(x: U32, y: U32) -> {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(x)}, Some{S.Wd.u32(y)}) == Some{S.Wd.u32(U32.or(x, y))} : Maybe<&2, Nt.Wd>}:
  match x y:
    case U32{_} U32{_}: {==}

def mul.op(x: U32, +k: Nat, y: U32, e: {U32.shln(1, k) == y : U32}) -> {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{S.Wd.u32(x)}, Some{S.Wd.u32(y)}) == Some{S.Wd.u32(U32.shln(x, k))} : Maybe<&2, Nt.Wd>}:
  match x y e:
    case U32{+v} U32{+w} +e1:
      %mul.pow(U32{v}, k) : {Some{S.Wd.u32(U32.mul(U32{v}, U32{w}))} == Some{S.Wd.u32(_)} : Maybe<&2, Nt.Wd>}
      %e1 : {Some{S.Wd.u32(U32.mul(U32{v}, _))} == Some{S.Wd.u32(U32.mul(U32{v}, U32.shln(1, k)))} : Maybe<&2, Nt.Wd>}
      {==}

def HH(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, c: Maybe<&2, Nt.Wd>, d: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, a, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, b, Some{S.Wd.u32(256)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, c, Some{S.Wd.u32(65536)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, d, Some{S.Wd.u32(16777216)}))))

# the four bytes as the code puts them together
def half.of(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), -e0: Maybe<&2, Nt.Wd>, -e1: Maybe<&2, Nt.Wd>, -e2: Maybe<&2, Nt.Wd>, -e3: Maybe<&2, Nt.Wd>,
  h0: {e0 == Some{S.Wd.u32(Sd.Byte.to_u32(b0))} : Maybe<&2, Nt.Wd>}, h1: {e1 == Some{S.Wd.u32(Sd.Byte.to_u32(b1))} : Maybe<&2, Nt.Wd>}, h2: {e2 == Some{S.Wd.u32(Sd.Byte.to_u32(b2))} : Maybe<&2, Nt.Wd>}, h3: {e3 == Some{S.Wd.u32(Sd.Byte.to_u32(b3))} : Maybe<&2, Nt.Wd>}) ->
  {HH(e0, e1, e2, e3) == Some{S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e0, Some{S.Wd.u32(Sd.Byte.to_u32(b0))}, h0) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, _, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, e1, Some{S.Wd.u32(256)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, e2, Some{S.Wd.u32(65536)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, e3, Some{S.Wd.u32(16777216)})))) == Some{S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e1, Some{S.Wd.u32(Sd.Byte.to_u32(b1))}, h1) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b0))}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, _, Some{S.Wd.u32(256)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, e2, Some{S.Wd.u32(65536)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, e3, Some{S.Wd.u32(16777216)})))) == Some{S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e2, Some{S.Wd.u32(Sd.Byte.to_u32(b2))}, h2) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b0))}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b1))}, Some{S.Wd.u32(256)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, _, Some{S.Wd.u32(65536)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, e3, Some{S.Wd.u32(16777216)})))) == Some{S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e3, Some{S.Wd.u32(Sd.Byte.to_u32(b3))}, h3) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b0))}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b1))}, Some{S.Wd.u32(256)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b2))}, Some{S.Wd.u32(65536)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, _, Some{S.Wd.u32(16777216)})))) == Some{S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b1))}, Some{S.Wd.u32(256)}), Some{S.Wd.u32(U32.shln(Sd.Byte.to_u32(b1), 8n))}, mul.op(Sd.Byte.to_u32(b1), 8n, 256, {==})) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b0))}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, _, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b2))}, Some{S.Wd.u32(65536)}), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b3))}, Some{S.Wd.u32(16777216)})))) == Some{S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b2))}, Some{S.Wd.u32(65536)}), Some{S.Wd.u32(U32.shln(Sd.Byte.to_u32(b2), 16n))}, mul.op(Sd.Byte.to_u32(b2), 16n, 65536, {==})) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b0))}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(U32.shln(Sd.Byte.to_u32(b1), 8n))}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, _, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b3))}, Some{S.Wd.u32(16777216)})))) == Some{S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_mul{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b3))}, Some{S.Wd.u32(16777216)}), Some{S.Wd.u32(U32.shln(Sd.Byte.to_u32(b3), 24n))}, mul.op(Sd.Byte.to_u32(b3), 24n, 16777216, {==})) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b0))}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(U32.shln(Sd.Byte.to_u32(b1), 8n))}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(U32.shln(Sd.Byte.to_u32(b2), 16n))}, _))) == Some{S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(U32.shln(Sd.Byte.to_u32(b2), 16n))}, Some{S.Wd.u32(U32.shln(Sd.Byte.to_u32(b3), 24n))}), Some{S.Wd.u32(U32.or(U32.shln(Sd.Byte.to_u32(b2), 16n), U32.shln(Sd.Byte.to_u32(b3), 24n)))}, or.op(U32.shln(Sd.Byte.to_u32(b2), 16n), U32.shln(Sd.Byte.to_u32(b3), 24n))) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b0))}, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(U32.shln(Sd.Byte.to_u32(b1), 8n))}, _)) == Some{S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(U32.shln(Sd.Byte.to_u32(b1), 8n))}, Some{S.Wd.u32(U32.or(U32.shln(Sd.Byte.to_u32(b2), 16n), U32.shln(Sd.Byte.to_u32(b3), 24n)))}), Some{S.Wd.u32(U32.or(U32.shln(Sd.Byte.to_u32(b1), 8n), U32.or(U32.shln(Sd.Byte.to_u32(b2), 16n), U32.shln(Sd.Byte.to_u32(b3), 24n))))}, or.op(U32.shln(Sd.Byte.to_u32(b1), 8n), U32.or(U32.shln(Sd.Byte.to_u32(b2), 16n), U32.shln(Sd.Byte.to_u32(b3), 24n)))) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_or{}}, Some{S.Wd.u32(Sd.Byte.to_u32(b0))}, _) == Some{S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))} : Maybe<&2, Nt.Wd>}
  or.op(Sd.Byte.to_u32(b0), U32.or(U32.shln(Sd.Byte.to_u32(b1), 8n), U32.or(U32.shln(Sd.Byte.to_u32(b2), 16n), U32.shln(Sd.Byte.to_u32(b3), 24n))))

def skip(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +xe: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Nat, +n: Nat, h: Is(Hp.State.of(m, r, g), xe, ls, Nt.Wd.num{n}), +fit: {Nt.Nat.fits(Nat.add(i, n)) == True{} : Bool}) -> Is(Hp.State.of(m, r, g), Cd.Exp.skip(xe, i), ls, Nt.Wd.num{Nat.add(i, n)}):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), xe, ls), Some{Nt.Wd.num{n}}, h) : {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{i}}) == Some{Nt.Wd.num{Nat.add(i, n)}} : Maybe<&2, Nt.Wd>}
  O.add(n, i, fit)

# FACT: the code for the four bytes from n on
def half(+all: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +a: Nat, +there: There(all, m, g, end, a), +pe: Nt.Exp, +xe: Nt.Exp, +ls: List<&2, Nt.Wd>, +n: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n),
  +hp: Is(Hp.State.of(m, r, g), pe, ls, Nt.Wd.adr{a}), +hx: Is(Hp.State.of(m, r, g), xe, ls, Nt.Wd.num{n}), +f1: {Nt.Nat.fits(1n+n) == True{} : Bool}, +f2: {Nt.Nat.fits(2n+n) == True{} : Bool}, +fit: {Nt.Nat.fits(3n+n) == True{} : Bool},
  +h0: {By.at(all, n) == Some{b0} : Maybe<&2, Word(8n)>}, +h1: {By.at(all, 1n+n) == Some{b1} : Maybe<&2, Word(8n)>}, +h2: {By.at(all, 2n+n) == Some{b2} : Maybe<&2, Word(8n)>}, +h3: {By.at(all, 3n+n) == Some{b3} : Maybe<&2, Word(8n)>}) ->
  Is(Hp.State.of(m, r, g), Cd.Half.get(pe, xe), ls, S.Wd.u32(B.Bytes.word(b0, b1, b2, b3))):
  +s = Hp.State.of(m, r, g)
  half.of(b0, b1, b2, b3, Nt.State.exp(s, Cd.Byte.get(pe, xe), ls), Nt.State.exp(s, Cd.Byte.get(pe, Cd.Exp.skip(xe, 1n)), ls), Nt.State.exp(s, Cd.Byte.get(pe, Cd.Exp.skip(xe, 2n)), ls), Nt.State.exp(s, Cd.Byte.get(pe, Cd.Exp.skip(xe, 3n)), ls),
    byte(all, m, r, g, end, a, there, pe, xe, ls, n, b0, hp, hx, h0), byte(all, m, r, g, end, a, there, pe, Cd.Exp.skip(xe, 1n), ls, 1n+n, b1, hp, skip(m, r, g, xe, ls, 1n, n, hx, f1), h1),
    byte(all, m, r, g, end, a, there, pe, Cd.Exp.skip(xe, 2n), ls, 2n+n, b2, hp, skip(m, r, g, xe, ls, 2n, n, hx, f2), h2), byte(all, m, r, g, end, a, there, pe, Cd.Exp.skip(xe, 3n), ls, 3n+n, b3, hp, skip(m, r, g, xe, ls, 3n, n, hx, fit), h3))

# The tag
# -------

def Eight(+c0: Bool, +c1: Bool, +c2: Bool, +c3: Bool, +c4: Bool, +c5: Bool, +c6: Bool, +c7: Bool) -> U32:
  U32{WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7, Word.zero(24n)}}}}}}}}}

def low.bit(c: Bool) -> {Bool.and(Bool.or(c, False{}), True{}) == c : Bool}:
  match c:
    case True{}: {==}
    case False{}: {==}

# FACT: the tag of the law is the first byte
def tag(e: Word(8n), f: Word(8n), g: Word(8n), h: Word(8n)) -> {U32.and(B.Bytes.word(e, f, g, h), 255) == Sd.Byte.to_u32(e) : U32}:
  match e f g h:
    case WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7, WNil{}}}}}}}}} WCon{+d0, WCon{+d1, WCon{+d2, WCon{+d3, WCon{+d4, WCon{+d5, WCon{+d6, WCon{+d7, WNil{}}}}}}}}} WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WNil{}}}}}}}}} WCon{+y0, WCon{+y1, WCon{+y2, WCon{+y3, WCon{+y4, WCon{+y5, WCon{+y6, WCon{+y7, WNil{}}}}}}}}}:
      %Equal.sym(Bool, Bool.and(Bool.or(c0, False{}), True{}), c0, low.bit(c0)) : {U32{WCon{_, WCon{Bool.and(Bool.or(c1, False{}), True{}), WCon{Bool.and(Bool.or(c2, False{}), True{}), WCon{Bool.and(Bool.or(c3, False{}), True{}), WCon{Bool.and(Bool.or(c4, False{}), True{}), WCon{Bool.and(Bool.or(c5, False{}), True{}), WCon{Bool.and(Bool.or(c6, False{}), True{}), WCon{Bool.and(Bool.or(c7, False{}), True{}), Word.and(24n, WCon{Bool.or(d0, False{}), WCon{Bool.or(d1, False{}), WCon{Bool.or(d2, False{}), WCon{Bool.or(d3, False{}), WCon{Bool.or(d4, False{}), WCon{Bool.or(d5, False{}), WCon{Bool.or(d6, False{}), WCon{Bool.or(d7, False{}), WCon{Bool.or(x0, False{}), WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}), WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}), WCon{y0, WCon{y1, WCon{y2, WCon{y3, WCon{y4, WCon{y5, WCon{y6, WCon{y7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(24n))}}}}}}}}} == Eight(c0, c1, c2, c3, c4, c5, c6, c7) : U32}
      %Equal.sym(Bool, Bool.and(Bool.or(c1, False{}), True{}), c1, low.bit(c1)) : {U32{WCon{c0, WCon{_, WCon{Bool.and(Bool.or(c2, False{}), True{}), WCon{Bool.and(Bool.or(c3, False{}), True{}), WCon{Bool.and(Bool.or(c4, False{}), True{}), WCon{Bool.and(Bool.or(c5, False{}), True{}), WCon{Bool.and(Bool.or(c6, False{}), True{}), WCon{Bool.and(Bool.or(c7, False{}), True{}), Word.and(24n, WCon{Bool.or(d0, False{}), WCon{Bool.or(d1, False{}), WCon{Bool.or(d2, False{}), WCon{Bool.or(d3, False{}), WCon{Bool.or(d4, False{}), WCon{Bool.or(d5, False{}), WCon{Bool.or(d6, False{}), WCon{Bool.or(d7, False{}), WCon{Bool.or(x0, False{}), WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}), WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}), WCon{y0, WCon{y1, WCon{y2, WCon{y3, WCon{y4, WCon{y5, WCon{y6, WCon{y7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(24n))}}}}}}}}} == Eight(c0, c1, c2, c3, c4, c5, c6, c7) : U32}
      %Equal.sym(Bool, Bool.and(Bool.or(c2, False{}), True{}), c2, low.bit(c2)) : {U32{WCon{c0, WCon{c1, WCon{_, WCon{Bool.and(Bool.or(c3, False{}), True{}), WCon{Bool.and(Bool.or(c4, False{}), True{}), WCon{Bool.and(Bool.or(c5, False{}), True{}), WCon{Bool.and(Bool.or(c6, False{}), True{}), WCon{Bool.and(Bool.or(c7, False{}), True{}), Word.and(24n, WCon{Bool.or(d0, False{}), WCon{Bool.or(d1, False{}), WCon{Bool.or(d2, False{}), WCon{Bool.or(d3, False{}), WCon{Bool.or(d4, False{}), WCon{Bool.or(d5, False{}), WCon{Bool.or(d6, False{}), WCon{Bool.or(d7, False{}), WCon{Bool.or(x0, False{}), WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}), WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}), WCon{y0, WCon{y1, WCon{y2, WCon{y3, WCon{y4, WCon{y5, WCon{y6, WCon{y7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(24n))}}}}}}}}} == Eight(c0, c1, c2, c3, c4, c5, c6, c7) : U32}
      %Equal.sym(Bool, Bool.and(Bool.or(c3, False{}), True{}), c3, low.bit(c3)) : {U32{WCon{c0, WCon{c1, WCon{c2, WCon{_, WCon{Bool.and(Bool.or(c4, False{}), True{}), WCon{Bool.and(Bool.or(c5, False{}), True{}), WCon{Bool.and(Bool.or(c6, False{}), True{}), WCon{Bool.and(Bool.or(c7, False{}), True{}), Word.and(24n, WCon{Bool.or(d0, False{}), WCon{Bool.or(d1, False{}), WCon{Bool.or(d2, False{}), WCon{Bool.or(d3, False{}), WCon{Bool.or(d4, False{}), WCon{Bool.or(d5, False{}), WCon{Bool.or(d6, False{}), WCon{Bool.or(d7, False{}), WCon{Bool.or(x0, False{}), WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}), WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}), WCon{y0, WCon{y1, WCon{y2, WCon{y3, WCon{y4, WCon{y5, WCon{y6, WCon{y7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(24n))}}}}}}}}} == Eight(c0, c1, c2, c3, c4, c5, c6, c7) : U32}
      %Equal.sym(Bool, Bool.and(Bool.or(c4, False{}), True{}), c4, low.bit(c4)) : {U32{WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{_, WCon{Bool.and(Bool.or(c5, False{}), True{}), WCon{Bool.and(Bool.or(c6, False{}), True{}), WCon{Bool.and(Bool.or(c7, False{}), True{}), Word.and(24n, WCon{Bool.or(d0, False{}), WCon{Bool.or(d1, False{}), WCon{Bool.or(d2, False{}), WCon{Bool.or(d3, False{}), WCon{Bool.or(d4, False{}), WCon{Bool.or(d5, False{}), WCon{Bool.or(d6, False{}), WCon{Bool.or(d7, False{}), WCon{Bool.or(x0, False{}), WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}), WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}), WCon{y0, WCon{y1, WCon{y2, WCon{y3, WCon{y4, WCon{y5, WCon{y6, WCon{y7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(24n))}}}}}}}}} == Eight(c0, c1, c2, c3, c4, c5, c6, c7) : U32}
      %Equal.sym(Bool, Bool.and(Bool.or(c5, False{}), True{}), c5, low.bit(c5)) : {U32{WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{_, WCon{Bool.and(Bool.or(c6, False{}), True{}), WCon{Bool.and(Bool.or(c7, False{}), True{}), Word.and(24n, WCon{Bool.or(d0, False{}), WCon{Bool.or(d1, False{}), WCon{Bool.or(d2, False{}), WCon{Bool.or(d3, False{}), WCon{Bool.or(d4, False{}), WCon{Bool.or(d5, False{}), WCon{Bool.or(d6, False{}), WCon{Bool.or(d7, False{}), WCon{Bool.or(x0, False{}), WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}), WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}), WCon{y0, WCon{y1, WCon{y2, WCon{y3, WCon{y4, WCon{y5, WCon{y6, WCon{y7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(24n))}}}}}}}}} == Eight(c0, c1, c2, c3, c4, c5, c6, c7) : U32}
      %Equal.sym(Bool, Bool.and(Bool.or(c6, False{}), True{}), c6, low.bit(c6)) : {U32{WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{_, WCon{Bool.and(Bool.or(c7, False{}), True{}), Word.and(24n, WCon{Bool.or(d0, False{}), WCon{Bool.or(d1, False{}), WCon{Bool.or(d2, False{}), WCon{Bool.or(d3, False{}), WCon{Bool.or(d4, False{}), WCon{Bool.or(d5, False{}), WCon{Bool.or(d6, False{}), WCon{Bool.or(d7, False{}), WCon{Bool.or(x0, False{}), WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}), WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}), WCon{y0, WCon{y1, WCon{y2, WCon{y3, WCon{y4, WCon{y5, WCon{y6, WCon{y7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(24n))}}}}}}}}} == Eight(c0, c1, c2, c3, c4, c5, c6, c7) : U32}
      %Equal.sym(Bool, Bool.and(Bool.or(c7, False{}), True{}), c7, low.bit(c7)) : {U32{WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{_, Word.and(24n, WCon{Bool.or(d0, False{}), WCon{Bool.or(d1, False{}), WCon{Bool.or(d2, False{}), WCon{Bool.or(d3, False{}), WCon{Bool.or(d4, False{}), WCon{Bool.or(d5, False{}), WCon{Bool.or(d6, False{}), WCon{Bool.or(d7, False{}), WCon{Bool.or(x0, False{}), WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}), WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}), WCon{y0, WCon{y1, WCon{y2, WCon{y3, WCon{y4, WCon{y5, WCon{y6, WCon{y7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(24n))}}}}}}}}} == Eight(c0, c1, c2, c3, c4, c5, c6, c7) : U32}
      %Equal.sym(Word(24n), Word.and(24n, WCon{Bool.or(d0, False{}), WCon{Bool.or(d1, False{}), WCon{Bool.or(d2, False{}), WCon{Bool.or(d3, False{}), WCon{Bool.or(d4, False{}), WCon{Bool.or(d5, False{}), WCon{Bool.or(d6, False{}), WCon{Bool.or(d7, False{}), WCon{Bool.or(x0, False{}), WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}), WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}), WCon{y0, WCon{y1, WCon{y2, WCon{y3, WCon{y4, WCon{y5, WCon{y6, WCon{y7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}, Word.zero(24n)), Word.zero(24n), Wo.and.zero(24n, WCon{Bool.or(d0, False{}), WCon{Bool.or(d1, False{}), WCon{Bool.or(d2, False{}), WCon{Bool.or(d3, False{}), WCon{Bool.or(d4, False{}), WCon{Bool.or(d5, False{}), WCon{Bool.or(d6, False{}), WCon{Bool.or(d7, False{}), WCon{Bool.or(x0, False{}), WCon{Bool.or(x1, False{}), WCon{Bool.or(x2, False{}), WCon{Bool.or(x3, False{}), WCon{Bool.or(x4, False{}), WCon{Bool.or(x5, False{}), WCon{Bool.or(x6, False{}), WCon{Bool.or(x7, False{}), WCon{y0, WCon{y1, WCon{y2, WCon{y3, WCon{y4, WCon{y5, WCon{y6, WCon{y7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}})) : {U32{WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7, _}}}}}}}}} == Eight(c0, c1, c2, c3, c4, c5, c6, c7) : U32}
      {==}
