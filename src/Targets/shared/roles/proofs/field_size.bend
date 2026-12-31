# roles: the length of a field
# ============================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../codec.bend as Cd
import ./field_spec.bend as S
import ./field_num.bend as D
import ./field_go.bend as G
import ./field_write.bend as Fw

# Seven bits less
# ---------------

def low.bit(x: Bool, c: Cmp) -> {Cmp.is_lt(Word.cmp.fin(x, False{}, c)) == Cmp.is_lt(c) : Bool}:
  match x c:
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      {==}

# below a number whose low bits are 0 only the high ones count
def low.bits(n: Nat, +m: Nat, a: Word(n), +b: Word(m), +c: Word(m)) -> {Cmp.is_lt(Word.cmp(Nat.add(n, m), W.cat(n, m, a, b), W.cat(n, m, Word.zero(n), c))) == Cmp.is_lt(Word.cmp(m, b, c)) : Bool}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +t}:
      Equal.trans(Bool, Cmp.is_lt(Word.cmp.fin(x, False{}, Word.cmp(Nat.add(p, m), W.cat(p, m, t, b), W.cat(p, m, Word.zero(p), c)))), Cmp.is_lt(Word.cmp(Nat.add(p, m), W.cat(p, m, t, b), W.cat(p, m, Word.zero(p), c))), Cmp.is_lt(Word.cmp(m, b, c)),
        low.bit(x, Word.cmp(Nat.add(p, m), W.cat(p, m, t, b), W.cat(p, m, Word.zero(p), c))), low.bits(p, m, t, b, c))

def High(+c: Word(25n)) -> U32:
  U32{W.cat(25n, 7n, c, Word.zero(7n))}

# 128 times the number c
def Up(+c: Word(25n)) -> U32:
  D.cat(Word.zero(7n), c)

def high.cmp(+a: Word(25n), +b: Word(25n)) -> {U32.cmp(High(a), High(b)) == Word.cmp(25n, a, b) : Cmp}:
  W.cmp.cat(25n, 7n, a, b, Word.zero(7n), Word.zero(7n))

def less.next(+x: U32, +c: Word(25n)) -> {U32.is_lt(x, Up(c)) == U32.is_lt(U32.shrn(x, 7n), High(c)) : Bool}:
  %Equal.sym(U32, U32.shrn(x, 7n), High(D.Hi(x)), D.rest.is(x)) : {U32.is_lt(x, Up(c)) == U32.is_lt(_, High(c)) : Bool}
  %Equal.sym(Cmp, U32.cmp(High(D.Hi(x)), High(c)), Word.cmp(25n, D.Hi(x), c), high.cmp(D.Hi(x), c)) : {U32.is_lt(x, Up(c)) == Cmp.is_lt(_) : Bool}
  %D.cat.eta(x) : {U32.is_lt(_, Up(c)) == Cmp.is_lt(Word.cmp(25n, D.Hi(x), c)) : Bool}
  low.bits(7n, 25n, D.Lo(x), D.Hi(x), c)

def less.two(+x: U32) -> {U32.is_lt(x, 16384) == U32.is_lt(U32.shrn(x, 7n), 128) : Bool}:
  less.next(x, D.Hi(16384))

def less.three(+x: U32) -> {U32.is_lt(x, 2097152) == U32.is_lt(U32.shrn(U32.shrn(x, 7n), 7n), 128) : Bool}:
  Equal.trans(Bool, U32.is_lt(x, 2097152), U32.is_lt(U32.shrn(x, 7n), 16384), U32.is_lt(U32.shrn(U32.shrn(x, 7n), 7n), 128), less.next(x, D.Hi(2097152)), less.two(U32.shrn(x, 7n)))

def less.four(+x: U32) -> {U32.is_lt(x, 268435456) == U32.is_lt(U32.shrn(U32.shrn(U32.shrn(x, 7n), 7n), 7n), 128) : Bool}:
  Equal.trans(Bool, U32.is_lt(x, 268435456), U32.is_lt(U32.shrn(x, 7n), 2097152), U32.is_lt(U32.shrn(U32.shrn(U32.shrn(x, 7n), 7n), 7n), 128), less.next(x, D.Hi(268435456)), less.three(U32.shrn(x, 7n)))

# How many bytes
# --------------

def Pick(last: Bool, n: Nat) -> Nat:
  match last:
    case True{}:
      1n
    case False{}:
      1n+n

# of the field of x, when at most k come after the first one
def Count(k: Nat, +x: U32) -> Nat:
  match k:
    case 0n:
      1n
    case 1n+j:
      Pick(U32.is_lt(x, 128), Count(j, U32.shrn(x, 7n)))

def len.cong(+xs: S.Bytes(), +ys: S.Bytes(), h: {xs == ys : S.Bytes()}) -> {By.len(xs) == By.len(ys) : Nat}:
  Equal.cong(S.Bytes(), Nat, zs => By.len(zs), xs, ys, h)

def count.pick(b: Bool, +n: Nat, +x: U32, +h: {U32.is_lt(x, 128) == b : Bool}, e: {By.len(S.Field(U32.shrn(x, 7n))) == n : Nat}) -> {By.len(S.Field(x)) == Pick(b, n) : Nat}:
  match b:
    case True{}:
      len.cong(S.Field(x), [D.Byte(x)], Fw.field.last(x, Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), 128n), U32.is_lt(x, 128), True{}, Equal.sym(Bool, U32.is_lt(x, 128), Nat.is_lt(U32.to_nat(x), 128n), Na.lt.to(x, 128)), h)))
    case False{}:
      %e : {By.len(S.Field(x)) == 1n+_ : Nat}
      len.cong(S.Field(x), Con{Fw.Low(x), S.Field(U32.shrn(x, 7n))}, Fw.field.more(x, Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), 128n), U32.is_lt(x, 128), False{}, Equal.sym(Bool, U32.is_lt(x, 128), Nat.is_lt(U32.to_nat(x), 128n), Na.lt.to(x, 128)), h)))

def count.is(k: Nat, +x: U32, +few: G.Few(k, x)) -> {By.len(S.Field(x)) == Count(k, x) : Nat}:
  match k:
    case 0n:
      len.cong(S.Field(x), [D.Byte(x)], Fw.field.last(x, G.few.last(x, few)))
    case 1n+(+j):
      count.pick(U32.is_lt(x, 128), Count(j, U32.shrn(x, 7n)), x, {==}, count.is(j, U32.shrn(x, 7n), G.few.next(j, x, few)))

# The expression
# --------------

def Pick.wd(+b: Bool, +x: U32, r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Some{b}, Some{S.Wd.u32(x)}, r)

def picks(a: Bool, b: Bool, c: Bool, d: Bool) -> {Pick.wd(a, 1, Pick.wd(b, 2, Pick.wd(c, 3, Pick.wd(d, 4, Some{S.Wd.u32(5)})))) == Some{S.Wd.u32(U32.from_nat(Pick(a, Pick(b, Pick(c, Pick(d, 1n))))))} : Maybe<&2, Nt.Wd>}:
  match a b c d:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} _:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def Below(+w: Maybe<&2, Nt.Wd>, +m: U32, +x: U32, r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, w, Some{S.Wd.u32(m)}), Some{S.Wd.u32(x)}, r)

# what the expression gives for the word w of its number
def Size(+w: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Below(w, 128, 1, Below(w, 16384, 2, Below(w, 2097152, 3, Below(w, 268435456, 4, Some{S.Wd.u32(5)}))))

def size.is(v: U32) -> {Size(Some{S.Wd.u32(v)}) == Some{S.Wd.u32(U32.from_nat(By.len(S.Field(v))))} : Maybe<&2, Nt.Wd>}:
  match v:
    case U32{+w}:
      +x = {U32{w} : U32}
      +a = U32.is_lt(x, 128)
      +y = U32.shrn(x, 7n)
      +z = U32.shrn(y, 7n)
      +u = U32.shrn(z, 7n)
      %Equal.sym(Nat, By.len(S.Field(x)), Count(4n, x), count.is(4n, x, G.few.all(x))) : {Size(Some{S.Wd.u32(x)}) == Some{S.Wd.u32(U32.from_nat(_))} : Maybe<&2, Nt.Wd>}
      %less.two(x) : {Size(Some{S.Wd.u32(x)}) == Some{S.Wd.u32(U32.from_nat(Pick(a, Pick(_, Pick(U32.is_lt(z, 128), Pick(U32.is_lt(u, 128), 1n))))))} : Maybe<&2, Nt.Wd>}
      %less.three(x) : {Size(Some{S.Wd.u32(x)}) == Some{S.Wd.u32(U32.from_nat(Pick(a, Pick(U32.is_lt(x, 16384), Pick(_, Pick(U32.is_lt(u, 128), 1n))))))} : Maybe<&2, Nt.Wd>}
      %less.four(x) : {Size(Some{S.Wd.u32(x)}) == Some{S.Wd.u32(U32.from_nat(Pick(a, Pick(U32.is_lt(x, 16384), Pick(U32.is_lt(x, 2097152), Pick(_, 1n))))))} : Maybe<&2, Nt.Wd>}
      picks(a, U32.is_lt(x, 16384), U32.is_lt(x, 2097152), U32.is_lt(x, 268435456))

def S.field.size(s, ls, e, v, means):
  match s means:
    case Nt.State{+m, +gs, +pages, +max, +oks} +h:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(e, ls, m, gs, pages), Some{S.Wd.u32(v)}, h) : {Size(_) == Some{S.Wd.u32(U32.from_nat(By.len(S.Field(v))))} : Maybe<&2, Nt.Wd>}
      size.is(v)
