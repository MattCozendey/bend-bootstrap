# roles: the bytes of a row of numbers
# ====================================
#
# Each number is a field. The names of Pair/role.bend and the heads and entries of a message are such rows.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/Model/impl.bend as F
import ./field_spec.bend as S

def Us() -> Data:
  List<&2, U32>

# Rows of names
# -------------

def go.if(b: Bool, +n: Nat, +tail: S.Bytes(), +k: Nat, ih: {F.Field.go(k, Nat.div(n, 128n), tail) == S.Plus(F.Field.go(k, Nat.div(n, 128n), Nil{}), tail) : S.Bytes()}) ->
  {F.Field.write(b, n, tail, m => bs => F.Field.go(k, m, bs)) == S.Plus(F.Field.write(b, n, Nil{}, m => bs => F.Field.go(k, m, bs)), tail) : S.Bytes()}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(S.Bytes(), S.Bytes(), r => Con{N.from(8n, Nat.add(128n, Nat.mod(n, 128n))), r}, F.Field.go(k, Nat.div(n, 128n), tail), S.Plus(F.Field.go(k, Nat.div(n, 128n), Nil{}), tail), ih)

def go.app(k: Nat, +n: Nat, +tail: S.Bytes()) -> {F.Field.go(k, n, tail) == S.Plus(F.Field.go(k, n, Nil{}), tail) : S.Bytes()}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      go.if(Nat.is_lt(n, 128n), n, tail, j, go.app(j, Nat.div(n, 128n), tail))

# what Name.put and Names.put of Pair/role.bend put
def Name(v: U32, tail: S.Bytes()) -> S.Bytes():
  F.Field.put(U32.to_nat(v), tail)

def Names(ns: List<&2, U32>, tail: S.Bytes()) -> S.Bytes():
  match ns:
    case Nil{}:
      tail
    case Con{v, rest}:
      Name(v, Names(rest, tail))

# a name is its field, and then the rest
def name.app(+v: U32, +tail: S.Bytes()) -> {Name(v, tail) == S.Plus(S.Field(v), tail) : S.Bytes()}:
  go.app(U32.to_nat(v), U32.to_nat(v), tail)

# the bytes before the ones that are read next, after the names ns
def End(ns: List<&2, U32>, +bs: S.Bytes()) -> S.Bytes():
  match ns:
    case Nil{}:
      bs
    case Con{+v, rest}:
      End(rest, S.Plus(bs, S.Field(v)))

def plus.plus(+a: S.Bytes(), +b: S.Bytes(), +c: S.Bytes()) -> {S.Plus(S.Plus(a, b), c) == S.Plus(a, S.Plus(b, c)) : S.Bytes()}:
  K.app.assoc(Word(8n), a, b, c)

def end.is(ns: List<&2, U32>, +bs: S.Bytes(), +cs: S.Bytes()) -> {S.Plus(End(ns, bs), cs) == S.Plus(bs, Names(ns, cs)) : S.Bytes()}:
  match ns:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      +ys = Names(rest, cs)
      Equal.trans(S.Bytes(), S.Plus(End(rest, S.Plus(bs, S.Field(v))), cs), S.Plus(S.Plus(bs, S.Field(v)), ys), S.Plus(bs, Name(v, ys)), end.is(rest, S.Plus(bs, S.Field(v)), cs),
        (%Equal.sym(S.Bytes(), Name(v, ys), S.Plus(S.Field(v), ys), name.app(v, ys)) : {S.Plus(S.Plus(bs, S.Field(v)), ys) == S.Plus(bs, _) : S.Bytes()}; plus.plus(bs, S.Field(v), ys)))

# How long
# --------

def Total(vs: Us(), +k: Nat) -> Nat:
  match vs:
    case Nil{}:
      k
    case Con{v, rest}:
      Total(rest, Nat.add(k, By.len(S.Field(v))))

def total.len(vs: Us(), +bs: S.Bytes()) -> {Total(vs, By.len(bs)) == By.len(End(vs, bs)) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      %K.len.app(Word(8n), bs, S.Field(v)) : {Total(rest, _) == By.len(End(rest, S.Plus(bs, S.Field(v)))) : Nat}
      total.len(rest, S.Plus(bs, S.Field(v)))

def end.more(vs: Us(), +bs: S.Bytes()) -> Gc.Le(By.len(bs), By.len(End(vs, bs))):
  match vs:
    case Nil{}:
      K.le.refl(By.len(bs))
    case Con{+v, +rest}:
      +ys = S.Plus(bs, S.Field(v))
      K.le.trans(By.len(bs), By.len(ys), By.len(End(rest, ys)), (%Equal.sym(Nat, By.len(ys), Nat.add(By.len(bs), By.len(S.Field(v))), K.len.app(Word(8n), bs, S.Field(v))) : Gc.Le(By.len(bs), _); K.le.add(By.len(bs), By.len(S.Field(v)))), end.more(rest, ys))

# a message: the length of the head, the head and the entries
def Told(+hs: Us(), +es: Us()) -> S.Bytes():
  End(List.append(&2, U32, hs, es), S.Field(U32.from_nat(Total(hs, 0n))))
