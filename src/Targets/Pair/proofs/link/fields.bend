# What is written reads back: numbers, names and bytes
# ====================================================
#
# Each reader gets a continuation. So a lemma says: when the continuation gives out for what was written, the reader gives out.

import Base
import ../../../shared/target.bend as T
import ../../Model/impl.bend as F
import ../../Model/proofs/pack.bend as Pk
import ../../role.bend as Ro
import ../../read.bend as Rd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Us() -> Data:
  List<&2, U32>

def B8() -> Data:
  Word(8n)

# How many bytes
# --------------

def go.size.if(b: Bool, +j: Nat, +n: Nat, +tail: T.Bytes(), ih: Le(1n+Ro.size(tail), Ro.size(F.Field.go(j, Nat.div(n, 128n), tail)))) ->
  Le(1n+Ro.size(tail), Ro.size(F.Field.write(b, n, tail, m => bs => F.Field.go(j, m, bs)))):
  match b:
    case True{}:
      K.le.refl(1n+Ro.size(tail))
    case False{}:
      K.le.succ(1n+Ro.size(tail), Ro.size(F.Field.go(j, Nat.div(n, 128n), tail)), ih)

def go.size(k: Nat, +n: Nat, +tail: T.Bytes()) -> Le(1n+Ro.size(tail), Ro.size(F.Field.go(k, n, tail))):
  match k:
    case 0n:
      K.le.refl(1n+Ro.size(tail))
    case 1n++j:
      go.size.if(Nat.is_lt(n, 128n), j, n, tail, go.size(j, Nat.div(n, 128n), tail))

# a field has one byte or more
def field.more(+n: Nat, +xs: T.Bytes(), +tail: T.Bytes(), +h: Le(Ro.size(tail), Ro.size(xs))) -> Le(1n+Ro.size(tail), Ro.size(F.Field.put(n, xs))):
  K.le.trans(1n+Ro.size(tail), 1n+Ro.size(xs), Ro.size(F.Field.put(n, xs)), K.le.both(Ro.size(tail), Ro.size(xs), h), go.size(n, n, xs))

def weak(+a: Nat, +b: Nat, h: Le(1n+a, b)) -> Le(a, b):
  K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), h)

def field.size(+n: Nat, +xs: T.Bytes(), +tail: T.Bytes(), +h: Le(Ro.size(tail), Ro.size(xs))) -> Le(Ro.size(tail), Ro.size(F.Field.put(n, xs))):
  weak(Ro.size(tail), Ro.size(F.Field.put(n, xs)), field.more(n, xs, tail, h))

def names.size(ns: Us(), +xs: T.Bytes(), +tail: T.Bytes(), +h: Le(Ro.size(tail), Ro.size(xs))) -> Le(Ro.size(tail), Ro.size(Ro.Names.put(ns, xs))):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      field.size(U32.to_nat(n), Ro.Names.put(rest, xs), tail, names.size(rest, xs, tail, h))

def list.size(+ns: Us(), +xs: T.Bytes(), +tail: T.Bytes(), +h: Le(Ro.size(tail), Ro.size(xs))) -> Le(Ro.size(tail), Ro.size(Ro.Names.list(ns, xs))):
  field.size(List.length(&2, U32, ns), Ro.Names.put(ns, xs), tail, names.size(ns, xs, tail, h))

def append.size(bs: T.Bytes(), +xs: T.Bytes(), +tail: T.Bytes(), +h: Le(Ro.size(tail), Ro.size(xs))) -> Le(Ro.size(tail), Ro.size(List.append(&2, B8(), bs, xs))):
  match bs:
    case Nil{}:
      h
    case Con{_, +rest}:
      K.le.succ(Ro.size(tail), Ro.size(List.append(&2, B8(), rest, xs)), append.size(rest, xs, tail, h))

def bytes.size(+bs: T.Bytes(), +xs: T.Bytes(), +tail: T.Bytes(), +h: Le(Ro.size(tail), Ro.size(xs))) -> Le(Ro.size(tail), Ro.size(Ro.Bytes.put(bs, xs))):
  field.size(Ro.size(bs), List.append(&2, B8(), bs, xs), tail, append.size(bs, xs, tail, h))

# as many bytes as names, or more
def names.count(ns: Us(), +xs: T.Bytes()) -> Le(List.length(&2, U32, ns), Ro.size(Ro.Names.put(ns, xs))):
  match ns:
    case Nil{}:
      K.le.of_zero(Ro.size(xs))
    case Con{+n, +rest}:
      +ys = Ro.Names.put(rest, xs)
      K.le.trans(1n+List.length(&2, U32, rest), 1n+Ro.size(ys), Ro.size(F.Field.put(U32.to_nat(n), ys)),
        K.le.both(List.length(&2, U32, rest), Ro.size(ys), names.count(rest, xs)), go.size(U32.to_nat(n), U32.to_nat(n), ys))

# Readers
# -------

def num(-A: Data, +n: Nat, +tail: T.Bytes(), -next: Nat -> T.Bytes() -> Maybe<&2, A>, -out: Maybe<&2, A>, h: {next(n)(tail) == out : Maybe<&2, A>}) ->
  {Rd.Num.read(A, F.Field.put(n, tail), next) == out : Maybe<&2, A>}:
  %Equal.sym(Maybe<&2, F.Field>, F.Field.read(F.Field.put(n, tail)), Some{F.Field{n, tail}}, Pk.read_after_put(n, tail)) : {Rd.Num.of(A, _, next) == out : Maybe<&2, A>}
  h

def same(-A: Data, +n: U32, -tail: T.Bytes(), -next: U32 -> T.Bytes() -> Maybe<&2, A>, -out: Maybe<&2, A>, h: {next(n)(tail) == out : Maybe<&2, A>}) ->
  {next(U32.from_nat(U32.to_nat(n)))(tail) == out : Maybe<&2, A>}:
  %Equal.sym(U32, U32.from_nat(U32.to_nat(n)), n, Na.from.to(n)) : {next(_)(tail) == out : Maybe<&2, A>}
  h

def name(-A: Data, +n: U32, +tail: T.Bytes(), -next: U32 -> T.Bytes() -> Maybe<&2, A>, -out: Maybe<&2, A>, h: {next(n)(tail) == out : Maybe<&2, A>}) ->
  {Rd.Name.read(A, Ro.Name.put(n, tail), next) == out : Maybe<&2, A>}:
  num(A, U32.to_nat(n), tail, m => next(U32.from_nat(m)), out, same(A, n, tail, next, out, h))

def names(ns: Us(), -A: Data, +tail: T.Bytes(), -next: Us() -> T.Bytes() -> Maybe<&2, A>, -out: Maybe<&2, A>, h: {next(ns)(tail) == out : Maybe<&2, A>}) ->
  {Rd.Names.read(List.length(&2, U32, ns), A, Ro.Names.put(ns, tail), next) == out : Maybe<&2, A>}:
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      name(A, n, Ro.Names.put(rest, tail), x => r => Rd.Names.read(List.length(&2, U32, rest), A, r, xs => next(Con{x, xs})), out,
        names(rest, A, tail, xs => next(Con{n, xs}), out, h))

def list(-A: Data, +ns: Us(), +tail: T.Bytes(), -next: Us() -> T.Bytes() -> Maybe<&2, A>, -out: Maybe<&2, A>, h: {next(ns)(tail) == out : Maybe<&2, A>}) ->
  {Rd.Names.list(A, Ro.Names.list(ns, tail), next) == out : Maybe<&2, A>}:
  num(A, List.length(&2, U32, ns), Ro.Names.put(ns, tail), n => r => Rd.Names.read(n, A, r, next), out, names(ns, A, tail, next, out, h))

def take(bs: T.Bytes(), -A: Data, -tail: T.Bytes(), -next: T.Bytes() -> T.Bytes() -> Maybe<&2, A>, -out: Maybe<&2, A>, h: {next(bs)(tail) == out : Maybe<&2, A>}) ->
  {Rd.Bytes.take(Ro.size(bs), A, List.append(&2, B8(), bs, tail), next) == out : Maybe<&2, A>}:
  match bs:
    case Nil{}:
      h
    case Con{+b, +rest}:
      take(rest, A, tail, xs => next(Con{b, xs}), out, h)

def bytes(-A: Data, +bs: T.Bytes(), +tail: T.Bytes(), -next: T.Bytes() -> T.Bytes() -> Maybe<&2, A>, -out: Maybe<&2, A>, h: {next(bs)(tail) == out : Maybe<&2, A>}) ->
  {Rd.Bytes.read(A, Ro.Bytes.put(bs, tail), next) == out : Maybe<&2, A>}:
  num(A, Ro.size(bs), List.append(&2, B8(), bs, tail), n => r => Rd.Bytes.take(n, A, r, next), out, take(bs, A, tail, next, out, h))

# Names to the end
# ----------------

def all.open(bs: T.Bytes(), -m: Nat, -A: Data, -next: Us() -> Maybe<&2, A>, -out: Maybe<&2, A>, some: Le(1n, Ro.size(bs)),
  h: {Rd.Name.read(A, bs, x => r => Rd.Names.all(m, A, r, xs => next(Con{x, xs}))) == out : Maybe<&2, A>}) -> {Rd.Names.all(1n+m, A, bs, next) == out : Maybe<&2, A>}:
  match bs:
    case Nil{}:
      K.ff({Rd.Names.all(1n+m, A, Nil{}, next) == out : Maybe<&2, A>}, some)
    case Con{_, _}:
      h

def all.name(+m: Nat, -A: Data, +n: U32, +tail: T.Bytes(), -next: Us() -> Maybe<&2, A>, -out: Maybe<&2, A>,
  h: {Rd.Names.all(m, A, tail, xs => next(Con{n, xs})) == out : Maybe<&2, A>}) -> {Rd.Names.all(1n+m, A, Ro.Name.put(n, tail), next) == out : Maybe<&2, A>}:
  all.open(Ro.Name.put(n, tail), m, A, next, out, field.more(U32.to_nat(n), tail, Nil{}, K.le.of_zero(Ro.size(tail))),
    name(A, n, tail, x => r => Rd.Names.all(m, A, r, xs => next(Con{x, xs})), out, h))

def all(ns: Us(), steps: Nat, -A: Data, -next: Us() -> Maybe<&2, A>, -out: Maybe<&2, A>, few: Le(List.length(&2, U32, ns), steps), h: {next(ns) == out : Maybe<&2, A>}) ->
  {Rd.Names.all(steps, A, Ro.Names.put(ns, Nil{}), next) == out : Maybe<&2, A>}:
  match ns steps:
    case Nil{} 0n:
      h
    case Nil{} 1n+_:
      h
    case Con{+n, +rest} 0n:
      K.ff({Rd.Names.all(0n, A, Ro.Names.put(Con{n, rest}, Nil{}), next) == out : Maybe<&2, A>}, few)
    case Con{+n, +rest} 1n++m:
      all.name(m, A, n, Ro.Names.put(rest, Nil{}), next, out, all(rest, m, A, xs => next(Con{n, xs}), out, few, h))

# the count of the names reads as one name more
def all.count(+m: Nat, -A: Data, +n: Nat, +tail: T.Bytes(), -next: Us() -> Maybe<&2, A>, -out: Maybe<&2, A>,
  h: {Rd.Names.all(m, A, tail, xs => next(Con{U32.from_nat(n), xs})) == out : Maybe<&2, A>}) -> {Rd.Names.all(1n+m, A, F.Field.put(n, tail), next) == out : Maybe<&2, A>}:
  all.open(F.Field.put(n, tail), m, A, next, out, field.more(n, tail, Nil{}, K.le.of_zero(Ro.size(tail))),
    num(A, n, tail, x => r => Rd.Names.all(m, A, r, xs => next(Con{U32.from_nat(x), xs})), out, h))
