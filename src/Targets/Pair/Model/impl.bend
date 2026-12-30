# Paired modules: the bytes of two programs as one program
# =======================================================

import Base
import ../../shared/target.bend as T
import ../../../Shared/shared.bend as Sd

# Unbounded unsigned base-128 length, little end first.
type Field is Data:
  Field{n: Nat, tail: T.Bytes()}

type Modules is Data:
  Modules{main: T.Bytes(), helper: T.Bytes()}

def Field.write(last: Bool, +n: Nat, tail: T.Bytes(), more: Nat -> T.Bytes() -> T.Bytes()) -> T.Bytes():
  match last:
    case True{}:
      Con{Sd.Word.from_nat(8n, n), tail}
    case False{}:
      Con{Sd.Word.from_nat(8n, Nat.add(128n, Nat.mod(n, 128n))), more(Nat.div(n, 128n), tail)}

# steps: at least the number of bytes after the first one
def Field.go(steps: Nat, +n: Nat, tail: T.Bytes()) -> T.Bytes():
  match steps:
    case 0n:
      Con{Sd.Word.from_nat(8n, n), tail}
    case 1n+k:
      Field.write(Nat.is_lt(n, 128n), n, tail, m => bs => Field.go(k, m, bs))

def Field.put(+n: Nat, tail: T.Bytes()) -> T.Bytes():
  Field.go(n, n, tail)

def Field.high(low: Nat, top: Maybe<&2, Field>) -> Maybe<&2, Field>:
  match top:
    case Some{Field{1n+h, tail}}:
      Some{Field{Nat.add(low, Nat.mul(128n, 1n+h)), tail}}
    case _:
      None{}

def Field.take(last: Bool, n: Nat, rest: T.Bytes(), more: Unit -> Maybe<&2, Field>) -> Maybe<&2, Field>:
  match last:
    case True{}:
      Some{Field{n, rest}}
    case False{}:
      Field.high(Nat.sub(n, 128n), more(Unit{}))

def Field.read(xs: T.Bytes()) -> Maybe<&2, Field>:
  match xs:
    case Nil{}:
      None{}
    case Con{+b, +rest}:
      Field.take(Nat.is_lt(Word.to_nat(8n, b), 128n), Word.to_nat(8n, b), rest, _ => Field.read(rest))

def Bytes.pack(+ma: T.Bytes(), he: T.Bytes()) -> T.Bytes():
  Field.put(List.length(&2, Word(8n), ma), List.append(&2, Word(8n), ma, he))

def Bytes.cut(f: Maybe<&2, Field>) -> Maybe<&2, Modules>:
  match f:
    case None{}:
      None{}
    case Some{Field{+n, +xs}}:
      Bool.pick(Maybe<&2, Modules>, Nat.is_le(n, List.length(&2, Word(8n), xs)),
        Some{Modules{List.take(&2, Word(8n), xs, n), List.drop(&2, Word(8n), xs, n)}}, None{})

def Bytes.unpack(w: T.Bytes()) -> Maybe<&2, Modules>:
  Bytes.cut(Field.read(w))
