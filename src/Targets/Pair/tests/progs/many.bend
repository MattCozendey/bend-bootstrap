# Two roles of a pair that handle many calls in one step, in the bytes of ../../role.bend: main offers n calls at once and waits for
# them, and the helper answers each call of a row in one message. The first number of the first input says which role it is.
# A value is one word of a body, a u32: the number, and then 8.
#
# A program cannot say where its values are. So each message is its size, the message, and then the values, and the address of an
# entry counts from the first value. ../many.ts adds the place of that one.
import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/bench/shared.bend as S
import ../../../shared/tests/progs/shared.bend as G
import ../../Model/impl.bend as F

# What a turn of a session stops at: a request and how it goes on, or a list of bytes, which is the result. gate.ts takes
# "Live." from the labels of the constructors
type Live is Type:
  Live.Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  Live.Con{b: Word(8n), r: List<&2, Word(8n)>}
  Live.Nil{}

def end(bs: List<&2, Word(8n)>) -> Live:
  match bs:
    case Nil{}:
      Live.Nil{}
    case Con{b, r}:
      Live.Con{b, r}

# the ticket of a call, and a value
type Item is Data:
  Item{t: Nat, x: U32}

# the first numbers of some bytes, and the bytes after them
type Cut is Data:
  Cut{ns: List<&2, Nat>, rest: List<&2, Word(8n)>}

def Cut.with(n: Nat, c: Cut) -> Cut:
  match c:
    case Cut{ns, rest}:
      Cut{Con{n, ns}, rest}

def Cut.field(f: Maybe<&2, F.Field>, more: List<&2, Word(8n)> -> Cut) -> Cut:
  match f:
    case Some{F.Field{n, rest}}:
      Cut.with(n, more(rest))
    case None{}:
      Cut{Nil{}, Nil{}}

def Cut.of(k: Nat, bs: List<&2, Word(8n)>) -> Cut:
  match k:
    case 0n:
      Cut{Nil{}, bs}
    case 1n+p:
      Cut.field(F.Field.read(bs), rest => Cut.of(p, rest))

# a word of a body, and the bytes after it
def item(t: Nat, bs: List<&2, Word(8n)>, more: List<&2, Word(8n)> -> List<&2, Item>) -> List<&2, Item>:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, Con{_, Con{_, Con{_, Con{_, rest}}}}}}}}:
      Con{Item{t, G.number(a, b, c, d)}, more(rest)}
    case _:
      Nil{}

# a command: submit or value, the ticket, the root, one slice, its cell, no children and 8 bytes. Else the row ends
def command(c: Cut, more: List<&2, Word(8n)> -> List<&2, Item>) -> List<&2, Item>:
  match c:
    case Cut{Con{_, Con{t, Con{_, Con{1n, Con{_, Con{0n, Con{8n, Nil{}}}}}}}}, rest}:
      item(t, rest, more)
    case _:
      Nil{}

# the calls or the values of a row. left: at least as many bytes as it has
def items(left: List<&2, Word(8n)>, bs: List<&2, Word(8n)>) -> List<&2, Item>:
  match left:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      command(Cut.of(7n, bs), more => items(rest, more))

def row(+bs: List<&2, Word(8n)>) -> List<&2, Item>:
  items(bs, bs)

# tag, ticket and block of each note
def notes(tag: Nat, xs: List<&2, Item>, tail: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      tail
    case Con{Item{+t, _}, rest}:
      F.Field.put(tag, F.Field.put(t, F.Field.put(t, notes(tag, rest, tail))))

# the place, 8 bytes, and a head of the key and no children
def entries(+at: Nat, xs: List<&2, Item>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Item{t, _}, rest}:
      +key = F.Field.put(t, F.Field.put(0n, Nil{}))
      F.Field.put(at, F.Field.put(8n, F.Field.put(List.length(&2, Word(8n), key), List.append(&2, Word(8n), key, entries(Nat.add(at, 8n), rest)))))

def values(xs: List<&2, Item>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Item{_, x}, rest}:
      List.append(&2, Word(8n), S.u32_bytes(x), List.append(&2, Word(8n), S.u32_bytes(8), values(rest)))

def sized(+bs: List<&2, Word(8n)>, tail: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  F.Field.put(List.length(&2, Word(8n), bs), List.append(&2, Word(8n), bs, tail))

# last: the last word, whose numbers are already bytes
def message(last: List<&2, Word(8n)>, tag: Nat, +xs: List<&2, Item>) -> List<&2, Word(8n)>:
  sized(sized(List.append(&2, Word(8n), last, notes(tag, xs, Nil{})), entries(0n, xs)), values(xs))

# The helper
# ----------

def answers(xs: List<&2, Item>) -> List<&2, Item>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Item{t, x}, rest}:
      Con{Item{t, G.next(x)}, answers(rest)}

# steps: at least the number of rows that come
def helper(steps: Nat, bs: List<&2, Word(8n)>) -> Live:
  match steps:
    case 0n:
      Live.Nil{}
    case 1n+p:
      Live.Do{message(F.Field.put(7n, Nil{}), 4n, answers(row(bs))), next => helper(p, next)}

# Main
# ----

def offers(n: Nat, +t: Nat, +seed: U32) -> List<&2, Item>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Item{t, G.mix(seed, U32.from_nat(t))}, offers(p, 1n+t, seed)}

# in any order
def sum(xs: List<&2, Item>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{Item{t, x}, rest}:
      sum(rest, U32.add(acc, G.mix(U32.from_nat(t), x)))

def waiting() -> List<&2, Word(8n)>:
  F.Field.put(3n, F.Field.put(0n, Nil{}))

# left: how many calls have no value yet. steps: at least the number of rows that come
def main.on(steps: Nat, +left: Nat, +acc: U32, bs: List<&2, Word(8n)>) -> Live:
  match steps:
    case 0n:
      Live.Nil{}
    case 1n+p:
      +xs = row(bs)
      +now = sum(xs, acc)
      +still = Nat.sub(left, List.length(&2, Item, xs))
      Bool.pick(Unit -> Live, Nat.is_eq(still, 0n), _ => end(S.u32_bytes(now)),
        _ => Live.Do{message(waiting(), 2n, Nil{}), next => main.on(p, still, now, next)})(Unit{})

def main.start(+n: Nat, seed: U32) -> Live:
  Live.Do{message(waiting(), 2n, offers(n, 1n, seed)), bs => main.on(1n+n, n, 0, bs)}

# the input of main is in a begin: 1, 8 bytes, the number of calls and the seed
def main.begin(xs: List<&2, U32>) -> Live:
  match xs:
    case Con{n, Con{seed, _}}:
      main.start(U32.to_nat(n), seed)
    case _:
      Live.Nil{}

def role(r: List<&2, Nat>, +bs: List<&2, Word(8n)>) -> Live:
  match r:
    case Con{0n, Nil{}}:
      main.begin(G.numbers(List.drop(&2, Word(8n), bs, 2n)))
    case _:
      helper(100000n, bs)

def main.of(c: Cut) -> Live:
  match c:
    case Cut{ns, rest}:
      role(ns, rest)

def main(i: List<&2, Word(8n)>) -> Live:
  main.of(Cut.of(1n, i))
