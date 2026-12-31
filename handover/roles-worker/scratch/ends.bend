import Base
import ../src/Compiler/bench/shared.bend as S
import ../src/Targets/shared/tests/progs/shared.bend as G

# calls beside another one, whose values are of each kind. The first number says which kind

type Box is Data:
  Box{x: U32, xs: List<&2, U32>}

type Fun is Type:
  Fun{k: U32, f: U32 -> U32}

type Bag is Data:
  Empty{}
  Bag{a: Array<U32>, n: Nat}

def fill(n: Nat, +s: U32) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{s, fill(p, G.next(s))}

def fold(xs: List<&2, U32>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      fold(rest, G.mix(acc, x))

def work(+n: Nat, +i: U32) -> U32:
  fold(fill(n, i), 0)

# a list of n numbers after some work
def list(+n: Nat, +m: Nat, +i: U32) -> List<&2, U32>:
  fill(m, work(n, i))

def box(+n: Nat, +m: Nat, +i: U32) -> Box:
  Box{work(n, i), fill(m, i)}

def fun(+n: Nat, +i: U32) -> U32 -> U32:
  +k = work(n, i)
  x => G.mix(x, k)

def held(+n: Nat, +i: U32) -> Fun:
  +k = work(n, i)
  Fun{k, x => G.mix(x, k)}

def both(+n: Nat, +i: U32) -> Nat & U32:
  +k = work(n, i)
  (U32.to_nat(U32.and(k, 65535)), U32.inc(k))

def use.box(b: Box, a: U32) -> U32:
  match b:
    case Box{x, xs}:
      G.mix(a, fold(xs, x))

def use.fun(f: Fun, a: U32) -> U32:
  match f:
    case Fun{k, g}:
      G.mix(k, g(a))

def use.both(p: Nat & U32, a: U32) -> U32:
  match p:
    case (n, x):
      G.mix(G.mix(U32.from_nat(n), x), a)

def one(k: Nat, +n: Nat, +m: Nat, +i: U32) -> U32:
  match k:
    case 0n:
      a b = work(n, i) list(n, m, U32.inc(i))
      fold(b, a)
    case 1n:
      a b = work(n, i) box(n, m, U32.inc(i))
      use.box(b, a)
    case 2n:
      a b = work(n, i) fun(n, U32.inc(i))
      b(a)
    case 3n:
      a b = work(n, i) held(n, U32.inc(i))
      use.fun(b, a)
    case _:
      a b = work(n, i) both(n, U32.inc(i))
      use.both(b, a)

def rounds(r: Nat, +k: Nat, +n: Nat, +m: Nat, +i: U32) -> U32:
  match r:
    case 0n:
      i
    case 1n+p:
      rounds(p, k, n, m, one(k, n, m, i))

# the kind, the rounds, the work, the length and the seed
def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{k, Con{r, Con{n, Con{m, Con{i, _}}}}}:
      S.u32_bytes(rounds(U32.to_nat(r), U32.to_nat(k), U32.to_nat(n), U32.to_nat(m), i))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
