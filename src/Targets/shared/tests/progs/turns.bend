# A value that another lane made, kept from one turn of a session to the next ones.
import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G
import ./keep.bend as K
import ./arrays.bend as A

# as in ../../../../Session/impl.bend: a session asks its host with a constructor whose name is Do
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

# a list of n numbers; the same list turned around, k times; its mix. No call here is beside another one
def list(n: Nat, +x: U32, xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      list(p, G.next(x), Con{x, xs})

def around(k: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      xs
    case 1n+p:
      around(p, List.reverse(&2, U32, xs))

def sum(xs: List<&2, U32>, x: U32) -> U32:
  match xs:
    case Nil{}:
      x
    case Con{y, rest}:
      sum(rest, G.mix(x, y))

# each turn turns a long list around until the collector has moved it, so that it would come to lie over cells that are
# not kept as they should be. Then it reads all of the kept value, and says a number that depends on the ones before
def ask(p: Nat, +k: A.Held, +x: U32) -> Live:
  match p:
    case 0n:
      End{}
    case 1n+q:
      Do{S.u32_bytes(x), r => ask(q, k, A.look(sum(around(24n, list(U32.to_nat(20000), x, Nil{})), 0), k))}

def first(t: K.Tree, n: Nat, s: Nat, p: Nat, +i: U32) -> Live:
  x k = A.spin(n, i) A.hand(s, t, i)
  ask(p, k, x)

# the most turns, the steps of the two calls of the first one, the depth of the kept value, and the seed
def start(xs: List<&2, U32>) -> Live:
  match xs:
    case Con{p, Con{n, Con{s, Con{d, Con{+i, _}}}}}:
      first(K.build(U32.to_nat(d), i), U32.to_nat(n), U32.to_nat(s), U32.to_nat(p), i)
    case _:
      End{}

def main(i: List<&2, Word(8n)>) -> Live:
  start(G.numbers(i))
