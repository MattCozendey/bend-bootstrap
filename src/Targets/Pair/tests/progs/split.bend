# rounds.bend for the gate of a pair: it offers the second call of each round, does the first one, and then joins. The first byte of
# each request says what it is: 0 a request for the user, 1 an offer, with the input of work.bend, and 2 a join. The response to
# a join is the result of the call, or nothing, and then main does the call.
import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/bench/shared.bend as S
import ../../../shared/tests/progs/shared.bend as G
import ../../../shared/tests/progs/work.bend as W

# A session asks its host with Do, and ends with a list of bytes. Session/impl.bend knows both by the names of their constructors
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  Con{head: Word(8n), tail: Live}
  Nil{}

def end(bs: List<&2, Word(8n)>) -> Live:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{b, end(rest)}

def mix(g: W.Got) -> U32:
  match g:
    case W.Got{x, _}:
      x

# the number that a response starts with
def first(xs: List<&2, U32>) -> U32:
  match xs:
    case Con{x, _}:
      x
    case Nil{}:
      0

def ask(tag: U32, bs: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live) -> Live:
  Do{Con{Sd.Byte.from_u32(tag), bs}, k}

# the input of work.bend for the call even(d, n, s)
def call(d: Nat, n: Nat, s: U32) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), S.u32_bytes(0), List.append(&2, Word(8n), S.u32_bytes(U32.from_nat(d)),
    List.append(&2, Word(8n), S.u32_bytes(U32.from_nat(n)), S.u32_bytes(s))))

def result(xs: List<&2, U32>, d: Nat, n: Nat, s: U32) -> W.Got:
  match xs:
    case Con{x, Con{m, Nil{}}}:
      W.Got{x, m}
    case _:
      W.even(d, n, s)

def rounds(k: Nat, +d: Nat, +n: Nat, +s: U32, +sum: W.Got) -> Live:
  match k:
    case 0n:
      end(W.show(sum))
    case 1n+p:
      ask(1, call(d, n, G.next(s)), _ =>
        +own = W.even(d, n, s)
        ask(2, S.u32_bytes(mix(own)), r =>
          +got = W.join(own, result(G.numbers(r), d, n, G.next(s)))
          ask(0, S.u32_bytes(mix(got)), x => rounds(p, d, n, G.next(G.mix(s, first(G.numbers(x)))), W.join(sum, got)))))

def start(xs: List<&2, U32>) -> Live:
  match xs:
    case Con{k, Con{d, Con{n, Con{s, Nil{}}}}}:
      rounds(U32.to_nat(k), U32.to_nat(d), U32.to_nat(n), s, W.Got{0, 0})
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> Live:
  start(G.numbers(i))
