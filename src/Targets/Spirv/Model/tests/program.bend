import Base
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/shared.bend as Sd
import ../impl.bend as Sv

# The runner of whole programs
# ============================
#
# The input, in bytes: how many groups less 1; a byte that is not 0 for a random order of the lanes; whether the driver gives a
# page more than the program needs, or refuses: 0, 1 or 2; how many words the program has, in 4 bytes, the lowest first; the
# program; its input. The program gets no response. Values 3 and 4 in the third byte select alternating widths.
#
# The output: a byte for how it ends, in the order of Oc.Outcome, then the output or the last request.

def Said.of(n: U32, bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(n), bs}

def Reqs.last(rs: List<&2, List<&2, Word(8n)>>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match rs:
    case Nil{}:
      r
    case Con{q, rest}:
      Reqs.last(rest, q)

def Outcome.show(o: Oc.Outcome) -> List<&2, Word(8n)>:
  match o:
    case Oc.Outcome.halt{_, out}:
      Said.of(0, out)
    case Oc.Outcome.yield{reqs}:
      Said.of(1, Reqs.last(reqs, Nil{}))
    case Oc.Outcome.out_of_memory{}:
      Said.of(2, Nil{})
    case Oc.Outcome.refused{}:
      Said.of(3, Nil{})
    case Oc.Outcome.no_result{}:
      Said.of(4, Nil{})
    case Oc.Outcome.unsupported{}:
      Said.of(5, Nil{})
    case Oc.Outcome.not_done{}:
      Said.of(6, Nil{})
    # the model gives none of these two
    case Oc.Outcome.out_of_stack{}:
      Said.of(7, Nil{})
    case Oc.Outcome.trap{}:
      Said.of(8, Nil{})

def Order.of(k: Nat, +seed: U32) -> List<&2, Nat>:
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      +next = U32.add(U32.mul(seed, 1664525), 1013904223)
      Con{U32.to_nat(U32.mod(U32.div(next, 65536), 4096)), Order.of(p, next)}

def Order.new(+seed: U32) -> List<&2, Nat>:
  Bool.pick(List<&2, Nat>, U32.is_eq(seed, 0), Nil{}, Order.of(U32.to_nat(20000), seed))

def Grows.of(n: U32) -> List<&2, Maybe<&2, Nat>>:
  match n:
    case 1:
      [Some{1n}, Some{1n}, Some{1n}, Some{1n}]
    case 2:
      [None{}]
    case _:
      Nil{}

def Rounds.of(n: U32) -> List<&2, Sv.Spirv.Round>:
  match n:
    case 3:
      [Sv.Spirv.Round{1n, Sd.Word.pad(8n, 8n, Sd.Byte.from_u32(1)), False{}}, Sv.Spirv.Round{2n, Word.zero(16n), False{}}, Sv.Spirv.Round{3n, Sd.Word.pad(8n, 8n, Sd.Byte.from_u32(1)), False{}}, Sv.Spirv.Round{4n, Word.zero(16n), False{}}]
    case 4:
      [Sv.Spirv.Round{1n, Word.zero(16n), False{}}, Sv.Spirv.Round{2n, Sd.Word.pad(8n, 8n, Sd.Byte.from_u32(1)), False{}}, Sv.Spirv.Round{3n, Word.zero(16n), False{}}, Sv.Spirv.Round{4n, Sd.Word.pad(8n, 8n, Sd.Byte.from_u32(1)), False{}}]
    case _:
      Nil{}

def Program.run(+rest: List<&2, Word(8n)>, groups: Word(8n), seed: Word(8n), grows: Word(8n), +n: Nat) -> List<&2, Word(8n)>:
  +selector : U32 = U32{Sd.Word.pad(8n, 24n, grows)}
  Outcome.show(Sv.Spirv.run(U32.to_nat(100000000), List.take(&2, Word(8n), rest, n), List.drop(&2, Word(8n), rest, n), Nil{},
    Sv.Spirv.Driver{Sd.Word.pad(16n, 48n, Word.not(16n, Word.zero(16n))), Grows.of(selector), True{}, Rounds.of(selector), Sd.Word.pad(8n, 8n, groups),
      Order.new(U32{Sd.Word.pad(8n, 24n, seed)})}))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match i:
    case Con{g, Con{s, Con{m, Con{a, Con{b, Con{c, Con{d, rest}}}}}}}:
      Program.run(rest, g, s, m, U32.to_nat(U32.mul(U32{Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, d)))}, 4)))
    case _:
      Nil{}
