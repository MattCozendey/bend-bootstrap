# the sort of upstream, which is not ours, with the depth from the input
import Base
import ../../../../Compiler/bench/shared.bend as S
import ../../../../../bend/bench/runtime/tree-bitonic/main.bend as M
import ./shared.bend as G

def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{d, _}:
      S.u32_bytes(M.stat_out(M.scan(M.bsort(U32.to_nat(d), False{}, 0))))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
