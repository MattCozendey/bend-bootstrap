import Base
import ../../../Shared/shared.bend as Sd
import ../Machine/impl.bend as Ma

# The bytes of the machine's module, for the tools that judge it
def U32.bytes(x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match x:
    case U32{+w}:
      +l = Sd.Word.low(16n, 16n, w)
      +h = Sd.Word.high(16n, 16n, w)
      Con{Sd.Word.low(8n, 8n, l), Con{Sd.Word.high(8n, 8n, l), Con{Sd.Word.low(8n, 8n, h), Con{Sd.Word.high(8n, 8n, h), r}}}}

def Words.bytes(ws: List<&2, U32>) -> List<&2, Word(8n)>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      U32.bytes(x, Words.bytes(rest))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Words.bytes(Ma.Machine.words())
