# a text of one record for each byte, built by string appends: about 15 bytes out for each byte in
import Base
import ../../../Shared/shared.bend as Sd

def records(xs: List<&2, Word(8n)>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{x, rest}:
      "{\"byte\": " ++ Nat.show(Word.to_nat(8n, x)) ++ "},\n" ++ records(rest)

def bytes(s: String) -> List<&2, Word(8n)>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{x}, rest}:
      Con{Sd.Byte.from_u32(x), bytes(rest)}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  bytes(records(i))
