import Base
import ../../../Shared/shared.bend as S
import ../../../Program/impl.bend as P

# A writer for the closed, monomorphic byte-stream ABI. Every token
# carries one padding byte except the characters in a spelling.
def tag(t: U32, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  S.Byte.from_u32(t) <> S.Byte.from_u32(0) <> xs

def letters(k: List<&2, Word(8n)>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k:
    case Nil{}: tag(5, acc)
    case Con{c, cs}: letters(cs, S.Byte.from_u32(6) <> c <> acc)

def label(k: List<&2, Word(8n)>, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  letters(k, tag(27, xs))

def width(n: Nat, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      tag(1, label([S.Byte.from_u32(90), S.Byte.from_u32(101), S.Byte.from_u32(114), S.Byte.from_u32(111)],
        label(P.Program.name.unit(), tag(24, xs))))
    case 1n+m:
      tag(1, label([S.Byte.from_u32(83), S.Byte.from_u32(117), S.Byte.from_u32(99), S.Byte.from_u32(99)],
        tag(1, width(m, label(P.Program.name.unit(), tag(24, tag(24, xs)))))))

def stream(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  +w = letters([S.Byte.from_u32(87), S.Byte.from_u32(111), S.Byte.from_u32(114), S.Byte.from_u32(100)],
    tag(15, width(8n, tag(22, tag(22, xs)))))
  +q = label([S.Byte.from_u32(81), S.Byte.from_u32(50)], tag(22, tag(1, w)))
  tag(0, tag(0, letters([S.Byte.from_u32(76), S.Byte.from_u32(105), S.Byte.from_u32(115), S.Byte.from_u32(116)], tag(15, q))))

def empty() -> List<&2, Word(8n)>:
  +end = tag(24, tag(21, tag(9, tag(13, tag(12, [])))))
  +body = tag(1, tag(1, label(P.Program.name.nil(), label(P.Program.name.unit(), end))))
  tag(11, letters(P.Program.name.main(), tag(1, stream(stream(tag(20, body))))))
