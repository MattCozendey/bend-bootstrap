# a chain of closures that capture 11 variables each: 10 bytes and the next closure
import Base

def Bytes() -> Data:
  List<&2, Word(8n)>

def pack(xs: Bytes(), next: Bytes() -> Bytes()) -> Bytes() -> Bytes():
  match xs:
    case Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, Con{i, Con{j, rest}}}}}}}}}}:
      pack(rest, out => next(Con{c, Con{a, Con{e, Con{b, Con{g, Con{d, Con{i, Con{f, Con{j, Con{h, out}}}}}}}}}}))
    case Con{a, rest}:
      pack(rest, out => next(Con{a, out}))
    case Nil{}:
      next

def main(i: Bytes()) -> Bytes():
  pack(i, out => out)(Nil{})
