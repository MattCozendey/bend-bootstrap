# a chain of partial applications, one for each byte, of 2 defs that the byte picks from
import Base

def Bytes() -> Data:
  List<&2, Word(8n)>

def keep(x: Word(8n), next: Bytes() -> Bytes(), out: Bytes()) -> Bytes():
  next(Con{x, out})

def swap(x: Word(8n), next: Bytes() -> Bytes(), out: Bytes()) -> Bytes():
  match out:
    case Nil{}:
      next(Con{x, Nil{}})
    case Con{y, rest}:
      next(Con{y, Con{x, rest}})

def pick(low: Bool, x: Word(8n), next: Bytes() -> Bytes()) -> Bytes() -> Bytes():
  match low:
    case True{}:
      keep(x, next)
    case False{}:
      swap(x, next)

def chain(xs: Bytes(), next: Bytes() -> Bytes()) -> Bytes() -> Bytes():
  match xs:
    case Nil{}:
      next
    case Con{WCon{+b, t}, rest}:
      chain(rest, pick(b, WCon{b, t}, next))

def main(i: Bytes()) -> Bytes():
  chain(i, out => out)(Nil{})
