# a list with two readers: the map over it must copy it, because the reverse needs the old bytes
import Base

def bump(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Word.inc(8n, x), bump(rest)}

def mix(xs: List<&2, Word(8n)>, ys: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs ys:
    case Con{x, xt} Con{y, yt}:
      Con{Word.xor(8n, x, y), mix(xt, yt)}
    case _ _:
      Nil{}

def main(+i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  mix(bump(i), List.reverse(&2, Word(8n), i))
