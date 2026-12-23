# an accumulator reverse, 9 times: a tail loop that moves the cells of one list to another
import Base

def rev(xs: List<&2, Word(8n)>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev(rest, Con{x, acc})

def turns(n: Nat, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      xs
    case 1n+p:
      turns(p, rev(xs, Nil{}))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  turns(9n, i)
