import Base

def fib(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n:
      1n
    case 2n+(+p):
      Nat.add(fib(p), fib(1n+p))

def out(n: Nat, p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+_:
      p

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  out(fib(List.length(&2, Word(8n), p)), p)
