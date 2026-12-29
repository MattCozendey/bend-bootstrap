# prints in order, an empty line and text outside of ASCII, also from a loop
import Base

def count(n: Nat, +i: Nat) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      do IO<Unit>:
        Unit <- IO.print("line " ++ Nat.show(i))
        count(p, 1n+i)

def main() -> IO(Unit):
  do IO<Unit>:
    Unit <- IO.print("first")
    Unit <- IO.print("")
    Unit <- IO.print("olá, λ → 世界 🌍")
    Unit <- count(3n, 1n)
    IO.print("last")
