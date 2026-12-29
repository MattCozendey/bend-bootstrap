# an exit in the middle: what comes after it does not run
import Base

def main() -> IO(Unit):
  do IO<Unit>:
    Unit <- IO.print("before")
    Unit <- IO.exit(7)
    IO.print("after")
