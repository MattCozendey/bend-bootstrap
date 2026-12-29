# a death in the middle: its message goes to stderr
import Base

def main() -> IO(Unit):
  do IO<Unit>:
    Unit <- IO.print("before")
    Unit <- IO.die(Unit, 3, "it died: não é possível")
    IO.print("after")
