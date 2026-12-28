# Array.atomic under IO: an operation gives the array and the value that was there before
import Base

def show(r: Array<U32> & U32) -> IO(Unit):
  (_, x) = r
  IO.print(U32.show(x))

def twice(r: Array<U32> & U32) -> IO(Unit):
  (a, x) = r
  do IO<Unit>:
    Unit <- IO.print(U32.show(x))
    show(Array.atomic.max(a, 1, 40))

def main() -> IO(Unit):
  twice(Array.atomic.add(Array.new(U32, 2n, 35), 1, 7))
