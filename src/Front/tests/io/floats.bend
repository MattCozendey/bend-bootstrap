# F32 under IO: the bits of results, a comparison and a conversion
import Base

def half(x: F32) -> F32:
  F32.div(x, 2.0)

def main() -> IO(Unit):
  do IO<Unit>:
    Unit <- IO.print(U32.show(F32.bits(F32.add(0.1, 0.2))))
    Unit <- IO.print(U32.show(F32.to_u32(F32.sqrt(F32.mul(12.0, half(24.0))))))
    IO.print(Bool.show(F32.is_lt(half(1.0), F32.sub(1.0, 0.25))))
