# names for the terms that the proofs of this area write again and again

import Base
import ../../Shader/impl.bend as Im
import ../impl.bend as Im2
import ../../../../Spirv/shared/memory.bend as Me
import ../../../../Shared/f32.bend as F3

def add.bits(a: U32, b: U32) -> Word(32n):
  F3.Float32.add(F3.Float32.bits(a), F3.Float32.bits(b))

def pick.of3(+d: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(d, 26n), d, 26n)

def with_word.bits(b2: Me.Buffer, i: U32, x: U32) -> Me.Buffer:
  Me.Buffer.with_word(b2, i, F3.Float32.bits(x))

def Let.var() -> Im.Code:
  Im2.Let(Im2.Many.var(), Im2.K(1), Im2.End())

def pick.of2(run: U32) -> U32:
  Bool.pick(U32, False{}, 0, run)

