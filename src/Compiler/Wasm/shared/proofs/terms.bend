# names for the terms that the proofs of this area write again and again

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sy
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/shared/shared/memory.bend as Me
import ../../../../Shared/shared.bend as Sh

def high.bits(p: Nat, v: Word(Nat.add(8n, Me.Wasm.Bytes.bits(p)))) -> Word(( Me.Wasm.Bytes.bits(p))):
  Sh.Word.high(8n, Me.Wasm.Bytes.bits(p), v)

def at.types(fx: Ex.Wasm.Fixed, x: U32) -> Maybe<&2, (Sy.Wasm.Functype)>:
  Ex.Wasm.at(Sy.Wasm.Functype, Ex.Wasm.Fixed.types(fx), x)

def at.funcs(fx: Ex.Wasm.Fixed, w: U32) -> Maybe<&2, (Sy.Wasm.Func)>:
  Ex.Wasm.at(Sy.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), w)

def num.i64() -> Sy.Wasm.Valtype:
  Sy.Wasm.Valtype.num{Sy.Wasm.Numtype.i64{}}

