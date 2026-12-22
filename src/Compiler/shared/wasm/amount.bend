# Facts about Wasm: shifts by a number, and signs
# ===============================================
#
# A shift of 64 bits looks at the low 6 bits of the word that says by how much,
# one of 32 bits at the low 5. The sign of a number of 64 bits is that of its
# high half.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/num/int.bend as In
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./shift.bend as Sh
import ./num.bend as N
import ./numop.bend as Q
import ./fixed.bend as Fx

# The amount
# ----------

# the low 6 bits
def Six(m: Nat, w: Word(m)) -> Word(6n):
  match m w:
    case 0n WNil{}:
      Word.zero(6n)
    case 1n+p WCon{b, t}:
      WCon{b, Sd.Word.low(5n, 1n, Six(p, t))}

# the value of the bits x, then the 6 bits w, less 64 when it is 64 or more
def six.step(x: Bool, w: Word(6n)) -> {In.Int.mod_width.step(64n, Q.bit(x, N.to(6n, w))) == N.to(6n, WCon{x, Sd.Word.low(5n, 1n, w)}) : Nat}:
  match x w:
    case False{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case False{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}:
      {==}
    case True{} WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}}}}:
      {==}

def six.go(m: Nat, w: Word(m)) -> {In.Int.mod_width.go(64n, m, w) == N.to(6n, Six(m, w)) : Nat}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Nat, In.Int.mod_width.go(64n, p, t), N.to(6n, Six(p, t)), six.go(p, t)) : {In.Int.mod_width.step(64n, Nat.double(_)) == N.to(6n, WCon{False{}, Sd.Word.low(5n, 1n, Six(p, t))}) : Nat}
      six.step(False{}, Six(p, t))
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Nat, In.Int.mod_width.go(64n, p, t), N.to(6n, Six(p, t)), six.go(p, t)) : {In.Int.mod_width.step(64n, 1n+Nat.double(_)) == N.to(6n, WCon{True{}, Sd.Word.low(5n, 1n, Six(p, t))}) : Nat}
      six.step(True{}, Six(p, t))

def six.low(h: U32, l: U32) -> {Six(64n, H.W64(h, l)) == Six(64n, H.W64(0, l)) : Word(6n)}:
  match h l:
    case U32{_} U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}:
      {==}

# the high half does not matter
def amount.low(+h: U32, +l: U32) -> {In.Int.mod_width(64n, H.W64(h, l)) == In.Int.mod_width(64n, H.W64(0, l)) : Nat}:
  %Equal.sym(Nat, In.Int.mod_width(64n, H.W64(h, l)), N.to(6n, Six(64n, H.W64(h, l))), six.go(64n, H.W64(h, l))) : {_ == In.Int.mod_width(64n, H.W64(0, l)) : Nat}
  %Equal.sym(Nat, In.Int.mod_width(64n, H.W64(0, l)), N.to(6n, Six(64n, H.W64(0, l))), six.go(64n, H.W64(0, l))) : {N.to(6n, Six(64n, H.W64(h, l))) == _ : Nat}
  Equal.cong(Word(6n), Nat, w => N.to(6n, w), Six(64n, H.W64(h, l)), Six(64n, H.W64(0, l)), six.low(h, l))

# by a number k < 64 in the low half
def amount(+h: U32, +k: Nat, +g: {Nat.is_lt(k, 64n) == True{} : Bool}, +f: {N.fits(32n, k) == True{} : Bool}) -> {In.Int.mod_width(64n, H.W64(h, U32.from_nat(k))) == k : Nat}:
  Equal.trans(Nat, In.Int.mod_width(64n, H.W64(h, U32.from_nat(k))), In.Int.mod_width(64n, H.W64(0, U32.from_nat(k))), k, amount.low(h, U32.from_nat(k)),
    (%Equal.sym(Word(64n), H.W64(0, U32.from_nat(k)), N.from(64n, k), Q.wide(k, f)) : {In.Int.mod_width(64n, _) == k : Nat};
     Q.amount(k, g, N.fits.more(32n, 32n, k, f))
     : {In.Int.mod_width(64n, H.W64(0, U32.from_nat(k))) == k : Nat}))

# of a shift of 32 bits, by a constant
def amount32(n: Nat, h: {Nat.is_lt(n, 32n) == True{} : Bool}) -> {U32.to_nat(U32.and(U32.from_nat(n), 31)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n++p:
      K.lt.zero({U32.to_nat(U32.and(U32.from_nat(32n+p), 31)) == 32n+p : Nat}, p, h)

# The low half of a shift
# -----------------------

def low.put(n: Nat, -m: Nat, c: Bool, w: Word(Nat.add(n, m))) -> {Sd.Word.low(n, m, Word.shl.put(Nat.add(n, m), c, w)) == Word.shl.put(n, c, Sd.Word.low(n, m, w)) : Word(n)}:
  match n w:
    case 0n _:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con.eq(p, c, Sd.Word.low(p, m, Word.shl.put(Nat.add(p, m), b, t)), Word.shl.put(p, b, Sd.Word.low(p, m, t)), low.put(p, m, b, t))

def low.shl(+w: Word(64n)) -> {H.lo(Word.shl(64n, w)) == U32.shl(H.lo(w)) : U32}:
  %Equal.sym(Word(64n), Word.shl(64n, w), Word.shl.put(64n, False{}, w), Q.shl.put(64n, w)) : {H.lo(_) == U32.shl(H.lo(w)) : U32}
  %Equal.sym(Word(32n), Word.shl(32n, Sd.Word.low(32n, 32n, w)), Word.shl.put(32n, False{}, Sd.Word.low(32n, 32n, w)), Q.shl.put(32n, Sd.Word.low(32n, 32n, w))) : {H.lo(Word.shl.put(64n, False{}, w)) == U32{_} : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, Sd.Word.low(32n, 32n, Word.shl.put(64n, False{}, w)), Word.shl.put(32n, False{}, Sd.Word.low(32n, 32n, w)), low.put(32n, 32n, False{}, w))

# left by k bits
def shl.low(k: Nat, +w: Word(64n)) -> {H.lo(Sd.Word.shl_by(64n, k, w)) == U32.shln(H.lo(w), k) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Sh.shln.shl(p, H.lo(w)) : {H.lo(Sd.Word.shl_by(64n, p, Word.shl(64n, w))) == _ : U32}
      %low.shl(w) : {H.lo(Sd.Word.shl_by(64n, p, Word.shl(64n, w))) == U32.shln(_, p) : U32}
      shl.low(p, Word.shl(64n, w))

# 32 bits and more leave nothing of 32
def shln.big(+l: U32, +j: Nat) -> {U32.shln(l, Nat.add(32n, j)) == 0 : U32}:
  +w = H.W64(0, l)
  %H.lo.of(0, l) : {U32.shln(_, Nat.add(32n, j)) == 0 : U32}
  %shl.low(Nat.add(32n, j), w) : {_ == 0 : U32}
  %Equal.sym(Word(64n), Sd.Word.shl_by(64n, Nat.add(32n, j), w), H.W64(U32.shln(l, j), 0), Sh.shl(j, 0, l)) : {H.lo(_) == 0 : U32}
  H.lo.of(U32.shln(l, j), 0)

def shrn.zero(j: Nat) -> {U32.shrn(0, j) == 0 : U32}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, u => U32.shr(u), U32.shrn(0, p), 0, shrn.zero(p))

def shrn.big(+l: U32, +j: Nat) -> {U32.shrn(l, Nat.add(32n, j)) == 0 : U32}:
  Equal.trans(U32, U32.shrn(l, Nat.add(32n, j)), U32.shrn(0, j), 0,
    K.p2.snd({0 == 0 : U32}, {U32.shrn(l, Nat.add(32n, j)) == U32.shrn(0, j) : U32}, H.inj(0, U32.shrn(l, Nat.add(32n, j)), 0, U32.shrn(0, j),
      Equal.trans(Word(64n), H.W64(0, U32.shrn(l, Nat.add(32n, j))), Sd.Word.shr_by(64n, Nat.add(32n, j), H.W64(0, l)), H.W64(0, U32.shrn(0, j)),
        Equal.sym(Word(64n), Sd.Word.shr_by(64n, Nat.add(32n, j), H.W64(0, l)), H.W64(0, U32.shrn(l, Nat.add(32n, j))), Sh.shr.lo(Nat.add(32n, j), l)), Sh.shr(j, 0, l)))),
    shrn.zero(j))

# Signs
# -----

def msb.tail(q: Nat, -b: Bool, t: Word(1n+q)) -> {Sd.Word.msb(2n+q, WCon{b, t}) == Sd.Word.msb(1n+q, t) : Bool}:
  match t:
    case WCon{_, _}:
      {==}

def msb.go.flip(p: Nat, b: Bool, t: Word(p)) -> {Sd.Word.msb(1n+p, Word.xor(1n+p, WCon{b, t}, Sd.Word.top(1n+p))) == Bool.not(Sd.Word.msb(1n+p, WCon{b, t})) : Bool}:
  match p b t:
    case 0n True{} WNil{}:
      {==}
    case 0n False{} WNil{}:
      {==}
    case 1n++q +b0 WCon{+c, +u}:
      Equal.trans(Bool, Sd.Word.msb(2n+q, WCon{Bool.xor(b0, False{}), Word.xor(1n+q, WCon{c, u}, Sd.Word.top(1n+q))}), Sd.Word.msb(1n+q, Word.xor(1n+q, WCon{c, u}, Sd.Word.top(1n+q))), Bool.not(Sd.Word.msb(1n+q, WCon{c, u})),
        msb.tail(q, Bool.xor(b0, False{}), Word.xor(1n+q, WCon{c, u}, Sd.Word.top(1n+q))), msb.go.flip(q, c, u))

def sign.flip(u: U32) -> {H.sign(U32.xor(u, 2147483648)) == Bool.not(H.sign(u)) : Bool}:
  match u:
    case U32{WCon{b, t}}:
      msb.go.flip(31n, b, t)

# a number of 64 bits is not negative
def is_ge.zero(+h: U32, +l: U32) -> {In.Int.is_ge_s(64n, H.W64(h, l), H.W64(0, 0)) == Bool.not(H.sign(h)) : Bool}:
  %Equal.sym(Word(64n), Word.xor(64n, H.W64(h, l), H.W64(2147483648, 0)), H.W64(U32.xor(h, 2147483648), U32.xor(l, 0)), H.xor(h, l, 2147483648, 0)) :
    {Cmp.is_ge(Word.cmp(64n, _, H.W64(2147483648, 0))) == Bool.not(H.sign(h)) : Bool}
  %Equal.sym(Bool, In.Int.is_ge_u(64n, H.W64(U32.xor(h, 2147483648), U32.xor(l, 0)), H.W64(2147483648, 0)), U32.is_ge(U32.xor(h, 2147483648), 2147483648), H.is_ge.hi(U32.xor(h, 2147483648), U32.xor(l, 0), 2147483648)) :
    {_ == Bool.not(H.sign(h)) : Bool}
  %Fx.sign.ge(U32.xor(h, 2147483648)) : {_ == Bool.not(H.sign(h)) : Bool}
  sign.flip(h)

def less.same(n: Nat, w: Word(n), k: Bool) -> {Word.adc(n, w, w, True{}, k) == Bool.pick(Word(n), k, Word.zero(n), W.ones(n)) : Word(n)}:
  match n w k:
    case 0n WNil{} True{}:
      {==}
    case 0n WNil{} False{}:
      {==}
    case 1n++p WCon{True{}, +t} True{}:
      W.con.eq(p, False{}, Word.adc(p, t, t, True{}, True{}), Word.zero(p), less.same(p, t, True{}))
    case 1n++p WCon{False{}, +t} True{}:
      W.con.eq(p, False{}, Word.adc(p, t, t, True{}, True{}), Word.zero(p), less.same(p, t, True{}))
    case 1n++p WCon{True{}, +t} False{}:
      W.con.eq(p, True{}, Word.adc(p, t, t, True{}, False{}), W.ones(p), less.same(p, t, False{}))
    case 1n++p WCon{False{}, +t} False{}:
      W.con.eq(p, True{}, Word.adc(p, t, t, True{}, False{}), W.ones(p), less.same(p, t, False{}))

# the high half of a difference of two words of the same kind
def minus.same(h: U32, k: Bool) -> {H.minus(h, h, k) == Bool.pick(U32, k, 0, 4294967295) : U32}:
  match h k:
    case U32{+w} True{}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.adc(32n, w, w, True{}, True{}), Word.zero(32n), less.same(32n, w, True{}))
    case U32{+w} False{}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.adc(32n, w, w, True{}, False{}), W.ones(32n), less.same(32n, w, False{}))
