# The cells of the shader and the words of a scan
# ===============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./rel.bend as Re
import ./slide_spec.bend as Ss

# the cells of the machine are ws, in q pages
def Good(+n: Re.Nums, +q: Nat, +ws: S.Ws(), +m: Mm.Buffers) -> Data:
  K.P2(Ss.Cells(n, ws, m), K.P2({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool}))

# the word o of a buffer is before the cell lo, or from the cell hi on
def Off(+o: U32, +lo: Nat, +hi: Nat) -> Data:
  Either<&2, &2, Li.Le(1n+U32.to_nat(o), Nat.double(lo)), Li.Le(Nat.double(hi), U32.to_nat(o))>

# only the cells from lo to hi, where cells move from, and those from base to end change
def Else(+m: Mm.Buffers, +m2: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat) -> Type:
  @+b: U32 -> @+o: U32 -> @out: Either<&2, &2, {U32.is_eq(b, 1) == False{} : Bool}, K.P2(Off(o, lo, hi), Off(o, base, end))> -> {Me.Read(m2, b, o) == Me.Read(m, b, o) : Maybe<&2, U32>}

# base: no cell before it is looked at. The old space ends at top, and its last word comes next only when there is one
def Inv(s: S.Pass, +base: Nat, +end: Nat) -> Data:
  match s:
    case S.Pass{_, +top, +x, last}:
      K.P2(K.P2(Li.Le(base, x), Li.Le(x, top)), K.P2(Li.Le(top, end), S.If(last, Li.Le(1n+base, top))))
