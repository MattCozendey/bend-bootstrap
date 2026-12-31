# The steps of Machine/proofs/bulk_spec.bend are Rt.scan
# =======================================================
#
# Scan.turn says which steps a turn of the shader does. A step is there one on the halves of the cells. Here: it is a step on the words
# of Native (Compiler/Runtime/proofs/scan_steps.bend), which the code of Rt.scan, follow, move and copy does.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./slide_spec.bend as Ss

# the cells of the machine are ws, in q pages
def Good(+n: Re.Nums, +q: Nat, +ws: S.Ws(), +m: Mm.Buffers) -> Data:
  K.P2(Ss.Cells(n, ws, m), K.P2({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool}))

# the state of the shader with the cells m where the words are in s
def Half(s: S.Pass, +m: Mm.Buffers) -> B.Scan:
  match s:
    case S.Pass{_, top, x, last}:
      B.Scan{m, Cd.Low8(top), Cd.Low8(x), last}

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

def Scan.means() -> Type:
  @+n: Re.Nums -> @+k: Nat -> @+q: Nat -> @+s: S.Pass -> @+m: Mm.Buffers -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat ->
  @good: Good(n, q, S.Pass.words(s), m) -> @fq: {N.fits(Nms.n16(), q) == True{} : Bool} -> @room: Li.Le(end, Q.times2(13n, q)) -> @high: Li.Le(hi, end) -> @ord: Li.Le(lo, hi) -> @inv: Inv(s, base, end) -> @fine: S.Fine(k, s, lo, hi, end) ->
    Sigma<&1, &1, Mm.Buffers, +m2 => B.Both({B.Scan.steps(k, Half(s, m), Cd.Low8(lo), Cd.Low8(hi)) == Some{Half(S.Pass.steps(k, s, lo, hi), m2)} : Maybe<&2, B.Scan>},
      B.Both(K.P2(Good(n, q, S.Pass.words(S.Pass.steps(k, s, lo, hi)), m2), Inv(S.Pass.steps(k, s, lo, hi), base, end)), Else(m, m2, lo, hi, base, end)))>
