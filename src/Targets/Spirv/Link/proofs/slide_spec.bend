# The steps of Machine/proofs/bulk_spec.bend are Rt.slide
# =======================================================
#
# Slide.turn says which steps a turn of the shader does. A step is there one on the halves of the cells. Here is what a step is on the
# words of Native: the one that Slide.code (Compiler/Runtime/lanes.bend) does in a round.

import Base
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./state.bend as St

# the word w, when the words from to on and before top go down by x
def Down.word(+x: Nat, +to: Nat, +top: Nat, w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.ptr{t, d, +a, o}:
      Nt.Wd.ptr{t, d, Bool.pick(Nat, Nat.is_lt(a, to), a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}
    case w0:
      w0

# ws after n rounds: the words from i on go to j
def Down(n: Nat, +x: Nat, +to: Nat, +top: Nat, +ws: List<&2, Nt.Wd>, +i: Nat, +j: Nat) -> List<&2, Nt.Wd>:
  match n:
    case 0n:
      ws
    case 1n+p:
      Down(p, x, to, top, Nt.Wds.set(ws, j, Down.word(x, to, top, Nt.Mem.get(ws, i))), 1n+i, 1n+j)

# the code finds out for each of the n words from i on whether it is a pointer: none of them stops the machine
def Asks(n: Nat, +ws: List<&2, Nt.Wd>, +i: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2(Sigma<&2, &2, Bool, b => {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, i), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}>, Asks(p, ws, 1n+i))

# the cells of the machine are ws, in q pages with room for the words before top
def Cells(+n: Re.Nums, +ws: List<&2, Nt.Wd>, +m: Mm.Buffers) -> Data:
  St.Words(ws, n, m, 1, 0n)

def Room(+m: Mm.Buffers, +q: Nat, +top: Nat, +ws: List<&2, Nt.Wd>) -> Data:
  K.P2({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, K.P2({N.fits(Nms.n16(), q) == True{} : Bool}, K.P2(Li.Le(top, Q.times2(13n, q)), {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool})))

# all but the d words of the cells from j on is the same
def Else(+m: Mm.Buffers, +m2: Mm.Buffers, +j: Nat, +d: Nat) -> Type:
  @+b: U32 -> @+o: U32 -> @out: {Bool.or(Bool.not(U32.is_eq(b, 1)), Bool.or(Nat.is_lt(U32.to_nat(o), Nat.double(j)), Nat.is_le(Nat.double(Nat.add(d, j)), U32.to_nat(o)))) == True{} : Bool} -> {Me.Read(m2, b, o) == Me.Read(m, b, o) : Maybe<&2, U32>}

# k steps are d rounds: k of them, or all c words that are left
def Slide.means() -> Type:
  @+n: Re.Nums -> @+k: Nat -> @+c: Nat -> @+q: Nat -> @+ws: List<&2, Nt.Wd> -> @+m: Mm.Buffers -> @+i: Nat -> @+j: Nat -> @+to: Nat -> @+top: Nat ->
  @cells: Cells(n, ws, m) -> @room: Room(m, q, top, ws) -> @left: {Nat.add(c, i) == top : Nat} -> @down: Li.Le(j, i) -> @most: Li.Le(Nat.sub(i, j), to) -> @low: Li.Le(to, top) -> @asks: Asks(c, ws, i) ->
    Sigma<&1, &1, Mm.Buffers, +m2 => B.Both({B.Slide.steps(k, B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{m2, Cd.Low8(Nat.add(Nat.min(k, c), i)), Cd.Low8(Nat.add(Nat.min(k, c), j))}} : Maybe<&2, B.Slide>},
      B.Both(Cells(n, Down(Nat.min(k, c), Nat.sub(i, j), to, top, ws, i, j), m2), Else(m, m2, j, Nat.min(k, c))))>
