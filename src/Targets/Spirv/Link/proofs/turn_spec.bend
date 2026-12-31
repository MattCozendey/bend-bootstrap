# A turn of Scan.bulk is some steps of Rt.scan
# ============================================
#
# Gr.Scan.bulk (../../Machine/group.bend) does up to four steps of Compiler/Runtime/proofs/scan_steps.bend in a turn. Of a cell of more
# than 8 words it copies 8 in the turn that moves the cell, and 8 more in each turn after it. Then the cells are behind the steps by these words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./scan_spec.bend as Sp

# what the shader keeps between turns: the words ws of the cells, the end of the old space, the local, whether the last word comes next, and the
# k words from a on that are still to copy to c
type Kept is Data:
  Kept{ws: List<&2, Nt.Wd>, top: Nat, x: Nat, last: Bool, k: Nat, a: Nat, c: Nat}

# where Rt.scan is
def Kept.pass(s: Kept) -> S.Pass:
  match s:
    case Kept{+ws, top, x, last, +k, +a, +c}:
      S.Pass{Cp.Copied(k, ws, a, c), top, x, last}

def Kept.words(s: Kept) -> S.Ws():
  match s:
    case Kept{ws, _, _, _, _, _, _}:
      ws

def Kept.left(s: Kept) -> Nat:
  match s:
    case Kept{_, _, _, _, k, _, _}:
      k

# the words of control that a turn reads and may write: the local 0 of the frame fp, Reg.top, and four words of the slice of the lane, from rel on
def Local(+fp: U32) -> U32:
  B.Local(fp, 0)

def Follow(+rel: U32) -> U32:
  U32.add(rel, Gr.At.follow())

def Many(+rel: U32) -> U32:
  U32.add(rel, Gr.At.copy())

def From(+rel: U32) -> U32:
  U32.add(rel, U32.add(Gr.At.copy(), 1))

def Into(+rel: U32) -> U32:
  U32.add(rel, U32.add(Gr.At.copy(), 2))

def Writes(+fp: U32, +rel: U32) -> List<&2, U32>:
  [Local(fp), 24, Follow(rel), Many(rel), From(rel), Into(rel)]

def Among(xs: List<&2, U32>, +i: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(U32.is_eq(i, x), Among(rest, i))

def Differ(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +rest}:
      Bool.and(Bool.not(Among(rest, x)), Differ(rest))

def Holds(+m: Mm.Buffers, +i: U32, +x: U32) -> Data:
  {Me.Read(m, 0, i) == Some{x} : Maybe<&2, U32>}

# control says so
def Control(+m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, s: Kept) -> Data:
  match s:
    case Kept{_, +top, +x, +last, +k, +a, +c}:
      K.P2(K.P2(Holds(m, 20, Cd.Low8(lo)), Holds(m, 22, Cd.Low8(hi))), K.P2(K.P2(Holds(m, 24, Cd.Low8(top)), Holds(m, Local(fp), Cd.Low8(x))), K.P2(K.P2(Holds(m, Follow(rel), Me.Bit(last)), Holds(m, Many(rel), U32.from_nat(k))),
        Sigma<&2, &2, U32, +y => Sigma<&2, &2, U32, +z => K.P2(K.P2(Holds(m, From(rel), y), Holds(m, Into(rel), z)), S.If(Nat.is_lt(0n, k), K.P2({y == Cd.Low8(a) : U32}, {z == Cd.Low8(c) : U32})))>>)))

# the words that are still to copy: the rest of a cell between lo and hi, to the end of the old space
def Rest(+lo: Nat, +hi: Nat, +base: Nat, s: Kept) -> Data:
  match s:
    case Kept{_, +top, _, _, +k, +a, +c}:
      S.If(Nat.is_lt(0n, k), K.P2(K.P2(Li.Le(lo, a), Li.Le(Nat.add(k, a), hi)), K.P2(Li.Le(base, c), {Nat.add(k, c) == top : Nat})))

# all words of the buffers are the same but for the cells that Rt.scan may write, and for Writes
def Else(+m: Mm.Buffers, +m2: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat) -> Type:
  @+b: U32 -> @+o: U32 -> @out: Either<&2, &2, {U32.is_eq(b, 1) == False{} : Bool}, K.P2(Sp.Off(o, lo, hi), Sp.Off(o, base, end))> -> @ctl: {Bool.and(U32.is_eq(b, 0), Among(Writes(fp, rel), o)) == False{} : Bool} ->
    {Me.Read(m2, b, o) == Me.Read(m, b, o) : Maybe<&2, U32>}

# a turn does something: a step, or some of the words that are still to copy; or the scan is over, and the function goes on
def Works(+ws: List<&2, U32>, +pc: U32, +d: Nat, +s: Kept, +s2: Kept) -> Data:
  Either<&2, &2, K.P2(Li.Le(1n, d), {S.Pass.more(Kept.pass(s)) == True{} : Bool}), Either<&2, &2, Li.Le(1n+Kept.left(s2), Kept.left(s)), K.P2({S.Pass.more(Kept.pass(s)) == False{} : Bool}, B.V(ws, Ma.Next(), U32.add(pc, 4)))>>

# the next instruction: this one again, or the first one of the function, when it has nothing to do any more
def Goes(+ws: List<&2, U32>, +pc: U32, +s2: Kept) -> Data:
  Either<&2, &2, B.V(ws, Ma.Next(), pc), K.P2(B.V(ws, Ma.Next(), U32.add(pc, 4)), K.P2({Kept.left(s2) == 0n : Nat}, {S.Pass.more(Kept.pass(s2)) == False{} : Bool}))>

# where a turn ends: d steps on
def Ends(+n: Re.Nums, +q: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Kept, +ws: List<&2, U32>, +m2: Mm.Buffers, +d: Nat, +s2: Kept) -> Type:
  B.Both({R.Run(Gr.Scan.bulk(), 0, 0, vs, m) == Some{Me.St{ws, m2}} : R.End()}, B.Both({S.Pass.steps(d, Kept.pass(s), lo, hi) == Kept.pass(s2) : S.Pass},
    B.Both(K.P2(K.P2(Sp.Good(n, q, Kept.words(s2), m2), Control(m2, fp, rel, lo, hi, s2)), K.P2(K.P2(Rest(lo, hi, base, s2), Sp.Inv(Kept.pass(s2), base, end)), K.P2(Goes(ws, pc, s2), K.P2(Works(ws, pc, d, s, s2), {B.Scan.rest(ws) == B.Scan.rest(vs) : List<&2, U32>})))),
      Else(m, m2, fp, rel, lo, hi, base, end))))

# base: the first word that the scan looks at. In the first turn of a scan the slice has to say 0 for Follow and for Many
def Turn() -> Type:
  @+n: Re.Nums -> @+q: Nat -> @+vs: List<&2, U32> -> @+m: Mm.Buffers -> @+fp: U32 -> @+rel: U32 -> @+pc: U32 -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+s: Kept ->
  @vars: K.P2(B.V(vs, Ma.Fp(), fp), K.P2(B.V(vs, Gr.Rel(), rel), B.V(vs, Ma.Pc(), pc))) -> @size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool} -> @differ: {Differ(Con{20, Con{22, Writes(fp, rel)}}) == True{} : Bool} ->
  @good: Sp.Good(n, q, Kept.words(s), m) -> @fq: {N.fits(Nms.n16(), q) == True{} : Bool} -> @room: Li.Le(end, Q.times2(13n, q)) -> @ord: Li.Le(lo, hi) -> @high: Li.Le(hi, base) -> @low: Li.Le(base, end) ->
  @control: Control(m, fp, rel, lo, hi, s) -> @rest: Rest(lo, hi, base, s) -> @inv: Sp.Inv(Kept.pass(s), base, end) -> @fine: S.Fine(4n, Kept.pass(s), lo, hi, end) ->
    Sigma<&1, &1, List<&2, U32>, +ws => Sigma<&1, &1, Mm.Buffers, +m2 => Sigma<&1, &1, Nat, +d => Sigma<&1, &1, Kept, +s2 => Ends(n, q, vs, m, fp, rel, pc, lo, hi, base, end, s, ws, m2, d, s2)>>>>
