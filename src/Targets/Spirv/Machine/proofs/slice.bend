import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./writes.bend as W

# A lane works on its slice
# =========================
#
# Group.slice(c) of ../group.bend on any lane does with the slice of that lane what c does with control. A view v is what c sees: its buffer 0 is the
# slice and ends where the slice ends, and the other buffers are the shared ones. So when c has a meaning on v, it touches no word of control outside of
# the slice, and this needs no premise. A code that asks for the number of the lane is none of these, and none may change the variable with the
# start of the slice.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Buffer.is_known(+b: U32) -> Bool:
  U32.is_eq(b, 0) || (U32.is_eq(b, 1) || (U32.is_eq(b, 2) || U32.is_eq(b, 3)))

def Exp.is_local(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{_}:
      True{}
    case Sh.Exp.at{+b, i}:
      Buffer.is_known(b) && Exp.is_local(i)
    case Sh.Exp.op{_, x, y}:
      Exp.is_local(x) && Exp.is_local(y)
    case Sh.Exp.ones{x}:
      Exp.is_local(x)
    case Sh.Exp.pick{c, x, y}:
      Exp.is_local(c) && (Exp.is_local(x) && Exp.is_local(y))
    case Sh.Exp.lane{}:
      False{}

def Code.is_local(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+v, e, d}:
      Bool.not(U32.is_eq(v, G.Base())) && (Exp.is_local(e) && Code.is_local(d))
    case Sh.Code.put{+b, i, e, d}:
      Buffer.is_known(b) && (Exp.is_local(i) && (Exp.is_local(e) && Code.is_local(d)))
    case Sh.Code.if{t, a, b, d}:
      Exp.is_local(t) && (Code.is_local(a) && (Code.is_local(b) && Code.is_local(d)))
    case Sh.Code.switch{e, cs, d}:
      Exp.is_local(e) && (Code.is_local(cs) && Code.is_local(d))
    case Sh.Code.case{a, cs}:
      Code.is_local(a) && Code.is_local(cs)

# the first n words of the buffer 0 of v are those of bs from the word start on
def Words.same(n: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      K.P2({Me.Read(v, 0, Gr.U(p)) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>}, Words.same(p, v, bs, start))

def Buffer.same(+v: Mm.Buffers, +bs: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(v, b) == Mm.Buffers.at(bs, b) : Maybe<&2, Mm.Buffer>}

def Shared.same(+v: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  K.P2(Buffer.same(v, bs, 1), K.P2(Buffer.same(v, bs, 2), Buffer.same(v, bs, 3)))

# v is what the lane sees whose slice has size words from the word start of control on
def View(+v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat) -> Data:
  K.P2(Words.same(size, v, bs, start), K.P2({W.Size(v, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, Shared.same(v, bs)))

def Based(+vs: List<&2, U32>, +start: U32) -> Data:
  {Me.At(U32, vs, G.Base(), 0) == Some{start} : Maybe<&2, U32>}

# whether the word q of control is in the slice
def Slice.has(+start: U32, +size: Nat, +q: U32) -> Bool:
  U32.is_lt(U32.sub(q, start), Gr.U(size))

def Kept.if(b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      {Me.Read(cs, 0, q) == Me.Read(bs, 0, q) : Maybe<&2, U32>}

# the word q of control is as it was, when it is not in the slice
def Kept(+start: U32, +size: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  Kept.if(Slice.has(start, size, q), bs, cs, q)

# the run r, which starts with the buffers bs, ends with the variables ws and with buffers of which u is the view
def Ends(+r: Maybe<&2, Me.St>, +start: U32, +size: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({r == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, K.P2(View(u, cs, start, size), K.P2(Based(ws, start), Kept(start, size, bs, cs, q))))>

# LEMMA M2: when c takes the view v to u, its slice on the lane l takes the buffers to some whose view is u, with the same variables, and it changes no
# other word of control. n: the lane that c runs on, which it does not ask for
def slice(c: Sh.Code, +l: U32, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32,
  +fits: Yes(N.fits(Nu.n32(), size)), +ok: Yes(Code.is_local(c)), +base: Based(vs, start), +view: View(v, bs, start, size),
  run: {Me.Code.run(c, n, k, i, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}) -> Ends(Me.Code.run(G.Group.slice(c), l, k, i, vs, bs), start, size, bs, ws, u, q):
  ?TODO
