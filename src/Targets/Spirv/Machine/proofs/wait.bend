import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ../group.bend as G
import ./together.bend as T
import ./writes.bend as W
import ./run.bend as R
import ./slice.bend as Sc
import ./slice_view.bend as Sv

# The first module of a program with forks
# ========================================
#
# Wait.shader of ../group.bend is the machine of ../impl.bend, which asks at the end of each eighth dispatch whether the other module is ready. m: the
# buffers of the machine, and w those of Wait.shader. Both make the same dispatches, and the words of control where they differ are none that the
# program reads, and it writes none of them but the word 3, its request. Which words a run touches, together.bend says.

# Words that may differ
# ---------------------

def Words() -> Data:
  List<&2, U32>

def Words.has(hs: Words(), +q: U32) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{h, rest}:
      U32.is_eq(h, q) || Words.has(rest, q)

def Words.less(hs: Words(), +q: U32) -> Words():
  match hs:
    case Nil{}:
      Nil{}
    case Con{+h, +rest}:
      Bool.pick(Words(), U32.is_eq(h, q), Words.less(rest, q), Con{h, Words.less(rest, q)})

# the words of the question: which module comes next; what the program asks for; how many dispatches there were; the two words that are kept, and
# whether it asked
def Asks() -> Words():
  [1, 3, 46, 47, 48, 49]

# those that only the question may write
def Asks.own() -> Words():
  [1, 46, 47, 48, 49]

# what may still differ after a touch: a word that the program writes is the same in both
def Touch.left(t: T.Touch, hs: Words()) -> Words():
  match t:
    case T.Touch{True{}, 0, +i}:
      Words.less(hs, i)
    case _:
      hs

# whether the touch reads no word that may differ, and writes none of the question
def Touch.is_fine(t: T.Touch, hs: Words()) -> Bool:
  match t:
    case T.Touch{False{}, 0, +i}:
      Bool.not(Words.has(hs, i))
    case T.Touch{True{}, 0, +i}:
      Bool.not(Words.has(Asks.own(), i))
    case _:
      True{}

def Touches.left(ts: T.Touches(), hs: Words()) -> Words():
  match ts:
    case Nil{}:
      hs
    case Con{t, rest}:
      Touches.left(rest, Touch.left(t, hs))

# the same of these touches, one after the other
def Touches.are_fine(ts: T.Touches(), +hs: Words()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+t, rest}:
      Touch.is_fine(t, hs) && Touches.are_fine(rest, Touch.left(t, hs))

# The two states
# --------------

def Only(b: Bool, d: Data) -> Data:
  match b:
    case True{}:
      d
    case False{}:
      Unit

# the first n words of control are the same, but for hs
def Words.like(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      K.P2(Only(Bool.not(Words.has(hs, Gr.U(p))), {Me.Read(w, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : Maybe<&2, U32>}), Words.like(p, w, m, hs))

# control has size words in both, which are the same but for hs, and the other buffers are the same
def Like(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words()) -> Data:
  K.P2(Words.like(size, w, m, hs), K.P2({W.Size(w, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, K.P2({W.Size(m, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, Sc.Shared.same(w, m))))

def Has(+w: Mm.Buffers, +i: U32, +x: U32) -> Data:
  {Me.Read(w, 0, i) == Some{x} : Maybe<&2, U32>}

# the word i of w is the word j of m
def Keeps(+w: Mm.Buffers, +i: U32, +m: Mm.Buffers, +j: U32) -> Data:
  {Me.Read(w, 0, i) == Me.Read(m, 0, j) : Maybe<&2, U32>}

# before a dispatch. a: whether the last one asked. Then the host has put its answer in the word 4, and the words 4 and 5 are kept
def Start(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, a: Bool) -> Data:
  match a:
    case False{}:
      K.P2(Like(w, m, size, Asks()), Has(w, G.Wait.asked(), 0))
    case True{}:
      K.P2(Like(w, m, size, Con{4, Con{5, Asks()}}), K.P2(Has(w, G.Wait.asked(), 1), K.P2(Keeps(w, G.Wait.kept(), m, 4), Keeps(w, U32.inc(G.Wait.kept()), m, 5))))

# after a dispatch that asked, before the host: the machine has the status 0, so it goes on; and this one asks for the module 1
def Asked(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat) -> Data:
  K.P2(Like(w, m, size, Con{0, Asks()}), K.P2(Has(m, 0, 0), K.P2(Has(w, 0, 7), K.P2(Has(w, 3, 1),
    K.P2(Has(w, G.Wait.asked(), 1), K.P2(Keeps(w, G.Wait.kept(), m, 4), Keeps(w, U32.inc(G.Wait.kept()), m, 5)))))))

# whether it asks: s is the status, r the next module, wide whether control has a slice for each lane, and c how many dispatches there were
def Is.asking(s: U32, r: U32, wide: U32, c: U32) -> Bool:
  U32.is_ne(U32.and(U32.and(Me.Bit(U32.is_eq(s, 0)), Me.Bit(U32.is_eq(r, 0))), U32.and(wide, Me.Bit(U32.is_eq(U32.and(c, 7), 0)))), 0)

def Ends.if(b: Bool, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words()) -> Data:
  match b:
    case True{}:
      Asked(w, m, size)
    case False{}:
      K.P2(Like(w, m, size, hs), Has(w, G.Wait.asked(), 0))

# after a dispatch with the touches ts of the machine: w0 are the buffers before it. A word that it wrote is the same in both, so a request of the program is
def Ends(+w0: Mm.Buffers, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +ts: T.Touches()) -> Data:
  Sigma<&2, &2, U32, c => Sigma<&2, &2, U32, s => Sigma<&2, &2, U32, r => Sigma<&2, &2, U32, wide =>
    K.P2(Has(w0, G.Wait.count(), c), K.P2(Has(w, G.Wait.count(), U32.add(c, 1)), K.P2(Has(m, 0, s), K.P2(Has(w, 1, r), K.P2(Has(m, G.Wait.wide(), wide),
      Ends.if(Is.asking(s, r, wide, U32.add(c, 1)), w, m, size, Con{G.Wait.count(), Touches.left(ts, Asks())})))))))>>>>

# the touches of the machine on the lane 0 in a dispatch whose loop ends in k turns at most
def Touched(+k: Nat, +m: Mm.Buffers) -> T.Touches():
  T.Shader.touches(Ma.Machine.shader(), k, 0, m)

# LEMMA B1: when a dispatch of the machine ends, and touches no word of the question but to write its request, one of Wait.shader ends with the same variables and like it
def wait(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +a: Bool, +vs: List<&2, U32>, +m2: Mm.Buffers, +fits: Sc.Yes(N.fits(Nu.n30(), size)), +room: {Nat.is_le(64n, size) == True{} : Bool}, +start: Start(w, m, size, a),
  +fine: Sc.Yes(Touches.are_fine(Touched(k, m), Asks())), run: {S.Shader.run(Ma.Machine.shader(), k, 0, m) == Some{Me.St{vs, m2}} : R.End()}) ->
  Sigma<&2, &2, Mm.Buffers, w2 => K.P2({S.Shader.run(G.Wait.shader(), k, 0, w) == Some{Me.St{vs, w2}} : R.End()}, Ends(w, w2, m2, size, Touched(k, m)))>:
  ?TODO
