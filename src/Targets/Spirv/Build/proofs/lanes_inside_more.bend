# What is asked of a turn of the walk, besides what the track says of it
# ======================================================================
#
# A lane is in its call, and sees what the walk from this call has: its own view of the buffers is that of the walk, with the words that it noted (ns). So that the lane makes the turn of the walk, the turn has More: a) it touches none of the noted words. b) A helper stores nothing in the first word of the
# memory (Firsts of ./lanes_inside_owned.bend). c) At a jump with a value that is a frame, the lane loads the flags of this frame before the jump. So they are a word that the turn may load, and none that is noted. d) After an instruction that makes a frame, the lane loads its flags too: the same is asked. e) The words of
# control with the names of ./lanes_inside_slice.bend stay as they are in a helper. f) A turn that leaves no status stores no word of control before the word 16.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/may_memory.bend as Mo
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_own_view.bend as O
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_owned.bend as Ow

def Vs() -> Data:
  List<&2, U32>

# A word that a lane looks at
# ---------------------------

# the code that only loads what e says
def Look(e: Sh.Exp) -> Sh.Code:
  Ma.Let(Ma.W(), e, Ma.End())

def Looked(+e: Sh.Exp, +vs: Vs(), +w: Mm.Buffers) -> T.Touches():
  T.Code.touches(Look(e), 0, 0, 0, vs, w)

# e has a value, and its loads are as those of the turn
def Reaches(+q: Ck.Rule, +ns: O.Ps(), +e: Sh.Exp, +vs: Vs(), +w: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(U32, x => R.Is(e, vs, w, x)), Gc.And(Mo.Yes(Mo.Touches.may(q, Looked(e, vs, w))), O.Frees(ns, Looked(e, vs, w))))

# c: a jump with the value il, ih
# -------------------------------

def Framed(+q: Ck.Rule, +ns: O.Ps(), +il: U32, +ih: U32, +xs: Vs(), +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, h => Gc.And(S.Vars.has(xs, ih, h), Gt.Only(J.Jump.is_frame(h), Reaches(q, ns, G.Flags(Ma.V(il)), xs, w))))

# k: the number of the operation, xs: the variables after the operands
def Frames(+q: Ck.Rule, +ns: O.Ps(), m: Gt.Mid, +w: Mm.Buffers) -> Data:
  match m:
    case Gt.Mid{+k, +xs, _, _, _}:
      Gc.And(Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{})), Framed(q, ns, Ma.XL(), Ma.XHi(), xs, w)),
        Gc.And(Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{})), Framed(q, ns, Ma.YL(), Ma.YHi(), xs, w)), Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{})), Framed(q, ns, Ma.YL(), Ma.YHi(), xs, w))))

# d: a new frame
# --------------

def New() -> Sh.Exp:
  Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(Ma.Op.number(Ma.Op.new{}))), G.IsFrame(Ma.V(Ma.RH())))

def Fork(+q: Ck.Rule, +ns: O.Ps(), +ws: Vs(), +u: Mm.Buffers) -> Data:
  Gc.Alt(R.Is(New(), ws, u, 0), Reaches(q, ns, G.Flags(Ma.V(Ma.RL())), ws, u))

# e and f: the words of control
# -----------------------------

def Stays(l: Nat, +two: Nat, +w: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Is.Sames(Is.Named(), 0n, two, w, u)

def High.one(t: T.Touch) -> Data:
  match t:
    case T.Touch{True{}, +b, +i}:
      Gc.Alt({U32.is_eq(b, 0) == False{} : Bool}, Gc.Le(16n, U32.to_nat(i)))
    case T.Touch{False{}, _, _}:
      Unit

def High.all(ts: T.Touches()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      Gc.And(High.one(t), High.all(rest))

def High(+u: Mm.Buffers, +ts: T.Touches()) -> Data:
  Gc.Alt(Hp.Ex(U32, n => Gc.And(S.Control.is(u, 0, n), {U32.is_eq(n, 0) == False{} : Bool})), High.all(ts))

# Together
# --------

# the turn of the machine from the variables vs and the buffers w to ws and u. q: the rule of the lane, ns: the words that it noted
def More(+l: Nat, +two: Nat, +q: Ck.Rule, +ns: O.Ps(), +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  +ts = Be.Touched(vs, w)
  Gc.And(Gc.And(O.Frees(ns, ts), Ow.Firsts(l, ts)), Gc.And(Gc.And(Hp.Ex(Gt.Mid, m => Gc.And(Gt.Mid.is(vs, w, m), Frames(q, ns, m, w))), Fork(q, ns, ws, u)), Gc.And(Stays(l, two, w, u), High(u, ts))))
