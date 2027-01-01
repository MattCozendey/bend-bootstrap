# Drive: a frame of the plain code goes on with some value
# ========================================================
#
# K runs a turn, and a frame waits. K may never give it a value, because what runs above it has no end or gets stuck. Goes: then too there is a value with
# which this frame, over those below it, never goes wrong: a type, or a list of types when the frame waits for the arguments of a call.
# This is the text of an OPEN LEMMA. Nothing uses it yet.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/turns.bend as Nu
import ./rel.bend as R

def Fms() -> Data:
  List<&2, Cd.Frame>

# n types and one more
def Types(n: Nat) -> Cd.Val:
  match n:
    case 0n:
      Cd.Val.con{Cd.Val.opq{}, Cd.Val.nil{}}
    case 1n+p:
      Cd.Val.con{Cd.Val.opq{}, Types(p)}

# the value that we give to a frame
type Gift is Data:
  Gift.term{}
  Gift.list{n: Nat}

def Gift.val(g: Gift) -> Cd.Val:
  match g:
    case Gift.term{}:
      Cd.Val.opq{}
    case Gift.list{n}:
      Types(n)

# the run from s never goes wrong
def Never(+kd: List<&2, Cd.Def>, +s: Cd.Step) -> Type:
  @+n: Nat -> {R.Step.is_wrong(Cd.State.run(n, kd, s)) == False{} : Bool}

# THE LEMMA: after n steps of a turn of a session, the frames are top, then f, then rest
def Goes() -> Type:
  @+ds: List<&2, Bk.Def> -> @+js: List<&2, List<&2, Word(8n)>> -> @+k: Maybe<&2, Cd.Val> -> @+w: Nu.Waits(js, k, ds) -> @+i: List<&2, Word(8n)> -> @+n: Nat ->
    @+c: Cd.Code -> @+e: Cd.Val -> @+top: Fms() -> @+f: Cd.Frame -> @+rest: Fms() ->
    @+at: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == Cd.Step.next{Cd.State{c, e, List.append(&2, Cd.Frame, top, Con{f, rest})}} : Cd.Step} ->
      Sigma<Gift, g => Never(Nv.Book.code(ds), Cd.Step.ret(Gift.val(g), Con{f, rest}))>
