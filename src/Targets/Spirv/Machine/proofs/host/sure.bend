import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../together.bend as T
import ../may.bend as My
import ../may_answer.bend as An
import ./model.bend as M

# Steps that touch only the words of control that they may touch
# ==============================================================
#
# As Step and Steps of ./model.bend, but a turn that touches another word (../may.bend) has no next state. What is shown of these steps holds for those (free), and each
# turn of theirs is fine (may).

# When a turn may read the answer of the host, the words 4 and 5: as the first one of its dispatch, where Next is still 0; or while the program has said no request yet. The code of the start reads the answer more than
# once. So behind a request each such read comes right after a dispatch began: in a run with many lanes other words stand there later (Owner.end of ../../group.bend)
def is.none(qs: M.Bytes()) -> Bool:
  match qs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def Early(+vs: List<&2, U32>, r: M.Rest) -> Bool:
  U32.is_eq(Maybe.default(&2, U32, Me.At(U32, vs, Ma.Next(), 0), 1), 0) || is.none(M.Rest.reqs(r))

def Turn.touches(+vs: List<&2, U32>, +m: Mm.Buffers) -> T.Touches():
  T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m)

def Turn.two(+vs: List<&2, U32>) -> U32:
  Maybe.default(&2, U32, Me.At(U32, vs, Ma.Two(), 0), 0)

# the turn from the variables vs on
def Turn.may(+vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest) -> Bool:
  An.Touches.may(Turn.two(vs), Turn.touches(vs, m)) && (My.Touches.may(Turn.two(vs), Turn.touches(vs, m)) || Early(vs, r))

def touches(+vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest, h: {Turn.may(vs, m, r) == True{} : Bool}) -> {An.Touches.may(Turn.two(vs), Turn.touches(vs, m)) == True{} : Bool}:
  K.and.l(An.Touches.may(Turn.two(vs), Turn.touches(vs, m)), My.Touches.may(Turn.two(vs), Turn.touches(vs, m)) || Early(vs, r), h)

def Turn.if(ok: Bool, c: M.Cfg) -> M.Cfg:
  match ok:
    case True{}:
      c
    case False{}:
      M.Cfg.bad{}

def Step.on(run: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, b: Nat, +r: M.Rest, most: U32) -> M.Cfg:
  match run:
    case Some{0}:
      M.Over(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), r, most)
    case Some{_}:
      Turn.if(Turn.may(vs, m, r), M.Turn(b, vs, m, r))
    case None{}:
      M.Cfg.bad{}

def Step(c: M.Cfg, most: U32) -> M.Cfg:
  match c:
    case M.Cfg.on{+vs, +m, b, r}:
      Step.on(Me.At(U32, vs, 0, 0), vs, m, b, r, most)
    case c0:
      c0

def Steps(k: Nat, c: M.Cfg, +most: U32) -> M.Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Steps(p, Step(c, most), most)
