import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../together.bend as T
import ../may.bend as My
import ./model.bend as M

# Steps that touch only the words of control that they may touch
# ==============================================================
#
# As Step and Steps of ./model.bend, but a turn that touches another word (../may.bend) has no next state. What is shown of these steps holds for those (free), and each
# turn of theirs is fine (may).

# the turn from the variables vs on
def Turn.may(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  My.Touches.may(Maybe.default(&2, U32, Me.At(U32, vs, Ma.Two(), 0), 0), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m))

def Turn.if(ok: Bool, c: M.Cfg) -> M.Cfg:
  match ok:
    case True{}:
      c
    case False{}:
      M.Cfg.bad{}

def Step.on(run: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, b: Nat, r: M.Rest, most: U32) -> M.Cfg:
  match run:
    case Some{0}:
      M.Over(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), r, most)
    case Some{_}:
      Turn.if(Turn.may(vs, m), M.Turn(b, vs, m, r))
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
