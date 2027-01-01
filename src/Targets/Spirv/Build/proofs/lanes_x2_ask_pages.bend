# The word 34 where the first lane waits for its next dispatch
# ============================================================
#
# LEMMA waits: Waits.pages.law of ./lanes_x2_ask_change.bend, if Home of ./lanes_solo_call.bend says N.Counted of ./lanes_now.bend (Home.pages.law): the view of the first lane has the word 34 and the memory of the buffers.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ./lanes_first_turn.bend as Ft
import ./lanes_now.bend as N
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_on.bend as On
import ./lanes_state.bend as S
import ./lanes_x2.bend as X
import ./lanes_x2_ask_change.bend as Ch

def Mu() -> Data:
  Maybe<&2, U32>

# PREMISE, STATE: a clause for Sized of ./lanes_solo_call.bend (handover/gaps/X2.txt)
def Home.pages.law() -> Type:
  @+g: N.Prog -> @+fx: Ss.Fix -> @+v: Mm.Buffers -> Ca.Home(g, fx, v) -> N.Counted(v)

def moved(+two: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(cs, 0n, two, v), sh: Fs.Shares(v, cs), h: N.Counted(v)) -> N.Counted(cs):
  (_, (s1, _)) = sh
  (+p, (+n, (+w, (+z, c)))) = h
  (p, (n, (Equal.trans(Mu(), Me.Read(cs, 0, 34), Me.Read(v, 0, 34), Some{p}, Equal.sym(Mu(), Me.Read(v, 0, 34), Me.Read(cs, 0, 34), Ft.inside(v, cs, Sl.Slice.size(two), 34n, {==}, vw)), w),
    (Equal.trans(Mu(), W.Size(cs, 1), W.Size(v, 1), Some{n}, Equal.sym(Mu(), W.Size(v, 1), W.Size(cs, 1), s1), z), c))))

def waits.of(home: Home.pages.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Mm.Buffers, h: On.Waits(g, fx, s, m)) -> N.Counted(m):
  (_, (+v, ((ho, _), (_, (+vw, _))))) = h
  moved(N.Prog.two(g), m, v, vw, Fs.shares.view(N.Prog.two(g), v, m, vw), home(g)(fx)(v)(ho))

# LEMMA
def waits(home: Home.pages.law()) -> Ch.Waits.pages.law():
  +z => +s => +m => fi => cd => pf => h => waits.of(home, X.Fixed.g(z), X.Fixed.x(z), s, m, h)
