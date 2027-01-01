# The first lane stays in the limit
# =================================
#
# While there is no checkpoint, the state says that the registers of the first lane have the limit of the program (Em.Free). It must say it again at each next call. Keeps.law says it once, for the module of one lane and for that of
# many: a lane that stands at a call goes some steps of its turns and of the host, and stands at a call again. LEMMA keeps is the part of a state.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_limits.bend as Ll
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../tuning.bend as Tn
import ./lane_named.bend as Nm
import ./lanes_small.bend as Sm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_bound.bend as Bo
import ./lanes_memory.bend as Em
import ./lanes_ground.bend as Gd
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_track.bend as Tr
import ./lanes_here_state.bend as He
import ./lanes_goes.bend as Go
import ./lanes_says.bend as Sy
import ./lanes_over_run.bend as Ov

# x as the lanes run it: with no limit, and with the most pages that there are
def Run(+x: Ss.Fix) -> Ss.Fix:
  He.With(x, N.Pages.all())

# the first lane is at the call c, with the space s. The machine watches no frame: the words of one are not those of the call, and the limit does not count them
def At(+g: N.Prog, +x: Ss.Fix, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +s: S.Space) -> Data:
  Hp.Ex(S.Cells, cs => Hp.Ex(Bl.Where, p => Hp.Ex(Hp.Eng, e => Hp.Ex(Bl.Words(), ws => Hp.Ex(Ss.Go, o => Gc.And(Tu.Fresh(g, c, v), Tu.Stands(g, Run(x), 0n, c, z, v, cs, s, p, e, Gc.Tree.nil{}, ws, o)))))))

# the call c from which the way starts: its values are good, and the nursery and the old space are where the layout has them. A limit is one of the layout: an old space that starts later has its end later too
def Starts(+g: N.Prog, +c: Ss.Call, +s1: S.Space) -> Data:
  Gc.And({Ss.Call.is_good(c) == True{} : Bool}, N.Rested(N.Prog.layout(g), None{}, 0n, 0, s1))

# THE WAY from the call c to the call d, for the program that starts at s. Each turn of it is one of this run of the program (Ov.Ups): behind the end of the run the lane may start the next one, with the next input, and the limit does not speak of that one. The call c has no more words than the run: the lanes know c by its step alone, and two calls with one step can have other words
def Way(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +s1: S.Space, +d: Ss.Call, +s2: S.Space) -> Data:
  Hp.Ex(Nat, k => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, v => Hp.Ex(Tr.Acts(), as => Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs =>
    Gc.And(Gc.And(Gc.And({Fl.State.run(k, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}, Sm.Small(N.Prog.blocks(g), s, c)), Gc.And(Gc.And(Nm.Fix.fine(Run(x)), Starts(g, c, s1)), {Gd.Fix.layout(x) == Tn.layout() : Rt.Layout})), Gc.And(At(g, x, c, z, v, s1), Gc.And(Gc.And(Gc.And(Tr.Track(as, N.Prog.two(g), z, v, y, u, hs), Ov.Ups(as, N.Prog.two(g), z, v, y, u)), Sy.Hosted(as, False{}, 0n, N.Prog.two(g), z, v)), At(g, x, d, y, u, s2)))))))))))

# OPEN. A collection on the way finds at most the l words that the program has then, and no block asks for more than m0: so the registers keep the limit. lim.bounds of the heap (../../../../Compiler/Runtime/proofs) says it of a run of Native whose
# engine refuses nothing. A lane that was refused memory ends with the status 5, or it has room without it
def Keeps.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+s: Fl.Step -> @+l: Nat -> @+m0: Nat -> @+c: Ss.Call -> @+s1: S.Space -> @+d: Ss.Call -> @+s2: S.Space ->
    V.Never(N.Prog.blocks(g), s) -> Bo.Limited(g, x, s, l, m0) -> Way(g, x, s, c, s1, d, s2) -> Em.Free(x, Go.Space.regs(s1)) -> Em.Free(x, Go.Space.regs(s2))

# without a limit there is nothing to say
def none(x: Ss.Fix, +r: Gc.Regs, h: {Ss.Fix.q(x) == Gc.Lim.none{} : Gc.Lim}) -> Em.Free(x, r):
  match x h:
    case Ss.Fix{+y, +lq, +max, _, _} h:
      (Nil{}, (%Equal.sym(Gc.Lim, lq, Gc.Lim.none{}, h) : Ll.Limited(y, _, max, Nil{}, r); (Unit{}, Unit{})))

# LEMMA
def keeps(rule: Keeps.law(), +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +s1: S.Space, +d: Ss.Call, +s2: S.Space, never: V.Never(N.Prog.blocks(g), s), b: Bo.Bound(g, x, s), +w: Way(g, x, s, c, s1, d, s2), +f: Em.First(x, None{}, Go.Space.regs(s1))) -> Em.First(x, None{}, Go.Space.regs(s2)):
  match b:
    case Inl{e}:
      none(x, Go.Space.regs(s2), e)
    case Inr{Tuple{+l, Tuple{+m0, +lm}}}:
      rule(g)(x)(s)(l)(m0)(c)(s1)(d)(s2)(never)(lm)(w)(f)
