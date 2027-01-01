# THE REGISTERS KEEP THE LIMIT: Keeps.law of ./lanes_limit.bend from one leg of the way
# ===================================================================================
#
# The way is cut at the calls. One leg goes from a call to the next one, or to the end of the way in the same call (Leg.law). The ways get shorter, so the law follows by induction.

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
import ./lanes_limit.bend as Lm
import ../../../../Shared/proofs/kit.bend as K

# as Lm.Way, with at most n steps
def Trip(+n: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +s1: S.Space, +d: Ss.Call, +s2: S.Space) -> Data:
  Hp.Ex(Nat, k => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, v => Hp.Ex(Tr.Acts(), as => Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.Le(List.length(&2, Tr.Act, as), n),
    Gc.And(Gc.And(Gc.And({Fl.State.run(k, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}, Sm.Small(N.Prog.blocks(g), s, c)), Gc.And(Gc.And(Nm.Fix.fine(Lm.Run(x)), Lm.Starts(g, c, s1)), {Gd.Fix.layout(x) == Tn.layout() : Rt.Layout})), Gc.And(Lm.At(g, x, c, z, v, s1), Gc.And(Gc.And(Gc.And(Tr.Track(as, N.Prog.two(g), z, v, y, u, hs), Ov.Ups(as, N.Prog.two(g), z, v, y, u)), Sy.Hosted(as, False{}, 0n, N.Prog.two(g), z, v)), Lm.At(g, x, d, y, u, s2))))))))))))

# the way that is left behind a leg: from the call e, with one step less at least, and the registers there keep the limit
def Left(n: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +d: Ss.Call, +s2: S.Space) -> Data:
  match n:
    case 0n:
      Empty
    case 1n+p:
      Hp.Ex(Ss.Call, e => Hp.Ex(S.Space, s3 => Gc.And(Trip(p, g, x, s, e, s3, d, s2), Em.Free(x, Go.Space.regs(s3)))))

# the run of the program goes wrong
def Wrong(+bs: S.Blocks(), +s: Fl.Step) -> Data:
  Hp.Ex(Nat, n => {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step})

# LEMMA, open here: one leg. The collection of a call that never ends well is a run of the program that goes wrong
def Leg.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+s: Fl.Step -> @+l: Nat -> @+m0: Nat -> @+n: Nat -> @+c: Ss.Call -> @+s1: S.Space -> @+d: Ss.Call -> @+s2: S.Space ->
    Bo.Limited(g, x, s, l, m0) -> Trip(n, g, x, s, c, s1, d, s2) -> Em.Free(x, Go.Space.regs(s1)) -> Gc.Alt(Wrong(N.Prog.blocks(g), s), Gc.Alt(Em.Free(x, Go.Space.regs(s2)), Left(n, g, x, s, d, s2)))

def trip.of(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +s1: S.Space, +d: Ss.Call, +s2: S.Space, h: Lm.Way(g, x, s, c, s1, d, s2)) -> Hp.Ex(Nat, n => Trip(n, g, x, s, c, s1, d, s2)):
  match h:
    case Tuple{+k, Tuple{+z, Tuple{+v, Tuple{+as, Tuple{+y, Tuple{+u, Tuple{+hs, +r}}}}}}}:
      (List.length(&2, Tr.Act, as), (k, (z, (v, (as, (y, (u, (hs, (K.le.refl(List.length(&2, Tr.Act, as)), r)))))))))

def Goal(+x: Ss.Fix, +s2: S.Space) -> Data:
  Em.Free(x, Go.Space.regs(s2))

def Copies(n: Nat) -> Type:
  match n:
    case 0n:
      Leg.law()
    case 1n+p:
      Leg.law() & Copies(p)

def Legs(+n: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +d: Ss.Call, +s2: S.Space) -> Type:
  @+e: Ss.Call -> @+s3: S.Space -> Trip(n, g, x, s, e, s3, d, s2) -> Em.Free(x, Go.Space.regs(s3)) -> Gc.Alt(Wrong(N.Prog.blocks(g), s), Goal(x, s2))

def legs.last(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +d: Ss.Call, +s2: S.Space, h: Gc.Alt(Wrong(N.Prog.blocks(g), s), Gc.Alt(Goal(x, s2), Left(0n, g, x, s, d, s2)))) -> Gc.Alt(Wrong(N.Prog.blocks(g), s), Goal(x, s2)):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{r}}:
      Inr{r}
    case Inr{Inr{h}}:
      Empty.absurd(Gc.Alt(Wrong(N.Prog.blocks(g), s), Goal(x, s2)), h)

def legs.more(+p: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +d: Ss.Call, +s2: S.Space, f: Legs(p, g, x, s, d, s2), h: Gc.Alt(Wrong(N.Prog.blocks(g), s), Gc.Alt(Goal(x, s2), Left(1n+p, g, x, s, d, s2)))) -> Gc.Alt(Wrong(N.Prog.blocks(g), s), Goal(x, s2)):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{r}}:
      Inr{r}
    case Inr{Inr{Tuple{+e, Tuple{+s3, Tuple{+t, +r}}}}}:
      f(e)(s3)(t)(r)

def leg.on(a: Leg.law(), +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +l: Nat, +m0: Nat, +n: Nat, +c: Ss.Call, +s1: S.Space, +d: Ss.Call, +s2: S.Space, +li: Bo.Limited(g, x, s, l, m0), +t: Trip(n, g, x, s, c, s1, d, s2), +r: Em.Free(x, Go.Space.regs(s1))) -> Gc.Alt(Wrong(N.Prog.blocks(g), s), Gc.Alt(Goal(x, s2), Left(n, g, x, s, d, s2))):
  a(g)(x)(s)(l)(m0)(n)(c)(s1)(d)(s2)(li)(t)(r)

def legs.on(+n: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +d: Ss.Call, +s2: S.Space, f: Legs(n, g, x, s, d, s2), +c: Ss.Call, +s1: S.Space, +t: Trip(n, g, x, s, c, s1, d, s2), +r: Em.Free(x, Go.Space.regs(s1))) -> Gc.Alt(Wrong(N.Prog.blocks(g), s), Goal(x, s2)):
  f(c)(s1)(t)(r)

def legs(+n: Nat, le: Copies(n), +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +l: Nat, +m0: Nat, +d: Ss.Call, +s2: S.Space, +li: Bo.Limited(g, x, s, l, m0)) -> Legs(n, g, x, s, d, s2):
  match n le:
    case 0n le:
      +c => +s1 => +t => +r => legs.last(g, x, s, d, s2, leg.on(le, g, x, s, l, m0, 0n, c, s1, d, s2, li, t, r))
    case 1n+p Tuple{a, le}:
      +c => +s1 => +t => +r => legs.more(p, g, x, s, d, s2, legs(p, le, g, x, s, l, m0, d, s2, li), leg.on(a, g, x, s, l, m0, 1n+p, c, s1, d, s2, li, t, r))

def done(+bs: S.Blocks(), +s: Fl.Step, +x: Ss.Fix, +s2: S.Space, nv: V.Never(bs, s), h: Gc.Alt(Wrong(bs, s), Goal(x, s2))) -> Goal(x, s2):
  match h:
    case Inl{Tuple{+n, +e}}:
      Empty.absurd(Goal(x, s2), nv(n)(e))
    case Inr{r}:
      r

def whole(le: @+n: Nat -> Copies(n), +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +l: Nat, +m0: Nat, +c: Ss.Call, +s1: S.Space, +d: Ss.Call, +s2: S.Space, nv: V.Never(N.Prog.blocks(g), s), +li: Bo.Limited(g, x, s, l, m0), +h: Hp.Ex(Nat, n => Trip(n, g, x, s, c, s1, d, s2)), +r: Em.Free(x, Go.Space.regs(s1))) -> Goal(x, s2):
  match h:
    case Tuple{+n, +t}:
      done(N.Prog.blocks(g), s, x, s2, nv, legs.on(n, g, x, s, d, s2, legs(n, le(n), g, x, s, l, m0, d, s2, li), c, s1, t, r))

# LAW, from Leg.law
def keeps(le: @+n: Nat -> Copies(n)) -> Lm.Keeps.law():
  +g => +x => +s => +l => +m0 => +c => +s1 => +d => +s2 => nv => +li => +h => +r => whole(le, g, x, s, l, m0, c, s1, d, s2, nv, li, trip.of(g, x, s, c, s1, d, s2, h), r)
