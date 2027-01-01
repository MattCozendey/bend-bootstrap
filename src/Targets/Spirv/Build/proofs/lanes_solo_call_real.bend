# The premises of Next.law hold together
# ======================================
#
# Next.law of lanes_solo_call.bend, at the call of lanes_arrives_real.bend with no turn behind it: the program begins, no question is open, and five turns are left.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_bound.bend as Bo
import ./lanes_shown.bend as Sn
import ./lanes_boots.bend as B
import ./lanes_real_offer.bend as Ro
import ./lanes_arrives_real.bend as Re
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_call.bend as Ca

def Is.wrong(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

# the program gives 5 after one step
def not(n: Nat) -> {Fl.State.run(n, Sn.Bs(), Re.Begin()) == Fl.Step.wrong{} : Fl.Step} -> Empty:
  match n:
    case 0n:
      h => (%Equal.cong(Fl.Step, Bool, s => Is.wrong(s), Re.Begin(), Fl.Step.wrong{}, h) : Bool.pick(Data, _, Empty, Unit); Unit{})
    case 1n+0n:
      h => (%Equal.cong(Fl.Step, Bool, s => Is.wrong(s), Fl.State.run(1n, Sn.Bs(), Re.Begin()), Fl.Step.wrong{}, h) : Bool.pick(Data, _, Empty, Unit); Unit{})
    case 2n++p:
      h => (%Equal.cong(Fl.Step, Bool, s => Is.wrong(s), Fl.State.run(2n+p, Sn.Bs(), Re.Begin()), Fl.Step.wrong{}, h) : Bool.pick(Data, _, Empty, Unit); Unit{})

def never() -> V.Never(Sn.Bs(), Re.Begin()):
  +n => not(n)

def Is.first(-X: Data, -Y: Data, h: Gc.Alt(X, Y)) -> Bool:
  match h:
    case Inl{_}:
      True{}
    case Inr{_}:
      False{}

# the call is not the end of the turn
def first(-X: Data, -Y: Data, h: Gc.Alt(X, Y), f: {Is.first(X, Y, h) == True{} : Bool}) -> X:
  match h f:
    case Inl{x} _:
      x
    case Inr{_} f:
      K.ff(X, f)

def stands() -> Ca.Stands.walk(Ro.Prog(), Ro.Fix(), Re.Begin(), Ro.Cpu(6), Re.Bs()):
  Ca.fresh.walk(Ro.Prog(), Ro.Fix(), Re.Begin(), Ro.Cpu(6), Re.Bs(), first(Ca.Fresh.walk(Ro.Prog(), Ro.Fix(), Re.Begin(), Ro.Cpu(6), Re.Bs()), Ca.Over.walk(Ro.Prog(), Ro.Fix(), Re.Begin(), Ro.Cpu(6), Re.Bs()), Ca.entered(Ro.Prog(), Ro.Fix(), Re.Begin(), Ro.Cpu(6), Re.Bs(), {==}, {==}, Re.arrives()), {==}))

# ALL PREMISES, but that the program is in the buffer 3 (Code.there of lanes_boots.bend): lanes_x2_code.bend has that, for the code of the compiler
def premises() -> (V.Never(N.Prog.blocks(Ro.Prog()), Re.Begin()) & Bo.Bound(Ro.Prog(), Ro.Fix(), Re.Begin())) & Gc.And(Ca.Stands.walk(Ro.Prog(), Ro.Fix(), Re.Begin(), Ro.Cpu(6), Re.Bs()), Gc.And(S.Control.is(Re.Bs(), 0, 0), B.Runs(Fs.Vs(Ro.Cpu(6), 8n, 5), N.Prog.two(Ro.Prog()), Ro.Cpu(6), 5))):
  ((never(), Inl{{==}}), (stands(), (Re.at(0, 0, {==}), Fs.runs(Ro.Cpu(6), 8n, 5))))
