# A main is right, with the number of steps that is proven
# ========================================================
#
# LEMMA main: Main.law of steps.bend with the bound of ends_law.bend, for which Turns.law is proven, with the law of one step (main_step_law.bend) and with what
# the program of a main is (built.bend). What is left is Open of main_step_law.bend: Turns.live with the kinds. work_here.bend has the same for
# a helper.

import Base
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Tus
import ./state.bend as Sa
import ./steps.bend as Sp
import ./main_step_law.bend as St
import ./main_whole.bend as Ml
import ./ends_law.bend as En
import ./built.bend as Bu

def Bound() -> Sp.Bounds(~Tune.limits()):
  En.bound(~Tune.limits())

def turned(n: Nat) -> Ml.Turned(~Bound(), n):
  match n:
    case 0n: Unit{}
    case 1n+m: (En.turns.wasm(), turned(m))

# what is open, for n steps. When it is closed defs, this is a recursion on n
def Opens(n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: (@+k: Nat -> St.Open(k)) & Opens(m)

def steps(n: Nat, h: Opens(n)) -> Ml.Many(~Bound(), ~St.Enough(), ~St.Most, n):
  match n h:
    case 0n _: Unit{}
    case 1n+m Tuple{a, b}: (St.step.law(a), steps(m, b))

# LEMMA
def main(one: @+n: Nat -> Opens(n), two: @+n: Nat -> Opens(n)) -> Sp.Main.law(~Tune.layout(), ~Tune.limits()):
  Ml.offers(~Bound(), ~St.Enough(), ~St.Most, +n => steps(n, one(n)), +n => steps(n, two(n)), +n => turned(n), Bu.main.wasm(), Bu.main.wasm())

# Both targets have the same layout and the same limits (work_law.bend): the law for one is that for the other. When one tuning.bend changes, this is refused
def spirv(one: @+n: Nat -> Opens(n), two: @+n: Nat -> Opens(n)) -> Sp.Main.law(~Tus.layout(), ~Tus.limits()):
  main(one, two)
