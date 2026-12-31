# A main is right, with the number of steps that is proven
# ========================================================
#
# LEMMA main: Main.law of steps.bend with the bound of ends_law.bend, for which Turns.law is proven. What is left is the law of one step (Main.step.law) and what
# the program of a main is (Main.built.law). work_here.bend has the same for a helper.

import Base
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ./state.bend as Sa
import ./steps.bend as Sp
import ./main_whole.bend as Ml
import ./ends_law.bend as En

def Bound() -> Sp.Bounds(~Tune.limits()):
  En.bound(~Tune.limits())

def turned(n: Nat) -> Ml.Turned(~Bound(), n):
  match n:
    case 0n: Unit{}
    case 1n+m: (En.turns.wasm(), turned(m))

# LEMMA
def main(~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, laws: @+n: Nat -> Ml.Many(~Bound(), ~steps, ~most, n), laws2: @+n: Nat -> Ml.Many(~Bound(), ~steps, ~most, n), built: Ml.Built(), built2: Ml.Built()) -> Sp.Main.law(~Tune.layout(), ~Tune.limits()):
  Ml.offers(~Bound(), ~steps, ~most, laws, laws2, +n => turned(n), built, built2)

# With the numbers of steps.bend, since a template that nothing uses is not checked
def main.here(laws: @+n: Nat -> Ml.Many(~Bound(), ~Sp.Four, ~Sp.One, n), laws2: @+n: Nat -> Ml.Many(~Bound(), ~Sp.Four, ~Sp.One, n), built: Ml.Built(), built2: Ml.Built()) -> Sp.Main.law(~Tune.layout(), ~Tune.limits()):
  main(~Sp.Four, ~Sp.One, laws, laws2, built, built2)
