# A main is right, with the number of steps that is proven
# ========================================================
#
# LEMMA main: Main.law of steps.bend with the bound of ends_law.bend, for which Turns.law is proven, with the law of one step (main_step_law.bend) and with what
# the program of a main is (built.bend). What is left is Open of main_step_law.bend: Main.block.law, with bk steps, and Turns.live with the kinds. work_here.bend has the same for
# a helper.

import Base
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Tus
import ./state.bend as Sa
import ./steps.bend as Sp
import ./main_step_law.bend as St
import ./main_whole.bend as Ml
import ./cut_step.bend as Cs
import ./ends_law.bend as En
import ./built.bend as Bu

def Bound() -> Sp.Bounds(~Tune.limits()):
  En.bound(~Tune.limits())

def turned(n: Nat) -> Ml.Turned(~Bound(), n):
  match n:
    case 0n: Unit{}
    case 1n+m: (En.turns.wasm(), turned(m))

# HOW MANY STEPS ARE ENOUGH for a step of the main r
def Steps(~bk: Sa.Role -> Nat) -> Sa.Role -> Ro.Run -> Nat -> Nat -> Nat:
  St.Steps(~bk, ~(r => Cs.Big(r)))

# what is open, for n steps. When it is closed defs, this is a recursion on n
def Opens(~bk: Sa.Role -> Nat, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: (@+k: Nat -> St.Wasm.Open(~bk, k)) & Opens(~bk, m)

def steps(~bk: Sa.Role -> Nat, n: Nat, h: Opens(~bk, n)) -> Ml.Many(~Bound(), ~Steps(~bk), ~St.Most, n):
  match n h:
    case 0n _: Unit{}
    case 1n+m Tuple{a, b}: (St.Wasm.step.law(~bk, a), steps(~bk, m, b))

# LEMMA
def main(~bk: Sa.Role -> Nat, one: @+n: Nat -> Opens(~bk, n), two: @+n: Nat -> Opens(~bk, n)) -> Sp.Main.law(~Tune.layout(), ~Tune.limits()):
  Ml.offers(~Bound(), ~Steps(~bk), ~St.Most, +n => steps(~bk, n, one(n)), +n => steps(~bk, n, two(n)), +n => turned(n), Bu.main.wasm(), Bu.main.wasm())

# With one step for a block, since a template that nothing uses is not checked
def main.here(one: @+n: Nat -> Opens(~Sp.One, n), two: @+n: Nat -> Opens(~Sp.One, n)) -> Sp.Main.law(~Tune.layout(), ~Tune.limits()):
  main(~Sp.One, one, two)

# Both targets have the same layout and the same limits (work_law.bend): the law for one is that for the other. When one tuning.bend changes, this is refused
def spirv(~bk: Sa.Role -> Nat, one: @+n: Nat -> Opens(~bk, n), two: @+n: Nat -> Opens(~bk, n)) -> Sp.Main.law(~Tus.layout(), ~Tus.limits()):
  main(~bk, one, two)

def spirv.here(one: @+n: Nat -> Opens(~Sp.One, n), two: @+n: Nat -> Opens(~Sp.One, n)) -> Sp.Main.law(~Tus.layout(), ~Tus.limits()):
  spirv(~Sp.One, one, two)
