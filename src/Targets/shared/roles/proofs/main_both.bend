# A main is right on both targets
# ===============================
#
# LEMMAS wasm, spirv: Main.law of steps.bend, from Main.block.law and Turns.live alone, with the step of main_step_law.bend and the bound of ends_law.bend.
# bk: the steps of Main.block.law. work_here.bend has the same for a helper.

import Base
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Tus
import ./state.bend as Sa
import ./steps.bend as Sp
import ./cut_step.bend as Cs
import ./main_step_law.bend as Ms
import ./main_law.bend as Ml
import ./main_here.bend as Mh
import ./built.bend as Bu

# what is open, as often as asked
def Stock(~bk: Sa.Role -> Nat) -> Type:
  @+m: Nat -> Ms.Wasm.Open(~bk, m)

# for n steps. When the two are closed defs, this is a recursion on n
def Stocks(~bk: Sa.Role -> Nat, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Stock(~bk) & Stocks(~bk, m)

def steps(~bk: Sa.Role -> Nat, n: Nat, h: Stocks(~bk, n)) -> Ml.Many(~Mh.Bound(), ~Ms.Steps(~bk, ~(r => Cs.Big(r))), ~Ms.Most, n):
  match n h:
    case 0n _: Unit{}
    case 1n+m Tuple{a, b}: (Ms.Wasm.step.law(~bk, a), steps(~bk, m, b))

# LEMMA
def wasm.of(~bk: Sa.Role -> Nat, one: @+n: Nat -> Stocks(~bk, n), two: @+n: Nat -> Stocks(~bk, n)) -> Sp.Main.law(~Tune.layout(), ~Tune.limits()):
  Mh.main(~Ms.Steps(~bk, ~(r => Cs.Big(r))), ~Ms.Most, +n => steps(~bk, n, one(n)), +n => steps(~bk, n, two(n)), Bu.main.wasm(), Bu.main.wasm())

# Both targets have the same layout and the same limits (work_law.bend): the law for one is that for the other. When one tuning.bend changes, this is refused
def other(h: Sp.Main.law(~Tune.layout(), ~Tune.limits())) -> Sp.Main.law(~Tus.layout(), ~Tus.limits()):
  h

# written out: the solver takes no template that nothing uses. Here with one step for a call of the program
def wasm(one: @+n: Nat -> Stocks(~Sp.One, n), two: @+n: Nat -> Stocks(~Sp.One, n)) -> Sp.Main.law(~Tune.layout(), ~Tune.limits()):
  wasm.of(~Sp.One, one, two)

def spirv(one: @+n: Nat -> Stocks(~Sp.One, n), two: @+n: Nat -> Stocks(~Sp.One, n)) -> Sp.Main.law(~Tus.layout(), ~Tus.limits()):
  other(wasm.of(~Sp.One, one, two))
