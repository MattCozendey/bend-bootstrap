# A helper is right, with the number of steps that is proven
# ==========================================================
#
# helper_step.bend has Work.step.law with the number of steps.bend, which says nothing. Here it is with the bound of ends_law.bend, for which Ends.law is
# proven, with the laws of the stretches (work_all.bend) and with what the program of a helper is (built.bend). LEMMA step: the law of one step. LEMMAS wasm,
# spirv: Work.law of both targets, from Never.law and Kinds.law alone.

import Base
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Spirv
import ./state.bend as Sa
import ./steps.bend as Sp
import ./work_size.bend as Si
import ./work_gives.bend as Gi
import ./work_notes.bend as No
import ./work_all.bend as Al
import ./helper_step.bend as St
import ./work_law.bend as Wl
import ./ends_law.bend as En
import ./built.bend as Bu

def Bound() -> Sp.Bounds(~Tune.limits()):
  En.bound(~Tune.limits())

# HOW MANY STEPS, AND BYTES OF A MESSAGE, ARE ENOUGH for a step of the helper r
def Steps(+r: Sa.Role) -> Nat -> Nat -> Nat:
  n => long => St.Steps(~Al.All, ~Al.Enter, r, n, long)

def Most(+r: Sa.Role) -> Nat:
  Si.Big(Si.Max(r))

# the two facts of the source program as often as asked
def Stock() -> Type:
  @+n: Nat -> Al.Facts(n)

def first.of(+q: Nat, h: No.Copies(~Tune.layout(), ~Tune.limits(), ~Al.All, ~Al.Enter, 1n, q)) -> Gi.Laws(~Tune.layout(), ~Tune.limits(), ~Al.All, ~Al.Enter, q):
  (a, _) = h
  a

# One step
# --------

def paid(due: Ro.Due, +r: Sa.Role, run: Ro.Run, +long: Nat, +f: Nat, h: Sp.Work.paid(~Tune.limits(), ~Bound(), ~Steps, ~Most, due, r, run, long, f)) -> St.Paid(~Tune.limits(), ~Al.All, ~Al.Enter, due, r, run, long, f):
  match due run h:
    case Ro.Due{False{}, _, _, _} _ _: Unit{}
    case Ro.Due{True{}, _, _, +m} Ro.Run{+q, +p, +i, +rs} Tuple{+big, Tuple{+good, Tuple{+ns, Tuple{+tr, Tuple{+e, +le}}}}}: (big, (Bound()(q)(p)(i)(rs)(good)(ns)(tr)(e), (le, En.ends.wasm()(q)(p)(i)(rs)(good)(ns)(tr)(e))))

# LEMMA
def step(one: Stock(), two: Stock()) -> Wl.Law(~Bound(), ~Steps, ~Most):
  +src => +max => +names => +r => +run => +of => +t => +st => state => +ss => +u => +cs => +hear => hold => +due => +f => pays =>
    St.step(~Tune.layout(), ~Tune.limits(), ~Al.All, ~Al.Enter, +q => first.of(q, Al.source(one)(q)(1n)), Al.source(two), src, max, names, r, run, of, t, st, state, ss, u, cs, hear, hold, due, f, paid(due, r, run, Ro.size(Ro.Says.bytes(ss)), f, pays))

# All steps
# ---------

# for n steps. When Never.law and Kinds.law are closed defs, this is a recursion on n
def Stocks(n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Stock() & Stock() & Stocks(m)

def steps(n: Nat, h: Stocks(n)) -> Wl.Many(~Bound(), ~Steps, ~Most, n):
  match n h:
    case 0n _: Unit{}
    case 1n+m Tuple{a, Tuple{b, c}}: (step(a, b), steps(m, c))

# LEMMA
def wasm(one: @+n: Nat -> Stocks(n), two: @+n: Nat -> Stocks(n)) -> Sp.Work.law(~Tune.layout(), ~Tune.limits()):
  Wl.helper(~Bound(), ~Steps, ~Most, +n => steps(n, one(n)), +n => steps(n, two(n)), Bu.worker.wasm(), Bu.worker.wasm())

# LEMMA
def spirv(one: @+n: Nat -> Stocks(n), two: @+n: Nat -> Stocks(n)) -> Sp.Work.law(~Spirv.layout(), ~Spirv.limits()):
  Wl.spirv(wasm(one, two))
