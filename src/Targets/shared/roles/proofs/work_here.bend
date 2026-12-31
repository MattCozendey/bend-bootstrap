# A helper is right, with the number of steps that is proven
# ==========================================================
#
# helper_step.bend has Work.step.law with the number of steps.bend, which says nothing. Here it is with the bound of ends_law.bend, for which Ends.law is
# proven, so what is left is a law of the stretches (Source) and what the program of a helper is (Work.built.law). LEMMA step: the law of one step. LEMMAS
# wasm, spirv: Work.law of both targets.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Spirv
import ./state.bend as Sa
import ./steps.bend as Sp
import ./work_gives.bend as Gi
import ./work_notes.bend as No
import ./helper_step.bend as St
import ./work_law.bend as Wl
import ./ends_law.bend as En

def Bound() -> Sp.Bounds(~Tune.limits()):
  En.bound(~Tune.limits())

# the laws of the stretches as often as asked, for so many rounds
def Source() -> Type:
  @+q: Nat -> @+n: Nat -> No.Copies(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, n, q)

def first.of(+q: Nat, h: No.Copies(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, 1n, q)) -> Gi.Laws(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, q):
  (a, _) = h
  a

# One step
# --------

def paid(due: Ro.Due, +r: Sa.Role, run: Ro.Run, +long: Nat, +f: Nat, h: Sp.Work.paid(~Tune.limits(), ~Bound(), ~St.Wasm.Steps, ~St.Wasm.Most, due, r, run, long, f)) -> St.Paid(~Tune.limits(), ~Sp.One, ~Sp.Two, due, r, run, long, f):
  match due run h:
    case Ro.Due{False{}, _, _, _} _ _: Unit{}
    case Ro.Due{True{}, _, _, +m} Ro.Run{+q, +p, +i, +rs} Tuple{+big, Tuple{+good, Tuple{+ns, Tuple{+tr, Tuple{+e, +le}}}}}: (big, (Bound()(q)(p)(i)(rs)(good)(ns)(tr)(e), (le, En.ends.wasm()(q)(p)(i)(rs)(good)(ns)(tr)(e))))

# LEMMA
def step(first: Source(), more: Source()) -> Wl.Law(~Bound(), ~St.Wasm.Steps, ~St.Wasm.Most):
  +src => +max => +names => +r => +run => +of => +t => +st => state => +ss => +u => +cs => +hear => hold => +due => +f => pays =>
    St.Wasm.step(+q => first.of(q, first(q)(1n)), more, src, max, names, r, run, of, t, st, state, ss, u, cs, hear, hold, due, f, paid(due, r, run, Ro.size(Ro.Says.bytes(ss)), f, pays))

# All steps
# ---------

# for n steps. When the laws of the stretches are closed defs, this is a recursion on n
def Sources(n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Source() & Source() & Sources(m)

def steps(n: Nat, h: Sources(n)) -> Wl.Many(~Bound(), ~St.Wasm.Steps, ~St.Wasm.Most, n):
  match n h:
    case 0n _: Unit{}
    case 1n+m Tuple{a, Tuple{b, c}}: (step(a, b), steps(m, c))

# LEMMA
def wasm(one: @+n: Nat -> Sources(n), two: @+n: Nat -> Sources(n), built: Wl.Built(), built2: Wl.Built()) -> Sp.Work.law(~Tune.layout(), ~Tune.limits()):
  Wl.helper(~Bound(), ~St.Wasm.Steps, ~St.Wasm.Most, +n => steps(n, one(n)), +n => steps(n, two(n)), built, built2)

# LEMMA
def spirv(one: @+n: Nat -> Sources(n), two: @+n: Nat -> Sources(n), built: Wl.Built(), built2: Wl.Built()) -> Sp.Work.law(~Spirv.layout(), ~Spirv.limits()):
  Wl.spirv(wasm(one, two, built, built2))
