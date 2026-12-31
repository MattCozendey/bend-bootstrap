# roles: Work.step.law of steps.bend in the memory of the WASM target
# ===================================================================
#
# LAW wasm: with the number of the proven Ends.law (ends_law.bend), from the laws that are open (Open of step_supply.bend). Each premise gives them n times.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ./state.bend as Sa
import ./steps.bend as Sp
import ./work_size.bend as Si
import ./collect_laid.bend as La
import ./enter_helper.bend as Eh
import ./ends_law.bend as En
import ./helper_step.bend as He
import ./step_supply.bend as Su

def Steps(+r: Sa.Role) -> Nat -> Nat -> Nat:
  n => long => He.Steps(~(r => Su.Real(r)), ~(r => Eh.Steps(r)), r, n, long)

def Most(+r: Sa.Role) -> Nat:
  Si.Big(Si.Max(r))

def target() -> Su.Target(Tune.layout()):
  ((La.wasm(), {==}), Eh.fits.wasm())

def paid(due: Ro.Due, +r: Sa.Role, run: Ro.Run, +long: Nat, +f: Nat, h: Sp.Work.paid(~Tune.limits(), ~En.bound(~Tune.limits()), ~(r => Steps(r)), ~(r => Most(r)), due, r, run, long, f)) -> He.Paid(~Tune.limits(), ~(r => Su.Real(r)), ~(r => Eh.Steps(r)), due, r, run, long, f):
  match due run h:
    case Ro.Due{False{}, _, _, _} _ _: Unit{}
    case Ro.Due{True{}, _, _, +m} Ro.Run{+q, +p, +i, +rs} Tuple{+big, Tuple{+good, Tuple{+ns, Tuple{+tr, Tuple{+e, +le}}}}}:
      (big, (En.bound(~Tune.limits())(q)(p)(i)(rs)(good)(ns)(tr)(e), (le, En.ends.wasm()(q)(p)(i)(rs)(good)(ns)(tr)(e))))

def wasm(first: @+n: Nat -> Su.Opens(~Tune.layout(), ~Tune.limits(), ~(r => Su.Real(r)), n), more: @+n: Nat -> Su.Opens(~Tune.layout(), ~Tune.limits(), ~(r => Su.Real(r)), n)) ->
  Sp.Work.step.law(~Tune.layout(), ~Tune.limits(), ~En.bound(~Tune.limits()), ~(r => Steps(r)), ~(r => Most(r))):
  +src => +max => +names => +r => +run => +of => +t => +st => state => +ss => +u => +cs => +hear => hold => +due => +f => pays =>
    He.step(~Tune.layout(), ~Tune.limits(), ~(r => Su.Real(r)), ~(r => Eh.Steps(r)), +q => Su.laws(~Tune.layout(), ~Tune.limits(), target(), q, first(3n+q)), +q => +n => Su.copies(~Tune.layout(), ~Tune.limits(), target(), n, q, more(Su.Need(n, q))),
      src, max, names, r, run, of, t, st, state, ss, u, cs, hear, hold, due, f, paid(due, r, run, Ro.size(Ro.Says.bytes(ss)), f, pays))
