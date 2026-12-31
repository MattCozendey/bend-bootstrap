# roles: the steps that a main is paid for are enough
# ===================================================
#
# The numbers alone. Steps is one sum for each place where a step of a main can start. row: the steps for the bytes of the row, up to Fun.act; b: those of one stretch.

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Session/impl.bend as Sn
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Tus
import ./state.bend as Sa
import ./work_near.bend as Ne
import ./main_end_spec.bend as Me
import ./main_far.bend as Fa
import ./steps.bend as Sp

# more than the stretches from any place
def Cap(+w: Nat, +z: Nat) -> Nat:
  Nat.add(Nat.mul(w, Fa.Wide(z)), Nat.add(Nat.mul(z, 6n), 5n))

def three(+a: Nat, +b: Nat, +c: Nat, +x: Nat, +y: Nat, +z: Nat, +f: Gc.Le(a, x), +g: Gc.Le(b, y), +h: Gc.Le(c, z)) -> Gc.Le(Nat.add(a, Nat.add(b, c)), Nat.add(x, Nat.add(y, z))):
  L.lin([a, b, c, x, y, z], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}, [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.V{2n}, L.V{5n}}], (f, (g, (h, Unit{}))), {==})

def left.cap(+w: Nat, +z: Nat, a: Sp.Far) -> Gc.Le(Fa.Left(w, z, a), Cap(w, z)):
  match a:
    case Sp.Far{+t, +m, +k}:
      three(Nat.mul(Nat.sub(w, t), Fa.Wide(z)), Nat.mul(Nat.sub(z, m), 6n), Nat.sub(5n, k), Nat.mul(w, Fa.Wide(z)), Nat.mul(z, 6n), 5n,
        Ne.mul.up(Nat.sub(w, t), w, Fa.Wide(z), K.sub.le(w, t)), Ne.mul.up(Nat.sub(z, m), z, 6n, K.sub.le(z, m)), K.sub.le(5n, k))

# THE STEPS OF A MAIN for a row of long bytes, when each turn of the run ends in z steps of Flow
def Steps(~row: Sa.Role -> Nat -> Nat, ~b: Sa.Role -> Nat) -> Sa.Role -> Ro.Run -> Nat -> Nat -> Nat:
  +r => +run => +z => +long => Nat.add(row(r)(long), Nat.add(Nat.mul(1n+Cap(Fa.Run.turns(run), z), b(r)), Fa.Ends.cost(z, Me.Role.max(r), run)))

# the step need not come to its end, or f steps are enough
def Enough(~row: Sa.Role -> Nat -> Nat, ~b: Sa.Role -> Nat, y: Maybe<&2, Nat>, +due: Ro.Due, +r: Sa.Role, +run: Ro.Run, +long: Nat, +f: Nat) -> Data:
  match y:
    case None{}: {Ro.Due.is_due(due) == False{} : Bool}
    case Some{z}: Gc.Le(Steps(~row, ~b)(r)(run)(z)(long), f)

def lt.same(-G: Type, n: Nat, h: Gc.Le(1n+n, n)) -> G:
  match n h:
    case 0n h1: K.ff(G, h1)
    case 1n+(+m) h1: lt.same(G, m, h1)

# row: the steps of the row, x: the sum from the place, y: that from any place, n: the steps that are given, m: those after the row
def numbers(-G: Type, +row: Nat, +x: Nat, +y: Nat, +n: Nat, +m: Nat, +le: Gc.Le(x, y), +all: Gc.Le(Nat.add(row, y), n), +fuel: Gc.Le(n, Nat.add(row, m)), +lt: Gc.Le(1n+m, x)) -> G:
  lt.same(G, n, L.lin([row, x, y, n, m], L.P{L.C{1n}, L.V{3n}}, L.V{3n}, [L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{0n}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.V{4n}}, L.V{1n}}], (le, (all, (fuel, (lt, Unit{})))), {==}))

# FACT: a chain with too few steps is one of a step that is not due. n: the steps of the whole step, m: those that the row leaves
def short.not(~row: Sa.Role -> Nat -> Nat, ~b: Sa.Role -> Nat, y: Maybe<&2, Nat>, +due: Ro.Due, +r: Sa.Role, +run: Ro.Run, +long: Nat, +a: Sp.Far, +n: Nat, +m: Nat, e: Enough(~row, ~b, y, due, r, run, long, n), +fuel: Gc.Le(n, Nat.add(row(r)(long), m)),
  h: Fa.Short(y, Me.Role.max(r), b(r), run, a, m)) -> {Ro.Due.is_due(due) == False{} : Bool}:
  match y e h:
    case None{} e1 _: e1
    case Some{+z} +e1 +h1:
      +w = Fa.Run.turns(run)
      +c = Fa.Ends.cost(z, Me.Role.max(r), run)
      +x = Fa.All(z, Me.Role.max(r), b(r), run, a)
      +u = Nat.add(Nat.mul(1n+Cap(w, z), b(r)), c)
      +le = {L.lin([Fa.Most(w, z, b(r), a), Nat.mul(1n+Cap(w, z), b(r)), c], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{1n}}], (Ne.mul.up(1n+Fa.Left(w, z, a), 1n+Cap(w, z), b(r), left.cap(w, z, a)), Unit{}), {==}) : Gc.Le(x, u)}
      numbers({Ro.Due.is_due(due) == False{} : Bool}, row(r)(long), x, u, n, m, le, e1, fuel, K.lt.le(m, x, h1))

# the row itself has them too
def row.not(~row: Sa.Role -> Nat -> Nat, ~b: Sa.Role -> Nat, y: Maybe<&2, Nat>, +due: Ro.Due, +r: Sa.Role, +run: Ro.Run, +long: Nat, +n: Nat, e: Enough(~row, ~b, y, due, r, run, long, n), +h: Gc.Lt(n, row(r)(long))) -> {Ro.Due.is_due(due) == False{} : Bool}:
  match y e:
    case None{} e1: e1
    case Some{+z} +e1:
      +u = Nat.add(Nat.mul(1n+Cap(Fa.Run.turns(run), z), b(r)), Fa.Ends.cost(z, Me.Role.max(r), run))
      lt.same({Ro.Due.is_due(due) == False{} : Bool}, n, K.le.trans(1n+n, row(r)(long), n, K.lt.le(n, row(r)(long), h), K.le.trans(row(r)(long), Nat.add(row(r)(long), u), n, K.le.add(row(r)(long), u), e1)))

# From Main.paid
# --------------

# with the bound of a session, each turn of its run ends
def Turns.law(~limits: Cfg.Limits, ~bound: Sp.Bounds(~limits)) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}) -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace ->
  @+gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Fa.Over(bound(q, p, i, rs, good, ns, tr, gives), Ro.Run{q, p, i, rs})

# the host takes so many bytes, when the step is due
def Fits(due: Ro.Due, +n: Nat) -> Data:
  match due:
    case Ro.Due{False{}, _, _, _}: Unit
    case Ro.Due{True{}, _, _, m}: Gc.Le(n, m)

# FACT: what Main.paid gives: the bound of the turns when the step is due, enough steps, and room for the message
# at the limits of the target: a template can not take both the limits and a bound that is typed by them
def paid(~bound: Sp.Bounds(~Tune.limits()), ~row: Sa.Role -> Nat -> Nat, ~b: Sa.Role -> Nat, ~most: Sa.Role -> Nat, turns: Turns.law(~Tune.limits(), ~bound), due: Ro.Due, +r: Sa.Role, run: Ro.Run, +long: Nat, +f: Nat, h: Sp.Main.paid(~Tune.limits(), ~bound, ~Steps(~row, ~b), ~most, due, r, run, long, f)) ->
  Hp.Ex(Maybe<&2, Nat>, y => Gc.And(Fa.Known(y, run), Gc.And(Enough(~row, ~b, y, due, r, run, long, f), Fits(due, most(r))))):
  match due run h:
    case Ro.Due{False{}, +x, +l, +m} +run1 _: (None{}, (Unit{}, ({==}, Unit{})))
    case Ro.Due{True{}, +x, +l, +m} Ro.Run{+q, +p, +i, +rs} Tuple{+fits, Tuple{+good, Tuple{+ns, Tuple{+tr, Tuple{+e, +le}}}}}: (Some{bound(q, p, i, rs, good, ns, tr, e)}, (turns(q, p, i, rs, good, ns, tr, e), (le, fits)))

def paid.spirv(~bound: Sp.Bounds(~Tus.limits()), ~row: Sa.Role -> Nat -> Nat, ~b: Sa.Role -> Nat, ~most: Sa.Role -> Nat, turns: Turns.law(~Tus.limits(), ~bound), due: Ro.Due, +r: Sa.Role, run: Ro.Run, +long: Nat, +f: Nat, h: Sp.Main.paid(~Tus.limits(), ~bound, ~Steps(~row, ~b), ~most, due, r, run, long, f)) ->
  Hp.Ex(Maybe<&2, Nat>, y => Gc.And(Fa.Known(y, run), Gc.And(Enough(~row, ~b, y, due, r, run, long, f), Fits(due, most(r))))):
  match due run h:
    case Ro.Due{False{}, +x, +l, +m} +run1 _: (None{}, (Unit{}, ({==}, Unit{})))
    case Ro.Due{True{}, +x, +l, +m} Ro.Run{+q, +p, +i, +rs} Tuple{+fits, Tuple{+good, Tuple{+ns, Tuple{+tr, Tuple{+e, +le}}}}}: (Some{bound(q, p, i, rs, good, ns, tr, e)}, (turns(q, p, i, rs, good, ns, tr, e), (le, fits)))

# written out: the solver takes no template that nothing uses. Here with the bound 0, and one step for each stretch
def Wasm.paid(turns: Turns.law(~Tune.limits(), ~Sp.None.bound()), +due: Ro.Due, +r: Sa.Role, +run: Ro.Run, +long: Nat, +f: Nat, h: Sp.Main.paid(~Tune.limits(), ~Sp.None.bound(), ~Steps(~(r => k => k), ~(r => 1n)), ~(r => 1n), due, r, run, long, f)) ->
  Hp.Ex(Maybe<&2, Nat>, y => Gc.And(Fa.Known(y, run), Gc.And(Enough(~(r => k => k), ~(r => 1n), y, due, r, run, long, f), Fits(due, 1n)))):
  paid(~Sp.None.bound(), ~(r => k => k), ~(r => 1n), ~(r => 1n), turns, due, r, run, long, f, h)

def None.spirv() -> Sp.Bounds(~Tus.limits()):
  +q => +p => +i => +rs => +good => +ns => +tr => +gives => 0n

def Spirv.paid(turns: Turns.law(~Tus.limits(), ~None.spirv()), +due: Ro.Due, +r: Sa.Role, +run: Ro.Run, +long: Nat, +f: Nat, h: Sp.Main.paid(~Tus.limits(), ~None.spirv(), ~Steps(~(r => k => k), ~(r => 1n)), ~(r => 1n), due, r, run, long, f)) ->
  Hp.Ex(Maybe<&2, Nat>, y => Gc.And(Fa.Known(y, run), Gc.And(Enough(~(r => k => k), ~(r => 1n), y, due, r, run, long, f), Fits(due, 1n)))):
  paid.spirv(~None.spirv(), ~(r => k => k), ~(r => 1n), ~(r => 1n), turns, due, r, run, long, f, h)

def Wasm.short.not(y: Maybe<&2, Nat>, +due: Ro.Due, +r: Sa.Role, +run: Ro.Run, +long: Nat, +a: Sp.Far, +n: Nat, +m: Nat, e: Enough(~(r => k => k), ~(r => 1n), y, due, r, run, long, n), +fuel: Gc.Le(n, Nat.add(long, m)), h: Fa.Short(y, Me.Role.max(r), 1n, run, a, m)) -> {Ro.Due.is_due(due) == False{} : Bool}:
  short.not(~(r => k => k), ~(r => 1n), y, due, r, run, long, a, n, m, e, fuel, h)

def Wasm.row.not(y: Maybe<&2, Nat>, +due: Ro.Due, +r: Sa.Role, +run: Ro.Run, +long: Nat, +n: Nat, e: Enough(~(r => k => k), ~(r => 1n), y, due, r, run, long, n), +h: Gc.Lt(n, long)) -> {Ro.Due.is_due(due) == False{} : Bool}:
  row.not(~(r => k => k), ~(r => 1n), y, due, r, run, long, n, e, h)
