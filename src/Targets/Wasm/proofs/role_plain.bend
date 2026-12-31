# The low language with the answers of the host in each step, and with all of them from the start
# ==============================================================================================
#
# The laws of the roles (steps.bend) speak of paged.bend: each step has its own answers of the host. role_right.bend asks for a right role on the
# machine of state.bend, which has all answers from the start. LEMMA goes.plain: a role that is right on the first is right on the second. Each step
# of the second is one of the first, with the slot that names the answers that are left.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../../shared/roles/proofs/state.bend as St
import ../../shared/roles/proofs/paged.bend as Pd
import ../../shared/roles/proofs/goes_map.bend as G
import ../../shared/roles/proofs/goes_slot.bend as Gs
import ../../Pair/Model/host.bend as H
import ../../Pair/body.bend as B
import ../../Pair/role.bend as Ro
import ./role_read.bend as Rr

def Rel(on: Bool, due: Bool, fx: Nat, fy: Nat, long: Nat, x: St.Cell, y: St.Cell) -> Data:
  K.P2({x == y : St.Cell}, {fx == fy : Nat})

def Oks(x: St.Cell) -> List<&2, Bool>:
  match x:
    case St.Cell{_, Nt.State{_, _, _, _, oks}}: oks

def look.same(x: St.Cell, +a: Nat, +n: Nat) -> {Pd.look(x, a, n) == Rr.Cell.look(x, a, n) : Maybe<&2, T.Bytes()>}:
  match x:
    case St.Cell{_, Nt.State{_, _, _, _, _}}: {==}

def reads(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: St.Cell, +y: St.Cell, w: Rel(True{}, due, fx, fy, long, x, y), +a: Nat, +n: Nat, +bs: T.Bytes(),
  h: {Pd.look(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Rr.Cell.look(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  (e, _) = w
  %look.same(x, a, n) : {_ == Some{bs} : Maybe<&2, T.Bytes()>}
  %Equal.sym(St.Cell, x, y, e) : {Pd.look(_, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}
  h

def Same(+due: Bool, +f: Nat, +long: Nat, y: Maybe<&2, H.Pulse<St.Cell>>, x: Maybe<&2, H.Pulse<St.Cell>>) -> Data:
  G.Pulse.same(St.Cell, St.Cell, a => b => Rel(True{}, due, f, f, long, a, b), due, y, x)

def same.self(m: Maybe<&2, H.Pulse<St.Cell>>, -due: Bool, -f: Nat, -long: Nat) -> Same(due, f, long, m, m):
  match m:
    case None{}: Unit{}
    case Some{H.Pulse.end{_, _}}: Inr{Inl{{==}}}
    case Some{H.Pulse.reply{_, _}}: ({==}, ({==}, {==}))

def step.same(x: St.Cell, +due: Bool, +f: Nat, +long: Nat, +live: H.Live, +mapped: Bool, +g: Nat, +bs: T.Bytes()) ->
  Same(due, f, long, Pd.drive(Gs.Slot(Pd.slot(Oks(x))), False{}, g, x, bs), St.Cell.drive(live, mapped, g, x, bs)):
  match x:
    case St.Cell{+p, Nt.State{+m, +gs, +pages, +max, +oks}}:
      %Equal.sym(List<&2, Bool>, Pd.Answers(Pd.slot(oks)), oks, Pd.named(oks)) :
        Same(due, f, long, St.Cell.drive(Gs.Slot(Pd.slot(oks)), False{}, g, St.Cell{p, Nt.State{m, gs, pages, max, _}}, bs), St.Cell.drive(live, mapped, g, St.Cell{p, Nt.State{m, gs, pages, max, oks}}, bs))
      same.self(St.Cell.drive(live, mapped, g, St.Cell{p, Nt.State{m, gs, pages, max, oks}}, bs), due, f, long)

def Step(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +x: St.Cell, +y: St.Cell, +live: H.Live, +mapped: Bool, +f: Nat, +bs: T.Bytes()) -> Type:
  Gs.Step(St.Cell, St.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, fy, long, most, Ro.size(bs), k => g => Pd.drive(Gs.Slot(k), False{}, g, y, bs), St.Cell.drive(live, mapped, f, x, bs))

def steps(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: St.Cell, +y: St.Cell, w: K.P2({x == y : St.Cell}, {fx == fy : Nat}), +live: H.Live, +mapped: Bool, +f: Nat, +bs: T.Bytes(), +most: Nat,
  met: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(bs))) -> Step(due, fx, fy, long, most, x, y, live, mapped, f, bs):
  (e, ef) = w
  %e : Step(due, fx, fy, long, most, x, _, live, mapped, f, bs)
  %ef : Step(due, fx, _, long, most, x, x, live, mapped, f, bs)
  (Pd.slot(Oks(x)), (f, (met, step.same(x, due, fx, long, live, mapped, f, bs))))

# LEMMA
def goes.plain(+n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, +x: St.Cell, +t: Ro.Talk,
  h: Ro.Role.goes(~St.Cell, ~Pd.look, ~Pd.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fuel, long, most}, ns, x, t)) ->
  Ro.Role.goes(~St.Cell, ~Rr.Cell.look, ~St.Cell.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fuel, long, most}, ns, x, t):
  Gs.goes.slot(~St.Cell, ~St.Cell, ~Rel, ~Rr.Cell.look, ~Pd.look, ~St.Cell.drive, ~Pd.drive,
    ~(+d => +a => +b => +l => +x => +y => +w => +p => +q => +o => e => reads(d, a, b, l, x, y, w, p, q, o, e)),
    ~(+on => +d => +a => +b => +l => +x => +y => +w => +live => +mapped => fair => far => +f => +bs => +mo => met => steps(d, a, b, l, x, y, w, live, mapped, f, bs, mo, met)),
    n, r, main, True{}, due, fuel, fuel, long, most, ns, x, x, ({==}, {==}), t, h)
