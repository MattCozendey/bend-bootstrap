# A role that is right with new answers in each step is right with all answers from the start
# ===========================================================================================
#
# Role.safe and Role.ends of steps.bend are for the machine of paged.bend, where the slot names the answers of a step. LEMMA goes: so the role is right on
# the machine of state.bend too, which role_right.bend of the WASM target takes: in each step the slot names the answers that this machine still has.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../target.bend as T
import ../../reach.bend as R
import ../../../Pair/Model/host.bend as H
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ./state.bend as St
import ./paged.bend as Pd
import ./goes_map.bend as G

def M() -> Data:
  Maybe<&2, H.Pulse<St.Cell>>

def Oks(y: St.Cell) -> List<&2, Bool>:
  match y:
    case St.Cell{_, Nt.State{_, _, _, _, oks}}:
      oks

# the slot that names the answers that y has
def Named(+y: St.Cell) -> H.Live:
  H.Live{Pd.slot(Oks(y)), Tr.Tree.none{}, Tr.Tree.none{}}

def drive.same(+g: Nat, y: St.Cell, +bs: T.Bytes(), +live: H.Live, +mapped: Bool) -> {Pd.drive(Named(y), False{}, g, y, bs) == St.Cell.drive(live, mapped, g, y, bs) : M()}:
  match y:
    case St.Cell{+p, Nt.State{+m, +gs, +pages, +max, +oks}}:
      Equal.cong(List<&2, Bool>, M(), xs => St.Turn.pulse(Nt.Program.turn(g, p, bs, Nt.State{m, gs, pages, max, xs}), St.Cell{p, Nt.State{m, gs, pages, max, xs}}), Pd.Answers(Pd.slot(oks)), oks, Pd.named(oks))

# a state of the one is the same state of the other
def Rel(on: Bool, due: Bool, fx: Nat, fy: Nat, long: Nat, x: St.Cell, y: St.Cell) -> Data:
  {x == y : St.Cell}

def look.read(y: St.Cell, +a: Nat, +n: Nat, +bs: T.Bytes(), e: {Pd.look(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {St.Cell.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  match y e:
    case St.Cell{_, Nt.State{_, _, _, _, _}} e:
      e

def reads(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: St.Cell, +y: St.Cell, +w: Rel(True{}, due, fx, fy, long, x, y), +a: Nat, +n: Nat, +bs: T.Bytes(), e: {Pd.look(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {St.Cell.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  %Equal.sym(St.Cell, x, y, w) : {St.Cell.read(_, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}
  look.read(y, a, n, bs, e)

def Same(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, y: M(), x: M()) -> Data:
  G.Pulse.same(St.Cell, St.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, y, x)

def same.self(m: M(), +due: Bool, +fx: Nat, +fy: Nat, +long: Nat) -> Same(due, fx, fy, long, m, m):
  match m:
    case None{}:
      Unit{}
    case Some{H.Pulse.end{_, _}}:
      Inr{Inl{{==}}}
    case Some{H.Pulse.reply{_, _}}:
      ({==}, {==})

def step(+g: Nat, +y: St.Cell, +bs: T.Bytes(), +live: H.Live, +mapped: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat) -> Same(due, fx, fy, long, Pd.drive(Named(y), False{}, g, y, bs), St.Cell.drive(live, mapped, g, y, bs)):
  %Equal.sym(M(), Pd.drive(Named(y), False{}, g, y, bs), St.Cell.drive(live, mapped, g, y, bs), drive.same(g, y, bs, live, mapped)) : Same(due, fx, fy, long, _, St.Cell.drive(live, mapped, g, y, bs))
  same.self(St.Cell.drive(live, mapped, g, y, bs), due, fx, fy, long)

def Paged(+n: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +y: St.Cell, +t: Ro.Talk) -> Type:
  Ro.Role.goes(~St.Cell, ~Pd.look, ~Pd.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, due, ns, y, t)

def Goes(+n: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +y: St.Cell, +t: Ro.Talk) -> Type:
  Ro.Role.goes(~St.Cell, ~St.Cell.read, ~St.Cell.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, due, ns, y, t)

# LEMMA, for the state x that is y
def goes.at(n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, +x: St.Cell, +y: St.Cell, +w: {x == y : St.Cell}, +t: Ro.Talk, h: Paged(n, r, main, Ro.Due{due, fuel, long, most}, ns, y, t)) ->
  Goes(n, r, main, Ro.Due{due, fuel, long, most}, ns, x, t):
  match n:
    case 0n:
      h
    case 1n+(+m):
      %Equal.sym(St.Cell, x, y, w) : Goes(1n+m, r, main, Ro.Due{due, fuel, long, most}, ns, _, t)
      +f => +live => +mapped => +ss => +u => +cs => +heard => claims => +met => fair => far =>
        G.step.map(~St.Cell, ~St.Cell, ~Rel, ~St.Cell.read, ~Pd.look, ~reads, due, fuel, fuel, long, most, St.Cell.drive(live, mapped, f, y, Ro.Says.bytes(ss)), g => Pd.drive(Named(y), False{}, g, y, Ro.Says.bytes(ss)),
          g => Ro.Due.is_met(Ro.Due{due, fuel, long, most}, g, Ro.size(Ro.Says.bytes(ss))), r, main, ns, u,
          b => v => Paged(m, r, main, Ro.Due{due, fuel, long, most}, ns, b, v), a => v => Goes(m, r, main, Ro.Due{due, fuel, long, most}, ns, a, v),
          +a => +b => +w1 => +v => j => goes.at(m, r, main, due, fuel, long, most, ns, a, b, w1, v, j),
          (f, (met, step(f, y, Ro.Says.bytes(ss), live, mapped, due, fuel, fuel, long))),
          +g => met2 => h(g)(Named(y))(False{})(ss)(u)(cs)(heard)(claims)(met2)(+a => +k => _ => G.none.safe(k))({==}))

# LEMMA
def goes(+n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +ns: B.Names, +y: St.Cell, +t: Ro.Talk, h: Paged(n, r, main, Ro.Due{due, fuel, long, most}, ns, y, t)) -> Goes(n, r, main, Ro.Due{due, fuel, long, most}, ns, y, t):
  goes.at(n, r, main, due, fuel, long, most, ns, y, y, {==}, t, h)
