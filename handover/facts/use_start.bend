import Base
import ../body.bend as B
import ../role.bend as Ro
import ../link.bend as L
import ../nest.bend as N
import ./top_text.bend as X
import ./top_heap.bend as He
import ./top_facts.bend as Fa
import ./top_take.bend as Tk
import ./top_start.bend as S
import ./link/roles.bend as Rk

def use1(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +x: X.P(), hf: S.Has.room(x), s: Tk.Known(1n, r, ns, cap, cs, t, x)) -> S.There.two(x):
  S.there.two(~stub(), ~stub.there(), r, ns, cap, cs, t, x, hf, s)

def use2(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +x: X.P(), hf: S.Has.room(x), s: Tk.Known(1n, r, ns, cap, cs, t, x)) -> S.There.one(x):
  S.there.one(~stub(), ~stub.there(), r, ns, cap, cs, t, x, hf, s)

def use3(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +x: X.P(), hf: S.Has.room(x), s: Tk.Known(1n, r, ns, cap, cs, t, x)) -> He.Once(Fa.gone(x)):
  S.once(~stub(), ~stub.once(), r, ns, cap, cs, t, x, hf, s)

def use4(+w: L.Who, +hw: Rk.is.role(w), +r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +x: X.P(), hf: S.Has.room(x), s: Tk.Known(1n, r, ns, cap, cs, t, x)) -> Fa.Runs.fine(Fa.started(x), w):
  S.fine(~stub(), w, hw, r, ns, cap, cs, t, x, hf, s)
