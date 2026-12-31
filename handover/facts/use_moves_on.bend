import Base
import ../body.bend as B
import ../role.bend as Ro
import ../nest.bend as N
import ../instances.bend as I
import ./top_text.bend as X
import ./top_take.bend as Tk
import ./top_next.bend as Nx
import ./top_start.bend as S
import ./top_home.bend as Hm
import ./top_moves_on.bend as Mo

def use(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +x: X.P(), +il: Bool, hf: S.Has.room(x), +o: Hm.Homed(x), s: Tk.Known(1n, r, ns, cap, cs, t, x)) -> Nx.Goes(N.Both.say(~I.X, ~I.X, x, Nil{}, il)):
  Mo.goes(r, ns, cap, cs, t, x, il, hf, o, s)
