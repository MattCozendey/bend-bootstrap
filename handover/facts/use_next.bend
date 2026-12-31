import Base
import ../../shared/target.bend as T
import ../nest.bend as N
import ../instances.bend as I
import ./top_text.bend as X
import ./top_state.bend as S
import ./top_next.bend as Nx

def use(+n: Nat, +c: S.Ctx, +rs: List<&2, T.Bytes()>, +x: X.P(), +is_last: Bool, go: Nx.Goes(N.Both.say(~I.X, ~I.X, x, Nil{}, is_last)), h: S.State(1n+n, c, rs, x)) -> Nx.Comes(q => z => S.State(n, c, q, z), rs, N.Both.say(~I.X, ~I.X, x, Nil{}, is_last)):
  Nx.state.next(~stub(), n, c, rs, x, is_last, go, h)
