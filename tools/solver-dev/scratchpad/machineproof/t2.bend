import Base
import /home/user/bend-bootstrap/src/Book/impl.bend as Bk
import /home/user/bend-bootstrap/src/Solver/Terms/impl.bend as T
import /home/user/bend-bootstrap/src/Solver/Terms/show.bend as Sh
import /home/user/bend-bootstrap/src/Solver/Terms/machine.bend as M
import /home/user/bend-bootstrap/src/Solver/Terms/values.bend as V
import /home/user/bend-bootstrap/src/Solver/Terms/proofs/machine.bend as Mp

def many(~P: Type, ~x: P, n: Nat) -> V.Many(n, P):
  match n:
    case 0n:
      Unit{}
    case 1n+m:
      (x, many(~P, ~x, m))

def force_t(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~ag: V.Table.Agrees(ds, ns, tb), ~ap: V.Names.Apart(ns), +n: Nat, +l: Nat, +v: M.Val, -log: List<&2, Nat>) -> V.Ran.From(ds, ns, l, V.Val.back(ns, l, v), M.Val.force(n, tb, v, log)):
  Mp.force_pars(n, ds, ns, l, tb, many(~V.Table.Agrees(ds, ns, tb), ~ag, n), many(~V.Names.Apart(ns), ~ap, n), v, log)

def old(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +tb: M.Table<T.Tm>, ag: V.Table.Agrees(ds, ns, tb), d: Nat, e: Nat) -> Sigma<V.Entry.Agrees(ds, ns, d, M.Table.get(T.Tm, tb, d)), _ => V.Entry.Agrees(ds, ns, e, M.Table.get(T.Tm, tb, e))>:
  (ag(d), ag(e))
