# Drive: the names of a table that gets a new name
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as Wk
import ../impl.bend as Dr
import ./tab_ix.bend as Ix
import ./tab_view.bend as V
import ../../../Shared/proofs/arith.bend as A

# the name i < m of a table that gets a new name
def at.add(+es: Dr.Ix, +m: Nat, -n: Nat, +i: Nat, +e: Dr.Ent, +h: V.Lt(i, m)) -> {Dr.Tab.at(Dr.Tab.add(Dr.Tab{es, m, n}, e), i) == Dr.Tab.at(Dr.Tab{es, m, n}, i) : Dr.Ent}:
  -t1 = V.Entry(Dr.Ix.get(Dr.Ix.set(es, m, e), i))
  %Equal.sym(Bool, Nat.is_lt(i, 1n+m), True{}, Wk.lt.succ(i, m, h)) : {V.Entry(Dr.Ix.at(_, Dr.Ix.set(es, m, e), i, 1n+m)) == Dr.Tab.at(Dr.Tab{es, m, n}, i) : Dr.Ent}
  %Equal.sym(Bool, Nat.is_lt(i, m), True{}, h) : {t1 == V.Entry(Dr.Ix.at(_, es, i, m)) : Dr.Ent}
  %Ix.set.other(es, m, i, e, V.gt.ne(i, m, h)) : {t1 == V.Entry(_) : Dr.Ent}
  {==}
