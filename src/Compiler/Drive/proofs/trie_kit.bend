# Drive: the names of a table that gets a new name
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as Wk
import ../impl.bend as Dr
import ./tab_ix.bend as Ix
import ./tab_view.bend as V

# the name i < m of a table that gets a new name
def at.add(+es: Dr.Ix, +m: Nat, -n: Nat, +i: Nat, +e: Dr.Ent, +h: V.Lt(i, m)) -> {Dr.Tab.at(Dr.Tab.add(Dr.Tab{es, m, n}, e), i) == Dr.Tab.at(Dr.Tab{es, m, n}, i) : Dr.Ent}:
  %Equal.sym(Bool, Nat.is_lt(i, 1n+m), True{}, Wk.lt.succ(i, m, h)) : {V.Entry(Dr.Ix.at(_, Dr.Ix.set(es, m, e), i, 1n+m)) == Dr.Tab.at(Dr.Tab{es, m, n}, i) : Dr.Ent}
  %Equal.sym(Bool, Nat.is_lt(i, m), True{}, h) : {V.Entry(Dr.Ix.get(Dr.Ix.set(es, m, e), i)) == V.Entry(Dr.Ix.at(_, es, i, m)) : Dr.Ent}
  Equal.cong(Maybe<&2, Dr.Ent>, Dr.Ent, z => V.Entry(z), Dr.Ix.get(Dr.Ix.set(es, m, e), i), Dr.Ix.get(es, i), Ix.set.other(es, m, i, e, V.gt.ne(i, m, h)))

# the new name m reads the new entry
def at.new(+es: Dr.Ix, +m: Nat, -n: Nat, +e: Dr.Ent) -> {Dr.Tab.at(Dr.Tab{Dr.Ix.set(es, m, e), 1n+m, n}, m) == e : Dr.Ent}:
  %Equal.sym(Bool, Nat.is_lt(m, 1n+m), True{}, V.lt.succ(m)) : {V.Entry(Dr.Ix.at(_, Dr.Ix.set(es, m, e), m, 1n+m)) == e : Dr.Ent}
  %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(Dr.Ix.set(es, m, e), m), Some{e}, Ix.set.at(es, m, e)) : {V.Entry(_) == e : Dr.Ent}
  {==}
