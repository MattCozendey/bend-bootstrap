# Where the slots of a helper are
# ===============================
#
# FACT covers: the words from 24 to the first cell have the low words and the slots of the role (Covers of run_keeps.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../slots.bend as Sl2
import ./collect_talk.bend as Ct
import ./run_keeps.bend as Rk
import ./state.bend as Sa
import ./work_room.bend as Wr

# the words from 24 to the first cell
def Words(+y: Rt.Layout) -> Nat:
  Nat.sub(Rt.Layout.start(y), 24n)

def of(+a: Nat, +c: Nat, +d: Nat, +k: Nat, +ed: {Nat.add(24n, d) == a : Nat}, +la: Gc.Le(40n, a), +le: Gc.Le(Nat.add(Nat.add(a, c), c), Nat.add(24n, k))) -> Rk.Covers(k, Sl2.Slots{a, c}):
  +ac = Nat.add(a, c)
  (L.le.less(24n, 16n, k, K.le.trans(40n, a, Nat.add(24n, k), la, K.le.trans(a, ac, Nat.add(24n, k), K.le.add(a, c), K.le.trans(ac, Nat.add(ac, c), Nat.add(24n, k), K.le.add(ac, c), le)))),
    (d, (Equal.trans(Nat, a, Nat.add(24n, d), Nat.add(d, 24n), Equal.sym(Nat, Nat.add(24n, d), a, ed), K.add.comm(24n, d)), L.le.less(24n, Nat.add(Nat.add(d, c), c), k, (%Equal.sym(Nat, Nat.add(24n, d), a, ed) : Gc.Le(Nat.add(Nat.add(_, c), c), Nat.add(24n, k)); le)))))

def at(+y: Rt.Layout, s: Sl2.Slots, +la: Gc.Le(40n, Sl2.Slots.states(s)), h: Ct.Room(y, s, 40n)) -> Rk.Covers(Words(y), s):
  match s la h:
    case Sl2.Slots{+a, +c} +la Tuple{_, Tuple{+le, _}}:
      +le2 = {(%K.add.comm(c, Nat.add(a, c)) : Gc.Le(_, Rt.Layout.start(y)); le) : Gc.Le(Nat.add(Nat.add(a, c), c), Rt.Layout.start(y))}
      +ac = Nat.add(a, c)
      +big = K.le.trans(40n, a, Rt.Layout.start(y), la, K.le.trans(a, ac, Rt.Layout.start(y), K.le.add(a, c), K.le.trans(ac, Nat.add(ac, c), Rt.Layout.start(y), K.le.add(ac, c), le2)))
      of(a, c, Nat.sub(a, 24n), Words(y), K.le.sub(24n, a, K.le.trans(24n, 40n, a, {==}, la)), la,
        (%Equal.sym(Nat, Nat.add(24n, Words(y)), Rt.Layout.start(y), K.le.sub(24n, Rt.Layout.start(y), K.le.trans(24n, 40n, Rt.Layout.start(y), {==}, big))) : Gc.Le(Nat.add(ac, c), _); le2))

# FACT
def covers(+y: Rt.Layout, r: Sa.Role, h: Wr.Role.asks(y, r)) -> Rk.Covers(Words(Sl2.Layout.role(y)), Rk.Role.slots(r)):
  match r h:
    case Sa.Role{Ss.Fix{_, _, _, _, _}, _, _, +s, _, _} Tuple{Tuple{_, Tuple{+es, _}}, Tuple{_, Tuple{_, Tuple{+la, +rm}}}}:
      %Equal.sym(Sl2.Slots, s, Sl2.Slots.of(y), es) : Rk.Covers(Words(Sl2.Layout.role(y)), _)
      at(Sl2.Layout.role(y), Sl2.Slots.of(y), la, rm)
