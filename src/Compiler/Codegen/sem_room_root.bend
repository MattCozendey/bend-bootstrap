# compiler: the register room at a compiled body's root
# =====================================================
#
# sx.Room (sem_expr_main) bounds the roots an expression holds, for the 64
# roots of Hp.h.count. At the root of a compiled body it follows from
# SS.FRoom (no caller roots) and a body with at most 64 registers.

import Base
import ../need_big.bend as N
import ../Machine/shared.bend as K
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/memory/impl.bend as MeI
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX

# Functions
# ---------

# no caller roots: the room of the root is ar + nregs <= 64 + first(ar)
def rr.room.nil(+ar: Nat, +nregs: Nat, +hn: {Nat.is_le(nregs, 64n) == True{} : Bool}) ->
  {SX.sx.Room(Nil{}, ar, Nil{}, nregs, Cg.Cg.r.first(ar)) == True{} : Bool}:
  +h2 = N.add_mono(ar, ar, nregs, 64n, N.le_refl(ar), N.toLe(nregs, 64n, hn))
  +h3 = N.le_rw_r(Nat.add(ar, nregs), Nat.add(ar, 64n), Nat.add(64n, ar), SE.se.nat_add_comm(ar, 64n), h2)
  +h4 = N.le_trans(Nat.add(ar, nregs), Nat.add(64n, ar), Nat.add(64n, Cg.Cg.r.first(ar)), h3,
    N.add_mono(64n, 64n, ar, Cg.Cg.r.first(ar), N.le_refl(64n), N.le_add_l(7n, ar)))
  +h5 = N.le_rw_l(Nat.add(ar, nregs), Nat.add(Nat.add(ar, 0n), nregs), Nat.add(64n, Cg.Cg.r.first(ar)),
    Equal.cong(Nat, Nat, z => Nat.add(z, nregs), ar, Nat.add(ar, 0n), Equal.sym(Nat, Nat.add(ar, 0n), ar, SE.se.nat_add_zero(ar))), h4)
  MeI.me.fromT(Nat.is_le(Nat.add(Nat.add(ar, 0n), nregs), Nat.add(64n, Cg.Cg.r.first(ar))), h5)

def rr.room.go(+ar: Nat, rs_caller: List<&2, Hp.Rt>, +nregs: Nat,
  +he: {List.is_empty(&2, Hp.Rt, rs_caller) == True{} : Bool}, +hn: {Nat.is_le(nregs, 64n) == True{} : Bool}) ->
  {SX.sx.Room(Nil{}, ar, rs_caller, nregs, Cg.Cg.r.first(ar)) == True{} : Bool}:
  match rs_caller:
    case Nil{}:
      rr.room.nil(ar, nregs, hn)
    case Con{r, rest}:
      Empty.absurd({SX.sx.Room(Nil{}, ar, Con{r, rest}, nregs, Cg.Cg.r.first(ar)) == True{} : Bool}, he)

# the room at the root of a compiled body (tg5.BodyOk2's premise), from FRoom
# and a body with at most 64 registers
def rr.room.root(+x: Hp.Cx, +ar: Nat, rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: SS.Bound,
  +nregs: Nat, hfr: SS.FRoom(x, rs_caller, fs, bd), +hn: {Nat.is_le(nregs, 64n) == True{} : Bool}) ->
  {SX.sx.Room(Nil{}, ar, rs_caller, nregs, Cg.Cg.r.first(ar)) == True{} : Bool}:
  rr.room.go(ar, rs_caller, nregs, SS.FRoom.empty(x, rs_caller, fs, bd, hfr), hn)

# the same for Cg.compile_def's registers: nat_max(mr, first(ar)) <= 64
def rr.room.top(+x: Hp.Cx, +ar: Nat, rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: SS.Bound,
  +mr: Nat, hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hn: {Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) == True{} : Bool}) ->
  {SX.sx.Room(Nil{}, ar, rs_caller, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), Cg.Cg.r.first(ar)) == True{} : Bool}:
  rr.room.root(x, ar, rs_caller, fs, bd, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), hfr, hn)
