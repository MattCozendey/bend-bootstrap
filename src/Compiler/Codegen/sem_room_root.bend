# compiler: the register room at a compiled body's root
# =====================================================
#
# sx.Room (sem_expr_main) bounds the roots an expression holds, for the 64
# roots of Hp.h.count. At the root of a compiled body it follows from
# SS.FRoom (no caller roots) and a body with at most 64 registers.

import Base
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_expr_main.bend as SX

# Functions
# ---------

# no caller roots: the room of the root is ar + nregs <= 64 + first(ar)
# the room at the root of a compiled body (tg5.BodyOk2's premise), from FRoom
# and a body with at most 64 registers (SS.FRoom.room, folded)
def rr.room.root(+x: Hp.Cx, +ar: Nat, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: SS.Bound,
  +nregs: Nat, hfr: SS.FRoom(x, rs_caller, fs, bd), +hn: {Nat.is_le(nregs, 64n) == True{} : Bool}) ->
  {SX.sx.Room(Nil{}, ar, rs_caller, nregs, Cg.Cg.r.first(ar)) == True{} : Bool}:
  SS.FRoom.room(x, ar, rs_caller, fs, bd, nregs, hfr, hn)

# the same for Cg.compile_def's registers: nat_max(mr, first(ar)) <= 64
def rr.room.top(+x: Hp.Cx, +ar: Nat, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: SS.Bound,
  +mr: Nat, hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hn: {Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) == True{} : Bool}) ->
  {SX.sx.Room(Nil{}, ar, rs_caller, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), Cg.Cg.r.first(ar)) == True{} : Bool}:
  rr.room.root(x, ar, rs_caller, fs, bd, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), hfr, hn)
