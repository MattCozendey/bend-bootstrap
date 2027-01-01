# roles: the slot of a number
# ===========================
#
# A number below Pt.slots() has a slot of its own. Any other one is past all slots, where a role finds nothing and puts nothing.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Shared/proofs/u32.bend as Ub
import ../../../Pair/tuning.bend as Pt
import ../slots.bend as Ss
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R

# how many numbers have a slot
def Room() -> Nat:
  U32.to_nat(Pt.slots())

def Least(b: Bool, +k: Nat) -> Nat:
  Bool.pick(Nat, b, k, Room())

def Low(+v: U32) -> Nat:
  Least(Nat.is_lt(U32.to_nat(v), Room()), U32.to_nat(v))

# the slots of the ticket v and of the cell v
def Ticket(+v: U32) -> Nat:
  Nat.mul(2n, Low(v))

def Cell(+v: U32) -> Nat:
  1n+Ticket(v)

def least.le(b: Bool, +k: Nat, +e: {Nat.is_lt(k, Room()) == b : Bool}) -> Gc.Le(Least(b, k), Room()):
  match b:
    case True{}:
      K.le.trans(k, 1n+k, Room(), L.le.up(1n, k), K.lt.le(k, Room(), e))
    case False{}:
      K.le.refl(Room())

def low.le(+v: U32) -> Gc.Le(Low(v), Room()):
  least.le(Nat.is_lt(U32.to_nat(v), Room()), U32.to_nat(v), {==})

def More() -> U32:
  U32.inc(Ss.Slots.count())

def more.le() -> Gc.Le(1n+Nat.mul(2n, Room()), U32.to_nat(More())):
  {==}

def cell.fits(+v: U32) -> {Nt.Nat.fits(Cell(v)) == True{} : Bool}:
  Ft.fits.le(Cell(v), More(), K.le.trans(Cell(v), 1n+Nat.mul(2n, Room()), U32.to_nat(More()),
    L.lin([Low(v), Room()], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], (low.le(v), (low.le(v), Unit{})), {==}), more.le()))

def ticket.fits(+v: U32) -> {Nt.Nat.fits(Ticket(v)) == True{} : Bool}:
  Ft.fits.le(Ticket(v), More(), K.le.trans(Ticket(v), 1n+Nat.mul(2n, Room()), U32.to_nat(More()),
    L.lin([Low(v), Room()], L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], (low.le(v), (low.le(v), Unit{})), {==}), more.le()))

# What the code computes
# ----------------------

def num.run(+w: Word(32n), +y: Nt.Wd) -> {Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{w}, y) == Some{Nt.Wd.num{U32.to_nat(U32{w})}} : Maybe<&2, Nt.Wd>}:
  +k = U32.to_nat(U32{w})
  O.fit.yes(Nt.Wd.num{k}, Nt.Nat.fits(k), (%Equal.sym(U32, U32.from_nat(k), U32{w}, Ub.back(U32{w})) : {Nat.is_eq(U32.to_nat(_), k) == True{} : Bool}; K.eq.refl(k)))

def num.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, v: U32, +he: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}) -> R.Num(m, r, g, ls, Rt.Op1(Nt.Op.num{}, e), U32.to_nat(v)):
  match v:
    case U32{+w}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.u32{w}}, he) : {Nt.Exp.op.run(Nt.Op.num{}, _, Nt.State.exp(R.St(m, r, g), Sl.Exp.any(), ls)) == Some{Nt.Wd.num{U32.to_nat(U32{w})}} : Maybe<&2, Nt.Wd>}
      num.run(w, Nt.Wd.none{})

def Exp.least(+n: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.lt{}, n, Rt.N(Room()), n, Rt.N(Room())}

def less.of(b: Bool, +j: Nat, +k: Nat, +e: {Nat.is_lt(j, k) == b : Bool}) -> {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{j}, Nt.Wd.num{k}) == Some{b} : Maybe<&2, Bool>}:
  match b:
    case True{}:
      O.less.yes(j, k, K.lt.le(j, k, e))
    case False{}:
      O.less.no(j, k, K.lt.not(j, k, e))

def least.if(b: Bool, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +n: Nt.Exp, +k: Nat, +hn: R.Num(m, r, g, ls, n, k)) ->
  {Nt.Exp.if.run(Some{b}, Nt.State.exp(R.St(m, r, g), n, ls), Some{Nt.Wd.num{Room()}}) == Some{Nt.Wd.num{Least(b, k)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      hn
    case False{}:
      {==}

def least.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +n: Nt.Exp, +k: Nat, +hn: R.Num(m, r, g, ls, n, k)) -> R.Num(m, r, g, ls, Exp.least(n), Least(Nat.is_lt(k, Room()), k)):
  +b = Nat.is_lt(k, Room())
  %Equal.sym(Maybe<&2, Bool>, Nt.State.test(R.St(m, r, g), Nt.Test.lt{}, n, Rt.N(Room()), ls), Some{b}, R.test.of(m, r, g, ls, Nt.Test.lt{}, n, Rt.N(Room()), k, Room(), b, hn, {==}, less.of(b, k, Room(), {==}))) :
    {Nt.Exp.if.run(_, Nt.State.exp(R.St(m, r, g), n, ls), Some{Nt.Wd.num{Room()}}) == Some{Nt.Wd.num{Least(b, k)}} : Maybe<&2, Nt.Wd>}
  least.if(b, m, r, g, ls, n, k, hn)

# FACT: the slot of a ticket, whatever number it is
def ticket.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +v: U32, +he: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}) -> R.Num(m, r, g, ls, Ss.Slot.ticket(e), Ticket(v)):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Exp.least(Rt.Op1(Nt.Op.num{}, e)), ls), Some{Nt.Wd.num{Low(v)}}, least.exp(m, r, g, ls, Rt.Op1(Nt.Op.num{}, e), U32.to_nat(v), num.exp(m, r, g, ls, e, v, he))) :
    {Nt.Exp.op.run(Nt.Op.mul{}, _, Some{Nt.Wd.num{2n}}) == Some{Nt.Wd.num{Ticket(v)}} : Maybe<&2, Nt.Wd>}
  Ao.mul(Low(v), 2n, ticket.fits(v))

# FACT: and that of a cell
def cell.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +v: U32, +he: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}) -> R.Num(m, r, g, ls, Ss.Slot.cell(e), Cell(v)):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Ss.Slot.ticket(e), ls), Some{Nt.Wd.num{Ticket(v)}}, ticket.exp(m, r, g, ls, e, v, he)) :
    {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{Cell(v)}} : Maybe<&2, Nt.Wd>}
  O.add(Ticket(v), 1n, cell.fits(v))

# Which numbers have a slot
# -------------------------

# FACT: the table has two slots for each number below Room
def count.is() -> {U32.to_nat(Ss.Slots.count()) == Nat.mul(2n, Room()) : Nat}:
  {==}

def least.no(+k: Nat, b: Bool, +e: {Nat.is_lt(k, Room()) == b : Bool}, +le: Gc.Le(Room(), k)) -> {Least(b, k) == Room() : Nat}:
  match b:
    case True{}:
      K.ff({k == Room() : Nat}, L.lin([k, Room()], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (K.lt.le(k, Room(), e), (le, Unit{})), {==}))
    case False{}:
      {==}

# FACT: a number from Pt.slots() on, 2^31 and more too, has its slots at or past the end of the table
def past(+v: U32, +le: Gc.Le(Room(), U32.to_nat(v))) -> Gc.And(Gc.Le(U32.to_nat(Ss.Slots.count()), Ticket(v)), Gc.Le(U32.to_nat(Ss.Slots.count()), Cell(v))):
  +e = {least.no(U32.to_nat(v), Nat.is_lt(U32.to_nat(v), Room()), {==}, le) : {Low(v) == Room() : Nat}}
  +c = U32.to_nat(Ss.Slots.count())
  +t = {(%Equal.sym(Nat, Low(v), Room(), e) : Gc.Le(c, Nat.mul(2n, _)); L.le.eq(c, Nat.mul(2n, Room()), count.is())) : Gc.Le(c, Ticket(v))}
  (t, K.le.trans(c, Ticket(v), Cell(v), t, L.le.up(1n, Ticket(v))))

# FACT: such a slot is free in every table
def free(+v: U32, +le: Gc.Le(Room(), U32.to_nat(v)), +xs: T.Slots(), +hc: Gc.Le(T.Len(xs), U32.to_nat(Ss.Slots.count()))) -> Gc.And({T.At(xs, Ticket(v)) == None{} : T.Slot()}, {T.At(xs, Cell(v)) == None{} : T.Slot()}):
  +c = U32.to_nat(Ss.Slots.count())
  +t = K.p2.fst(Gc.Le(c, Ticket(v)), Gc.Le(c, Cell(v)), past(v, le))
  +d = K.p2.snd(Gc.Le(c, Ticket(v)), Gc.Le(c, Cell(v)), past(v, le))
  (T.at.past(xs, Ticket(v), K.le.trans(T.Len(xs), c, Ticket(v), hc, t)), T.at.past(xs, Cell(v), K.le.trans(T.Len(xs), c, Cell(v), hc, d)))
