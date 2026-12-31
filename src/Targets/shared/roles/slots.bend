import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../Pair/tuning.bend as Pt

# Slots
# =====
#
# What a role knows of a small number: the ticket of a call, or the cell of a value that came. The
# slot of a number is a place in the memory, so it costs the same however many there are. The
# slots are in front of the nursery: the functions of a role take a layout whose nursery starts
# after them. A role gives a number again as soon as it can, since a collection moves the values of
# all slots up to the last one that is used.

type State is Data:
  # nothing is known of the number
  State.free{}
  # a call without an answer
  State.open{}
  # a call that this role runs
  State.local{}
  State.value{}

def State.number(s: State) -> Nat:
  match s:
    case State.free{}:
      0n
    case State.open{}:
      1n
    case State.local{}:
      2n
    case State.value{}:
      3n

# how many slots there are: one for each ticket and one for each cell. Each slot takes two words
def Slots.count() -> U32:
  U32.shl(Pt.slots())

# the layout y, with the slots in front of a smaller nursery. The old space starts where it did
def Layout.role(y: Rt.Layout) -> Rt.Layout:
  match y:
    case Rt.Layout{start, nursery, spare, slack, pages, grow, input, extra}:
      +size = U32.shl(Slots.count())
      Rt.Layout{U32.add(start, size), U32.sub(nursery, size), spare, slack, pages, grow, input, extra}

# where the slots are, and how many
type Slots is Data:
  Slots{at: Nat, count: Nat}

# y: the layout of the target
def Slots.of(y: Rt.Layout) -> Slots:
  Slots{Rt.Layout.start(y), U32.to_nat(Slots.count())}

# the word of the memory, one of those that no function of the runtime uses, that has the number
# of slots up to the last one that is used
def Used.at() -> Nat:
  31n

def Exp.used() -> Nt.Exp:
  Nt.Exp.load{Rt.A(Used.at()), 0n}

# the slot of the ticket or of the cell with the number e, a U32. A number from Pt.slots() on is past
# all slots: twice as much could have more than 32 bits, and be the slot of another one
def Slot.ticket(e: Nt.Exp) -> Nt.Exp:
  +n = Rt.Op1(Nt.Op.num{}, e)
  +most = Rt.N(U32.to_nat(Pt.slots()))
  Nt.Exp.op{Nt.Op.mul{}, Nt.Exp.if{Nt.Test.lt{}, n, most, n, most}, Rt.N(2n)}

def Slot.cell(e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.add{}, Slot.ticket(e), Rt.N(1n)}

# the address of the states, and of the values
def Slots.states(s: Slots) -> Nat:
  match s:
    case Slots{at, _}:
      at

def Slots.values(s: Slots) -> Nat:
  match s:
    case Slots{at, count}:
      Nat.add(at, count)

def Slots.most(s: Slots) -> Nat:
  match s:
    case Slots{_, count}:
      count

# what the slot i has
def Slot.state(s: Slots, +i: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.lt{}, i, Exp.used(), Nt.Exp.load{Rt.Plus(Rt.A(Slots.states(s)), i), 0n}, Rt.N(0n)}

# the value of a slot that is not free
def Slot.value(s: Slots, i: Nt.Exp) -> Nt.Exp:
  Nt.Exp.load{Rt.Plus(Rt.A(Slots.values(s)), i), 0n}

# whether the slot i has the state t
def Slot.is(s: Slots, i: Nt.Exp, t: State, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Rt.Eq(Slot.state(s, i), Rt.N(State.number(t)), h, m)

def Slots.set(+s: Slots, +i: Nt.Exp, t: Nt.Exp, v: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.store{Rt.Plus(Rt.A(Slots.states(s)), i), 0n, t, Nt.Ins.store{Rt.Plus(Rt.A(Slots.values(s)), i), 0n, v, c}}

def Code.put(b: Nat) -> Nat:
  b

def Code.free(b: Nat) -> Nat:
  Nat.add(1n, b)

def Code.trim(b: Nat) -> Nat:
  Nat.add(2n, b)

# how many functions there are
def Code.count() -> Nat:
  3n

# i, t, v: the slot i gets the state t and the value v; none when there is no such slot. Slots
# below it that were not used are free
def Fun.put(+b: Nat, +s: Slots) -> Nt.Fun:
  +i = Rt.L(0n)
  Rt.Def(Code.put(b), 3n, Rt.Lt(i, Exp.used(), Slots.set(s, i, Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n})),
    Rt.Lt(i, Rt.N(Slots.most(s)), Slots.set(s, Exp.used(), Rt.N(0n), Rt.W(Nt.Wd.nil{}),
      Nt.Ins.store{Rt.A(Used.at()), 0n, Nt.Exp.op{Nt.Op.add{}, Exp.used(), Rt.N(1n)}, Rt.Go(Code.put(b), [i, Rt.L(1n), Rt.L(2n)])}), Rt.Ret(Nt.Wd.none{}))))

# give the slot i the state t and the value v, and bind none or a number
def Slot.put(b: Nat, i: Nt.Exp, t: State, v: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Code.put(b), [i, Rt.N(State.number(t)), v], c}

# i: the slot i is free
def Fun.free(+b: Nat, +s: Slots) -> Nt.Fun:
  Rt.Def(Code.free(b), 1n, Rt.Lt(Rt.L(0n), Exp.used(), Slots.set(s, Rt.L(0n), Rt.N(State.number(State.free{})), Rt.W(Nt.Wd.nil{}), Rt.Go(Code.trim(b), [])), Rt.Ret(Nt.Wd.num{0n})))

# leave out the free slots at the end. Each one was put there once, so this adds nothing to the
# cost of a slot
def Fun.trim(+b: Nat, s: Slots) -> Nt.Fun:
  +last = Rt.L(0n)
  Rt.Def(Code.trim(b), 0n, Rt.Eq(Exp.used(), Rt.N(0n), Rt.Ret(Nt.Wd.num{0n}), Nt.Ins.let{Rt.Sub(Exp.used(), Rt.N(1n)),
    Slot.is(s, last, State.free{}, Nt.Ins.store{Rt.A(Used.at()), 0n, last, Rt.Go(Code.trim(b), [])}, Rt.Ret(Nt.Wd.num{0n}))}))

# the slot i is free, and its number can be used again. Binds a number
def Slot.free(b: Nat, i: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Code.free(b), [i], c}

def Slots.funs(+b: Nat, +s: Slots) -> List<&2, Nt.Fun>:
  [Fun.put(b, s), Fun.free(b, s), Fun.trim(b, s)]
