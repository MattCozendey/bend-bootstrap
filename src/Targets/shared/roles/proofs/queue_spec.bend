# roles: the calls that wait in a helper
# ======================================
#
# Fun.submit, Fun.cancel and Fun.next of ../worker.bend, against what both sides know of the calls (Talk of Pair/role.bend).
# Worker.has (talk_held.bend) holds before and after each of them.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ../slots.bend as Ss
import ../worker.bend as Wk
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_number.bend as Nu
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts

# the slots at a: two for each number that has one
def Slots(+a: Nat) -> Ss.Slots:
  Ss.Slots{a, U32.to_nat(Ss.Slots.count())}

# what stays as it is while a row is read
type Place is Data:
  Place{b: Nat, a: Nat, end: Nat, r: Gc.Regs, g: Hp.Eng, new: List<&2, Gc.Spot>, old: List<&2, Gc.Spot>, cs: List<&2, Cu.Cut>, fs: List<&2, Nt.Fun>}

# the functions are there; the slots are in the memory, after the words of a role and in front of all cells
def Place.fine(p: Place) -> Data:
  match p:
    case Place{+b, +a, +end, _, +g, +new, +old, _, +fs}:
      +c = U32.to_nat(Ss.Slots.count())
      Gc.And(Gc.And(Gc.Le(40n, a), Ts.Low(new, old, Nat.add(c, Nat.add(a, c)))),
        Gc.And(R.Place(a, c, end, g), Gc.Funs.in(Con{Wk.Fun.next(b, Slots(a)), Con{Wk.Fun.submit(b, Slots(a)), Con{Wk.Fun.cancel(b, Slots(a)), Ss.Slots.funs(Wk.Code.slots(b), Slots(a))}}}, fs)))

# there is place for a cell of two words, for which Fun.next asks: else a collection comes first
def Place.room(p: Place) -> Data:
  match p:
    case Place{_, _, +end, +r, _, _, _, _, _}: Gc.And(Gc.Regs.room(r, 2n), Gc.Le(Hp.Regs.lim(r), end))

# the helper with the memory m knows t. run: the call that runs; qs: those that wait
def Knows(p: Place, +t: Pr.Talk, +run: List<&2, Th.Call>, +qs: Th.Nexts(), +m: T.Mem()) -> Data:
  match p:
    case Place{_, +a, _, _, _, +new, +old, +cs, _}:
      Hp.Ex(Th.Seens(), ss => Hp.Ex(T.Slots(), xs => Gc.And(Th.Table(ss, xs, m, new, old, a, U32.to_nat(Ss.Slots.count())), Th.Worker.has(t, cs, run, Nil{}, qs, ss, m))))

def Place.state(p: Place, m: T.Mem()) -> Nt.State:
  match p:
    case Place{_, _, _, r, +g, _, _, _, _}: Hp.State.of(m, r, g)

def Place.run(p: Place, +q: Nat, f: Nat -> Nat, +ws: List<&2, Nt.Wd>, +m: T.Mem()) -> Nt.Res:
  match p:
    case Place{b, _, _, r, +g, _, _, _, +fs}: Gc.Fn.run(q, Nt.Fn.rt{f(b)}, ws, Hp.State.of(m, r, g), fs)

# the heap has what it had
def Keeps(p: Place, +m: T.Mem(), +n: T.Mem()) -> Data:
  match p:
    case Place{_, _, _, _, _, +new, +old, _, _}: Ah.Keeps(m, new, old, n, new, old)

# w is what the helper has for the call o: its function, or opq when it could not read the block
def Call.held(p: Place, +o: Pa.Offer, +m: T.Mem(), +w: Nt.Wd) -> Data:
  match p:
    case Place{_, _, _, _, _, +new, +old, +cs, _}:
      Hp.Ex(Fl.Val, v => Gc.And(Th.Next.made(Some{o}, cs, v), Gc.And({Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(v), m, new, old, w))))

# the words of a reader (0 to 30), Made.at and the j words from the address e on are in n as in m
def Stays(+m: T.Mem(), +n: T.Mem(), +e: Nat, +j: Nat) -> Data:
  Gc.And({Hp.Mem.words(31n, n, 0n) == Hp.Mem.words(31n, m, 0n) : T.Mem()}, Gc.And({Nt.Mem.get(n, Wk.Made.at()) == Nt.Mem.get(m, Wk.Made.at()) : Nt.Wd}, {Hp.Mem.words(j, n, e) == Hp.Mem.words(j, m, e) : T.Mem()}))

# e is past the slots
def Place.past(p: Place, +e: Nat) -> Data:
  match p:
    case Place{_, +a, _, _, _, _, _, _, _}:
      +c = U32.to_nat(Ss.Slots.count())
      Gc.Le(Nat.add(c, Nat.add(a, c)), e)

# the run ends with a number, and the helper knows t, while the same call runs. e, j: the words of the row, or any others past the slots
def Knew(+p: Place, +t: Pr.Talk, +run: List<&2, Th.Call>, +m: T.Mem(), +e: Nat, +j: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(T.Mem(), n => Hp.Ex(Th.Nexts(), qs => Gc.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Place.state(p, n)} : Nt.Res}, Gc.And(Knows(p, t, run, qs, n), Gc.And(Keeps(p, m, n), Stays(m, n, e, j))))))

# or the ticket k has no slot, and nothing changed
def Submitted(+p: Place, +t: Pr.Talk, +run: List<&2, Th.Call>, +k: U32, +m: T.Mem(), +e: Nat, +j: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And(Gc.Le(Nu.Room(), U32.to_nat(k)), {r == Nt.Res.ret{Nt.Wd.none{}, Place.state(p, m)} : Nt.Res}), Knew(p, t, run, m, e, j, r))

# the same, where the call that runs can be the one that ends: then Reg.next is nil
def Canceled(+p: Place, +t: Pr.Talk, +run: List<&2, Th.Call>, +m: T.Mem(), +e: Nat, +j: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Knew(p, t, run, m, e, j, r), Hp.Ex(T.Mem(), n => Hp.Ex(Th.Nexts(), qs => Gc.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Nt.State.set(Place.state(p, n), Nt.Reg.next(), Nt.Wd.nil{})} : Nt.Res}, Gc.And(Knows(p, t, Nil{}, qs, n), Gc.And(Keeps(p, m, n), Stays(m, n, e, j)))))))

# all words below the slots are in n as in m, but the number of the slots (31), Ticket.at() and First.at()
def Rests(+m: T.Mem(), +n: T.Mem()) -> Data:
  Gc.And({Hp.Mem.words(31n, n, 0n) == Hp.Mem.words(31n, m, 0n) : T.Mem()}, Gc.And({Hp.Mem.words(3n, n, Wk.Busy.at()) == Hp.Mem.words(3n, m, Wk.Busy.at()) : T.Mem()}, {Hp.Mem.words(3n, n, Wk.Last.at()) == Hp.Mem.words(3n, m, Wk.Last.at()) : T.Mem()}))

# and so are the cells
def Left(+m: T.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: T.Mem()) -> Data:
  Gc.And(Ah.Keeps(m, new, old, n, new, old), Rests(m, n))

# the first call that somebody still needs, and those after it
type Turn is Data:
  Turn{t: U32, o: Pa.Offer, qs: Th.Nexts()}

def Nexts.turn(qs: Th.Nexts()) -> Maybe<&2, Turn>:
  match qs:
    case Nil{}: None{}
    case Con{Th.Next{t, Some{o}}, rest}: Some{Turn{t, o, rest}}
    case Con{Th.Next{_, None{}}, rest}: Nexts.turn(rest)

# the helper knows t, and the call c runs as soon as Ins.start says so in the word Busy.at. No call is there now
def Ready(+p: Place, +t: Pr.Talk, c: Th.Call, +qs: Th.Nexts(), +m: T.Mem()) -> Data:
  match c:
    case Th.Call{+k, o}: Gc.And(Knows(p, t, [Th.Call{k, o}], qs, Nt.Wds.set(m, Wk.Busy.at(), Nt.Wd.num{1n})), {Nt.Mem.get(m, Wk.Ticket.at()) == S.Wd.u32(k) : Nt.Wd})

# q: the steps that are left. No call is left: the step ends. Else the call starts, with its ticket in the word for it: the
# locals are the ticket, its slot, the state and the value of the slot, and what Slot.free gave
def Begun(+p: Place, +t: Pr.Talk, u: Maybe<&2, Turn>, +m: T.Mem(), +q: Nat, +r: Nt.Res) -> Data:
  match p u:
    case Place{+b, +a, +end, +rs, +g, +new, +old, +cs, +fs} None{}:
      Hp.Ex(T.Mem(), n => Hp.Ex(Nat, k => Gc.And({r == Gc.Fn.run(k, Nt.Fn.rt{Wk.Code.finish(b)}, [Nt.Wd.nil{}], Hp.State.of(n, rs, g), fs) : Nt.Res}, Gc.And(Gc.Le(q, k),
        Gc.And(Knows(Place{b, a, end, rs, g, new, old, cs, fs}, t, Nil{}, Nil{}, n), Left(m, new, old, n))))))
    case Place{+b, +a, +end, +rs, +g, +new, +old, +cs, +fs} Some{Turn{+tk, +o, +qs}}:
      +pl = {Place{b, a, end, rs, g, new, old, cs, fs} : Place}
      Hp.Ex(T.Mem(), n => Hp.Ex(Nat, k => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, st => Gc.And({r == Nt.Ins.run(k, Wk.Ins.start(Rt.L(3n), 5n), [S.Wd.u32(tk), Nt.Wd.num{Nu.Ticket(tk)}, Nt.Wd.num{st}, w, Nt.Wd.num{0n}], Hp.State.of(n, rs, g), fs) : Nt.Res}, Gc.And(Gc.Le(q, k),
        Gc.And(Call.held(pl, o, n, w), Gc.And(Ready(pl, t, Th.Call{tk, o}, qs, n), Left(m, new, old, n)))))))))

# steps for a put, a free and a trim, whatever the table has
def Steps() -> Nat:
  Nat.add(16n, Nat.mul(8n, Nu.Room()))
