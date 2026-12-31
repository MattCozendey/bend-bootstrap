# roles: what a role has of the things that both sides know
# =========================================================
#
# Talk (../../../Pair/role.bend) says what both sides know: cells, offers and calls. A role has slots for them
# (slots_table.bend) and some low words. Main.has and Worker.has say how the two belong together, before and after each
# command of a row; for main from its first command on, which is Say.begin. What Reg.next holds between two steps is not
# here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ../slots.bend as Ss
import ../main.bend as Ma
import ../worker.bend as Wk
import ./slots_table.bend as T
import ./slots_number.bend as Nu
import ./call_spec.bend as C

# What the slots stand for
# ------------------------

# t: the state of the slot, less 1, as in T.Full. v: what its word stands for
type Seen is Data:
  Seen{t: Nat, v: Fl.Val}

# None: a free slot
def Seens() -> Data:
  List<&2, Maybe<&2, Seen>>

def Seens.at(ss: Seens(), i: Nat) -> Maybe<&2, Seen>:
  match ss i:
    case Nil{} _: None{}
    case Con{s, _} 0n: s
    case Con{_, rest} 1n+p: Seens.at(rest, p)

def Seen.held(s: Maybe<&2, Seen>, x: T.Slot(), +m: T.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>) -> Data:
  match s x:
    case None{} None{}: Unit
    case Some{Seen{t, +v}} Some{T.Full{u, w}}: Gc.And({u == t : Nat}, Gc.And({Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(v), m, new, old, w)))
    case None{} Some{_}: Empty
    case Some{_} None{}: Empty

def Seens.held(ss: Seens(), xs: T.Slots(), +m: T.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>) -> Data:
  match ss xs:
    case Nil{} Nil{}: Unit
    case Con{s, rest} Con{x, more}: Gc.And(Seen.held(s, x, m, new, old), Seens.held(rest, more, m, new, old))
    case Nil{} Con{_, _}: Empty
    case Con{_, _} Nil{}: Empty

# a collection reads the value of a free slot, too. v: the address of the first value
def Gaps(xs: T.Slots(), +m: T.Mem(), +v: Nat) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{None{}, rest}: Gc.And({Nt.Mem.get(m, v) == Nt.Wd.nil{} : Nt.Wd}, Gaps(rest, m, 1n+v))
    case Con{Some{_}, rest}: Gaps(rest, m, 1n+v)

# the table at a, of c slots, stands for ss
def Table(+ss: Seens(), +xs: T.Slots(), +m: T.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +c: Nat) -> Data:
  Gc.And(T.Table(xs, m, a, c), Gc.And(Gaps(xs, m, Nat.add(a, c)), Seens.held(ss, xs, m, new, old)))

# The cells
# ---------

# v is the function that a helper makes of the offer o (call.read of call_laws.bend). cs: the cuts of the helper
def Offer.made(o: Pa.Offer, +cs: List<&2, Cu.Cut>, +v: Fl.Val) -> Data:
  match o:
    case Pa.Offer{+f, +vs, _}: Hp.Ex(Nt.Fn, k => Gc.And(C.Cuts.has(cs, f, k, Fl.Val.length(vs)), {v == Fl.Val.fun{k, vs} : Fl.Val}))

def Item.made(x: B.Item, +cs: List<&2, Cu.Cut>, +v: Fl.Val) -> Data:
  match x:
    case B.Item.val{u}: {v == u : Fl.Val}
    case B.Item.hole{}: Empty
    case B.Item.call{o}: Offer.made(o, cs, v)

# the slot of a cell has its item. Or it is free: a role can fail to read a block, and a number can have no slot
def Cell.seen(s: Maybe<&2, Seen>, x: B.Item, +cs: List<&2, Cu.Cut>) -> Data:
  match s:
    case None{}: Unit
    case Some{Seen{t, +v}}: Gc.And({t == 2n : Nat}, Item.made(x, cs, v))

def Got.seen(got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: Seens()) -> Data:
  match got:
    case Nil{}: Unit
    case Con{Pr.Row{+k, x}, rest}: Gc.And(Cell.seen(Seens.at(ss, Nu.Cell(k)), x, cs), Got.seen(rest, cs, ss))

# The offers of main
# ------------------

type Now is Data:
  Now.open{}
  Now.local{}
  Now.value{v: Fl.Val}

# an offer whose frame of the join is on the stack
type Mine is Data:
  Mine{o: Pa.Offer, now: Now}

def Now.seen(n: Now) -> Seen:
  match n:
    case Now.open{}: Seen{0n, Fl.Val.nil{}}
    case Now.local{}: Seen{1n, Fl.Val.nil{}}
    case Now.value{v}: Seen{2n, v}

def Now.offer(n: Now, o: Pa.Offer) -> Maybe<&2, Pr.Open>:
  match n:
    case Now.open{}: Some{Pr.Open{None{}, o}}
    case Now.local{}: None{}
    case Now.value{_}: None{}

# the last offer comes first. Tickets count from 1
def Mines.seen(ms: List<&2, Mine>, +open: Pr.Table(Pr.Open), +ss: Seens()) -> Data:
  match ms:
    case Nil{}: Unit
    case Con{Mine{o, +n}, +rest}:
      +t = {1n+List.length(&2, Mine, rest) : Nat}
      Gc.And({Seens.at(ss, Nat.mul(2n, t)) == Some{Now.seen(n)} : Maybe<&2, Seen>},
        Gc.And({Pr.Table.get(~Pr.Open, open, U32.from_nat(t)) == Now.offer(n, o) : Maybe<&2, Pr.Open>}, Mines.seen(rest, open, ss)))

# no other offer is open, so the next ticket is free
def Opens.below(open: Pr.Table(Pr.Open), +n: Nat) -> Data:
  match open:
    case Nil{}: Unit
    case Con{Pr.Row{+k, _}, rest}: Gc.And(Gc.And(Gc.Le(1n, U32.to_nat(k)), Gc.Le(U32.to_nat(k), n)), Opens.below(rest, n))

def Main.has(t: Pr.Talk, +ms: List<&2, Mine>, +ss: Seens(), +m: T.Mem()) -> Data:
  match t:
    case Pr.Talk{got, _, _, _, +open, work, _, _}:
      +n = List.length(&2, Mine, ms)
      Gc.And(Got.seen(got, Nil{}, ss), Gc.And(Gc.And({work == Nil{} : Pr.Table(Pa.Offer)}, Gc.Le(n, Ma.Open.most())),
        Gc.And({Nt.Mem.get(m, Ma.Ticket.at()) == Nt.Wd.num{1n+n} : Nt.Wd}, Gc.And(Mines.seen(ms, open, ss), Opens.below(open, n)))))

# what the claims of the rows so far say of the offers
def Mines.right(+r: Pr.Run, ms: List<&2, Mine>) -> Type:
  match ms:
    case Nil{}: Unit
    case Con{Mine{+o, Now.value{+v}}, rest}: Pr.Offer.gives(r, o, v) & Mines.right(r, rest)
    case Con{Mine{_, Now.open{}}, rest}: Mines.right(r, rest)
    case Con{Mine{_, Now.local{}}, rest}: Mines.right(r, rest)

# The calls of a helper
# ---------------------

# a call that runs or that is done
type Call is Data:
  Call{t: U32, o: Pa.Offer}

# a call that waits. None: nobody needs it any more
type Next is Data:
  Next{t: U32, o: Maybe<&2, Pa.Offer>}

def Nexts() -> Data:
  List<&2, Next>

def Nexts.names(qs: Nexts()) -> List<&2, U32>:
  match qs:
    case Nil{}: Nil{}
    case Con{Next{t, _}, rest}: Con{t, Nexts.names(rest)}

def Calls.names(cs: List<&2, Call>, tail: List<&2, U32>) -> List<&2, U32>:
  match cs:
    case Nil{}: tail
    case Con{Call{t, _}, rest}: Con{t, Calls.names(rest, tail)}

def Names.miss(ts: List<&2, U32>, +t: U32) -> Bool:
  match ts:
    case Nil{}: True{}
    case Con{u, rest}: Bool.not(U32.is_eq(u, t)) && Names.miss(rest, t)

def Names.differ(ts: List<&2, U32>) -> Bool:
  match ts:
    case Nil{}: True{}
    case Con{+t, +rest}: Names.miss(rest, t) && Names.differ(rest)

# 1 more than the ticket of the first call; 0 when there is none
def Nexts.first(qs: Nexts()) -> Nat:
  match qs:
    case Nil{}: 0n
    case Con{Next{t, _}, _}: 1n+U32.to_nat(t)

def Nexts.last(qs: Nexts(), n: Nat) -> Nat:
  match qs:
    case Nil{}: n
    case Con{Next{t, _}, rest}: Nexts.last(rest, 1n+U32.to_nat(t))

# opq: a call that the helper could not read, so it will say that it has no value for it
def Next.made(o: Maybe<&2, Pa.Offer>, +cs: List<&2, Cu.Cut>, +v: Fl.Val) -> Data:
  match o:
    case None{}: {v == Fl.Val.nil{} : Fl.Val}
    case Some{o}: Gc.Alt({v == Fl.Val.opq{} : Fl.Val}, Offer.made(o, cs, v))

# the queue, from the first call to the last one. The state of a slot leads to the next one
def Nexts.seen(qs: Nexts(), +cs: List<&2, Cu.Cut>, +work: Pr.Table(Pa.Offer), +ss: Seens()) -> Data:
  match qs:
    case Nil{}: Unit
    case Con{Next{+t, +o}, +rest}:
      Gc.And(Gc.And(Gc.Le(1n+U32.to_nat(t), Nu.Room()), {Pr.Table.get(~Pa.Offer, work, t) == o : Maybe<&2, Pa.Offer>}),
        Gc.And(Hp.Ex(Fl.Val, v => Gc.And({Seens.at(ss, Nu.Ticket(t)) == Some{Seen{Nexts.first(rest), v}} : Maybe<&2, Seen>}, Next.made(o, cs, v))),
          Nexts.seen(rest, cs, work, ss)))

def Calls.seen(cs: List<&2, Call>, +work: Pr.Table(Pa.Offer)) -> Data:
  match cs:
    case Nil{}: Unit
    case Con{Call{+t, o}, rest}: Gc.And({Pr.Table.get(~Pa.Offer, work, t) == Some{o} : Maybe<&2, Pa.Offer>}, Calls.seen(rest, work))

# i is twice the ticket of a call that waits
def Nexts.have(qs: Nexts(), +i: Nat) -> Bool:
  match qs:
    case Nil{}: False{}
    case Con{Next{+t, _}, rest}: Nat.is_eq(Nu.Ticket(t), i) || Nexts.have(rest, i)

# the slots of all other tickets are free: the code takes any other one for a call that waits. even: whether i is even
def Nexts.only(ss: Seens(), +qs: Nexts(), +i: Nat, +even: Bool) -> Data:
  match ss:
    case Nil{}: Unit
    case Con{None{}, rest}: Nexts.only(rest, qs, 1n+i, Bool.not(even))
    case Con{Some{_}, rest}: Gc.And({Bool.not(even) || Nexts.have(qs, i) == True{} : Bool}, Nexts.only(rest, qs, 1n+i, Bool.not(even)))

# the call that runs, if there is one
def Busy.has(run: List<&2, Call>, +m: T.Mem()) -> Data:
  match run:
    case Nil{}: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}
    case Con{Call{U32{w}, _}, Nil{}}: Gc.And({Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(m, Wk.Ticket.at()) == Nt.Wd.u32{w} : Nt.Wd})
    case Con{_, Con{_, _}}: Empty

def Last.has(+qs: Nexts(), +m: T.Mem()) -> Data:
  match qs:
    case Nil{}: Unit
    case Con{q, rest}: {Nt.Mem.get(m, Wk.Last.at()) == Nt.Wd.num{Nexts.last(Con{q, rest}, 0n)} : Nt.Wd}

# run: the call that runs; ds: those that are done in this step, before the message says it (none while a row is read);
# qs: those that wait
def Worker.has(t: Pr.Talk, +cs: List<&2, Cu.Cut>, +run: List<&2, Call>, +ds: List<&2, Call>, +qs: Nexts(), +ss: Seens(), +m: T.Mem()) -> Data:
  match t:
    case Pr.Talk{got, _, _, _, open, +work, _, _}:
      Gc.And(Got.seen(got, cs, ss), Gc.And(Gc.And({open == Nil{} : Pr.Table(Pr.Open)}, {Names.differ(Calls.names(run, Calls.names(ds, Nexts.names(qs)))) == True{} : Bool}),
        Gc.And(Gc.And(Busy.has(run, m), Gc.And({Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{Nexts.first(qs)} : Nt.Wd}, Last.has(qs, m))),
          Gc.And(Gc.And(Calls.seen(run, work), Calls.seen(ds, work)), Gc.And(Nexts.seen(qs, cs, work, ss), Nexts.only(ss, qs, 0n, True{}))))))
