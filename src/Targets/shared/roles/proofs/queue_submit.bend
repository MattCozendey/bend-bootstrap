# roles: a call comes to a helper
# ===============================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Shared/proofs/u32.bend as Ub
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ../slots.bend as Ss
import ../worker.bend as Wk
import ./slots_table.bend as T
import ./slots_number.bend as Nu
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./queue_facts.bend as Qf
import ./queue_links.bend as Ql
import ./queue_run.bend as Qr
import ./queue_spec.bend as Q
import ./queue_stays.bend as Sy

def Count() -> Nat:
  U32.to_nat(Ss.Slots.count())

# where the slots end
def Top(+a: Nat) -> Nat:
  Nat.add(Count(), Nat.add(a, Count()))

# The calls that run
# ------------------

def miss.if(b: Bool, +work: Qf.Works(), +t: U32, +k: U32, +o: Pa.Offer, +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +g: {Pr.Table.get(~Pa.Offer, work, t) == Some{o} : Qf.Item()}, +e: {U32.is_eq(t, k) == b : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: K.none.some(Pa.Offer, {False{} == True{} : Bool}, o, Equal.trans(Qf.Item(), None{}, Pr.Table.get(~Pa.Offer, work, k), Some{o}, Equal.sym(Qf.Item(), Pr.Table.get(~Pa.Offer, work, k), None{}, no), (%Ub.u32.eq(t, k, e) : {Pr.Table.get(~Pa.Offer, work, _) == Some{o} : Qf.Item()}; g)))

# a slot whose ticket waits
def sole.have(+e: Bool, +qs: H.Nexts(), +i: Nat, +x: H.Seen, +h: {H.Nexts.have(qs, i) == True{} : Bool}) -> Qf.Sole(Some{x}, e, H.Nexts.have(qs, Nat.add(i, 0n))):
  %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : {Bool.not(e) || H.Nexts.have(qs, _) == True{} : Bool}
  %Equal.sym(Bool, H.Nexts.have(qs, i), True{}, h) : {Bool.not(e) || _ == True{} : Bool}
  K.or.t(Bool.not(e))

def runs.miss(run: List<&2, H.Call>, +work: Qf.Works(), +qs: H.Nexts(), +k: U32, +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +m: Qf.Miss(qs, k), h: H.Calls.seen(run, work)) -> {H.Names.miss(H.Calls.names(run, H.Nexts.names(qs)), k) == True{} : Bool}:
  match run h:
    case Nil{} _: m
    case Con{H.Call{+t, +o}, +rest} Tuple{+g, more}:
      K.and.i(Bool.not(U32.is_eq(t, k)), H.Names.miss(H.Calls.names(rest, H.Nexts.names(qs)), k), miss.if(U32.is_eq(t, k), work, t, k, o, no, g, {==}), runs.miss(rest, work, qs, k, no, m, more))

def runs.more(run: List<&2, H.Call>, +qs: H.Nexts(), +k: U32, +o: Qf.Item(), +t: U32, +ne: {U32.is_eq(k, t) == False{} : Bool}, +m: {H.Names.miss(H.Calls.names(run, H.Nexts.names(qs)), t) == True{} : Bool}) -> {H.Names.miss(H.Calls.names(run, H.Nexts.names(Qf.Snoc(qs, H.Next{k, o}))), t) == True{} : Bool}:
  match run m:
    case Nil{} +m1: Qf.miss.snoc(qs, k, o, t, Np.eq.sym(k, t, False{}, ne), m1)
    case Con{H.Call{+u, _}, +rest} +m1:
      +r = H.Names.miss(H.Calls.names(rest, H.Nexts.names(qs)), t)
      K.and.i(Bool.not(U32.is_eq(u, t)), H.Names.miss(H.Calls.names(rest, H.Nexts.names(Qf.Snoc(qs, H.Next{k, o}))), t), K.and.l(Bool.not(U32.is_eq(u, t)), r, m1), runs.more(rest, qs, k, o, t, ne, K.and.r(Bool.not(U32.is_eq(u, t)), r, m1)))

def runs.snoc(run: List<&2, H.Call>, +qs: H.Nexts(), +k: U32, +o: Qf.Item(), +m: {H.Names.miss(H.Calls.names(run, H.Nexts.names(qs)), k) == True{} : Bool}, +d: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}) -> {H.Names.differ(H.Calls.names(run, H.Nexts.names(Qf.Snoc(qs, H.Next{k, o})))) == True{} : Bool}:
  match run m d:
    case Nil{} +m1 +d1: Qf.differ.snoc(qs, k, o, m1, d1)
    case Con{H.Call{+u, _}, +rest} +m1 +d1:
      +l = {H.Calls.names(rest, H.Nexts.names(qs)) : List<&2, U32>}
      +l2 = {H.Calls.names(rest, H.Nexts.names(Qf.Snoc(qs, H.Next{k, o}))) : List<&2, U32>}
      K.and.i(H.Names.miss(l2, u), H.Names.differ(l2), runs.more(rest, qs, k, o, u, Np.eq.sym(u, k, False{}, K.not.t(U32.is_eq(u, k), K.and.l(Bool.not(U32.is_eq(u, k)), H.Names.miss(l, k), m1))), K.and.l(H.Names.miss(l, u), H.Names.differ(l), d1)),
        runs.snoc(rest, qs, k, o, K.and.r(Bool.not(U32.is_eq(u, k)), H.Names.miss(l, k), m1), K.and.r(H.Names.miss(l, u), H.Names.differ(l), d1)))

def runs.queue(run: List<&2, H.Call>, +qs: H.Nexts(), +d: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}) -> Qf.Differ(qs):
  match run d:
    case Nil{} d1: d1
    case Con{H.Call{+u, _}, +rest} +d1: runs.queue(rest, qs, K.and.r(H.Names.miss(H.Calls.names(rest, H.Nexts.names(qs)), u), H.Names.differ(H.Calls.names(rest, H.Nexts.names(qs))), d1))

def calls.put(rs: List<&2, H.Call>, +x: Qf.Item(), +work: Qf.Works(), +k: U32, +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, h: H.Calls.seen(rs, work)) -> H.Calls.seen(rs, Qf.Work(x, work, k)):
  match rs h:
    case Nil{} _: Unit{}
    case Con{H.Call{+t, +o}, +rest} Tuple{+g, more}:
      (Equal.trans(Qf.Item(), Pr.Table.get(~Pa.Offer, Qf.Work(x, work, k), t), Pr.Table.get(~Pa.Offer, work, t), Some{o}, Qf.work.other(x, work, k, t, Np.eq.sym(t, k, False{}, K.not.t(U32.is_eq(t, k), miss.if(U32.is_eq(t, k), work, t, k, o, no, g, {==})))), g), calls.put(rest, x, work, k, no, more))

def busy.keep(run: List<&2, H.Call>, +m: T.Mem(), +n: T.Mem(), +e33: {Nt.Mem.get(n, Wk.Busy.at()) == Nt.Mem.get(m, Wk.Busy.at()) : Nt.Wd}, +e32: {Nt.Mem.get(n, Wk.Ticket.at()) == Nt.Mem.get(m, Wk.Ticket.at()) : Nt.Wd}, h: H.Busy.has(run, m)) -> H.Busy.has(run, n):
  match run h:
    case Nil{} e: Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.Busy.at()), Nt.Mem.get(m, Wk.Busy.at()), Nt.Wd.num{0n}, e33, e)
    case Con{H.Call{U32{+w}, _}, Nil{}} Tuple{e, f}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.Busy.at()), Nt.Mem.get(m, Wk.Busy.at()), Nt.Wd.num{1n}, e33, e), Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.Ticket.at()), Nt.Mem.get(m, Wk.Ticket.at()), Nt.Wd.u32{w}, e32, f))
    case Con{_, Con{_, _}} e: e

# What the helper knows
# ---------------------

# Worker.has without the parts of the talk that a helper does not look at
def Has(+got: Pr.Blocks(), +work: Qf.Works(), +cs: List<&2, Cu.Cut>, +run: List<&2, H.Call>, +qs: H.Nexts(), +ss: H.Seens(), +m: T.Mem()) -> Data:
  Gc.And(H.Got.seen(got, cs, ss), Gc.And(Gc.And({Nil{} == Nil{} : Pr.Table(Pr.Open)}, {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}),
    Gc.And(Gc.And(H.Busy.has(run, m), Gc.And({Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, H.Last.has(qs, m))),
      Gc.And(Gc.And(H.Calls.seen(run, work), Unit), Gc.And(H.Nexts.seen(qs, cs, work, ss), H.Nexts.only(ss, qs, 0n, True{}))))))

# the run gives a number, and the helper knows the call, too
def Took(+a: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +m: T.Mem(), +e0: Nat, +j0: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(T.Mem(), n => Hp.Ex(H.Nexts(), qs => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Gc.And({z == Nt.Res.ret{Nt.Wd.num{0n}, R.St(n, r, g)} : Nt.Res},
    Gc.And(H.Table(ss, xs, n, new, old, a, Count()), Gc.And(Has(got, work, cs, run, qs, ss, n), Gc.And(Ah.Keeps(m, new, old, n, new, old), Q.Stays(m, n, e0, j0)))))))))

# A call that waits already
# -------------------------

def last.give(qs: H.Nexts(), +k: U32, +x: Qf.Item(), +m: T.Mem(), +n: T.Mem(), +e: {Nt.Mem.get(n, Wk.Last.at()) == Nt.Mem.get(m, Wk.Last.at()) : Nt.Wd}, h: H.Last.has(qs, m)) -> H.Last.has(Qf.Give(qs, k, x), n):
  match qs h:
    case Nil{} _: Unit{}
    case Con{H.Next{+t, +o}, +rest} h1:
      %Equal.sym(Nat, H.Nexts.last(Qf.Give(rest, k, x), 1n+U32.to_nat(t)), H.Nexts.last(rest, 1n+U32.to_nat(t)), Qf.give.last(rest, k, x, 1n+U32.to_nat(t))) : {Nt.Mem.get(n, Wk.Last.at()) == Nt.Wd.num{_} : Nt.Wd}
      Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.Last.at()), Nt.Mem.get(m, Wk.Last.at()), Nt.Wd.num{H.Nexts.last(rest, 1n+U32.to_nat(t))}, e, h1)

# a word of the helper after a slot is written
def slot.low(+a: Nat, +la: Gc.Le(40n, a), +m: T.Mem(), +i: Nat, +x: T.Slot(), +hi: Gc.Le(1n+i, Count()), +b: Nat, +o: Qr.Own(b)) -> {Nt.Mem.get(R.Slot.mem(m, a, Count(), i, x), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Fe.slot.same(m, a, Count(), i, x, b, hi, Qr.low.out(b, a, Count(), la, o))

# n: the state of the slot, v0: what its word stands for
def give.has(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +x: Qf.Item(), +v: Fl.Val, +md: H.Next.made(x, cs, v), +n: Nat, +v0: Fl.Val, +y: T.Slot(), +hi: Gc.Le(1n+Nu.Ticket(k), Count()), +at: {H.Seens.at(ss, Nu.Ticket(k)) == Some{H.Seen{n, v0}} : Ts.X()},
  hr2: H.Calls.seen(run, Qf.Work(x, work, k))) -> Has(got, Qf.Work(x, work, k), cs, run, Qf.Give(qs, k, x), Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{n, v}}), R.Slot.mem(m, a, Count(), Nu.Ticket(k), y)):
  +i = Nu.Ticket(k)
  +qs2 = {Qf.Give(qs, k, x) : H.Nexts()}
  +m2 = {R.Slot.mem(m, a, Count(), i, y) : T.Mem()}
  +s = {Some{H.Seen{n, v}} : Ts.X()}
  +hv = {(%Equal.sym(Bool, H.Nexts.have(qs2, i), H.Nexts.have(qs, i), Qf.give.have(qs, k, x, i)) : {_ == True{} : Bool}; Qf.have.of(ss, qs, k, H.Seen{n, v0}, at, hn)) : {H.Nexts.have(qs2, i) == True{} : Bool}}
  (Ts.got.ticket(got, cs, ss, Nu.Low(k), s, hg), (({==}, (%Equal.sym(List<&2, U32>, H.Nexts.names(qs2), H.Nexts.names(qs), Qf.give.names(qs, k, x)) : {H.Names.differ(H.Calls.names(run, _)) == True{} : Bool}; hd)),
    ((busy.keep(run, m, m2, slot.low(a, la, m, i, y, hi, Wk.Busy.at(), ({==}, ({==}, {==}))), slot.low(a, la, m, i, y, hi, Wk.Ticket.at(), ({==}, ({==}, {==}))), hb),
        ((%Equal.sym(Nat, H.Nexts.first(qs2), H.Nexts.first(qs), Qf.give.first(qs, k, x)) : {Nt.Mem.get(m2, Wk.First.at()) == Nt.Wd.num{_} : Nt.Wd}; Equal.trans(Nt.Wd, Nt.Mem.get(m2, Wk.First.at()), Nt.Mem.get(m, Wk.First.at()), Nt.Wd.num{H.Nexts.first(qs)}, slot.low(a, la, m, i, y, hi, Wk.First.at(), ({==}, ({==}, {==}))), hf)),
          last.give(qs, k, x, m, m2, slot.low(a, la, m, i, y, hi, Wk.Last.at(), ({==}, ({==}, {==}))), hl))),
      ((hr2, Unit{}), (Qf.seen.give(qs, cs, work, ss, k, x, n, v0, v, at, md, hs),
        Qf.only.put(ss, i, s, qs2, 0n, True{}, sole.have(Qf.Par(i, True{}), qs2, i, H.Seen{n, v}, hv), Qf.only.give(ss, qs, k, x, 0n, True{}, hn)))))))

def tb.used(+m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, tb: H.Table(ss, xs, m, new, old, a, Count())) -> T.Used(m, T.Len(xs)):
  ((hu, _), _) = tb
  hu

def tb.len(+m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, tb: H.Table(ss, xs, m, new, old, a, Count())) -> Gc.Le(T.Len(xs), Count()):
  ((_, (hc, _)), _) = tb
  hc

def tb.table(+m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, tb: H.Table(ss, xs, m, new, old, a, Count())) -> T.Table(xs, m, a, Count()):
  (t, _) = tb
  t

def tb.held(+m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, tb: H.Table(ss, xs, m, new, old, a, Count())) -> H.Seens.held(ss, xs, m, new, old):
  (_, (_, h)) = tb
  h

def lo.of(+a: Nat, +la: Gc.Le(40n, a)) -> Gc.Le(32n, a):
  K.le.trans(32n, 40n, a, {==}, la)

def seen.full(s: Ts.X(), +n: Nat, +w: Nt.Wd, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), h: H.Seen.held(s, Ql.Full(n, w), m, new, old)) -> Hp.Ex(Fl.Val, v => {s == Some{H.Seen{n, v}} : Ts.X()}):
  match s h:
    case Some{H.Seen{+t, +v}} Tuple{e, _}: (v, (%e : {Some{H.Seen{_, v}} == Some{H.Seen{n, v}} : Ts.X()}; {==}))
    case None{} e: Empty.absurd(Hp.Ex(Fl.Val, v => {None{} == Some{H.Seen{n, v}} : Ts.X()}), e)

def again.of(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +n: Nat, +w0: Nt.Wd, +ex: {T.At(xs, Nu.Ticket(k)) == Ql.Full(n, w0) : T.Slot()}, h: Hp.Ex(Fl.Val, v0 => {H.Seens.at(ss, Nu.Ticket(k)) == Some{H.Seen{n, v0}} : Ts.X()})) -> Took(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  match h:
    case Tuple{+v0, +at}:
      +i = Nu.Ticket(k)
      +hc = {tb.len(m, ss, xs, new, old, a, tb) : Gc.Le(T.Len(xs), Count())}
      +in = {R.full.in(xs, i, T.Full{n, w0}, ex) : Gc.Le(1n+i, T.Len(xs))}
      +hi = {K.le.trans(1n+i, T.Len(xs), Count(), in, hc) : Gc.Le(1n+i, Count())}
      (R.Slot.mem(m, a, Count(), i, Ql.Full(n, w)), (Qf.Give(qs, k, Some{o}), (Ts.Put(ss, i, Some{H.Seen{n, v}}), (T.Put(xs, i, Ql.Full(n, w)),
        (Qr.run.again(b, q, k, w, xs, m, r, g, a, Count(), end, p, fs, here, put, tb.table(m, ss, xs, new, old, a, tb), tb.used(m, ss, xs, new, old, a, tb), n, w0, ex, hi),
          (Ts.table.put(0n, ss, xs, m, new, old, a, Count(), i, Some{H.Seen{n, v}}, Ql.Full(n, w), lo.of(a, la), hi, in, low, ({==}, (gv, hv)), tb),
            (give.has(b, a, end, r, g, new, old, cs, fs, la, m, ss, xs, tb, got, work, run, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, Some{o}, v, md, n, v0, Ql.Full(n, w), hi, at, calls.put(run, Some{o}, work, k, no, hr)),
              (Ts.quiet.put(0n, m, new, old, a, Count(), T.Len(xs), i, Ql.Full(n, w), lo.of(a, la), hi, in, low), Sy.slot(m, a, Count(), i, Ql.Full(n, w), e0, j0, la, hi, past)))))))))

# FACT: a call that waits already
def again(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +n: Nat, +w0: Nt.Wd, +ex: {T.At(xs, Nu.Ticket(k)) == Ql.Full(n, w0) : T.Slot()}) -> Took(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  again.of(b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, o, w, v, md, gv, hv, no, q, n, w0, ex, seen.full(H.Seens.at(ss, Nu.Ticket(k)), n, w0, m, new, old, (%ex : H.Seen.held(H.Seens.at(ss, Nu.Ticket(k)), _, m, new, old); Ts.held.at(ss, xs, Nu.Ticket(k), m, new, old, tb.held(m, ss, xs, new, old, a, tb)))))

# Numbers
# -------

def tick.low(+k: U32, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room())) -> {Nu.Ticket(k) == Nat.mul(2n, U32.to_nat(k)) : Nat}:
  Equal.cong(Nat, Nat, n => Nat.mul(2n, n), Nu.Low(k), U32.to_nat(k), Ts.low.is(Nat.is_lt(U32.to_nat(k), Nu.Room()), U32.to_nat(k), {==}, lt))

def twice.lt(+n: Nat, +z: Nat, +lt: Gc.Le(1n+n, z)) -> Gc.Le(1n+Nat.mul(2n, n), Nat.mul(2n, z)):
  L.lin([n, z], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (lt, (lt, Unit{})), {==})

def tick.in(+k: U32, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room())) -> Gc.Le(1n+Nu.Ticket(k), Count()):
  %Equal.sym(Nat, Count(), Nat.mul(2n, Nu.Room()), Nu.count.is()) : Gc.Le(1n+Nu.Ticket(k), _)
  %Equal.sym(Nat, Nu.Ticket(k), Nat.mul(2n, U32.to_nat(k)), tick.low(k, lt)) : Gc.Le(1n+_, Nat.mul(2n, Nu.Room()))
  twice.lt(U32.to_nat(k), Nu.Room(), lt)

def num.end(+n: Nat, +z: Nat, +c: Nat, +a: Nat, +end: Nat, +lt: Gc.Le(1n+n, z), +ec: {c == Nat.mul(2n, z) : Nat}, +la: Gc.Le(40n, a), +le: Gc.Le(Nat.add(c, Nat.add(a, c)), end)) -> Gc.Le(3n+n, end):
  +le1 = {(%ec : Gc.Le(Nat.add(_, Nat.add(a, _)), end); le) : Gc.Le(Nat.add(Nat.mul(2n, z), Nat.add(a, Nat.mul(2n, z))), end)}
  +tz = {L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}} : L.E}
  L.lin([n, z, a, end], L.P{L.C{3n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.C{40n}, L.V{2n}}, L.F{L.P{tz, L.P{L.V{2n}, tz}}, L.V{3n}}], (lt, (la, (le1, Unit{}))), {==})

def fits.two(+k: U32, +a: Nat, +end: Nat, +g: Hp.Eng, p: R.Place(a, Count(), end, g), +la: Gc.Le(40n, a), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room())) -> {Nt.Nat.fits(2n+U32.to_nat(k)) == True{} : Bool}:
  match p:
    case Tuple{_, Tuple{+cap, Tuple{_, +le}}}: R.fits(2n+U32.to_nat(k), end, cap, num.end(U32.to_nat(k), Nu.Room(), Count(), a, end, lt, Nu.count.is(), la, le))

def fits.one(+k: U32, +a: Nat, +end: Nat, +g: Hp.Eng, p: R.Place(a, Count(), end, g), +la: Gc.Le(40n, a), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room())) -> {Nt.Nat.fits(1n+U32.to_nat(k)) == True{} : Bool}:
  match p:
    case Tuple{_, Tuple{+cap, Tuple{_, +le}}}: R.fits(1n+U32.to_nat(k), end, cap, K.le.trans(2n+U32.to_nat(k), 3n+U32.to_nat(k), end, L.le.up(1n, 2n+U32.to_nat(k)), num.end(U32.to_nat(k), Nu.Room(), Count(), a, end, lt, Nu.count.is(), la, le)))

def fits.own(+k: U32, +a: Nat, +end: Nat, +g: Hp.Eng, p: R.Place(a, Count(), end, g), +la: Gc.Le(40n, a), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room())) -> {Nt.Nat.fits(U32.to_nat(k)) == True{} : Bool}:
  match p:
    case Tuple{_, Tuple{+cap, Tuple{_, +le}}}: R.fits(U32.to_nat(k), end, cap, K.le.trans(1n+U32.to_nat(k), 3n+U32.to_nat(k), end, L.le.up(2n, 1n+U32.to_nat(k)), num.end(U32.to_nat(k), Nu.Room(), Count(), a, end, lt, Nu.count.is(), la, le)))

# how many slots before i get a place first
def far.of(b: Bool, +n: Nat, +i: Nat, +e: {Nat.is_lt(i, n) == b : Bool}) -> Hp.Ex(Nat, j => Gc.And(R.Far(j, n, i), Gc.Le(j, 1n+i))):
  match b:
    case True{}: (0n, (K.lt.le(i, n, e), K.le.of_zero(1n+i)))
    case False{}:
      (1n+Nat.sub(i, n), (Equal.trans(Nat, Nat.add(Nat.sub(i, n), n), Nat.add(n, Nat.sub(i, n)), i, K.add.comm(Nat.sub(i, n), n), K.le.sub(n, i, K.lt.not(i, n, e))), K.sub.le(i, n)))

# A new call
# ----------

def put.low(+a: Nat, +la: Gc.Le(40n, a), +j: Nat, +m: T.Mem(), +n: Nat, +i: Nat, +x: T.Slot(), +hi: Gc.Le(1n+i, Count()), +far: R.Far(j, n, i), +b: Nat, +o: Qr.Own(b)) -> {Nt.Mem.get(R.Put.mem(j, m, a, Count(), n, i, x), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Fe.put.same(j, m, a, Count(), n, i, x, b, hi, far, Qr.low.out(b, a, Count(), la, o))

def last.new(qs: H.Nexts(), +k: U32, +x: Qf.Item(), +n: T.Mem(), +e: {Nt.Mem.get(n, Wk.Last.at()) == Nt.Wd.num{1n+U32.to_nat(k)} : Nt.Wd}) -> H.Last.has(Qf.Snoc(qs, H.Next{k, x}), n):
  match qs:
    case Nil{}: e
    case Con{H.Next{+t, +o}, +rest}:
      %Equal.sym(Nat, H.Nexts.last(Qf.Snoc(rest, H.Next{k, x}), 1n+U32.to_nat(t)), 1n+U32.to_nat(k), Qf.last.snoc(rest, k, x, 1n+U32.to_nat(t))) : {Nt.Mem.get(n, Wk.Last.at()) == Nt.Wd.num{_} : Nt.Wd}
      e

# tt: what the slots stand for at the end, n: the memory
def snoc.has(+got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +qs: H.Nexts(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), +m: T.Mem(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +o: Pa.Offer, +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +mq: Qf.Miss(qs, k), +tt: H.Seens(), +n: T.Mem(),
  gt: H.Got.seen(got, cs, tt), +e33: {Nt.Mem.get(n, Wk.Busy.at()) == Nt.Mem.get(m, Wk.Busy.at()) : Nt.Wd}, +e32: {Nt.Mem.get(n, Wk.Ticket.at()) == Nt.Mem.get(m, Wk.Ticket.at()) : Nt.Wd}, +e36: {Nt.Mem.get(n, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(Qf.Snoc(qs, H.Next{k, Some{o}}))} : Nt.Wd}, +e37: {Nt.Mem.get(n, Wk.Last.at()) == Nt.Wd.num{1n+U32.to_nat(k)} : Nt.Wd},
  st: H.Nexts.seen(Qf.Snoc(qs, H.Next{k, Some{o}}), cs, Qf.Work(Some{o}, work, k), tt), nt: H.Nexts.only(tt, Qf.Snoc(qs, H.Next{k, Some{o}}), 0n, True{})) -> Has(got, Qf.Work(Some{o}, work, k), cs, run, Qf.Snoc(qs, H.Next{k, Some{o}}), tt, n):
  (gt, (({==}, runs.snoc(run, qs, k, Some{o}, runs.miss(run, work, qs, k, no, mq, hr), hd)), ((busy.keep(run, m, n, e33, e32, hb), (e36, last.new(qs, k, Some{o}, n, e37))), ((calls.put(run, Some{o}, work, k, no, hr), Unit{}), (st, nt)))))

# the slot of the new call
def only.new(+ss: H.Seens(), +qs: H.Nexts(), +k: U32, +o: Pa.Offer, +v: Fl.Val, +hn: H.Nexts.only(ss, qs, 0n, True{})) -> H.Nexts.only(Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{0n, v}}), Qf.Snoc(qs, H.Next{k, Some{o}}), 0n, True{}):
  Qf.only.put(ss, Nu.Ticket(k), Some{H.Seen{0n, v}}, Qf.Snoc(qs, H.Next{k, Some{o}}), 0n, True{}, sole.have(Qf.Par(Nu.Ticket(k), True{}), Qf.Snoc(qs, H.Next{k, Some{o}}), Nu.Ticket(k), H.Seen{0n, v}, Qf.snoc.last(qs, k, Some{o})), Qf.only.snoc(ss, qs, H.Next{k, Some{o}}, 0n, True{}, hn))

# FACT: it is the first one
def new.first(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(Nil{}))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(Nil{})} : Nt.Wd}, +hl: H.Last.has(Nil{}, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(Nil{}, cs, work, ss), +hn: H.Nexts.only(ss, Nil{}, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +ex: {T.At(xs, Nu.Ticket(k)) == None{} : T.Slot()}, +j: Nat, +far: R.Far(j, T.Len(xs), Nu.Ticket(k)), +steps: Gc.Le(j, q)) -> Took(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  +i = Nu.Ticket(k)
  +x = Ql.Full(0n, w)
  +hi = {tick.in(k, lt) : Gc.Le(1n+i, Count())}
  +lo = {lo.of(a, la) : Gc.Le(32n, a)}
  +m1 = {R.Put.mem(j, m, a, Count(), T.Len(xs), Nu.Ticket(k), Ql.Full(0n, w)) : T.Mem()}
  +m2 = {Qr.Lasted(m1, k) : T.Mem()}
  +y = {Nt.Wd.num{1n+U32.to_nat(k)} : Nt.Wd}
  +m3 = {Nt.Wds.set(m2, Wk.First.at(), y) : T.Mem()}
  +s1 = {Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{0n, v}}) : H.Seens()}
  +x1 = {T.Put(xs, Nu.Ticket(k), Ql.Full(0n, w)) : T.Slots()}
  +f = {fits.one(k, a, end, g, p, la, lt) : {Nt.Nat.fits(1n+U32.to_nat(k)) == True{} : Bool}}
  +o36 = {({==}, ({==}, {==})) : Qr.Own(Wk.First.at())}
  +o37 = {({==}, ({==}, {==})) : Qr.Own(Wk.Last.at())}
  +tb1 = {Ts.table.put(j, ss, xs, m, new, old, a, Count(), i, Some{H.Seen{0n, v}}, x, lo, hi, far, low, ({==}, (gv, hv)), tb) : H.Table(s1, x1, m1, new, old, a, Count())}
  +tb2 = {Qr.low.table(s1, x1, m1, new, old, a, Count(), la, low, Wk.Last.at(), y, o37, tb1) : H.Table(s1, x1, m2, new, old, a, Count())}
  +e33 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, Wk.Busy.at()), Nt.Mem.get(m2, Wk.Busy.at()), Nt.Mem.get(m, Wk.Busy.at()), Me.get.other(m2, Wk.First.at(), Wk.Busy.at(), y, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(m2, Wk.Busy.at()), Nt.Mem.get(m1, Wk.Busy.at()), Nt.Mem.get(m, Wk.Busy.at()), Me.get.other(m1, Wk.Last.at(), Wk.Busy.at(), y, {==}), put.low(a, la, j, m, T.Len(xs), i, x, hi, far, Wk.Busy.at(), ({==}, ({==}, {==}))))) : {Nt.Mem.get(m3, Wk.Busy.at()) == Nt.Mem.get(m, Wk.Busy.at()) : Nt.Wd}}
  +e32 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, Wk.Ticket.at()), Nt.Mem.get(m2, Wk.Ticket.at()), Nt.Mem.get(m, Wk.Ticket.at()), Me.get.other(m2, Wk.First.at(), Wk.Ticket.at(), y, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(m2, Wk.Ticket.at()), Nt.Mem.get(m1, Wk.Ticket.at()), Nt.Mem.get(m, Wk.Ticket.at()), Me.get.other(m1, Wk.Last.at(), Wk.Ticket.at(), y, {==}), put.low(a, la, j, m, T.Len(xs), i, x, hi, far, Wk.Ticket.at(), ({==}, ({==}, {==}))))) : {Nt.Mem.get(m3, Wk.Ticket.at()) == Nt.Mem.get(m, Wk.Ticket.at()) : Nt.Wd}}
  +e2 = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, Wk.First.at()), Nt.Mem.get(m1, Wk.First.at()), Nt.Wd.num{0n}, Me.get.other(m1, Wk.Last.at(), Wk.First.at(), y, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(m1, Wk.First.at()), Nt.Mem.get(m, Wk.First.at()), Nt.Wd.num{0n}, put.low(a, la, j, m, T.Len(xs), i, x, hi, far, Wk.First.at(), o36), hf)) : {Nt.Mem.get(m2, Wk.First.at()) == Nt.Wd.num{0n} : Nt.Wd}}
  +e37 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, Wk.Last.at()), Nt.Mem.get(m2, Wk.Last.at()), y, Me.get.other(m2, Wk.First.at(), Wk.Last.at(), y, {==}), Me.get.same(m1, Wk.Last.at(), y)) : {Nt.Mem.get(m3, Wk.Last.at()) == y : Nt.Wd}}
  (m3, ([H.Next{k, Some{o}}], (s1, (x1, (Qr.run.new(b, q, j, k, w, xs, m, r, g, a, Count(), end, p, la, fs, here, put, tb.table(m, ss, xs, new, old, a, tb), tb.used(m, ss, xs, new, old, a, tb), ex, hi, far, steps, f, Nt.Res.ret{Nt.Wd.num{0n}, R.St(m3, r, g)}, Qr.link.first(1n+q, k, w, m1, r, g, a, Count(), end, p, la, fs, f, e2)),
    (Qr.low.table(s1, x1, m2, new, old, a, Count(), la, low, Wk.First.at(), y, o36, tb2),
      (snoc.has(got, work, run, Nil{}, cs, ss, m, hg, hd, hb, hf, hl, hr, hs, hn, k, o, no, {==}, s1, m3, Ts.got.ticket(got, cs, ss, Nu.Low(k), Some{H.Seen{0n, v}}, hg), e33, e32, Me.get.same(m2, Wk.First.at(), y), e37,
          ((lt, Qf.work.own(Some{o}, work, k)), ((v, (Ts.put.at(ss, i, Some{H.Seen{0n, v}}), md)), Unit{})), only.new(ss, Nil{}, k, o, v, hn)),
        (Ah.keeps.trans(m, new, old, m1, new, old, m3, new, old, Ts.quiet.put(j, m, new, old, a, Count(), T.Len(xs), i, x, lo, hi, far, low),
          Ah.keeps.trans(m1, new, old, m2, new, old, m3, new, old, Qr.low.quiet(m1, new, old, a, Count(), la, low, Wk.Last.at(), y, o37), Qr.low.quiet(m2, new, old, a, Count(), la, low, Wk.First.at(), y, o36))),
          Sy.trans(m, m1, m3, e0, j0, Sy.put(j, m, a, Count(), T.Len(xs), i, x, e0, j0, la, hi, far, past), Sy.trans(m1, m2, m3, e0, j0, Sy.low(m1, Wk.Last.at(), y, a, Count(), e0, j0, la, {==}, {==}, {==}, past), Sy.low(m2, Wk.First.at(), y, a, Count(), e0, j0, la, {==}, {==}, {==}, past)))))))))))

# FACT: the last call has a slot, whose state is 1
def end.at(rest: H.Nexts(), +t: U32, +p: Qf.Item(), +cs: List<&2, Cu.Cut>, +work: Qf.Works(), +ss: H.Seens(), h: H.Nexts.seen(Con{H.Next{t, p}, rest}, cs, work, ss)) ->
  Hp.Ex(Fl.Val, v => Gc.And(Gc.Le(1n+U32.to_nat(Qf.End(rest, t)), Nu.Room()), {H.Seens.at(ss, Nu.Ticket(Qf.End(rest, t))) == Some{H.Seen{0n, v}} : Ts.X()})):
  match rest h:
    case Nil{} Tuple{Tuple{lt, _}, Tuple{Tuple{+v, Tuple{e, _}}, _}}: (v, (lt, e))
    case Con{H.Next{+u, +q}, +more} Tuple{_, Tuple{_, h1}}: end.at(more, u, q, cs, work, ss, h1)

def slot.full(x: T.Slot(), +n: Nat, +v: Fl.Val, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), h: H.Seen.held(Some{H.Seen{n, v}}, x, m, new, old)) -> Hp.Ex(Nt.Wd, w => {x == Ql.Full(n, w) : T.Slot()}):
  match x h:
    case Some{T.Full{+u, +w}} Tuple{e, _}: (w, Equal.cong(Nat, T.Slot(), z => Ql.Full(z, w), u, n, e))
    case None{} e: Empty.absurd(Hp.Ex(Nt.Wd, w => {None{} == Ql.Full(n, w) : T.Slot()}), e)

# a word of the helper after the state of a slot is written
def state.low(+a: Nat, +la: Gc.Le(40n, a), +m: T.Mem(), +i: Nat, +n: Nat, +b: Nat, +o: Qr.Own(b)) -> {Nt.Mem.get(Ql.Stated(m, i, a, n), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Me.get.other(m, Nat.add(i, a), b, Nt.Wd.num{1n+n}, Me.ne.gt(Nat.add(i, a), b, K.le.trans(1n+b, a, Nat.add(i, a), Qr.low.a(b, a, la, o), L.le.up(i, a))))

def snoc.first(+t: U32, +p: Qf.Item(), +rest: H.Nexts(), +q: H.Next) -> {H.Nexts.first(Qf.Snoc(Con{H.Next{t, p}, rest}, q)) == 1n+U32.to_nat(t) : Nat}:
  {==}

def state.quiet(+m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +i: Nat, +n: Nat, +hi: Gc.Le(1n+i, Count())) -> Ah.Keeps(m, new, old, Ql.Stated(m, i, a, n), new, old):
  +c = {Count() : Nat}
  Ts.quiet(m, new, old, Top(a), Nat.add(i, a), Nt.Wd.num{1n+n}, K.le.trans(4n, 40n, Nat.add(i, a), {==}, K.le.trans(40n, a, Nat.add(i, a), la, L.le.up(i, a))),
    L.lin([i, a, c], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (hi, Unit{}), {==}), low)

# another state of a slot changes nothing here
def relink.only(x: Ts.X(), +n: Nat, +ss: H.Seens(), +qs: H.Nexts(), +i: Nat, +e: {H.Seens.at(ss, i) == x : Ts.X()}, +h: H.Nexts.only(ss, qs, 0n, True{})) -> H.Nexts.only(Ts.Put(ss, i, Qf.Relink(x, n)), qs, 0n, True{}):
  match x:
    case Some{H.Seen{+t, +v}}: Qf.only.put(ss, i, Some{H.Seen{n, v}}, qs, 0n, True{}, (%e : Qf.Sole(_, Qf.Par(i, True{}), H.Nexts.have(qs, Nat.add(i, 0n))); Qf.only.at(ss, i, qs, 0n, True{}, h)), h)
    case None{}: Qf.only.put(ss, i, None{}, qs, 0n, True{}, Unit{}, h)

# FACT: or it comes after the last one. l: the ticket of this one, vl and wl: what its slot has
def new.last(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +t0: U32, +p0: Qf.Item(), +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(Con{H.Next{t0, p0}, rest}))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(Con{H.Next{t0, p0}, rest})} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t0, p0}, rest}, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(Con{H.Next{t0, p0}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t0, p0}, rest}, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +ex: {T.At(xs, Nu.Ticket(k)) == None{} : T.Slot()}, +j: Nat, +far: R.Far(j, T.Len(xs), Nu.Ticket(k)), +steps: Gc.Le(j, q), +l: U32, +ql: {Qf.End(rest, t0) == l : U32}, +ll: Gc.Le(1n+U32.to_nat(l), Nu.Room()), +wl: Nt.Wd, +al: {T.At(xs, Nu.Ticket(l)) == Ql.Full(0n, wl) : T.Slot()}, +mq: Qf.Miss(Con{H.Next{t0, p0}, rest}, k)) -> Took(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  +qs = {Con{H.Next{t0, p0}, rest} : H.Nexts()}
  +i = Nu.Ticket(k)
  +il = Nu.Ticket(l)
  +x = Ql.Full(0n, w)
  +hi = {tick.in(k, lt) : Gc.Le(1n+i, Count())}
  +lo = {lo.of(a, la) : Gc.Le(32n, a)}
  +m1 = {R.Put.mem(j, m, a, Count(), T.Len(xs), Nu.Ticket(k), Ql.Full(0n, w)) : T.Mem()}
  +m2 = {Qr.Lasted(m1, k) : T.Mem()}
  +y = {Nt.Wd.num{1n+U32.to_nat(k)} : Nt.Wd}
  +m3 = {Ql.Stated(m2, il, a, 1n+U32.to_nat(k)) : T.Mem()}
  +s1 = {Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{0n, v}}) : H.Seens()}
  +x1 = {T.Put(xs, Nu.Ticket(k), Ql.Full(0n, w)) : T.Slots()}
  +s2 = {Qf.Link(s1, l, 1n+U32.to_nat(k)) : H.Seens()}
  +o37 = {({==}, ({==}, {==})) : Qr.Own(Wk.Last.at())}
  +ne = {(%ql : {U32.is_eq(_, k) == False{} : Bool}; Qf.end.ne(rest, t0, k, Np.eq.sym(k, t0, False{}, Qf.miss.ne(t0, rest, p0, k, mq)), Qf.miss.rest(t0, rest, p0, k, mq))) : {U32.is_eq(l, k) == False{} : Bool}}
  +ne2 = {Np.eq.sym(l, k, False{}, ne) : {U32.is_eq(k, l) == False{} : Bool}}
  +a1 = {Equal.trans(T.Slot(), T.At(x1, il), T.At(xs, il), Ql.Full(0n, wl), (%Qf.tick.ne(l, k, ll, ne2) : {T.At(x1, il) == T.Pick(_, x, T.At(xs, il)) : T.Slot()}; T.at.set(xs, i, x, il)), al) : {T.At(x1, il) == Ql.Full(0n, wl) : T.Slot()}}
  +tb1 = {Ts.table.put(j, ss, xs, m, new, old, a, Count(), i, Some{H.Seen{0n, v}}, x, lo, hi, far, low, ({==}, (gv, hv)), tb) : H.Table(s1, x1, m1, new, old, a, Count())}
  +tb2 = {Qr.low.table(s1, x1, m1, new, old, a, Count(), la, low, Wk.Last.at(), y, o37, tb1) : H.Table(s1, x1, m2, new, old, a, Count())}
  +e33 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, Wk.Busy.at()), Nt.Mem.get(m2, Wk.Busy.at()), Nt.Mem.get(m, Wk.Busy.at()), state.low(a, la, m2, il, 1n+U32.to_nat(k), Wk.Busy.at(), ({==}, ({==}, {==}))), Equal.trans(Nt.Wd, Nt.Mem.get(m2, Wk.Busy.at()), Nt.Mem.get(m1, Wk.Busy.at()), Nt.Mem.get(m, Wk.Busy.at()), Me.get.other(m1, Wk.Last.at(), Wk.Busy.at(), y, {==}), put.low(a, la, j, m, T.Len(xs), i, x, hi, far, Wk.Busy.at(), ({==}, ({==}, {==}))))) : {Nt.Mem.get(m3, Wk.Busy.at()) == Nt.Mem.get(m, Wk.Busy.at()) : Nt.Wd}}
  +e32 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, Wk.Ticket.at()), Nt.Mem.get(m2, Wk.Ticket.at()), Nt.Mem.get(m, Wk.Ticket.at()), state.low(a, la, m2, il, 1n+U32.to_nat(k), Wk.Ticket.at(), ({==}, ({==}, {==}))), Equal.trans(Nt.Wd, Nt.Mem.get(m2, Wk.Ticket.at()), Nt.Mem.get(m1, Wk.Ticket.at()), Nt.Mem.get(m, Wk.Ticket.at()), Me.get.other(m1, Wk.Last.at(), Wk.Ticket.at(), y, {==}), put.low(a, la, j, m, T.Len(xs), i, x, hi, far, Wk.Ticket.at(), ({==}, ({==}, {==}))))) : {Nt.Mem.get(m3, Wk.Ticket.at()) == Nt.Mem.get(m, Wk.Ticket.at()) : Nt.Wd}}
  +e36 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, Wk.First.at()), Nt.Mem.get(m2, Wk.First.at()), Nt.Mem.get(m, Wk.First.at()), state.low(a, la, m2, il, 1n+U32.to_nat(k), Wk.First.at(), ({==}, ({==}, {==}))), Equal.trans(Nt.Wd, Nt.Mem.get(m2, Wk.First.at()), Nt.Mem.get(m1, Wk.First.at()), Nt.Mem.get(m, Wk.First.at()), Me.get.other(m1, Wk.Last.at(), Wk.First.at(), y, {==}), put.low(a, la, j, m, T.Len(xs), i, x, hi, far, Wk.First.at(), ({==}, ({==}, {==}))))) : {Nt.Mem.get(m3, Wk.First.at()) == Nt.Mem.get(m, Wk.First.at()) : Nt.Wd}}
  +e37 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, Wk.Last.at()), Nt.Mem.get(m2, Wk.Last.at()), y, state.low(a, la, m2, il, 1n+U32.to_nat(k), Wk.Last.at(), ({==}, ({==}, {==}))), Me.get.same(m1, Wk.Last.at(), y)) : {Nt.Mem.get(m3, Wk.Last.at()) == y : Nt.Wd}}
  +f1 = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, Wk.First.at()), Nt.Mem.get(m1, Wk.First.at()), Nt.Wd.num{1n+U32.to_nat(t0)}, Me.get.other(m1, Wk.Last.at(), Wk.First.at(), y, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(m1, Wk.First.at()), Nt.Mem.get(m, Wk.First.at()), Nt.Wd.num{1n+U32.to_nat(t0)}, put.low(a, la, j, m, T.Len(xs), i, x, hi, far, Wk.First.at(), ({==}, ({==}, {==}))), hf)) : {Nt.Mem.get(m2, Wk.First.at()) == Nt.Wd.num{1n+U32.to_nat(t0)} : Nt.Wd}}
  +lv = {(%ql : {Nt.Mem.get(m, Wk.Last.at()) == Nt.Wd.num{1n+U32.to_nat(_)} : Nt.Wd}; %Qf.end.last(rest, t0) : {Nt.Mem.get(m, Wk.Last.at()) == Nt.Wd.num{_} : Nt.Wd}; hl) : {Nt.Mem.get(m, Wk.Last.at()) == Nt.Wd.num{1n+U32.to_nat(l)} : Nt.Wd}}
  +l1 = {Equal.trans(Nt.Wd, Nt.Mem.get(m1, Wk.Last.at()), Nt.Mem.get(m, Wk.Last.at()), Nt.Wd.num{1n+U32.to_nat(l)}, put.low(a, la, j, m, T.Len(xs), i, x, hi, far, Wk.Last.at(), o37), lv) : {Nt.Mem.get(m1, Wk.Last.at()) == Nt.Wd.num{1n+U32.to_nat(l)} : Nt.Wd}}
  +tl = {tick.low(l, ll) : {il == Nat.mul(2n, U32.to_nat(l)) : Nat}}
  +fi = {Qf.fits.of(qs, cs, work, ss, hs) : Qf.Fits(qs)}
  +sn = {(%ql : Qf.Linked(qs, 1n+U32.to_nat(k), s1, Qf.Link(s1, _, 1n+U32.to_nat(k))); Qf.linked.of(qs, t0, 1n+U32.to_nat(k), s1, fi, runs.queue(run, qs, hd))) : Qf.Linked(qs, 1n+U32.to_nat(k), s1, s2)}
  +ak = {Equal.trans(Ts.X(), H.Seens.at(s2, i), H.Seens.at(s1, i), Some{H.Seen{0n, v}}, Qf.put.other(s1, l, Qf.Relink(H.Seens.at(s1, il), 1n+U32.to_nat(k)), k, lt, ne), Ts.put.at(ss, i, Some{H.Seen{0n, v}})) : {H.Seens.at(s2, i) == Some{H.Seen{0n, v}} : Ts.X()}}
  +nq = {Qf.Snoc(qs, H.Next{k, Some{o}}) : H.Nexts()}
  +on = {only.new(ss, qs, k, o, v, hn) : H.Nexts.only(s1, nq, 0n, True{})}
  (m3, (nq, (s2, (T.Put(x1, il, Ql.Full(1n+U32.to_nat(k), wl)), (Qr.run.new(b, q, j, k, w, xs, m, r, g, a, Count(), end, p, la, fs, here, put, tb.table(m, ss, xs, new, old, a, tb), tb.used(m, ss, xs, new, old, a, tb), ex, hi, far, steps, fits.one(k, a, end, g, p, la, lt), Nt.Res.ret{Nt.Wd.num{0n}, R.St(m3, r, g)},
      (%Equal.sym(Nat, il, Nat.mul(2n, U32.to_nat(l)), tl) : Do.Does(Qr.Link(a, Count()), 1n+q, Qr.Env(m1, k, w), R.St(m2, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, R.St(Ql.Stated(m2, _, a, 1n+U32.to_nat(k)), r, g)});
        Qr.link.last(1n+q, k, w, m1, r, g, a, Count(), end, p, la, fs, fits.one(k, a, end, g, p, la, lt), fits.two(k, a, end, g, p, la, lt), U32.to_nat(t0), f1, U32.to_nat(l), l1, (%tl : Gc.Le(1n+_, Count()); tick.in(l, ll)), fits.own(l, a, end, g, p, la, ll)))),
    (Ql.table.link(s1, x1, m2, new, old, a, Count(), il, 0n, wl, 1n+U32.to_nat(k), lo, low, a1, tb2),
      (snoc.has(got, work, run, qs, cs, ss, m, hg, hd, hb, hf, hl, hr, hs, hn, k, o, no, mq, s2, m3, Ts.got.ticket(got, cs, s1, Nu.Low(l), Qf.Relink(H.Seens.at(s1, il), 1n+U32.to_nat(k)), Ts.got.ticket(got, cs, ss, Nu.Low(k), Some{H.Seen{0n, v}}, hg)), e33, e32,
          Equal.trans(Nt.Wd, Nt.Mem.get(m3, Wk.First.at()), Nt.Mem.get(m, Wk.First.at()), Nt.Wd.num{1n+U32.to_nat(t0)}, e36, hf), e37,
          Qf.seen.snoc(qs, cs, Qf.Work(Some{o}, work, k), k, Some{o}, v, s1, s2, sn, lt, Qf.work.own(Some{o}, work, k), ak, md, Qf.seen.move(qs, cs, Some{o}, work, k, ss, s1, mq, Qf.same.put(qs, ss, k, Some{H.Seen{0n, v}}, fi, mq), hs)),
          relink.only(H.Seens.at(s1, il), 1n+U32.to_nat(k), s1, nq, il, {==}, on)),
        (Ah.keeps.trans(m, new, old, m1, new, old, m3, new, old, Ts.quiet.put(j, m, new, old, a, Count(), T.Len(xs), i, x, lo, hi, far, low),
          Ah.keeps.trans(m1, new, old, m2, new, old, m3, new, old, Qr.low.quiet(m1, new, old, a, Count(), la, low, Wk.Last.at(), y, o37), state.quiet(m2, new, old, a, la, low, il, 1n+U32.to_nat(k), tick.in(l, ll)))),
          Sy.trans(m, m1, m3, e0, j0, Sy.put(j, m, a, Count(), T.Len(xs), i, x, e0, j0, la, hi, far, past), Sy.trans(m1, m2, m3, e0, j0, Sy.low(m1, Wk.Last.at(), y, a, Count(), e0, j0, la, {==}, {==}, {==}, past), Sy.state(m2, Nt.Wd.num{2n+U32.to_nat(k)}, a, Count(), il, e0, j0, la, tick.in(l, ll), past)))))))))))

# The law
# -------

# or the ticket has no slot
def Done(+a: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +m: T.Mem(), +k: U32, +e0: Nat, +j0: Nat, +z: Nt.Res) -> Data:
  Gc.Alt(Gc.And(Gc.Le(Nu.Room(), U32.to_nat(k)), {z == Nt.Res.ret{Nt.Wd.none{}, R.St(m, r, g)} : Nt.Res}), Took(a, r, g, new, old, cs, got, work, run, m, e0, j0, z))

def seen.none(s: Ts.X(), +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), h: H.Seen.held(s, None{}, m, new, old)) -> {s == None{} : Ts.X()}:
  match s h:
    case None{} _: {==}
    case Some{H.Seen{+t, +v}} e: Empty.absurd({Some{H.Seen{t, v}} == None{} : Ts.X()}, e)

def new.slot(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +t0: U32, +p0: Qf.Item(), +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(Con{H.Next{t0, p0}, rest}))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(Con{H.Next{t0, p0}, rest})} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t0, p0}, rest}, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(Con{H.Next{t0, p0}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t0, p0}, rest}, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +ex: {T.At(xs, Nu.Ticket(k)) == None{} : T.Slot()}, +j: Nat, +far: R.Far(j, T.Len(xs), Nu.Ticket(k)), +steps: Gc.Le(j, q), +l: U32, +ql: {Qf.End(rest, t0) == l : U32}, +ll: Gc.Le(1n+U32.to_nat(l), Nu.Room()), +mq: Qf.Miss(Con{H.Next{t0, p0}, rest}, k), h: Hp.Ex(Nt.Wd, wl => {T.At(xs, Nu.Ticket(l)) == Ql.Full(0n, wl) : T.Slot()})) -> Took(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  (+wl, +al) = h
  new.last(b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, t0, p0, rest, hg, hd, hb, hf, hl, hr, hs, hn, k, o, w, v, md, gv, hv, no, q, lt, ex, j, far, steps, l, ql, ll, wl, al, mq)

def new.end(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +t0: U32, +p0: Qf.Item(), +rest: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(Con{H.Next{t0, p0}, rest}))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(Con{H.Next{t0, p0}, rest})} : Nt.Wd}, +hl: H.Last.has(Con{H.Next{t0, p0}, rest}, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(Con{H.Next{t0, p0}, rest}, cs, work, ss), +hn: H.Nexts.only(ss, Con{H.Next{t0, p0}, rest}, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +ex: {T.At(xs, Nu.Ticket(k)) == None{} : T.Slot()}, +j: Nat, +far: R.Far(j, T.Len(xs), Nu.Ticket(k)), +steps: Gc.Le(j, q), +mq: Qf.Miss(Con{H.Next{t0, p0}, rest}, k), h: Hp.Ex(Fl.Val, v2 => Gc.And(Gc.Le(1n+U32.to_nat(Qf.End(rest, t0)), Nu.Room()), {H.Seens.at(ss, Nu.Ticket(Qf.End(rest, t0))) == Some{H.Seen{0n, v2}} : Ts.X()}))) -> Took(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  (+v2, (+ll, +e)) = h
  +il = Nu.Ticket(Qf.End(rest, t0))
  new.slot(b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, t0, p0, rest, hg, hd, hb, hf, hl, hr, hs, hn, k, o, w, v, md, gv, hv, no, q, lt, ex, j, far, steps, Qf.End(rest, t0), {==}, ll, mq, slot.full(T.At(xs, il), 0n, v2, m, new, old, (%e : H.Seen.held(_, T.At(xs, il), m, new, old); Ts.held.at(ss, xs, il, m, new, old, tb.held(m, ss, xs, new, old, a, tb)))))

def new.any(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +ex: {T.At(xs, Nu.Ticket(k)) == None{} : T.Slot()}, +j: Nat, +far: R.Far(j, T.Len(xs), Nu.Ticket(k)), +steps: Gc.Le(j, q), +mq: Qf.Miss(qs, k)) -> Took(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  match qs hd hf hl hs hn mq:
    case Nil{} +hd1 +hf1 +hl1 +hs1 +hn1 _: new.first(b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, hg, hd1, hb, hf1, hl1, hr, hs1, hn1, k, o, w, v, md, gv, hv, no, q, lt, ex, j, far, steps)
    case Con{H.Next{+t0, +p0}, +rest} +hd1 +hf1 +hl1 +hs1 +hn1 +mq1: new.end(b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, t0, p0, rest, hg, hd1, hb, hf1, hl1, hr, hs1, hn1, k, o, w, v, md, gv, hv, no, q, lt, ex, j, far, steps, mq1, end.at(rest, t0, p0, cs, work, ss, hs1))

def new.far(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +many: Gc.Le(Nat.mul(2n, Nu.Room()), q), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +ex: {T.At(xs, Nu.Ticket(k)) == None{} : T.Slot()}, h: Hp.Ex(Nat, j => Gc.And(R.Far(j, T.Len(xs), Nu.Ticket(k)), Gc.Le(j, 1n+Nu.Ticket(k))))) -> Took(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  (+j, (+far, +lj)) = h
  +i = Nu.Ticket(k)
  new.any(b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, o, w, v, md, gv, hv, no, q, lt, ex, j, far, K.le.trans(j, 1n+i, q, lj, K.le.trans(1n+i, Count(), q, tick.in(k, lt), (%Equal.sym(Nat, Count(), Nat.mul(2n, Nu.Room()), Nu.count.is()) : Gc.Le(_, q); many))),
    Qf.miss.free(qs, cs, work, ss, k, seen.none(H.Seens.at(ss, i), m, new, old, (%ex : H.Seen.held(H.Seens.at(ss, i), _, m, new, old); Ts.held.at(ss, xs, i, m, new, old, tb.held(m, ss, xs, new, old, a, tb)))), hs))

def free.any(z: Bool, +b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +many: Gc.Le(Nat.mul(2n, Nu.Room()), q), +ex: {T.At(xs, Nu.Ticket(k)) == None{} : T.Slot()}, +e: {Nat.is_lt(U32.to_nat(k), Nu.Room()) == z : Bool}) -> Done(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, k, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  match z e:
    case True{} e1: Inr{new.far(b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, o, w, v, md, gv, hv, no, q, many, K.lt.le(U32.to_nat(k), Nu.Room(), e1), ex, far.of(Nat.is_lt(Nu.Ticket(k), T.Len(xs)), T.Len(xs), Nu.Ticket(k), {==}))}
    case False{} +e1:
      +ge = {K.lt.not(U32.to_nat(k), Nu.Room(), e1) : Gc.Le(Nu.Room(), U32.to_nat(k))}
      Inl{(ge, Qr.run.past(b, q, k, w, xs, m, r, g, a, Count(), end, p, fs, here, put, tb.table(m, ss, xs, new, old, a, tb), tb.used(m, ss, xs, new, old, a, tb), tb.len(m, ss, xs, new, old, a, tb), ex, K.p2.fst(Gc.Le(Count(), Nu.Ticket(k)), Gc.Le(Count(), Nu.Cell(k)), Nu.past(k, ge))))}

def slot.any(x: T.Slot(), +b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +many: Gc.Le(Nat.mul(2n, Nu.Room()), q), +ex: {T.At(xs, Nu.Ticket(k)) == x : T.Slot()}) -> Done(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, k, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  match x ex:
    case None{} +ex1: free.any(Nat.is_lt(U32.to_nat(k), Nu.Room()), b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, o, w, v, md, gv, hv, no, q, many, ex1, {==})
    case Some{T.Full{+n, +w0}} +ex1: Inr{again(b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, o, w, v, md, gv, hv, no, q, n, w0, ex1)}

# FACT: submit, for a talk whose parts are known
def submit.at(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Top(a)), +p: R.Place(a, Count(), end, g), +here: Qr.Found(Qr.Submit(b, a, Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +q: Nat, +many: Gc.Le(Nat.mul(2n, Nu.Room()), q)) -> Done(a, r, g, new, old, cs, got, Qf.Work(Some{o}, work, k), run, m, k, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  slot.any(T.At(xs, Nu.Ticket(k)), b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, o, w, v, md, gv, hv, no, q, many, {==})
