# roles: what a helper knows after its message
# ============================================
#
# The message ends the calls that are done. Then both sides know only those that run or wait, and the helper has what it had for them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ../worker.bend as Wk
import ./slots_table.bend as T
import ./talk_held.bend as H
import ./queue_facts.bend as Qf
import ./queue_cancel.bend as Qc
import ./queue_calls.bend as Qa

# the tickets of the calls that are done
def Tickets(ds: List<&2, H.Call>) -> Qa.Us():
  match ds:
    case Nil{}: Nil{}
    case Con{H.Call{k, _}, rest}: Con{k, Tickets(rest)}

# the calls that are left when those of ks end, the first one first
def Ended(ks: Qa.Us(), work: Qf.Works()) -> Qf.Works():
  match ks:
    case Nil{}: work
    case Con{+k, rest}: Ended(rest, Pr.Table.del(~Pa.Offer, work, k))

# FACT: any other ticket has the call that it had
def ended.other(ks: Qa.Us(), +work: Qf.Works(), +t: U32, h: Qa.Miss(ks, t)) -> {Pr.Table.get(~Pa.Offer, Ended(ks, work), t) == Pr.Table.get(~Pa.Offer, work, t) : Qf.Item()}:
  match ks h:
    case Nil{} _: {==}
    case Con{+k, +rest} +h1:
      +w = {Pr.Table.del(~Pa.Offer, work, k) : Qf.Works()}
      Equal.trans(Qf.Item(), Pr.Table.get(~Pa.Offer, Ended(rest, w), t), Pr.Table.get(~Pa.Offer, w, t), Pr.Table.get(~Pa.Offer, work, t), ended.other(rest, w, t, K.and.r(Bool.not(U32.is_eq(k, t)), H.Names.miss(rest, t), h1)),
        Qf.work.other(None{}, work, k, t, K.not.t(U32.is_eq(k, t), K.and.l(Bool.not(U32.is_eq(k, t)), H.Names.miss(rest, t), h1))))

# Which tickets are others
# ------------------------

# the calls that run or wait are none of ks
def Apart(+ks: Qa.Us(), ts: Qa.Us()) -> Data:
  match ts:
    case Nil{}: Unit
    case Con{t, rest}: Gc.And({H.Names.miss(ks, t) == True{} : Bool}, Apart(ks, rest))

def miss.turn(xs: Qa.Us(), +ys: Qa.Us(), +t: U32, h: Qa.Miss(xs, t), +g: Qa.Miss(ys, t)) -> Qa.Miss(List.reverse.go(&2, U32, xs, ys), t):
  match xs h:
    case Nil{} _: g
    case Con{+x, +rest} +h1:
      +n = {Bool.not(U32.is_eq(x, t)) : Bool}
      miss.turn(rest, Con{x, ys}, t, K.and.r(n, H.Names.miss(rest, t), h1), K.and.i(n, H.Names.miss(ys, t), K.and.l(n, H.Names.miss(rest, t), h1), g))

def miss.reverse(+xs: Qa.Us(), +t: U32, h: Qa.Miss(xs, t)) -> Qa.Miss(List.reverse(&2, U32, xs), t):
  miss.turn(xs, Nil{}, t, h, {==})

# x comes after those of ds
def miss.tickets(ds: List<&2, H.Call>, +x: U32, +ts: Qa.Us(), h: Qa.Differ(H.Calls.names(ds, Con{x, ts}))) -> Qa.Miss(Tickets(ds), x):
  match ds h:
    case Nil{} _: {==}
    case Con{H.Call{+u, _}, +rest} +h1:
      +l = {H.Calls.names(rest, Con{x, ts}) : Qa.Us()}
      K.and.i(Bool.not(U32.is_eq(u, x)), H.Names.miss(Tickets(rest), x), Qa.not.sym(x, u, Qa.miss.at(rest, x, ts, u, K.and.l(H.Names.miss(l, u), H.Names.differ(l), h1))), miss.tickets(rest, x, ts, K.and.r(H.Names.miss(l, u), H.Names.differ(l), h1)))

# x comes before them
def miss.before(ds: List<&2, H.Call>, +x: U32, +ts: Qa.Us(), h: Qa.Miss(H.Calls.names(ds, ts), x)) -> Qa.Miss(Tickets(ds), x):
  match ds h:
    case Nil{} _: {==}
    case Con{H.Call{+u, _}, +rest} +h1:
      +n = {Bool.not(U32.is_eq(u, x)) : Bool}
      K.and.i(n, H.Names.miss(Tickets(rest), x), K.and.l(n, H.Names.miss(H.Calls.names(rest, ts), x), h1), miss.before(rest, x, ts, K.and.r(n, H.Names.miss(H.Calls.names(rest, ts), x), h1)))

# t is not in what comes after those of run
def miss.rest(run: List<&2, H.Call>, +t: U32, +ts: Qa.Us(), h: Qa.Miss(H.Calls.names(run, ts), t)) -> Qa.Miss(ts, t):
  match run h:
    case Nil{} h1: h1
    case Con{H.Call{+u, _}, +rest} h1: miss.rest(rest, t, ts, K.and.r(Bool.not(U32.is_eq(u, t)), H.Names.miss(H.Calls.names(rest, ts), t), h1))

def apart.after(ts: Qa.Us(), +ds: List<&2, H.Call>, +h: Qa.Differ(H.Calls.names(ds, ts))) -> Apart(List.reverse(&2, U32, Tickets(ds)), ts):
  match ts h:
    case Nil{} _: Unit{}
    case Con{+t, +rest} +h1: (miss.reverse(Tickets(ds), t, miss.tickets(ds, t, rest, h1)), apart.after(rest, ds, Qa.differ.drop(ds, t, rest, h1)))

def apart.run(run: List<&2, H.Call>, +ds: List<&2, H.Call>, +ts: Qa.Us(), +h: Qa.Differ(H.Calls.names(run, H.Calls.names(ds, ts)))) -> Apart(List.reverse(&2, U32, Tickets(ds)), H.Calls.names(run, Nil{})):
  match run h:
    case Nil{} _: Unit{}
    case Con{H.Call{+t, _}, +rest} +h1:
      +l = {H.Calls.names(rest, H.Calls.names(ds, ts)) : Qa.Us()}
      (miss.reverse(Tickets(ds), t, miss.before(ds, t, ts, miss.rest(rest, t, H.Calls.names(ds, ts), K.and.l(H.Names.miss(l, t), H.Names.differ(l), h1)))), apart.run(rest, ds, ts, K.and.r(H.Names.miss(l, t), H.Names.differ(l), h1)))

# What the helper has
# -------------------

def calls.keep(cs: List<&2, H.Call>, +ks: Qa.Us(), +work: Qf.Works(), a: Apart(ks, H.Calls.names(cs, Nil{})), h: H.Calls.seen(cs, work)) -> H.Calls.seen(cs, Ended(ks, work)):
  match cs a h:
    case Nil{} _ _: Unit{}
    case Con{H.Call{+t, +o}, +rest} Tuple{m, a1} Tuple{e, h1}: (Equal.trans(Qf.Item(), Pr.Table.get(~Pa.Offer, Ended(ks, work), t), Pr.Table.get(~Pa.Offer, work, t), Some{o}, ended.other(ks, work, t, m), e), calls.keep(rest, ks, work, a1, h1))

def nexts.keep(qs: H.Nexts(), +cs: List<&2, Cu.Cut>, +ks: Qa.Us(), +work: Qf.Works(), +ss: H.Seens(), a: Apart(ks, H.Nexts.names(qs)), h: H.Nexts.seen(qs, cs, work, ss)) -> H.Nexts.seen(qs, cs, Ended(ks, work), ss):
  match qs a h:
    case Nil{} _ _: Unit{}
    case Con{H.Next{+t, +o}, +rest} Tuple{m, a1} Tuple{Tuple{lt, e}, Tuple{v, h1}}:
      ((lt, Equal.trans(Qf.Item(), Pr.Table.get(~Pa.Offer, Ended(ks, work), t), Pr.Table.get(~Pa.Offer, work, t), o, ended.other(ks, work, t, m), e)), (v, nexts.keep(rest, cs, ks, work, ss, a1, h1)))

# the words of a helper on its calls
def Same(+m: T.Mem(), +n: T.Mem()) -> Data:
  Gc.And(Gc.And({Nt.Mem.get(n, Wk.Busy.at()) == Nt.Mem.get(m, Wk.Busy.at()) : Nt.Wd}, {Nt.Mem.get(n, Wk.Ticket.at()) == Nt.Mem.get(m, Wk.Ticket.at()) : Nt.Wd}), Gc.And({Nt.Mem.get(n, Wk.First.at()) == Nt.Mem.get(m, Wk.First.at()) : Nt.Wd}, {Nt.Mem.get(n, Wk.Last.at()) == Nt.Mem.get(m, Wk.Last.at()) : Nt.Wd}))

def busy.keep(run: List<&2, H.Call>, +m: T.Mem(), +n: T.Mem(), +e1: {Nt.Mem.get(n, Wk.Busy.at()) == Nt.Mem.get(m, Wk.Busy.at()) : Nt.Wd}, +e2: {Nt.Mem.get(n, Wk.Ticket.at()) == Nt.Mem.get(m, Wk.Ticket.at()) : Nt.Wd}, h: H.Busy.has(run, m)) -> H.Busy.has(run, n):
  match run h:
    case Nil{} h1: Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.Busy.at()), Nt.Mem.get(m, Wk.Busy.at()), Nt.Wd.num{0n}, e1, h1)
    case Con{H.Call{U32{+w}, +o}, Nil{}} Tuple{a, b}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.Busy.at()), Nt.Mem.get(m, Wk.Busy.at()), Nt.Wd.num{1n}, e1, a), Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.Ticket.at()), Nt.Mem.get(m, Wk.Ticket.at()), Nt.Wd.u32{w}, e2, b))
    case Con{H.Call{U32{+w}, +o}, Con{+x, +more}} h1: Empty.absurd(H.Busy.has(Con{H.Call{U32{w}, o}, Con{x, more}}, n), h1)

# the tickets without those of ds
def miss.out(run: List<&2, H.Call>, +ds: List<&2, H.Call>, +ts: Qa.Us(), +t: U32, h: Qa.Miss(H.Calls.names(run, H.Calls.names(ds, ts)), t)) -> Qa.Miss(H.Calls.names(run, ts), t):
  match run h:
    case Nil{} h1: miss.rest(ds, t, ts, h1)
    case Con{H.Call{+u, _}, +rest} +h1:
      +l = {H.Calls.names(rest, H.Calls.names(ds, ts)) : Qa.Us()}
      +n = {Bool.not(U32.is_eq(u, t)) : Bool}
      K.and.i(n, H.Names.miss(H.Calls.names(rest, ts), t), K.and.l(n, H.Names.miss(l, t), h1), miss.out(rest, ds, ts, t, K.and.r(n, H.Names.miss(l, t), h1)))

def differ.out(run: List<&2, H.Call>, +ds: List<&2, H.Call>, +ts: Qa.Us(), h: Qa.Differ(H.Calls.names(run, H.Calls.names(ds, ts)))) -> Qa.Differ(H.Calls.names(run, ts)):
  match run h:
    case Nil{} h1: Qa.differ.rest(ds, ts, h1)
    case Con{H.Call{+u, _}, +rest} +h1:
      +l = {H.Calls.names(rest, H.Calls.names(ds, ts)) : Qa.Us()}
      K.and.i(H.Names.miss(H.Calls.names(rest, ts), u), H.Names.differ(H.Calls.names(rest, ts)), miss.out(rest, ds, ts, u, K.and.l(H.Names.miss(l, u), H.Names.differ(l), h1)), differ.out(rest, ds, ts, K.and.r(H.Names.miss(l, u), H.Names.differ(l), h1)))

# the talk without the calls ks
def Said(t: Pr.Talk, +ks: Qa.Us(), +sent2: Pr.Blocks(), +lent2: List<&2, Pr.Spot>) -> Pr.Talk:
  match t:
    case Pr.Talk{got, _, _, wait, open, work, rest, asked}: Pr.Talk{got, sent2, lent2, wait, open, Ended(ks, work), rest, asked}

# FACT: the message ends the calls ds. sent, lent: what the message changes besides
def done.says(t: Pr.Talk, +cs: List<&2, Cu.Cut>, +run: List<&2, H.Call>, +ds: List<&2, H.Call>, +qs: H.Nexts(), +ss: H.Seens(), +m: T.Mem(), +n: T.Mem(), e: Same(m, n), +sent2: Pr.Blocks(), +lent2: List<&2, Pr.Spot>, h: H.Worker.has(t, cs, run, ds, qs, ss, m)) ->
  H.Worker.has(Said(t, List.reverse(&2, U32, Tickets(ds)), sent2, lent2), cs, run, Nil{}, qs, ss, n):
  match t e h:
    case Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{Tuple{+e1, +e2}, Tuple{+e3, +e4}} Tuple{hg, Tuple{Tuple{ho, +hd}, Tuple{Tuple{hb, Tuple{hf, hl}}, Tuple{Tuple{hr, _}, Tuple{hs, hn}}}}}:
      +ts = {H.Nexts.names(qs) : Qa.Us()}
      (hg, ((ho, differ.out(run, ds, ts, hd)), ((busy.keep(run, m, n, e1, e2, hb), (Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.First.at()), Nt.Mem.get(m, Wk.First.at()), Nt.Wd.num{H.Nexts.first(qs)}, e3, hf), Qc.last.keep(qs, m, n, e4, hl))),
        ((calls.keep(run, List.reverse(&2, U32, Tickets(ds)), work, apart.run(run, ds, ts, hd), hr), Unit{}), (nexts.keep(qs, cs, List.reverse(&2, U32, Tickets(ds)), work, ss, apart.after(ts, ds, Qa.differ.rest(run, H.Calls.names(ds, ts), hd)), hs), hn)))))
