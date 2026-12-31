# roles: a helper after its message
# =================================
#
# The message of a helper ends the calls that are done (Talk.ends of steps.bend). Its low words, its slots and its cells stay, but for the word 0, which says
# where the message is. FACT rests: so it is between two steps again (Sa.Work.rests), with the calls that are left.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/done_slot.bend as Dl
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../target.bend as Tg
import ../cut.bend as Cu
import ../slots.bend as Sl
import ../worker.bend as Wo
import ./closed.bend as Cl
import ./mark.bend as Mk
import ./block_spec.bend as Bs
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./talk_slots.bend as Tl
import ./talk_offer.bend as To
import ./offer_after.bend as Oa
import ./offer_levels.bend as Lv
import ./offer_slot.bend as Os
import ./offer_state.bend as Ot
import ./keep_state.bend as Ks
import ./off_state.bend as Of
import ./state.bend as Sa
import ./steps.bend as St
import ./queue_facts.bend as Qf
import ./queue_calls.bend as Qa
import ./queue_ends.bend as Qe

# The talk
# --------

def tickets.same(ds: List<&2, Th.Call>) -> {St.Calls.tickets(ds) == Qe.Tickets(ds) : Qa.Us()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Th.Call{+k, _}, +rest}:
      Equal.cong(Qa.Us(), Qa.Us(), l => Con{k, l}, St.Calls.tickets(rest), Qe.Tickets(rest), tickets.same(rest))

# FACT: a helper has no offers, so the end of its calls changes only them
def talk.ends(ks: Qa.Us(), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +work: Ro.Table(Pa.Offer), +rest: List<&2, Tg.Bytes()>, +asked: List<&2, Tg.Bytes()>) ->
  {St.Talk.ends(ks, Ro.Talk{got, sent, lent, wait, Nil{}, work, rest, asked}) == Ro.Talk{got, sent, lent, wait, Nil{}, Qe.Ended(ks, work), rest, asked} : Ro.Talk}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +more}:
      talk.ends(more, got, sent, lent, wait, Ro.Table.del(~Pa.Offer, work, k), rest, asked)

# FACT: another ticket has the call that it had
def cut.other(ks: Qa.Us(), +us: Ro.Table(Pa.Offer), +t: U32, h: Qa.Miss(ks, t)) -> {Ro.Table.get(~Pa.Offer, Ro.Table.cut(~Pa.Offer, ks, us), t) == Ro.Table.get(~Pa.Offer, us, t) : Maybe<&2, Pa.Offer>}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{+k, +rest} +h1:
      +w = {Ro.Table.cut(~Pa.Offer, rest, us) : Ro.Table(Pa.Offer)}
      Equal.trans(Maybe<&2, Pa.Offer>, Ro.Table.get(~Pa.Offer, Ro.Table.del(~Pa.Offer, w, k), t), Ro.Table.get(~Pa.Offer, w, t), Ro.Table.get(~Pa.Offer, us, t),
        Qf.work.other(None{}, w, k, t, K.not.t(U32.is_eq(k, t), K.and.l(Bool.not(U32.is_eq(k, t)), Th.Names.miss(rest, t), h1))), cut.other(rest, us, t, K.and.r(Bool.not(U32.is_eq(k, t)), Th.Names.miss(rest, t), h1)))

def jobs.keep(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +ks: Qa.Us(), +us: Ro.Table(Pa.Offer), +t: U32, +n: Nat, +c: Ss.Call, +miss: Qa.Miss(ks, t), h: Sa.Jobs.at(cs, bs, us, t, n, c)) -> Sa.Jobs.at(cs, bs, Ro.Table.cut(~Pa.Offer, ks, us), t, n, c):
  (+o, (+e, more)) = h
  (o, (Equal.trans(Maybe<&2, Pa.Offer>, Ro.Table.get(~Pa.Offer, Ro.Table.cut(~Pa.Offer, ks, us), t), Ro.Table.get(~Pa.Offer, us, t), Some{o}, cut.other(ks, us, t, miss), e), more))

def stop.at(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +ks: Qa.Us(), +us: Ro.Table(Pa.Offer), +k: U32, +d: Ss.Call, miss: Gc.And(Qa.Miss(ks, k), Unit), h: Hp.Ex(Nat, n => Sa.Jobs.at(cs, bs, us, k, n, d))) -> Hp.Ex(Nat, n => Sa.Jobs.at(cs, bs, Ro.Table.cut(~Pa.Offer, ks, us), k, n, d)):
  (+m, _) = miss
  (+n, h) = h
  (n, jobs.keep(cs, bs, ks, us, k, n, d, m, h))

# FACT: the call that stops is one of those that are left
def stop.keep(js: List<&2, Th.Call>, c: Sa.Stop, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +ks: Qa.Us(), +us: Ro.Table(Pa.Offer), miss: Qe.Apart(ks, Th.Calls.names(js, Nil{})), h: Sa.Stop.fine(js, c, cs, bs, us)) -> Sa.Stop.fine(js, c, cs, bs, Ro.Table.cut(~Pa.Offer, ks, us)):
  match js c miss h:
    case Nil{} Sa.Stop.none{} _ h:
      h
    case Nil{} Sa.Stop.next{} _ h:
      h
    case Nil{} Sa.Stop.refused{} _ h:
      h
    case Nil{} Sa.Stop.at{_} _ h:
      h
    case Con{Th.Call{+k, _}, Nil{}} Sa.Stop.at{+d} miss Tuple{at, few}:
      (stop.at(cs, bs, ks, us, k, d, miss, at), few)
    case Con{Th.Call{_, _}, Nil{}} Sa.Stop.refused{} _ h:
      h
    case Con{Th.Call{_, _}, Nil{}} Sa.Stop.none{} _ h:
      h
    case Con{Th.Call{_, _}, Nil{}} Sa.Stop.next{} _ h:
      h
    case Con{Th.Call{_, _}, Con{_, _}} Sa.Stop.none{} _ h:
      h
    case Con{Th.Call{_, _}, Con{_, _}} Sa.Stop.next{} _ h:
      h
    case Con{Th.Call{_, _}, Con{_, _}} Sa.Stop.refused{} _ h:
      h
    case Con{Th.Call{_, _}, Con{_, _}} Sa.Stop.at{_} _ h:
      h

# The memory
# ----------

# FACT: a word from 1 to 38
def word.keep(+q: Nat, +m: T.Mem(), +n: T.Mem(), +v: Nt.Wd, +i: Nat, +q39: Gc.Le(39n, q), +hi: Gc.Le(1n+i, 39n), +ne: {Nat.is_eq(0n, i) == False{} : Bool}, +same: Bs.Same.below(q, m, n)) -> {Nt.Mem.get(Nt.Wds.set(n, 0n, v), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(n, 0n, v), i), Nt.Mem.get(n, i), Nt.Mem.get(m, i), Me.get.other(n, 0n, i, v, ne), Os.below.get(q, m, n, i, K.le.trans(1n+i, 39n, q, hi, q39), same))

def made.keep(js: List<&2, Th.Call>, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +n: T.Mem(), +r2: Gc.Regs, +i: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +e: {Nt.Mem.get(n, Wo.Made.at()) == Nt.Mem.get(m, Wo.Made.at()) : Nt.Wd}, h: Sa.Made.at(js, Ss.Here{m, r, g, new, old})) -> Sa.Made.at(js, Ss.Here{n, r2, i, new, old}):
  match js h:
    case Nil{} h:
      h
    case Con{_, _} Tuple{+k, Tuple{a, small}}:
      (k, (Equal.trans(Nt.Wd, Nt.Mem.get(n, Wo.Made.at()), Nt.Mem.get(m, Wo.Made.at()), Nt.Wd.num{k}, e, a), small))

def spans.end(+m: T.Mem(), +n: T.Mem(), r: Gc.Regs, +w: Nt.Wd, +end: Nat, +g: Hp.Eng, +i: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +up: Gc.Le(Gc.Regs.end(Hp.Regs.keep(r, w)), end), h: Sa.Spans.at(Ss.Here{m, r, g, new, old})) -> Sa.Spans.at(Ss.Here{n, Hp.Regs.ended(Hp.Regs.keep(r, w), end), i, new, old}):
  match r up h:
    case Gc.Regs{_, _, +from, _, +top, _, +end0, _} +up Tuple{a, Tuple{b, +c}}:
      (a, (b, K.le.trans(top, end0, end, c, up)))

def next.end(r: Gc.Regs, +w: Nt.Wd, +end: Nat) -> {Mk.Regs.next(Hp.Regs.ended(Hp.Regs.keep(r, w), end)) == w : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# LEMMA: the slots and the cells, with the word 0
def table.keep(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +fit: Gc.Regs.fit(y, r, new, old), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +n: T.Mem(), +v: Nt.Wd, +a: Nat, +c: Nat, +q: Nat, +la: Gc.Le(39n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), q),
  +same: Bs.Same.below(q, m, n), +k: Ah.Keeps(m, new, old, n, new, old), h: Th.Table(ss, xs, m, new, old, a, c)) -> Gc.And(Th.Table(ss, xs, Nt.Wds.set(n, 0n, v), new, old, a, c), Ah.Keeps(m, new, old, Nt.Wds.set(n, 0n, v), new, old)):
  +k5 = {Dl.zero.keeps(y, fine, r, new, old, fit, n, v) : Ah.Keeps(n, new, old, Nt.Wds.set(n, 0n, v), new, old)}
  (Tl.table.set(ss, xs, n, new, old, a, c, 0n, v, Ot.low.out(a, c, 0n, la, {==}, {==}), k5, Ks.table.same(ss, xs, q, m, n, new, old, new, old, a, c, K.le.trans(32n, 39n, a, {==}, la), past, same, k, h)),
    Ah.keeps.trans(m, new, old, n, new, old, Nt.Wds.set(n, 0n, v), new, old, k, k5))

def Ends(+ks: Qa.Us(), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, Tg.Bytes()>, +asked: List<&2, Tg.Bytes()>) -> Ro.Talk:
  St.Talk.ends(ks, Ro.Talk{got, sent, lent, wait, open, work, rest, asked})

def open.none(-got: Ro.Blocks(), -sent: Ro.Blocks(), -lent: List<&2, Ro.Spot>, -wait: Ro.Wait, +open: Ro.Table(Ro.Open), -work: Ro.Table(Pa.Offer), -rest: List<&2, Tg.Bytes()>, -asked: List<&2, Tg.Bytes()>, -cs: List<&2, Cu.Cut>, -js: List<&2, Th.Call>, -ds: List<&2, Th.Call>, -qs: Th.Nexts(), -ss: Th.Seens(), -m: T.Mem(),
  h: Th.Worker.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, cs, js, ds, qs, ss, m)) -> {open == Nil{} : Ro.Table(Ro.Open)}:
  (_, ((e, _), _)) = h
  e

def all.differ(-got: Ro.Blocks(), -sent: Ro.Blocks(), -lent: List<&2, Ro.Spot>, -wait: Ro.Wait, -open: Ro.Table(Ro.Open), -work: Ro.Table(Pa.Offer), -rest: List<&2, Tg.Bytes()>, -asked: List<&2, Tg.Bytes()>, -cs: List<&2, Cu.Cut>, +js: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), -ss: Th.Seens(), -m: T.Mem(),
  h: Th.Worker.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, cs, js, ds, qs, ss, m)) -> Qa.Differ(Th.Calls.names(js, Th.Calls.names(ds, Th.Nexts.names(qs)))):
  (_, ((_, d), _)) = h
  d

# FACT: the helper is between two steps
def rests(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c),
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, Tg.Bytes()>, +asked: List<&2, Tg.Bytes()>, +us: Ro.Table(Pa.Offer), +js: List<&2, Th.Call>, +sc: Sa.Stop, +ds: List<&2, Th.Call>, +qs: Th.Nexts(),
  +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +fit: Gc.Regs.fit(y, r, new, old), +w: Nt.Wd, +n: T.Mem(), +v: Nt.Wd, +end: Nat, +i: Hp.Eng, +p: Nat, +sp: Gc.Le(Rt.Layout.start(y), p), +same: Bs.Same.below(p, m, n), +kn: Ah.Keeps(m, new, old, n, new, old), +up: Gc.Le(Gc.Regs.end(Hp.Regs.keep(r, w)), end),
  +live2: Hp.Live(y, Gc.Lim.none{}, max, Hp.Regs.ended(Hp.Regs.keep(r, w), end), i, new, old), +sent2: Ro.Blocks(), +lent2: List<&2, Ro.Spot>, stops: Sa.Stop.fine(js, sc, cs, Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), us), +flats: Ah.Flats(m, max), hold: Ah.Holds(Sa.Stop.tree(b, sc), m, new, old, w),
  keeps: Sa.Work.keeps(Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, js, ds, qs, Ss.Here{m, r, g, new, old})) ->
  Sa.Work.rests(Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ends(List.reverse(&2, U32, St.Calls.tickets(ds)), got, sent2, lent2, wait, open, work, rest, asked), Ro.Table.cut(~Pa.Offer, List.reverse(&2, U32, St.Calls.tickets(ds)), us), js, sc, qs,
    Ss.Here{Nt.Wds.set(n, 0n, v), Hp.Regs.ended(Hp.Regs.keep(r, w), end), i, new, old}):
  match keeps:
    case Tuple{made, Tuple{+ss, Tuple{Tuple{+xs, +tab}, Tuple{+has, Tuple{+bot, +spans}}}}}:
      +n2 = {Nt.Wds.set(n, 0n, v) : T.Mem()}
      +r2 = Hp.Regs.ended(Hp.Regs.keep(r, w), end)
      +x = {Ss.Fix{y, Gc.Lim.none{}, max, st, ps} : Ss.Fix}
      +t0 = {List.reverse(&2, U32, Qe.Tickets(ds)) : Qa.Us()}
      +eo = open.none(got, sent, lent, wait, open, work, rest, asked, cs, js, ds, qs, ss, m, has)
      +hd = all.differ(got, sent, lent, wait, open, work, rest, asked, cs, js, ds, qs, ss, m, has)
      +has0 = {(%eo : Th.Worker.has(Ro.Talk{got, sent, lent, wait, _, work, rest, asked}, cs, js, ds, qs, ss, m); has) : Th.Worker.has(Ro.Talk{got, sent, lent, wait, Nil{}, work, rest, asked}, cs, js, ds, qs, ss, m)}
      +la = {L.fst(Gc.Le(39n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)), Gc.Le(Rt.Layout.start(y), Rt.Layout.old(y))), front) : Gc.Le(39n, a)}
      +pa = {L.fst(Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)), Gc.Le(Rt.Layout.start(y), Rt.Layout.old(y)), L.snd(Gc.Le(39n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)), Gc.Le(Rt.Layout.start(y), Rt.Layout.old(y))), front)) : Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y))}
      +past = {K.le.trans(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y), p, pa, sp) : Gc.Le(Nat.add(c, Nat.add(a, c)), p)}
      +p39 = {K.le.trans(39n, Nat.add(a, c), p, K.le.trans(39n, a, Nat.add(a, c), la, K.le.add(a, c)), K.le.trans(Nat.add(a, c), Nat.add(c, Nat.add(a, c)), p, L.le.up(c, Nat.add(a, c)), past)) : Gc.Le(39n, p)}
      +both = {table.keep(y, fine, r, new, old, fit, ss, xs, m, n, v, a, c, p, la, past, same, kn, tab) : Gc.And(Th.Table(ss, xs, n2, new, old, a, c), Ah.Keeps(m, new, old, n2, new, old))}
      +k = {L.snd(Th.Table(ss, xs, n2, new, old, a, c), Ah.Keeps(m, new, old, n2, new, old), both) : Ah.Keeps(m, new, old, n2, new, old)}
      %Equal.sym(Ro.Table(Ro.Open), open, Nil{}, eo) : Sa.Work.rests(Sa.Role{x, gs, b, Sl.Slots{a, c}, cs, q}, Ends(List.reverse(&2, U32, St.Calls.tickets(ds)), got, sent2, lent2, wait, _, work, rest, asked), Ro.Table.cut(~Pa.Offer, List.reverse(&2, U32, St.Calls.tickets(ds)), us), js, sc, qs, Ss.Here{n2, r2, i, new, old})
      %Equal.sym(Qa.Us(), St.Calls.tickets(ds), Qe.Tickets(ds), tickets.same(ds)) : Sa.Work.rests(Sa.Role{x, gs, b, Sl.Slots{a, c}, cs, q}, Ends(List.reverse(&2, U32, _), got, sent2, lent2, wait, Nil{}, work, rest, asked), Ro.Table.cut(~Pa.Offer, List.reverse(&2, U32, _), us), js, sc, qs, Ss.Here{n2, r2, i, new, old})
      %Equal.sym(Ro.Talk, Ends(t0, got, sent2, lent2, wait, Nil{}, work, rest, asked), Ro.Talk{got, sent2, lent2, wait, Nil{}, Qe.Ended(t0, work), rest, asked}, talk.ends(t0, got, sent2, lent2, wait, work, rest, asked)) :
        Sa.Work.rests(Sa.Role{x, gs, b, Sl.Slots{a, c}, cs, q}, _, Ro.Table.cut(~Pa.Offer, t0, us), js, sc, qs, Ss.Here{n2, r2, i, new, old})
      ((made.keep(js, m, r, g, n2, r2, i, new, old, word.keep(p, m, n, v, Wo.Made.at(), p39, {==}, {==}, same), made),
          (ss, ((xs, L.fst(Th.Table(ss, xs, n2, new, old, a, c), Ah.Keeps(m, new, old, n2, new, old), both)),
            (Qe.done.says(Ro.Talk{got, sent, lent, wait, Nil{}, work, rest, asked}, cs, js, ds, qs, ss, m, n2, ((word.keep(p, m, n, v, Wo.Busy.at(), p39, {==}, {==}, same), word.keep(p, m, n, v, Wo.Ticket.at(), p39, {==}, {==}, same)), (word.keep(p, m, n, v, Wo.First.at(), p39, {==}, {==}, same), word.keep(p, m, n, v, Wo.Last.at(), p39, {==}, {==}, same))), sent2, lent2, has0),
              (Ah.keep(Re.Frames.tree(Nil{}), m, new, old, n2, new, old, k, Ts.Turn.frame(), bot), spans.end(m, n2, r, w, end, g, i, new, old, up, spans)))))),
        (stop.keep(js, sc, cs, Ss.Fix.bs(x), t0, us, Qe.apart.run(js, ds, Th.Nexts.names(qs), hd), stops),
          ((live2, Ah.flats.move(m, n2, max, word.keep(p, m, n, v, 1n, p39, {==}, {==}, same), flats)),
            (%Equal.sym(Nt.Wd, Mk.Regs.next(r2), w, next.end(r, w, end)) : Ah.Holds(Sa.Stop.tree(b, sc), n2, new, old, _); Ah.keep(Sa.Stop.tree(b, sc), m, new, old, n2, new, old, k, w, hold)))))
