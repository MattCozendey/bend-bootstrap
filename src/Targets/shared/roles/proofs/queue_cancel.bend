# roles: nobody needs a call of a helper any more
# ===============================================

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
import ./queue_submit.bend as Qs
import ../main.bend as Ma
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./field_spec.bend as S

def Cancel(+b: Nat, +a: Nat, +c: Nat) -> Nt.Fun:
  Wk.Fun.cancel(b, Ss.Slots{a, c})

def Run(+b: Nat, +q: Nat, +k: U32, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.cancel(b)}, [S.Wd.u32(k)], R.St(m, r, g), fs)

# What it writes
# --------------

# a call that does not run
def Wait(+b: Nat, +a: Nat, +c: Nat) -> Nt.Ins:
  +i = Rt.L(1n)
  +ok = Rt.Ret(Nt.Wd.num{0n})
  Nt.Ins.let{Ss.Slot.ticket(Rt.L(0n)), Nt.Ins.let{Ss.Slot.state(Ss.Slots{a, c}, i), Rt.Eq(Rt.L(2n), Rt.N(0n), ok, Wk.Queue.put(b, i, Rt.L(2n), Rt.W(Nt.Wd.nil{}), ok))}}

def wait.none(+b: Nat, +q: Nat, +k: U32, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, c}), fs), +t: T.Table(xs, m, a, c), +hu: T.Used(m, T.Len(xs)), +e: {T.At(xs, Nu.Ticket(k)) == None{} : T.Slot()}) -> Do.Does(Wait(b, a, c), 1n+q, [S.Wd.u32(k)], R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, r, g)}):
  +i = Nu.Ticket(k)
  (Nt.Wd.num{i}, (Nu.ticket.exp(m, r, g, [S.Wd.u32(k)], Rt.L(0n), k, {==}), (Nt.Wd.num{0n}, (Qr.state.is(xs, m, r, g, a, c, end, p, [S.Wd.u32(k), Nt.Wd.num{i}], Rt.L(1n), i, None{}, t, {==}, e), Inl{({==}, (Nt.Wd.num{0n}, ({==}, {==})))}))))

def wait.some(+b: Nat, +q: Nat, +k: U32, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, c}), fs), +t: T.Table(xs, m, a, c), +hu: T.Used(m, T.Len(xs)), +n: Nat, +w0: Nt.Wd, +e: {T.At(xs, Nu.Ticket(k)) == Ql.Full(n, w0) : T.Slot()}, +hi: Gc.Le(1n+Nu.Ticket(k), c)) ->
  Do.Does(Wait(b, a, c), 1n+q, [S.Wd.u32(k)], R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, R.St(R.Slot.mem(m, a, c, Nu.Ticket(k), Ql.Full(n, Nt.Wd.nil{})), r, g)}):
  +i = Nu.Ticket(k)
  +x = Ql.Full(n, Nt.Wd.nil{})
  (Nt.Wd.num{i}, (Nu.ticket.exp(m, r, g, [S.Wd.u32(k)], Rt.L(0n), k, {==}), (Nt.Wd.num{1n+n}, (Qr.state.is(xs, m, r, g, a, c, end, p, [S.Wd.u32(k), Nt.Wd.num{i}], Rt.L(1n), i, Ql.Full(n, w0), t, {==}, e),
    Inr{({==}, ([Nt.Wd.num{i}, Nt.Wd.num{1n+n}, Nt.Wd.nil{}], (Nt.Wd.num{0n}, (R.St(R.Slot.mem(m, a, c, i, x), r, g), ({==}, (R.put.run(0n, 1n+q, Wk.Code.slots(b), m, r, g, a, c, end, p, fs, put, T.Len(xs), i, x, hu, hi, R.full.in(xs, i, T.Full{n, w0}, e), K.le.of_zero(q)),
      (Nt.Wd.num{0n}, ({==}, {==}))))))))}))))

def busy.test(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +ls: T.Mem(), +n: Nat, +e: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{n} : Nt.Wd}) -> {Nt.State.test(R.St(m, r, g), Nt.Test.eq{}, Ma.Low.get(Wk.Busy.at()), Rt.N(1n), ls) == Some{Nat.is_eq(n, 1n)} : Maybe<&2, Bool>}:
  R.test.of(m, r, g, ls, Nt.Test.eq{}, Ma.Low.get(Wk.Busy.at()), Rt.N(1n), n, 1n, Nat.is_eq(n, 1n), (%e : {Nt.State.exp(R.St(m, r, g), Ma.Low.get(Wk.Busy.at()), ls) == Some{_} : Maybe<&2, Nt.Wd>}; Qr.low.load(m, r, g, a, c, end, p, la, ls, Wk.Busy.at(), ({==}, ({==}, {==})))), {==}, {==})

def rel.is(k: U32, t: U32) -> {Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Some{S.Wd.u32(k)}, Some{S.Wd.u32(t)}) == Some{U32.is_eq(k, t)} : Maybe<&2, Bool>}:
  match k t:
    case U32{_} U32{_}: {==}

def own.test(+k: U32, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +t: U32, +e: {Nt.Mem.get(m, Wk.Ticket.at()) == S.Wd.u32(t) : Nt.Wd}) ->
  {Nt.State.test(R.St(m, r, g), Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(0n), Ma.Low.get(Wk.Ticket.at()), [S.Wd.u32(k)]) == Some{U32.is_eq(k, t)} : Maybe<&2, Bool>}:
  +ls = {[S.Wd.u32(k)] : T.Mem()}
  +h = {(%e : {Nt.State.exp(R.St(m, r, g), Ma.Low.get(Wk.Ticket.at()), ls) == Some{_} : Maybe<&2, Nt.Wd>}; Qr.low.load(m, r, g, a, c, end, p, la, ls, Wk.Ticket.at(), ({==}, ({==}, {==})))) : {Nt.State.exp(R.St(m, r, g), Ma.Low.get(Wk.Ticket.at()), ls) == Some{S.Wd.u32(t)} : Maybe<&2, Nt.Wd>}}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Ma.Low.get(Wk.Ticket.at()), ls), Some{S.Wd.u32(t)}, h) : {Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Some{S.Wd.u32(k)}, _) == Some{U32.is_eq(k, t)} : Maybe<&2, Bool>}
  rel.is(k, t)

# no call runs, or another one
def Other(run: List<&2, H.Call>, +k: U32) -> Data:
  match run:
    case Nil{}: Unit
    case Con{H.Call{+t, _}, rest}: Gc.And({U32.is_eq(k, t) == False{} : Bool}, Other(rest, k))

def own.word(t: U32, +m: T.Mem(), +o: Pa.Offer, h: H.Busy.has([H.Call{t, o}], m)) -> Gc.And({Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(m, Wk.Ticket.at()) == S.Wd.u32(t) : Nt.Wd}):
  match t h:
    case U32{_} h1: h1

def run.wait(run: List<&2, H.Call>, +b: Nat, +q: Nat, +k: U32, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +here: Qr.Found(Cancel(b, a, c), fs), +hb: H.Busy.has(run, m), ot: Other(run, k), +z: Nt.Res,
  go: Do.Does(Wait(b, a, c), 1n+q, [S.Wd.u32(k)], R.St(m, r, g), fs, z)) -> {Run(b, 2n+q, k, m, r, g, fs) == z : Nt.Res}:
  match run hb ot:
    case Nil{} +e _: Do.fun.run(Cancel(b, a, c), 1n+q, [S.Wd.u32(k)], R.St(m, r, g), fs, z, here, {==}, Inr{(busy.test(m, r, g, a, c, end, p, la, [S.Wd.u32(k)], 0n, e), go)})
    case Con{H.Call{+t, +o}, Nil{}} +h Tuple{+ne, _}:
      +y = own.word(t, m, o, h)
      +e1 = {K.p2.fst({Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(m, Wk.Ticket.at()) == S.Wd.u32(t) : Nt.Wd}, y) : {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{1n} : Nt.Wd}}
      +e2 = {K.p2.snd({Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(m, Wk.Ticket.at()) == S.Wd.u32(t) : Nt.Wd}, y) : {Nt.Mem.get(m, Wk.Ticket.at()) == S.Wd.u32(t) : Nt.Wd}}
      Do.fun.run(Cancel(b, a, c), 1n+q, [S.Wd.u32(k)], R.St(m, r, g), fs, z, here, {==},
        Inl{(busy.test(m, r, g, a, c, end, p, la, [S.Wd.u32(k)], 1n, e1), Inr{((%ne : {Nt.State.test(R.St(m, r, g), Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(0n), Ma.Low.get(Wk.Ticket.at()), [S.Wd.u32(k)]) == Some{_} : Maybe<&2, Bool>}; own.test(k, m, r, g, a, c, end, p, la, t, e2)), go)})})
    case Con{H.Call{U32{_}, _}, Con{_, _}} h _: Empty.absurd({Run(b, 2n+q, k, m, r, g, fs) == z : Nt.Res}, h)

# the state when the call that runs ends
def Stop(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng) -> Nt.State:
  Nt.State.set(R.St(Nt.Wds.set(m, Wk.Busy.at(), Nt.Wd.num{0n}), r, g), Nt.Reg.next(), Nt.Wd.nil{})

def run.stop(+b: Nat, +q: Nat, +k: U32, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +here: Qr.Found(Cancel(b, a, c), fs), +t: U32, +e: {U32.is_eq(k, t) == True{} : Bool},
  +e1: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{1n} : Nt.Wd}, +e2: {Nt.Mem.get(m, Wk.Ticket.at()) == S.Wd.u32(t) : Nt.Wd}) -> {Run(b, 2n+q, k, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Stop(m, r, g)} : Nt.Res}:
  +y = {Nt.Wd.num{0n} : Nt.Wd}
  Do.fun.run(Cancel(b, a, c), 1n+q, [S.Wd.u32(k)], R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Stop(m, r, g)}, here, {==},
    Inl{(busy.test(m, r, g, a, c, end, p, la, [S.Wd.u32(k)], 1n, e1), Inl{((%e : {Nt.State.test(R.St(m, r, g), Nt.Test.rel{Nt.Rel.eq{}}, Rt.L(0n), Ma.Low.get(Wk.Ticket.at()), [S.Wd.u32(k)]) == Some{_} : Maybe<&2, Bool>}; own.test(k, m, r, g, a, c, end, p, la, t, e2)),
      (Wk.Busy.at(), (y, (R.St(Nt.Wds.set(m, Wk.Busy.at(), y), r, g), ({==}, ({==}, (Qr.low.store(m, r, g, a, c, end, p, la, Wk.Busy.at(), y, ({==}, ({==}, {==}))), (Nt.Wd.nil{}, ({==}, (Nt.Wd.num{0n}, ({==}, {==})))))))))))})})

# What the helper knows after it
# ------------------------------

def same.own(qs: H.Nexts(), +ss: H.Seens()) -> Qf.Same(qs, ss, ss):
  match qs:
    case Nil{}: Unit{}
    case Con{H.Next{_, _}, +rest}: ({==}, same.own(rest, ss))

def calls.other(rs: List<&2, H.Call>, +x: Qf.Item(), +work: Qf.Works(), +k: U32, ot: Other(rs, k), h: H.Calls.seen(rs, work)) -> H.Calls.seen(rs, Qf.Work(x, work, k)):
  match rs ot h:
    case Nil{} _ _: Unit{}
    case Con{H.Call{+t, +o}, +rest} Tuple{+ne, more} Tuple{+g, after}: (Equal.trans(Qf.Item(), Pr.Table.get(~Pa.Offer, Qf.Work(x, work, k), t), Pr.Table.get(~Pa.Offer, work, t), Some{o}, Qf.work.other(x, work, k, t, ne), g), calls.other(rest, x, work, k, more, after))

# the run gives a number, or it ends the call that runs
def Ended(+a: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +m: T.Mem(), +e0: Nat, +j0: Nat, +z: Nt.Res) -> Data:
  Gc.Alt(Qs.Took(a, r, g, new, old, cs, got, work, run, m, e0, j0, z), Hp.Ex(H.Nexts(), qs => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Gc.And({z == Nt.Res.ret{Nt.Wd.num{0n}, Stop(m, r, g)} : Nt.Res},
    Gc.And(H.Table(ss, xs, Nt.Wds.set(m, Wk.Busy.at(), Nt.Wd.num{0n}), new, old, a, Qs.Count()), Gc.And(Qs.Has(got, work, cs, Nil{}, qs, ss, Nt.Wds.set(m, Wk.Busy.at(), Nt.Wd.num{0n})), Gc.And(Ah.Keeps(m, new, old, Nt.Wds.set(m, Wk.Busy.at(), Nt.Wd.num{0n}), new, old), Q.Stays(m, Nt.Wds.set(m, Wk.Busy.at(), Nt.Wd.num{0n}), e0, j0)))))))))

def nil.held(+n: Nat, +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots()) -> H.Seen.held(Some{H.Seen{n, Fl.Val.nil{}}}, Ql.Full(n, Nt.Wd.nil{}), m, new, old):
  ({==}, ({==}, Inl{({==}, {==})}))

def nil.made(+cs: List<&2, Cu.Cut>) -> H.Next.made(None{}, cs, Fl.Val.nil{}):
  {==}

def full.of(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +here: Qr.Found(Cancel(b, a, Qs.Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Qs.Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +q: Nat, +ot: Other(run, k), +n: Nat, +w0: Nt.Wd, +ex: {T.At(xs, Nu.Ticket(k)) == Ql.Full(n, w0) : T.Slot()}, h: Hp.Ex(Fl.Val, v0 => {H.Seens.at(ss, Nu.Ticket(k)) == Some{H.Seen{n, v0}} : Ts.X()})) -> Qs.Took(a, r, g, new, old, cs, got, Qf.Work(None{}, work, k), run, m, e0, j0, Run(b, 2n+q, k, m, r, g, fs)):
  match h:
    case Tuple{+v0, +at}:
      +i = Nu.Ticket(k)
      +x = Ql.Full(n, Nt.Wd.nil{})
      +s = {Some{H.Seen{n, Fl.Val.nil{}}} : Ts.X()}
      +hc = {Qs.tb.len(m, ss, xs, new, old, a, tb) : Gc.Le(T.Len(xs), Qs.Count())}
      +in = {R.full.in(xs, i, T.Full{n, w0}, ex) : Gc.Le(1n+i, T.Len(xs))}
      +hi = {K.le.trans(1n+i, T.Len(xs), Qs.Count(), in, hc) : Gc.Le(1n+i, Qs.Count())}
      (R.Slot.mem(m, a, Qs.Count(), i, x), (Qf.Give(qs, k, None{}), (Ts.Put(ss, i, s), (T.Put(xs, i, x),
        (run.wait(run, b, q, k, m, r, g, a, Qs.Count(), end, p, la, fs, here, hb, ot, Nt.Res.ret{Nt.Wd.num{0n}, R.St(R.Slot.mem(m, a, Qs.Count(), i, x), r, g)}, wait.some(b, q, k, xs, m, r, g, a, Qs.Count(), end, p, la, fs, put, Qs.tb.table(m, ss, xs, new, old, a, tb), Qs.tb.used(m, ss, xs, new, old, a, tb), n, w0, ex, hi)),
          (Ts.table.put(0n, ss, xs, m, new, old, a, Qs.Count(), i, s, x, Qs.lo.of(a, la), hi, in, low, nil.held(n, m, new, old), tb),
            (Qs.give.has(b, a, end, r, g, new, old, cs, fs, la, m, ss, xs, tb, got, work, run, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, None{}, Fl.Val.nil{}, nil.made(cs), n, v0, x, hi, at, calls.other(run, None{}, work, k, ot, hr)),
              (Ts.quiet.put(0n, m, new, old, a, Qs.Count(), T.Len(xs), i, x, Qs.lo.of(a, la), hi, in, low), Sy.slot(m, a, Qs.Count(), i, x, e0, j0, la, hi, past)))))))))

def waits(x: T.Slot(), +b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +here: Qr.Found(Cancel(b, a, Qs.Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Qs.Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +run: List<&2, H.Call>, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +q: Nat, +ot: Other(run, k), +ex: {T.At(xs, Nu.Ticket(k)) == x : T.Slot()}) -> Qs.Took(a, r, g, new, old, cs, got, Qf.Work(None{}, work, k), run, m, e0, j0, Run(b, 2n+q, k, m, r, g, fs)):
  match x ex:
    case Some{T.Full{+n, +w0}} +ex1: full.of(b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, run, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, q, ot, n, w0, ex1, Qs.seen.full(H.Seens.at(ss, Nu.Ticket(k)), n, w0, m, new, old, (%ex1 : H.Seen.held(H.Seens.at(ss, Nu.Ticket(k)), _, m, new, old); Ts.held.at(ss, xs, Nu.Ticket(k), m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb)))))
    case None{} +ex1:
      +i = Nu.Ticket(k)
      +mq = {Qf.miss.free(qs, cs, work, ss, k, Qs.seen.none(H.Seens.at(ss, i), m, new, old, (%ex1 : H.Seen.held(H.Seens.at(ss, i), _, m, new, old); Ts.held.at(ss, xs, i, m, new, old, Qs.tb.held(m, ss, xs, new, old, a, tb)))), hs) : Qf.Miss(qs, k)}
      (m, (qs, (ss, (xs, (run.wait(run, b, q, k, m, r, g, a, Qs.Count(), end, p, la, fs, here, hb, ot, Nt.Res.ret{Nt.Wd.num{0n}, R.St(m, r, g)}, wait.none(b, q, k, xs, m, r, g, a, Qs.Count(), end, p, la, fs, put, Qs.tb.table(m, ss, xs, new, old, a, tb), Qs.tb.used(m, ss, xs, new, old, a, tb), ex1)),
        (tb, ((hg, (({==}, hd), ((hb, (hf, hl)), ((calls.other(run, None{}, work, k, ot, hr), Unit{}), (Qf.seen.move(qs, cs, None{}, work, k, ss, ss, mq, same.own(qs, ss), hs), hn))))), (Ah.keeps.refl(m, new, old), Sy.refl(m, e0, j0)))))))))

def last.keep(qs: H.Nexts(), +m: T.Mem(), +n: T.Mem(), +e: {Nt.Mem.get(n, Wk.Last.at()) == Nt.Mem.get(m, Wk.Last.at()) : Nt.Wd}, h: H.Last.has(qs, m)) -> H.Last.has(qs, n):
  match qs h:
    case Nil{} _: Unit{}
    case Con{+q, +rest} h1: Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.Last.at()), Nt.Mem.get(m, Wk.Last.at()), Nt.Wd.num{H.Nexts.last(Con{q, rest}, 0n)}, e, h1)

def stops(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +here: Qr.Found(Cancel(b, a, Qs.Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Qs.Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Pa.Offer, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names([H.Call{t, o}], H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has([H.Call{t, o}], m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen([H.Call{t, o}], work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +q: Nat, +e: {U32.is_eq(k, t) == True{} : Bool}, y: Gc.And({Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(m, Wk.Ticket.at()) == S.Wd.u32(t) : Nt.Wd})) -> Ended(a, r, g, new, old, cs, got, Qf.Work(None{}, work, k), [H.Call{t, o}], m, e0, j0, Run(b, 2n+q, k, m, r, g, fs)):
  match y:
    case Tuple{+e1, +e2}:
      +z = {Nt.Wd.num{0n} : Nt.Wd}
      +n = {Nt.Wds.set(m, Wk.Busy.at(), z) : T.Mem()}
      +ns = H.Nexts.names(qs)
      +mq = {(%Equal.sym(U32, k, t, Ub.u32.eq(k, t, e)) : Qf.Miss(qs, _); K.and.l(H.Names.miss(ns, t), H.Names.differ(ns), hd)) : Qf.Miss(qs, k)}
      Inr{(qs, (ss, (xs, (run.stop(b, q, k, m, r, g, a, Qs.Count(), end, p, la, fs, here, t, e, e1, e2), (Qr.low.table(ss, xs, m, new, old, a, Qs.Count(), la, low, Wk.Busy.at(), z, ({==}, ({==}, {==})), tb),
        ((hg, (({==}, K.and.r(H.Names.miss(ns, t), H.Names.differ(ns), hd)), ((Me.get.same(m, Wk.Busy.at(), z), (Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.First.at()), Nt.Mem.get(m, Wk.First.at()), Nt.Wd.num{H.Nexts.first(qs)}, Me.get.other(m, Wk.Busy.at(), Wk.First.at(), z, {==}), hf), last.keep(qs, m, n, Me.get.other(m, Wk.Busy.at(), Wk.Last.at(), z, {==}), hl))),
          ((Unit{}, Unit{}), (Qf.seen.move(qs, cs, None{}, work, k, ss, ss, mq, same.own(qs, ss), hs), hn))))), (Qr.low.quiet(m, new, old, a, Qs.Count(), la, low, Wk.Busy.at(), z, ({==}, ({==}, {==}))), Sy.low(m, Wk.Busy.at(), z, a, Qs.Count(), e0, j0, la, {==}, {==}, {==}, past))))))))}

def one.any(j: Bool, +b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +here: Qr.Found(Cancel(b, a, Qs.Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Qs.Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +t: U32, +o: Pa.Offer, +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names([H.Call{t, o}], H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has([H.Call{t, o}], m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen([H.Call{t, o}], work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +q: Nat, +e: {U32.is_eq(k, t) == j : Bool}) -> Ended(a, r, g, new, old, cs, got, Qf.Work(None{}, work, k), [H.Call{t, o}], m, e0, j0, Run(b, 2n+q, k, m, r, g, fs)):
  match j e:
    case True{} +e1: stops(b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, t, o, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, q, e1, own.word(t, m, o, hb))
    case False{} +e1: Inl{waits(T.At(xs, Nu.Ticket(k)), b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, [H.Call{t, o}], qs, hg, hd, hb, hf, hl, hr, hs, hn, k, q, (e1, Unit{}), {==})}

# FACT: cancel, for a talk whose parts are known
def cancel.at(run: List<&2, H.Call>, +b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Qs.Top(a)), +p: R.Place(a, Qs.Count(), end, g), +here: Qr.Found(Cancel(b, a, Qs.Count()), fs), +put: Qr.Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, Qs.Count()}), fs), +e0: Nat, +j0: Nat, +past: Gc.Le(Qs.Top(a), e0), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), +got: Pr.Blocks(), +work: Qf.Works(), +qs: H.Nexts(), +hg: H.Got.seen(got, cs, ss), +hd: {H.Names.differ(H.Calls.names(run, H.Nexts.names(qs))) == True{} : Bool}, +hb: H.Busy.has(run, m), +hf: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{H.Nexts.first(qs)} : Nt.Wd}, +hl: H.Last.has(qs, m), +hr: H.Calls.seen(run, work), +hs: H.Nexts.seen(qs, cs, work, ss), +hn: H.Nexts.only(ss, qs, 0n, True{}), +k: U32, +q: Nat) -> Ended(a, r, g, new, old, cs, got, Qf.Work(None{}, work, k), run, m, e0, j0, Run(b, 2n+q, k, m, r, g, fs)):
  match run hd hb hr:
    case Nil{} +hd1 +hb1 +hr1: Inl{waits(T.At(xs, Nu.Ticket(k)), b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, Nil{}, qs, hg, hd1, hb1, hf, hl, hr1, hs, hn, k, q, Unit{}, {==})}
    case Con{H.Call{+t, +o}, Nil{}} +hd1 +hb1 +hr1: one.any(U32.is_eq(k, t), b, a, end, r, g, new, old, cs, fs, la, low, p, here, put, e0, j0, past, m, ss, xs, tb, got, work, t, o, qs, hg, hd1, hb1, hf, hl, hr1, hs, hn, k, q, {==})
    case Con{H.Call{U32{+uw}, +uo}, Con{+u2, +more}} _ h _: Empty.absurd(Ended(a, r, g, new, old, cs, got, Qf.Work(None{}, work, k), Con{H.Call{U32{uw}, uo}, Con{u2, more}}, m, e0, j0, Run(b, 2n+q, k, m, r, g, fs)), h)
