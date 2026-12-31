# roles: what Fun.submit of a helper writes
# =========================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../slots.bend as Ss
import ../main.bend as Ma
import ../worker.bend as Wk
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_number.bend as Nu
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./queue_links.bend as Ql

# The words of a helper
# ---------------------

# the word b is one of them, and not the number of the slots
def Own(+b: Nat) -> Data:
  Gc.And(Gc.Le(1n+b, 40n), Gc.And(Gc.Le(4n, b), {Nat.is_eq(31n, b) == False{} : Bool}))

def low.a(+b: Nat, +a: Nat, +la: Gc.Le(40n, a), o: Own(b)) -> Gc.Le(1n+b, a):
  (x, _) = o
  K.le.trans(1n+b, 40n, a, x, la)

def past.a(+a: Nat, +c: Nat) -> Gc.Le(a, Nat.add(a, c)):
  K.le.add(a, c)

def low.top(+b: Nat, +a: Nat, +c: Nat, +la: Gc.Le(40n, a), +o: Own(b)) -> Gc.Le(1n+b, Nat.add(c, Nat.add(a, c))):
  K.le.trans(1n+b, a, Nat.add(c, Nat.add(a, c)), low.a(b, a, la, o), K.le.trans(a, Nat.add(a, c), Nat.add(c, Nat.add(a, c)), past.a(a, c), L.le.up(c, Nat.add(a, c))))

def low.end(+b: Nat, +a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +o: Own(b)) -> Gc.Le(1n+b, end):
  (_, (_, (_, le))) = p
  K.le.trans(1n+b, Nat.add(c, Nat.add(a, c)), end, low.top(b, a, c, la, o), le)

def low.out(+b: Nat, +a: Nat, +c: Nat, +la: Gc.Le(40n, a), +o: Own(b)) -> Fe.Out(b, a, c):
  (K.p2.snd(Gc.Le(4n, b), {Nat.is_eq(31n, b) == False{} : Bool}, K.p2.snd(Gc.Le(1n+b, 40n), Gc.And(Gc.Le(4n, b), {Nat.is_eq(31n, b) == False{} : Bool}), o)),
    (Inl{low.a(b, a, la, o)}, Inl{K.le.trans(1n+b, a, Nat.add(a, c), low.a(b, a, la, o), past.a(a, c))}))

def low.four(+b: Nat, o: Own(b)) -> Gc.Le(4n, b):
  (_, (x, _)) = o
  x

def pages(+a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, p: R.Place(a, c, end, g)) -> {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  (e, _) = p
  e

def low.load(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +ls: T.Mem(), +b: Nat, +o: Own(b)) -> {Nt.State.exp(R.St(m, r, g), Ma.Low.get(b), ls) == Some{Nt.Mem.get(m, b)} : Maybe<&2, Nt.Wd>}:
  O.load(m, Hp.Eng.pages(g), end, b, 0n, pages(a, c, end, g, p), low.end(b, a, c, end, g, p, la, o))

def low.store(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +b: Nat, +w: Nt.Wd, +o: Own(b)) -> {Nt.State.store(R.St(m, r, g), b, w) == Some{R.St(Nt.Wds.set(m, b, w), r, g)} : Maybe<&2, Nt.State>}:
  O.store(m, r, g, end, b, w, pages(a, c, end, g, p), low.end(b, a, c, end, g, p, la, o), K.le.trans(2n, 4n, b, {==}, low.four(b, o)))

def low.quiet(+m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +c: Nat, +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Nat.add(c, Nat.add(a, c))), +b: Nat, +w: Nt.Wd, +o: Own(b)) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old):
  Ts.quiet(m, new, old, Nat.add(c, Nat.add(a, c)), b, w, low.four(b, o), low.top(b, a, c, la, o), low)

# FACT: a word of a helper is no part of the table
def low.table(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Ts.Spots(), +old: Ts.Spots(), +a: Nat, +c: Nat, +la: Gc.Le(40n, a), +low: Ts.Low(new, old, Nat.add(c, Nat.add(a, c))), +b: Nat, +w: Nt.Wd, +o: Own(b), h: H.Table(ss, xs, m, new, old, a, c)) -> H.Table(ss, xs, Nt.Wds.set(m, b, w), new, old, a, c):
  Ts.table.set(ss, xs, m, new, old, a, c, b, w, low.out(b, a, c, la, o), low.quiet(m, new, old, a, c, la, low, b, w, o), h)

# Numbers
# -------

def inc.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +n: Nat, +h: R.Num(m, r, g, ls, e, n), +f: {Nt.Nat.fits(1n+n) == True{} : Bool}) -> R.Num(m, r, g, ls, Wk.Exp.inc(e), 1n+n):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.num{n}}, h) : {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{1n+n}} : Maybe<&2, Nt.Wd>}
  O.add(n, 1n, f)

def sub.one(+n: Nat, +f: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  %K.sub.zero(n) : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.sub(1n+n, 1n, K.le.of_zero(n), (%Equal.sym(Nat, Nat.sub(n, 0n), n, K.sub.zero(n)) : {Nt.Nat.fits(_) == True{} : Bool}; f))

# the slot of the last call, from the number in the word for it
def back.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +n: Nat, +h: R.Num(m, r, g, ls, e, 1n+n), +f: {Nt.Nat.fits(n) == True{} : Bool}, +f2: {Nt.Nat.fits(Nat.mul(2n, n)) == True{} : Bool}) ->
  R.Num(m, r, g, ls, Nt.Exp.op{Nt.Op.mul{}, Rt.Sub(e, Rt.N(1n)), Rt.N(2n)}, Nat.mul(2n, n)):
  +s = {(%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.num{1n+n}}, h) : {Nt.Exp.op.run(Nt.Op.sub{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}; sub.one(n, f)) : R.Num(m, r, g, ls, Rt.Sub(e, Rt.N(1n)), n)}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.Sub(e, Rt.N(1n)), ls), Some{Nt.Wd.num{n}}, s) : {Nt.Exp.op.run(Nt.Op.mul{}, _, Some{Nt.Wd.num{2n}}) == Some{Nt.Wd.num{Nat.mul(2n, n)}} : Maybe<&2, Nt.Wd>}
  Ao.mul(n, 2n, f2)

# Submit
# ------

def Submit(+b: Nat, +a: Nat, +c: Nat) -> Nt.Fun:
  Wk.Fun.submit(b, Ss.Slots{a, c})

def Found(+f: Nt.Fun, +fs: R.Funs()) -> Data:
  {Nt.Fun.find(fs, Do.Fun.name(f)) == Some{f} : Maybe<&2, Nt.Fun>}

def Run(+b: Nat, +q: Nat, +k: U32, +w: Nt.Wd, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.submit(b)}, [S.Wd.u32(k), w], R.St(m, r, g), fs)

def state.is(+xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +ls: T.Mem(), +i: Nt.Exp, +k: Nat, +x: T.Slot(), +t: T.Table(xs, m, a, c), +hi: R.Num(m, r, g, ls, i, k), +e: {T.At(xs, k) == x : T.Slot()}) ->
  R.Num(m, r, g, ls, Ss.Slot.state(Ss.Slots{a, c}, i), T.Slot.state(x)):
  %e : R.Num(m, r, g, ls, Ss.Slot.state(Ss.Slots{a, c}, i), T.Slot.state(_))
  R.state.exp(xs, m, r, g, a, c, end, p, ls, i, k, t, hi)

# FACT: a call that waits gets another value
def run.again(+b: Nat, +q: Nat, +k: U32, +w: Nt.Wd, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +fs: R.Funs(), +here: Found(Submit(b, a, c), fs), +put: Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, c}), fs),
  +t: T.Table(xs, m, a, c), +hu: T.Used(m, T.Len(xs)), +n: Nat, +w0: Nt.Wd, +e: {T.At(xs, Nu.Ticket(k)) == Ql.Full(n, w0) : T.Slot()}, +hi: Gc.Le(1n+Nu.Ticket(k), c)) ->
  {Run(b, 2n+q, k, w, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.St(R.Slot.mem(m, a, c, Nu.Ticket(k), Ql.Full(n, w)), r, g)} : Nt.Res}:
  +i = Nu.Ticket(k)
  +ls = {[S.Wd.u32(k), w] : T.Mem()}
  +ls1 = {[S.Wd.u32(k), w, Nt.Wd.num{i}] : T.Mem()}
  +m1 = {R.Slot.mem(m, a, c, i, Ql.Full(n, w)) : T.Mem()}
  Do.fun.run(Submit(b, a, c), 1n+q, ls, R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, R.St(m1, r, g)}, here, {==},
    (Nt.Wd.num{i}, (Nu.ticket.exp(m, r, g, ls, Rt.L(0n), k, {==}), (Nt.Wd.num{1n+n}, (state.is(xs, m, r, g, a, c, end, p, ls1, Rt.L(2n), i, Ql.Full(n, w0), t, {==}, e),
      Inr{({==}, ([Nt.Wd.num{i}, Nt.Wd.num{1n+n}, w], (Nt.Wd.num{0n}, (R.St(m1, r, g), ({==}, (R.put.run(0n, 1n+q, Wk.Code.slots(b), m, r, g, a, c, end, p, fs, put, T.Len(xs), i, Ql.Full(n, w), hu, hi, R.full.in(xs, i, T.Full{n, w0}, e), K.le.of_zero(q)),
        (Nt.Wd.num{0n}, ({==}, {==})))))))) })))))

# FACT: a number without a slot
def run.past(+b: Nat, +q: Nat, +k: U32, +w: Nt.Wd, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +fs: R.Funs(), +here: Found(Submit(b, a, c), fs), +put: Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, c}), fs),
  +t: T.Table(xs, m, a, c), +hu: T.Used(m, T.Len(xs)), +hc: Gc.Le(T.Len(xs), c), +e: {T.At(xs, Nu.Ticket(k)) == None{} : T.Slot()}, +hi: Gc.Le(c, Nu.Ticket(k))) -> {Run(b, 2n+q, k, w, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, R.St(m, r, g)} : Nt.Res}:
  +i = Nu.Ticket(k)
  +ls = {[S.Wd.u32(k), w] : T.Mem()}
  +ls1 = {[S.Wd.u32(k), w, Nt.Wd.num{i}] : T.Mem()}
  Do.fun.run(Submit(b, a, c), 1n+q, ls, R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.none{}, R.St(m, r, g)}, here, {==},
    (Nt.Wd.num{i}, (Nu.ticket.exp(m, r, g, ls, Rt.L(0n), k, {==}), (Nt.Wd.num{0n}, (state.is(xs, m, r, g, a, c, end, p, ls1, Rt.L(2n), i, None{}, t, {==}, e),
      Inl{({==}, ([Nt.Wd.num{i}, Nt.Wd.num{1n}, w], (Nt.Wd.none{}, (R.St(m, r, g), ({==}, (R.put.none(1n+q, Wk.Code.slots(b), m, r, g, a, c, end, p, fs, put, T.Len(xs), i, Ql.Full(0n, w), hu, hc, hi, K.le.of_zero(q)),
        Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))})))))

# the memory after the put, with the number of the new call as the last one
def Lasted(+m1: T.Mem(), +k: U32) -> T.Mem():
  Nt.Wds.set(m1, Wk.Last.at(), Nt.Wd.num{1n+U32.to_nat(k)})

def Env(+m1: T.Mem(), +k: U32, +w: Nt.Wd) -> T.Mem():
  [S.Wd.u32(k), w, Nt.Wd.num{Nu.Ticket(k)}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Mem.get(m1, Wk.Last.at())]

# what comes after the word for the last call is written
def Link(+a: Nat, +c: Nat) -> Nt.Ins:
  +n = Wk.Exp.inc(Rt.Op1(Nt.Op.num{}, Rt.L(0n)))
  +ok = Rt.Ret(Nt.Wd.num{0n})
  Rt.Eq(Ma.Low.get(Wk.First.at()), Rt.N(0n), Ma.Low.put(Wk.First.at(), n, ok), Nt.Ins.store{Rt.Plus(Rt.A(Ss.Slots.states(Ss.Slots{a, c})), Nt.Exp.op{Nt.Op.mul{}, Rt.Sub(Rt.L(5n), Rt.N(1n)), Rt.N(2n)}), 0n, Wk.Exp.inc(n), ok})

def run.new(+b: Nat, +q: Nat, +j: Nat, +k: U32, +w: Nt.Wd, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +here: Found(Submit(b, a, c), fs), +put: Found(Ss.Fun.put(Wk.Code.slots(b), Ss.Slots{a, c}), fs),
  +t: T.Table(xs, m, a, c), +hu: T.Used(m, T.Len(xs)), +e: {T.At(xs, Nu.Ticket(k)) == None{} : T.Slot()}, +hi: Gc.Le(1n+Nu.Ticket(k), c), +far: R.Far(j, T.Len(xs), Nu.Ticket(k)), +steps: Gc.Le(j, q), +f: {Nt.Nat.fits(1n+U32.to_nat(k)) == True{} : Bool}, +z: Nt.Res,
  go: Do.Does(Link(a, c), 1n+q, Env(R.Put.mem(j, m, a, c, T.Len(xs), Nu.Ticket(k), Ql.Full(0n, w)), k, w), R.St(Lasted(R.Put.mem(j, m, a, c, T.Len(xs), Nu.Ticket(k), Ql.Full(0n, w)), k), r, g), fs, z)) -> {Run(b, 2n+q, k, w, m, r, g, fs) == z : Nt.Res}:
  +i = Nu.Ticket(k)
  +ls = {[S.Wd.u32(k), w] : T.Mem()}
  +ls1 = {[S.Wd.u32(k), w, Nt.Wd.num{i}] : T.Mem()}
  +ls2 = {[S.Wd.u32(k), w, Nt.Wd.num{i}, Nt.Wd.num{0n}, Nt.Wd.num{0n}] : T.Mem()}
  +m1 = {R.Put.mem(j, m, a, c, T.Len(xs), i, Ql.Full(0n, w)) : T.Mem()}
  Do.fun.run(Submit(b, a, c), 1n+q, ls, R.St(m, r, g), fs, z, here, {==},
    (Nt.Wd.num{i}, (Nu.ticket.exp(m, r, g, ls, Rt.L(0n), k, {==}), (Nt.Wd.num{0n}, (state.is(xs, m, r, g, a, c, end, p, ls1, Rt.L(2n), i, None{}, t, {==}, e),
      Inl{({==}, ([Nt.Wd.num{i}, Nt.Wd.num{1n}, w], (Nt.Wd.num{0n}, (R.St(m1, r, g), ({==}, (R.put.run(j, 1n+q, Wk.Code.slots(b), m, r, g, a, c, end, p, fs, put, T.Len(xs), i, Ql.Full(0n, w), hu, hi, far, steps),
        Inr{({==}, (Nt.Mem.get(m1, Wk.Last.at()), (low.load(m1, r, g, a, c, end, p, la, ls2, Wk.Last.at(), ({==}, ({==}, {==}))),
          (Wk.Last.at(), (Nt.Wd.num{1n+U32.to_nat(k)}, (R.St(Lasted(m1, k), r, g), ({==}, (inc.exp(m1, r, g, Env(m1, k, w), Rt.Op1(Nt.Op.num{}, Rt.L(0n)), U32.to_nat(k), Nu.num.exp(m1, r, g, Env(m1, k, w), Rt.L(0n), k, {==}), f),
            (low.store(m1, r, g, a, c, end, p, la, Wk.Last.at(), Nt.Wd.num{1n+U32.to_nat(k)}, ({==}, ({==}, {==}))), go)))))))))}))))))})))))

# FACT: no call waited, so the new one is the first one, too
def link.first(+q: Nat, +k: U32, +w: Nt.Wd, +m1: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +f: {Nt.Nat.fits(1n+U32.to_nat(k)) == True{} : Bool},
  +e: {Nt.Mem.get(Lasted(m1, k), Wk.First.at()) == Nt.Wd.num{0n} : Nt.Wd}) ->
  Do.Does(Link(a, c), q, Env(m1, k, w), R.St(Lasted(m1, k), r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, R.St(Nt.Wds.set(Lasted(m1, k), Wk.First.at(), Nt.Wd.num{1n+U32.to_nat(k)}), r, g)}):
  +m2 = {Lasted(m1, k) : T.Mem()}
  +ls = {Env(m1, k, w) : T.Mem()}
  +own = {({==}, ({==}, {==})) : Own(Wk.First.at())}
  +n = {Nt.Wd.num{1n+U32.to_nat(k)} : Nt.Wd}
  Inl{(R.test.of(m2, r, g, ls, Nt.Test.eq{}, Ma.Low.get(Wk.First.at()), Rt.N(0n), 0n, 0n, True{}, (%e : {Nt.State.exp(R.St(m2, r, g), Ma.Low.get(Wk.First.at()), ls) == Some{_} : Maybe<&2, Nt.Wd>}; low.load(m2, r, g, a, c, end, p, la, ls, Wk.First.at(), own)), {==}, {==}),
    (Wk.First.at(), (n, (R.St(Nt.Wds.set(m2, Wk.First.at(), n), r, g), ({==}, (inc.exp(m2, r, g, ls, Rt.Op1(Nt.Op.num{}, Rt.L(0n)), U32.to_nat(k), Nu.num.exp(m2, r, g, ls, Rt.L(0n), k, {==}), f),
      (low.store(m2, r, g, a, c, end, p, la, Wk.First.at(), n, own), (Nt.Wd.num{0n}, ({==}, {==})))))))))}

def plus.zero(-x: Maybe<&2, Nt.Wd>, +b: Nat, h: {x == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}) -> {Nt.Wd.plus(x, 0n) == Some{b} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.adr{b}}, h) : {Nt.Wd.plus(_, 0n) == Some{b} : Maybe<&2, Nat>}
  {==}

# FACT: or the last one leads to it. l: the ticket of the last one, whose slot is i
def link.last(+q: Nat, +k: U32, +w: Nt.Wd, +m1: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: R.Place(a, c, end, g), +la: Gc.Le(40n, a), +fs: R.Funs(), +f: {Nt.Nat.fits(1n+U32.to_nat(k)) == True{} : Bool}, +f2: {Nt.Nat.fits(2n+U32.to_nat(k)) == True{} : Bool},
  +o: Nat, +e: {Nt.Mem.get(Lasted(m1, k), Wk.First.at()) == Nt.Wd.num{1n+o} : Nt.Wd}, +l: Nat, +el: {Nt.Mem.get(m1, Wk.Last.at()) == Nt.Wd.num{1n+l} : Nt.Wd}, +hi: Gc.Le(1n+Nat.mul(2n, l), c), +fl: {Nt.Nat.fits(l) == True{} : Bool}) ->
  Do.Does(Link(a, c), q, Env(m1, k, w), R.St(Lasted(m1, k), r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, R.St(Ql.Stated(Lasted(m1, k), Nat.mul(2n, l), a, 1n+U32.to_nat(k)), r, g)}):
  match p:
    case Tuple{+ep, Tuple{+cap, Tuple{+lo, +le}}}:
      +m2 = {Lasted(m1, k) : T.Mem()}
      +ls = {Env(m1, k, w) : T.Mem()}
      +i = Nat.mul(2n, l)
      +n = {Nt.Wd.num{2n+U32.to_nat(k)} : Nt.Wd}
      +in = {R.in.state(i, a, c, end, le, hi) : Gc.Le(1n+Nat.add(i, a), end)}
      +ix = {L.lin([i, a], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}) : Gc.Le(1n+i, 1n+Nat.add(i, a))}
      +hl = {(%el : {Nt.State.exp(R.St(m2, r, g), Rt.L(5n), ls) == Some{_} : Maybe<&2, Nt.Wd>}; {==}) : R.Num(m2, r, g, ls, Rt.L(5n), 1n+l)}
      Inr{(R.test.of(m2, r, g, ls, Nt.Test.eq{}, Ma.Low.get(Wk.First.at()), Rt.N(0n), 1n+o, 0n, False{}, (%e : {Nt.State.exp(R.St(m2, r, g), Ma.Low.get(Wk.First.at()), ls) == Some{_} : Maybe<&2, Nt.Wd>}; low.load(m2, r, g, a, c, end, (ep, (cap, (lo, le))), la, ls, Wk.First.at(), ({==}, ({==}, {==})))), {==}, {==}),
        (Nat.add(i, a), (n, (R.St(Ql.Stated(m2, i, a, 1n+U32.to_nat(k)), r, g), (plus.zero(Nt.State.exp(R.St(m2, r, g), Rt.Plus(Rt.A(a), Nt.Exp.op{Nt.Op.mul{}, Rt.Sub(Rt.L(5n), Rt.N(1n)), Rt.N(2n)}), ls), Nat.add(i, a),
            R.adr.exp(m2, r, g, ls, Nt.Exp.op{Nt.Op.mul{}, Rt.Sub(Rt.L(5n), Rt.N(1n)), Rt.N(2n)}, i, a, back.exp(m2, r, g, ls, Rt.L(5n), l, hl, fl, R.fits(i, end, cap, K.le.trans(1n+i, 1n+Nat.add(i, a), end, ix, in))), R.fits(Nat.add(i, a), end, cap, in))),
          (inc.exp(m2, r, g, ls, Wk.Exp.inc(Rt.Op1(Nt.Op.num{}, Rt.L(0n))), 1n+U32.to_nat(k), inc.exp(m2, r, g, ls, Rt.Op1(Nt.Op.num{}, Rt.L(0n)), U32.to_nat(k), Nu.num.exp(m2, r, g, ls, Rt.L(0n), k, {==}), f), f2),
            (O.store(m2, r, g, end, Nat.add(i, a), n, ep, in, R.two(Nat.add(i, a), R.past.state(i, a, lo))), (Nt.Wd.num{0n}, ({==}, {==})))))))))}
