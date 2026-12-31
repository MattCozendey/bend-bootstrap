# roles: the memory between two slices of a handle, as one state
# ==============================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./commands_evict.bend as Ev
import ./commands_kids.bend as Kd
import ./read_state.bend as St
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as C

# What does not change
# --------------------

# r: the registers at the start. The slots are at a, c of them. all: the bytes of the row, which is at e. m0, new0, old0, ss0: the memory, the
# cells and the slots at the start. n: how many tickets the role has
type Env is Data:
  Env{y: Rt.Layout, q: Gc.Lim, max: Nat, r: Gc.Regs, g: Hp.Eng, cs: C.Cuts(), a: Nat, c: Nat, e: Nat, all: S.Bytes(), m0: T.Mem(), new0: C.Spots(), old0: C.Spots(), ss0: H.Seens(), n: Nat}

def E.y(v: Env) -> Rt.Layout:
  match v:
    case Env{y, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: y

def E.q(v: Env) -> Gc.Lim:
  match v:
    case Env{_, q, _, _, _, _, _, _, _, _, _, _, _, _, _}: q

def E.max(v: Env) -> Nat:
  match v:
    case Env{_, _, max, _, _, _, _, _, _, _, _, _, _, _, _}: max

def E.r(v: Env) -> Gc.Regs:
  match v:
    case Env{_, _, _, r, _, _, _, _, _, _, _, _, _, _, _}: r

def E.g(v: Env) -> Hp.Eng:
  match v:
    case Env{_, _, _, _, g, _, _, _, _, _, _, _, _, _, _}: g

def E.cs(v: Env) -> C.Cuts():
  match v:
    case Env{_, _, _, _, _, cs, _, _, _, _, _, _, _, _, _}: cs

def E.a(v: Env) -> Nat:
  match v:
    case Env{_, _, _, _, _, _, a, _, _, _, _, _, _, _, _}: a

def E.c(v: Env) -> Nat:
  match v:
    case Env{_, _, _, _, _, _, _, c, _, _, _, _, _, _, _}: c

def E.e(v: Env) -> Nat:
  match v:
    case Env{_, _, _, _, _, _, _, _, e, _, _, _, _, _, _}: e

def E.all(v: Env) -> S.Bytes():
  match v:
    case Env{_, _, _, _, _, _, _, _, _, all, _, _, _, _, _}: all

def E.m0(v: Env) -> T.Mem():
  match v:
    case Env{_, _, _, _, _, _, _, _, _, _, m0, _, _, _, _}: m0

def E.new0(v: Env) -> C.Spots():
  match v:
    case Env{_, _, _, _, _, _, _, _, _, _, _, new0, _, _, _}: new0

def E.old0(v: Env) -> C.Spots():
  match v:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, old0, _, _}: old0

def E.ss0(v: Env) -> H.Seens():
  match v:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, ss0, _}: ss0

def E.n(v: Env) -> Nat:
  match v:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, n}: n

# the end of the slots, of the memory and of the row, and the registers with hp at h
def E.top(+v: Env) -> Nat:
  Nat.add(E.c(v), Nat.add(E.a(v), E.c(v)))

def E.end(+v: Env) -> Nat:
  Gc.Regs.end(E.r(v))

def E.words(+v: Env) -> Nat:
  Nt.Byte.words(By.len(E.all(v)))

def E.last(+v: Env) -> Nat:
  Nat.add(E.words(v), E.e(v))

def E.at(+v: Env, +h: Nat) -> Gc.Regs:
  Hp.Regs.at(E.r(v), h)

def E.most(+v: Env) -> Nat:
  Hp.Regs.most(E.y(v), E.r(v))

def Ok(+v: Env) -> Data:
  Gc.And(Gc.And(Gc.Layout.fine(E.y(v)), Gc.And(R.Place(E.a(v), E.c(v), E.end(v), E.g(v)), {E.c(v) == Nat.mul(2n, Nu.Room()) : Nat})),
    Gc.And(Gc.And(Gc.Le(E.top(v), Rt.Layout.start(E.y(v))), Gc.Le(E.top(v), Rt.Layout.old(E.y(v)))), Gc.And(Gc.Le(E.top(v), E.e(v)), Gc.And(Gc.Le(E.last(v), Gc.Regs.hp(E.r(v))), Gc.Le(E.most(v), E.end(v))))))

def ok.fine(+v: Env, ok: Ok(v)) -> Gc.Layout.fine(E.y(v)):
  ((x, (_, _)), ((_, _), (_, (_, _)))) = ok
  x

def ok.place(+v: Env, ok: Ok(v)) -> R.Place(E.a(v), E.c(v), E.end(v), E.g(v)):
  ((_, (x, _)), ((_, _), (_, (_, _)))) = ok
  x

def ok.count(+v: Env, ok: Ok(v)) -> {E.c(v) == Nat.mul(2n, Nu.Room()) : Nat}:
  ((_, (_, x)), ((_, _), (_, (_, _)))) = ok
  x

def ok.start(+v: Env, ok: Ok(v)) -> Gc.Le(E.top(v), Rt.Layout.start(E.y(v))):
  ((_, (_, _)), ((x, _), (_, (_, _)))) = ok
  x

def ok.old(+v: Env, ok: Ok(v)) -> Gc.Le(E.top(v), Rt.Layout.old(E.y(v))):
  ((_, (_, _)), ((_, x), (_, (_, _)))) = ok
  x

def ok.row(+v: Env, ok: Ok(v)) -> Gc.Le(E.top(v), E.e(v)):
  ((_, (_, _)), ((_, _), (x, (_, _)))) = ok
  x

def ok.last(+v: Env, ok: Ok(v)) -> Gc.Le(E.last(v), Gc.Regs.hp(E.r(v))):
  ((_, (_, _)), ((_, _), (_, (x, _)))) = ok
  x

def ok.most(+v: Env, ok: Ok(v)) -> Gc.Le(E.most(v), E.end(v)):
  ((_, (_, _)), ((_, _), (_, (_, x)))) = ok
  x

def place.lo(+a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, p: R.Place(a, c, end, g)) -> Gc.Le(32n, a):
  (_, (_, (x, _))) = p
  x

def ok.lo(+v: Env, +ok: Ok(v)) -> Gc.Le(32n, E.a(v)):
  place.lo(E.a(v), E.c(v), E.end(v), E.g(v), ok.place(v, ok))

def ok.a(+v: Env, +ok: Ok(v)) -> Gc.Le(E.a(v), E.top(v)):
  L.lin([E.a(v), E.c(v)], L.V{0n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==})

def ok.te(+v: Env, +ok: Ok(v)) -> Gc.Le(32n, E.top(v)):
  K.le.trans(32n, E.a(v), E.top(v), ok.lo(v, ok), ok.a(v, ok))

def ok.low.e(+v: Env, +ok: Ok(v)) -> Gc.Le(32n, E.e(v)):
  K.le.trans(32n, E.top(v), E.e(v), ok.te(v, ok), ok.row(v, ok))

# What the memory has
# -------------------

# hp is at h, after some slices. got: the cells now. ss: what the slots stand for, and xs: what is in them
def Held(+v: Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots()) -> Data:
  Gc.And(Hp.Live(E.y(v), E.q(v), E.max(v), E.at(v, h), E.g(v), new, old), Gc.And(Ah.Keeps(E.m0(v), E.new0(v), E.old0(v), m, new, old), Gc.And(H.Table(ss, xs, m, new, old, E.a(v), E.c(v)),
    Gc.And(H.Got.seen(got, E.cs(v), ss), Gc.And(C.Evens(E.n(v), E.ss0(v), ss), Gc.And(C.Lows(E.a(v), E.m0(v), m), Gc.And(By.words(E.all(v), m, E.e(v)), Gc.Le(Gc.Regs.hp(E.r(v)), h))))))))

def held.live(+v: Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: Held(v, got, h, m, new, old, ss, xs)) -> Hp.Live(E.y(v), E.q(v), E.max(v), E.at(v, h), E.g(v), new, old):
  (x, _) = t
  x

def held.table(+v: Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: Held(v, got, h, m, new, old, ss, xs)) -> H.Table(ss, xs, m, new, old, E.a(v), E.c(v)):
  (_, (_, (x, _))) = t
  x

def held.got(+v: Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: Held(v, got, h, m, new, old, ss, xs)) -> H.Got.seen(got, E.cs(v), ss):
  (_, (_, (_, (x, _)))) = t
  x

def held.words(+v: Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: Held(v, got, h, m, new, old, ss, xs)) -> By.words(E.all(v), m, E.e(v)):
  (_, (_, (_, (_, (_, (_, (x, _))))))) = t
  x

def held.up(+v: Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: Held(v, got, h, m, new, old, ss, xs)) -> Gc.Le(Gc.Regs.hp(E.r(v)), h):
  (_, (_, (_, (_, (_, (_, (_, x))))))) = t
  x

# the row ends below the cells to come
def held.past(+v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Held(v, got, h, m, new, old, ss, xs)) -> Gc.Le(E.last(v), h):
  K.le.trans(E.last(v), Gc.Regs.hp(E.r(v)), h, ok.last(v, ok), held.up(v, got, h, m, new, old, ss, xs, t))

def held.top(+v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Held(v, got, h, m, new, old, ss, xs)) -> Gc.Le(E.top(v), h):
  K.le.trans(E.top(v), E.e(v), h, ok.row(v, ok), K.le.trans(E.e(v), E.last(v), h, L.le.up(E.words(v), E.e(v)), held.past(v, ok, got, h, m, new, old, ss, xs, t)))

# One word
# --------

def set.words(+n: Nat, +m: T.Mem(), +b: Nat, +w: Nt.Wd, +e: Nat, h: Gc.Alt(Gc.Le(1n+b, e), Gc.Le(Nat.add(n, e), b))) -> {Hp.Mem.words(n, Nt.Wds.set(m, b, w), e) == Hp.Mem.words(n, m, e) : T.Mem()}:
  match h:
    case Inl{p}: Ev.words.set(n, m, b, w, e, p)
    case Inr{p}: Kd.words.past(n, m, b, w, e, p)

# FACT: a new word that is in no cell, no slot and not in the row
def held.set(+v: Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +b: Nat, +w: Nt.Wd, +low: Gc.Le(4n, b), +an: Hp.Spots.apart(new, b, 1n), +ao: Hp.Spots.apart(old, b, 1n), +out: Fe.Out(b, E.a(v), E.c(v)),
  +its: Gc.Alt({C.Is.its(b) == True{} : Bool}, Gc.Le(E.a(v), b)), +far: Gc.Alt(Gc.Le(1n+b, E.e(v)), Gc.Le(E.last(v), b)), t: Held(v, got, h, m, new, old, ss, xs)) -> Held(v, got, h, Nt.Wds.set(m, b, w), new, old, ss, xs):
  match t:
    case Tuple{live, Tuple{keeps, Tuple{table, Tuple{seen, Tuple{evens, Tuple{lows, Tuple{words, up}}}}}}}:
      +n = {Nt.Wds.set(m, b, w) : T.Mem()}
      +k = {Ah.put(m, new, old, [w], b, low, an, ao) : Ah.Keeps(m, new, old, n, new, old)}
      (live, (Ah.keeps.trans(E.m0(v), E.new0(v), E.old0(v), m, new, old, n, new, old, keeps, k), (Ts.table.set(ss, xs, m, new, old, E.a(v), E.c(v), b, w, out, k, table), (seen, (evens,
        (C.lows.trans(E.a(v), E.m0(v), m, n, lows, C.lows.set(E.a(v), m, b, w, its)),
          (Equal.trans(T.Mem(), Hp.Mem.words(E.words(v), n, E.e(v)), Hp.Mem.words(E.words(v), m, E.e(v)), Nt.Bytes.words(E.all(v)), set.words(E.words(v), m, b, w, E.e(v), far), words), up)))))))

def held.quiet(+v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: Held(v, got, h, m, new, old, ss, xs)) -> Ts.Low(new, old, E.top(v)):
  Ts.low.live(E.y(v), E.q(v), E.max(v), E.at(v, h), E.g(v), new, old, E.top(v), ok.start(v, ok), ok.old(v, ok), held.live(v, got, h, m, new, old, ss, xs, t))

def held.low.of(+v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +b: Nat, +w: Nt.Wd, +low: Gc.Le(4n, b), +lt: Gc.Le(1n+b, 31n), +its: {C.Is.its(b) == True{} : Bool}, q: Ts.Low(new, old, E.top(v)), t: Held(v, got, h, m, new, old, ss, xs)) ->
  Held(v, got, h, Nt.Wds.set(m, b, w), new, old, ss, xs):
  match q:
    case Tuple{+qn, +qo}:
      +bt = {K.le.trans(1n+b, 32n, E.top(v), K.le.trans(1n+b, 31n, 32n, lt, {==}), ok.te(v, ok)) : Gc.Le(1n+b, E.top(v))}
      held.set(v, got, h, m, new, old, ss, xs, b, w, low, Ts.apart.one(new, E.top(v), b, bt, qn), Ts.apart.one(old, E.top(v), b, bt, qo), Ev.out.low(b, E.a(v), E.c(v), ok.lo(v, ok), lt), Inl{its}, Inl{K.le.trans(1n+b, E.top(v), E.e(v), bt, ok.row(v, ok))}, t)

# FACT: a new low word: the place after a field, or the address of the children
def held.low(+v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +b: Nat, +w: Nt.Wd, +low: Gc.Le(4n, b), +lt: Gc.Le(1n+b, 31n), +its: {C.Is.its(b) == True{} : Bool}, +t: Held(v, got, h, m, new, old, ss, xs)) ->
  Held(v, got, h, Nt.Wds.set(m, b, w), new, old, ss, xs):
  held.low.of(v, ok, got, h, m, new, old, ss, xs, b, w, low, lt, its, held.quiet(v, ok, got, h, m, new, old, ss, xs, t), t)

# hp
# --

def live.up(+v: Env, +fine: Gc.Layout.fine(E.y(v)), +h: Nat, +new: C.Spots(), +old: C.Spots(), +i: Nat, +past: Gc.Le(h, i), +room: Gc.Le(i, E.most(v)), +live: Hp.Live(E.y(v), E.q(v), E.max(v), E.at(v, h), E.g(v), new, old)) ->
  Hp.Live(E.y(v), E.q(v), E.max(v), E.at(v, i), E.g(v), new, old):
  %St.at.at(E.r(v), h, i) : Hp.Live(E.y(v), E.q(v), E.max(v), _, E.g(v), new, old)
  Hp.up(E.y(v), fine, E.q(v), E.max(v), E.at(v, h), E.g(v), new, old, live, i, (%Equal.sym(Nat, Gc.Regs.hp(E.at(v, h)), h, St.at.hp(E.r(v), h)) : Gc.Le(_, i); past),
    (%Equal.sym(Nat, Hp.Regs.most(E.y(v), E.at(v, h)), E.most(v), St.at.most(E.r(v), E.y(v), h)) : Gc.Le(i, _); room))

# FACT: hp goes up to i
def held.go(+v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +i: Nat, +past: Gc.Le(h, i), +room: Gc.Le(i, E.most(v)), t: Held(v, got, h, m, new, old, ss, xs)) -> Held(v, got, i, m, new, old, ss, xs):
  match t:
    case Tuple{+live, Tuple{keeps, Tuple{table, Tuple{seen, Tuple{evens, Tuple{lows, Tuple{words, up}}}}}}}:
      (live.up(v, ok.fine(v, ok), h, new, old, i, past, room, live), (keeps, (table, (seen, (evens, (lows, (words, K.le.trans(Gc.Regs.hp(E.r(v)), h, i, up, past))))))))

# the n words from k on are in no cell
def Open(+k: Nat, +n: Nat, +new: C.Spots(), +old: C.Spots()) -> Data:
  Gc.And(Hp.Spots.apart(new, k, n), Hp.Spots.apart(old, k, n))

def held.open(+v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +n: Nat, +room: Gc.Le(Nat.add(n, h), E.most(v)), +t: Held(v, got, h, m, new, old, ss, xs)) -> Open(h, n, new, old):
  L.snd(Gc.Le(4n, h), Open(h, n, new, old), Hp.apart.hp(E.y(v), ok.fine(v, ok), E.at(v, h), new, old, Wr.live.fit(E.y(v), E.q(v), E.max(v), E.at(v, h), E.g(v), new, old, held.live(v, got, h, m, new, old, ss, xs, t)), h, n,
    (%Equal.sym(Nat, Gc.Regs.hp(E.at(v, h)), h, St.at.hp(E.r(v), h)) : Gc.Le(_, h); K.le.refl(h)), Inl{(%Equal.sym(Nat, Hp.Regs.most(E.y(v), E.at(v, h)), E.most(v), St.at.most(E.r(v), E.y(v), h)) : Gc.Le(Nat.add(n, h), _); room)}))

# spots that are apart from 1 + n words are apart from the first one, and from the others
def part.one(+b: Nat, +k: Nat, +n: Nat, +s: Nat, h: Gc.Alt(Gc.Le(Nat.add(1n+n, k), b), Gc.Le(Nat.add(s, b), k))) -> Gc.Alt(Gc.Le(Nat.add(1n, k), b), Gc.Le(Nat.add(s, b), k)):
  match h:
    case Inl{+p}: Inl{K.le.trans(1n+k, Nat.add(1n+n, k), b, L.le.up(n, k), p)}
    case Inr{p}: Inr{p}

def part.more(+b: Nat, +k: Nat, +n: Nat, +s: Nat, h: Gc.Alt(Gc.Le(Nat.add(1n+n, k), b), Gc.Le(Nat.add(s, b), k))) -> Gc.Alt(Gc.Le(Nat.add(n, 1n+k), b), Gc.Le(Nat.add(s, b), 1n+k)):
  match h:
    case Inl{+p}: Inl{(%Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), K.add.succ(n, k)) : Gc.Le(_, b); p)}
    case Inr{+p}: Inr{K.le.trans(Nat.add(s, b), k, 1n+k, p, L.le.up(1n, k))}

def spots.one(ps: C.Spots(), +k: Nat, +n: Nat, h: Hp.Spots.apart(ps, k, 1n+n)) -> Hp.Spots.apart(ps, k, 1n):
  match ps h:
    case Nil{} _: Unit{}
    case Con{Gc.Spot{+b, +s}, +rest} Tuple{h, g}: (part.one(b, k, n, s, h), spots.one(rest, k, n, g))

def spots.more(ps: C.Spots(), +k: Nat, +n: Nat, h: Hp.Spots.apart(ps, k, 1n+n)) -> Hp.Spots.apart(ps, 1n+k, n):
  match ps h:
    case Nil{} _: Unit{}
    case Con{Gc.Spot{+b, +s}, +rest} Tuple{h, g}: (part.more(b, k, n, s, h), spots.more(rest, k, n, g))

# The children
# ------------

def out.high(+v: Env, +ok: Ok(v), +k: Nat, +le: Gc.Le(E.top(v), k)) -> Fe.Out(k, E.a(v), E.c(v)):
  Ev.out.of(k, E.a(v), E.c(v), ok.lo(v, ok), le)

def held.kid(y: Maybe<&2, Nt.Wd>, +v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +k: Nat, +le: Gc.Le(E.top(v), k), +far: Gc.Le(E.last(v), k), +an: Hp.Spots.apart(new, k, 1n), +ao: Hp.Spots.apart(old, k, 1n), +t: Held(v, got, h, m, new, old, ss, xs)) ->
  Held(v, got, h, Kd.Kid.mem(y, m, k), new, old, ss, xs):
  match y:
    case None{}: t
    case Some{+w}: held.set(v, got, h, m, new, old, ss, xs, k, w, K.le.trans(4n, 32n, k, {==}, K.le.trans(32n, E.top(v), k, ok.te(v, ok), le)), an, ao, out.high(v, ok, k, le), Inr{K.le.trans(E.a(v), E.top(v), k, ok.a(v, ok), le)}, Inr{far}, t)

# FACT: the values of the children are in no cell, after the row
def held.kids(ns: List<&2, U32>, +v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +bs: S.Bytes(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +k: Nat, +le: Gc.Le(E.top(v), k), +far: Gc.Le(E.last(v), k), +an: Hp.Spots.apart(new, k, Ev.len(ns)), +ao: Hp.Spots.apart(old, k, Ev.len(ns)), +t: Held(v, got, h, m, new, old, ss, xs)) ->
  Held(v, got, h, Kd.Kids.mem(ns, bs, xs, m, k), new, old, ss, xs):
  match ns an ao:
    case Nil{} _ _: held.low(v, ok, got, h, m, new, old, ss, xs, 24n, Nt.Wd.num{By.len(bs)}, {==}, {==}, {==}, t)
    case Con{+j, +rest} +an +ao:
      +n = Ev.len(rest)
      +bs2 = S.Plus(bs, S.Field(j))
      +y = {Kd.Here(T.At(xs, Nu.Cell(j))) : Maybe<&2, Nt.Wd>}
      +m1 = {Ev.Read.mem(j, bs, m) : T.Mem()}
      +t1 = {held.low(v, ok, got, h, m, new, old, ss, xs, 24n, Nt.Wd.num{By.len(bs2)}, {==}, {==}, {==}, t) : Held(v, got, h, m1, new, old, ss, xs)}
      held.kids(rest, v, ok, got, h, bs2, Kd.Kid.mem(y, m1, k), new, old, ss, xs, 1n+k, K.le.trans(E.top(v), k, 1n+k, le, L.le.up(1n, k)), K.le.trans(E.last(v), k, 1n+k, far, L.le.up(1n, k)), spots.more(new, k, n, an), spots.more(old, k, n, ao),
        held.kid(y, v, ok, got, h, m1, new, old, ss, xs, k, le, far, spots.one(new, k, n, an), spots.one(old, k, n, ao), t1))

# The slots
# ---------

# the words from the end of the slots on
def words.put(n: Nat, +j: Nat, +m: T.Mem(), +a: Nat, +c: Nat, +l: Nat, +i: Nat, +x: T.Slot(), +e: Nat, +lo: Gc.Le(32n, a), +hi: Gc.Le(1n+i, c), +far: R.Far(j, l, i), +h: Gc.Le(Nat.add(c, Nat.add(a, c)), e)) ->
  {Hp.Mem.words(n, R.Put.mem(j, m, a, c, l, i, x), e) == Hp.Mem.words(n, m, e) : T.Mem()}:
  match n:
    case 0n: {==}
    case 1n+(+p):
      +o = {R.Put.mem(j, m, a, c, l, i, x) : T.Mem()}
      %Equal.sym(Nt.Wd, Nt.Mem.get(o, e), Nt.Mem.get(m, e), Fe.put.same(j, m, a, c, l, i, x, e, hi, far, Ev.out.of(e, a, c, lo, h))) : {Con{_, Hp.Mem.words(p, o, 1n+e)} == Con{Nt.Mem.get(m, e), Hp.Mem.words(p, m, 1n+e)} : T.Mem()}
      Equal.cong(T.Mem(), T.Mem(), r => Con{Nt.Mem.get(m, e), r}, Hp.Mem.words(p, o, 1n+e), Hp.Mem.words(p, m, 1n+e), words.put(p, j, m, a, c, l, i, x, 1n+e, lo, hi, far, K.le.trans(Nat.add(c, Nat.add(a, c)), e, 1n+e, h, L.le.up(1n, e))))

def twice.lt(+n: Nat, +r: Nat, +lt: Gc.Le(1n+n, r)) -> Gc.Le(2n+Nat.mul(2n, n), Nat.mul(2n, r)):
  %Equal.sym(Nat, Nat.mul(2n, n), Nat.add(n, n), Ts.twice.is(n)) : Gc.Le(2n+_, Nat.mul(2n, r))
  %Equal.sym(Nat, Nat.mul(2n, r), Nat.add(r, r), Ts.twice.is(r)) : Gc.Le(2n+Nat.add(n, n), _)
  L.lin([n, r], L.P{L.C{2n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.V{1n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (lt, (lt, Unit{})), {==})

def cell.lt(+k: U32, +j: Nat, +e: {Nu.Low(k) == j : Nat}, +lt: Gc.Le(1n+j, Nu.Room())) -> Gc.Le(1n+Nu.Cell(k), Nat.mul(2n, Nu.Room())):
  twice.lt(Nu.Low(k), Nu.Room(), (%Equal.sym(Nat, Nu.Low(k), j, e) : Gc.Le(1n+_, Nu.Room()); lt))

def cell.in(+v: Env, +ok: Ok(v), +k: U32, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room())) -> Gc.Le(1n+Nu.Cell(k), E.c(v)):
  %Equal.sym(Nat, E.c(v), Nat.mul(2n, Nu.Room()), ok.count(v, ok)) : Gc.Le(1n+Nu.Cell(k), _)
  cell.lt(k, U32.to_nat(k), Ts.low.is(Nat.is_lt(U32.to_nat(k), Nu.Room()), U32.to_nat(k), {==}, lt), lt)

# FACT: a value goes to the slot of the cell k
def held.put(+v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +k: U32, +x: B.Item, +u: Fl.Val, +w: Nt.Wd, +j: Nat, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +far: R.Far(j, T.Len(xs), Nu.Cell(k)), +made: H.Item.made(x, E.cs(v), u),
  +good: {Re.Val.is_good(u, Re.Place.value{}) == True{} : Bool}, +hw: Ah.Holds(Re.Tree.of(u), m, new, old, w), +q: Ts.Low(new, old, E.top(v)), t: Held(v, got, h, m, new, old, ss, xs)) ->
  Held(v, Pr.Table.put(~B.Item, got, k, x), h, R.Put.mem(j, m, E.a(v), E.c(v), T.Len(xs), Nu.Cell(k), Some{T.Full{2n, w}}), new, old, Ts.Put(ss, Nu.Cell(k), Some{H.Seen{2n, u}}), T.Put(xs, Nu.Cell(k), Some{T.Full{2n, w}})):
  match t:
    case Tuple{live, Tuple{keeps, Tuple{table, Tuple{seen, Tuple{evens, Tuple{lows, Tuple{words, up}}}}}}}:
      +a = E.a(v)
      +c = E.c(v)
      +i = Nu.Cell(k)
      +y = {Some{T.Full{2n, w}} : T.Slot()}
      +n = {R.Put.mem(j, m, a, c, T.Len(xs), i, y) : T.Mem()}
      +hi = {cell.in(v, ok, k, lt) : Gc.Le(1n+i, c)}
      +lo = {ok.lo(v, ok) : Gc.Le(32n, a)}
      (live, (Ah.keeps.trans(E.m0(v), E.new0(v), E.old0(v), m, new, old, n, new, old, keeps, Ts.quiet.put(j, m, new, old, a, c, T.Len(xs), i, y, lo, hi, far, q)), (Ts.table.put(j, ss, xs, m, new, old, a, c, i, Some{H.Seen{2n, u}}, y, lo, hi, far, q, ({==}, (good, hw)), table),
        (Ts.got.put(got, E.cs(v), ss, k, x, u, lt, made, seen), (C.evens.put(E.n(v), E.ss0(v), ss, k, Some{H.Seen{2n, u}}, evens), (C.lows.trans(a, E.m0(v), m, n, lows, C.lows.put(a, j, m, a, c, T.Len(xs), i, y, hi, far, K.le.refl(a))),
          (Equal.trans(T.Mem(), Hp.Mem.words(E.words(v), n, E.e(v)), Hp.Mem.words(E.words(v), m, E.e(v)), Nt.Bytes.words(E.all(v)), words.put(E.words(v), j, m, a, c, T.Len(xs), i, y, E.e(v), lo, hi, far, ok.row(v, ok)), words), up)))))))

def table.len(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +a: Nat, +c: Nat, h: H.Table(ss, xs, m, new, old, a, c)) -> {T.Len(xs) == Ts.Len(ss) : Nat}:
  (_, (_, x)) = h
  Ts.held.len(ss, xs, m, new, old, x)

def table.few(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +a: Nat, +c: Nat, h: H.Table(ss, xs, m, new, old, a, c)) -> Gc.Le(T.Len(xs), c):
  ((_, (x, _)), _) = h
  x

# FACT: the slot of the cell k is free, and the cell can have any item
def held.lost(+v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +k: U32, +x: B.Item, +b: Bool, +lt: {Nat.is_lt(Nu.Cell(k), T.Len(xs)) == b : Bool}, +q: Ts.Low(new, old, E.top(v)), t: Held(v, got, h, m, new, old, ss, xs)) ->
  Held(v, Pr.Table.put(~B.Item, got, k, x), h, Fe.Free.mem(b, xs, m, E.a(v), E.c(v), Nu.Cell(k)), new, old, Ts.Free(b, ss, Nu.Cell(k)), Fe.Free(b, xs, Nu.Cell(k))):
  match t:
    case Tuple{live, Tuple{keeps, Tuple{+table, Tuple{seen, Tuple{evens, Tuple{lows, Tuple{words, up}}}}}}}:
      +a = E.a(v)
      +c = E.c(v)
      +i = Nu.Cell(k)
      +n = {Fe.Free.mem(b, xs, m, a, c, i) : T.Mem()}
      +lo = {ok.lo(v, ok) : Gc.Le(32n, a)}
      +hc = {table.few(ss, xs, m, new, old, a, c, table) : Gc.Le(T.Len(xs), c)}
      +ls = {(%table.len(ss, xs, m, new, old, a, c, table) : {Nat.is_lt(i, _) == b : Bool}; lt) : {Nat.is_lt(i, Ts.Len(ss)) == b : Bool}}
      (live, (Ah.keeps.trans(E.m0(v), E.new0(v), E.old0(v), m, new, old, n, new, old, keeps, Ts.quiet.free(b, xs, m, new, old, a, c, i, lo, hc, lt, q)), (Ts.table.free(b, ss, xs, m, new, old, a, c, i, lo, lt, q, table),
        (Ts.got.lost(got, E.cs(v), b, ss, k, x, ls, seen), (C.evens.free(E.n(v), E.ss0(v), ss, b, k, ls, evens), (C.lows.trans(a, E.m0(v), m, n, lows, C.lows.free(a, b, xs, m, a, c, i, lt, hc, K.le.refl(a))),
          (Equal.trans(T.Mem(), Hp.Mem.words(E.words(v), n, E.e(v)), Hp.Mem.words(E.words(v), m, E.e(v)), Nt.Bytes.words(E.all(v)), Ev.words.free(E.words(v), b, xs, m, a, c, i, E.e(v), lt, hc, lo, ok.row(v, ok)), words), up)))))))

# The reader
# ----------

# FACT: a run that makes new cells from h on, and leaves the words below k and the row alone
def held.read(+v: Env, +ok: Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +k: Nat, +i: Nat, +o: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +past: Gc.Le(Gc.Regs.hp(E.r(v)), i), +te: Gc.Le(E.top(v), k),
  live2: Hp.Live(E.y(v), E.q(v), E.max(v), E.at(v, i), E.g(v), new2, old2), +keeps2: Ah.Keeps(m, new, old, o, new2, old2), +first: C.First(k, m, o), words2: By.words(E.all(v), o, E.e(v)), t: Held(v, got, h, m, new, old, ss, xs)) -> Held(v, got, i, o, new2, old2, ss, xs):
  match t:
    case Tuple{_, Tuple{keeps, Tuple{table, Tuple{seen, Tuple{evens, Tuple{lows, _}}}}}}:
      (live2, (Ah.keeps.trans(E.m0(v), E.new0(v), E.old0(v), m, new, old, o, new2, old2, keeps, keeps2), (C.table.first(ss, xs, k, m, new, old, o, new2, old2, E.a(v), E.c(v), ok.lo(v, ok), te, first, keeps2, table),
        (seen, (evens, (C.lows.trans(E.a(v), E.m0(v), m, o, lows, C.lows.first(E.a(v), k, m, o, K.le.trans(E.a(v), E.top(v), k, ok.a(v, ok), te), first)), (words2, past)))))))
