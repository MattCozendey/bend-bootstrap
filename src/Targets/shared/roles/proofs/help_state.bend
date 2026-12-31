# roles: what is true between two fields of a row
# ===============================================
#
# The code of a row of commands reads fields, writes slots and a few low words, and puts cells and other words from Reg.hp on. Inv says
# what the memory has before each command and before each slice. The facts are the moves that keep it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../names.bend as Nm
import ../cut.bend as Cu
import ../slots.bend as Ss
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./commands_evict.bend as Ev
import ./commands_kids.bend as Kd
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as Hd

def Spots() -> Data:
  List<&2, Gc.Spot>

def Cuts() -> Data:
  List<&2, Cu.Cut>

# What stays the same
# -------------------

# fs: the functions of the role. v, cd, bl, sl: the first numbers of those for the commands, the codec, a block and the slots. a, c: the slots; k: how many
# numbers have one. o: what the reader of a block does with a call; d, cs: see read_state.bend. r: the registers when the row starts. all: the row, at the
# address e. end: where the memory ends. m0, new0, old0, ss0: the memory, the cells and the slots when the row starts
type Env is Data:
  Env{fs: List<&2, Nt.Fun>, v: Nat, cd: Nat, bl: Nat, sl: Nat, a: Nat, c: Nat, k: Nat, ns: Nm.Names, us: List<&2, B.Func>, o: Nt.Ins, d: Nat, cs: Cuts(), y: Rt.Layout, l: Gc.Lim, max: Nat, r: Gc.Regs, g: Hp.Eng, e: Nat, end: Nat, all: S.Bytes(), m0: T.Mem(), new0: Spots(), old0: Spots(), ss0: H.Seens()}

def E.fs(x: Env) -> List<&2, Nt.Fun>:
  match x:
    case Env{fs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: fs

def E.v(x: Env) -> Nat:
  match x:
    case Env{_, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: v

def E.cd(x: Env) -> Nat:
  match x:
    case Env{_, _, cd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: cd

def E.bl(x: Env) -> Nat:
  match x:
    case Env{_, _, _, bl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: bl

def E.sl(x: Env) -> Nat:
  match x:
    case Env{_, _, _, _, sl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: sl

def E.a(x: Env) -> Nat:
  match x:
    case Env{_, _, _, _, _, a, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: a

def E.c(x: Env) -> Nat:
  match x:
    case Env{_, _, _, _, _, _, c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: c

def E.k(x: Env) -> Nat:
  match x:
    case Env{_, _, _, _, _, _, _, k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: k

def E.ns(x: Env) -> Nm.Names:
  match x:
    case Env{_, _, _, _, _, _, _, _, ns, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: ns

def E.us(x: Env) -> List<&2, B.Func>:
  match x:
    case Env{_, _, _, _, _, _, _, _, _, us, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: us

def E.o(x: Env) -> Nt.Ins:
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, o, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: o

def E.d(x: Env) -> Nat:
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, d, _, _, _, _, _, _, _, _, _, _, _, _, _}: d

def E.cs(x: Env) -> Cuts():
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, cs, _, _, _, _, _, _, _, _, _, _, _, _}: cs

def E.y(x: Env) -> Rt.Layout:
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, y, _, _, _, _, _, _, _, _, _, _, _}: y

def E.l(x: Env) -> Gc.Lim:
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, l, _, _, _, _, _, _, _, _, _, _}: l

def E.max(x: Env) -> Nat:
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, max, _, _, _, _, _, _, _, _, _}: max

def E.r(x: Env) -> Gc.Regs:
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r, _, _, _, _, _, _, _, _}: r

def E.g(x: Env) -> Hp.Eng:
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, g, _, _, _, _, _, _, _}: g

def E.e(x: Env) -> Nat:
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _, _, _, _, _, _}: e

def E.end(x: Env) -> Nat:
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, end, _, _, _, _, _}: end

def E.all(x: Env) -> S.Bytes():
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, all, _, _, _, _}: all

def E.m0(x: Env) -> T.Mem():
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, m0, _, _, _}: m0

def E.new0(x: Env) -> Spots():
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, new0, _, _}: new0

def E.old0(x: Env) -> Spots():
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, old0, _}: old0

def E.ss0(x: Env) -> H.Seens():
  match x:
    case Env{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ss0}: ss0

# the first address after the slots
def E.top(+x: Env) -> Nat:
  Nat.add(E.c(x), Nat.add(E.a(x), E.c(x)))

def E.words(+x: Env) -> Nat:
  Nt.Byte.words(By.len(E.all(x)))

# the slots, and the row past them and below the cells to come
def Env.fine(+x: Env) -> Data:
  Gc.And(Gc.And(Gc.Layout.fine(E.y(x)), Gc.And(Gc.Le(E.top(x), Rt.Layout.start(E.y(x))), Gc.Le(E.top(x), Rt.Layout.old(E.y(x))))),
    Gc.And(Gc.And({E.c(x) == U32.to_nat(Ss.Slots.count()) : Nat}, {E.k(x) == Nu.Room() : Nat}),
      Gc.And(R.Place(E.a(x), E.c(x), E.end(x), E.g(x)), Gc.And(S.Room(E.all(x), E.e(x), E.end(x), E.g(x)), Gc.And(Gc.Le(E.top(x), E.e(x)), Gc.And(Gc.Le(Nat.add(E.words(x), E.e(x)), Gc.Regs.hp(E.r(x))), Gc.Le(1n+Rt.Layout.start(E.y(x)), Gc.Regs.hp(E.r(x)))))))))

def fine.layout(+x: Env, h: Env.fine(x)) -> Gc.Layout.fine(E.y(x)): ((a, _), _) = h; a
def fine.start(+x: Env, h: Env.fine(x)) -> Gc.Le(E.top(x), Rt.Layout.start(E.y(x))): ((_, (a, _)), _) = h; a
def fine.old(+x: Env, h: Env.fine(x)) -> Gc.Le(E.top(x), Rt.Layout.old(E.y(x))): ((_, (_, a)), _) = h; a
def fine.count(+x: Env, h: Env.fine(x)) -> {E.c(x) == U32.to_nat(Ss.Slots.count()) : Nat}: (_, ((a, _), _)) = h; a
def fine.numbers(+x: Env, h: Env.fine(x)) -> {E.k(x) == Nu.Room() : Nat}: (_, ((_, a), _)) = h; a
def fine.place(+x: Env, h: Env.fine(x)) -> R.Place(E.a(x), E.c(x), E.end(x), E.g(x)): (_, (_, (a, _))) = h; a
def fine.room(+x: Env, h: Env.fine(x)) -> S.Room(E.all(x), E.e(x), E.end(x), E.g(x)): (_, (_, (_, (a, _)))) = h; a
def fine.past(+x: Env, h: Env.fine(x)) -> Gc.Le(E.top(x), E.e(x)): (_, (_, (_, (_, (a, _))))) = h; a
def fine.row(+x: Env, h: Env.fine(x)) -> Gc.Le(Nat.add(E.words(x), E.e(x)), Gc.Regs.hp(E.r(x))): (_, (_, (_, (_, (_, (a, _)))))) = h; a
def fine.some(+x: Env, h: Env.fine(x)) -> Gc.Le(1n+Rt.Layout.start(E.y(x)), Gc.Regs.hp(E.r(x))): (_, (_, (_, (_, (_, (_, a)))))) = h; a

def place.low(+a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, h: R.Place(a, c, end, g)) -> Gc.Le(32n, a):
  (_, (_, (a1, _))) = h
  a1

def fine.low(+x: Env, +h: Env.fine(x)) -> Gc.Le(32n, E.a(x)):
  place.low(E.a(x), E.c(x), E.end(x), E.g(x), fine.place(x, h))

def past.a(+x: Env, +fine: Env.fine(x)) -> Gc.Le(E.a(x), E.e(x)):
  Kd.past.low(E.a(x), E.c(x), E.e(x), fine.past(x, fine))

# What moves
# ----------

# h: where the next cell goes. ss, xs: what the slots stand for, and the slots
type Now is Data:
  Now{h: Nat, m: T.Mem(), new: Spots(), old: Spots(), ss: H.Seens(), xs: T.Slots()}

def Live(+x: Env, +h: Nat, +new: Spots(), +old: Spots()) -> Data:
  Hp.Live(E.y(x), E.l(x), E.max(x), Hp.Regs.at(E.r(x), h), E.g(x), new, old)

# all but the cells
def Mem.ok(+x: Env, +m: T.Mem(), +new: Spots(), +old: Spots(), +ss: H.Seens(), +xs: T.Slots()) -> Data:
  Gc.And(Ah.Flats(m, E.max(x)), Gc.And(H.Table(ss, xs, m, new, old, E.a(x), E.c(x)), Gc.And(By.words(E.all(x), m, E.e(x)), Gc.And(Ah.Keeps(E.m0(x), E.new0(x), E.old0(x), m, new, old), Hd.Lows(E.a(x), E.m0(x), m)))))

def Inv(+x: Env, n: Now) -> Data:
  match n:
    case Now{+h, +m, +new, +old, +ss, +xs}:
      Gc.And(Gc.And(Gc.Le(Gc.Regs.hp(E.r(x)), h), Live(x, h, new, old)), Gc.And(Hd.Evens(E.k(x), E.ss0(x), ss), Mem.ok(x, m, new, old, ss, xs)))

def N.h(n: Now) -> Nat:
  match n:
    case Now{h, _, _, _, _, _}: h

def N.m(n: Now) -> T.Mem():
  match n:
    case Now{_, m, _, _, _, _}: m

def N.ss(n: Now) -> H.Seens():
  match n:
    case Now{_, _, _, _, ss, _}: ss

def N.xs(n: Now) -> T.Slots():
  match n:
    case Now{_, _, _, _, _, xs}: xs

def Now.state(+x: Env, n: Now) -> Nt.State:
  match n:
    case Now{h, m, _, _, _, _}: R.St(m, Hp.Regs.at(E.r(x), h), E.g(x))

# One word
# --------

# the word b can be written: it is one of those of Hd.Is.its, or it is in no cell, from h on
def Free(+x: Env, +h: Nat, +b: Nat) -> Data:
  Gc.Alt(Gc.And({Hd.Is.its(b) == True{} : Bool}, Gc.And(Gc.Le(4n, b), Gc.Le(1n+b, 31n))), Gc.And(Gc.Le(h, b), Gc.Le(1n+b, Hp.Regs.most(E.y(x), E.r(x)))))

def most.at(+y: Rt.Layout, r: Gc.Regs, +h: Nat) -> {Hp.Regs.most(y, Hp.Regs.at(r, h)) == Hp.Regs.most(y, r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def hp.at(r: Gc.Regs, +h: Nat) -> {Gc.Regs.hp(Hp.Regs.at(r, h)) == h : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def at.at(r: Gc.Regs, +h: Nat, +i: Nat) -> {Hp.Regs.at(Hp.Regs.at(r, h), i) == Hp.Regs.at(r, i) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

# a row past the slots is past the word b, or below it
def words.one(+x: Env, +fine: Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(E.r(x)), h), +m: T.Mem(), +b: Nat, +w: Nt.Wd, f: Free(x, h, b)) -> {Hp.Mem.words(E.words(x), Nt.Wds.set(m, b, w), E.e(x)) == Hp.Mem.words(E.words(x), m, E.e(x)) : T.Mem()}:
  match f:
    case Inl{Tuple{_, Tuple{_, +lt}}}:
      Ev.words.set(E.words(x), m, b, w, E.e(x), K.le.trans(1n+b, 31n, E.e(x), lt, K.le.trans(31n, 32n, E.e(x), {==}, K.le.trans(32n, E.a(x), E.e(x), fine.low(x, fine), Kd.past.low(E.a(x), E.c(x), E.e(x), fine.past(x, fine))))))
    case Inr{Tuple{+hb, _}}:
      Kd.words.past(E.words(x), m, b, w, E.e(x), K.le.trans(Nat.add(E.words(x), E.e(x)), Gc.Regs.hp(E.r(x)), b, fine.row(x, fine), K.le.trans(Gc.Regs.hp(E.r(x)), h, b, up, hb)))

def one.out(+x: Env, +fine: Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(E.r(x)), h), +b: Nat, f: Free(x, h, b)) -> Fe.Out(b, E.a(x), E.c(x)):
  match f:
    case Inl{Tuple{_, Tuple{_, +lt}}}: Ev.out.low(b, E.a(x), E.c(x), fine.low(x, fine), lt)
    case Inr{Tuple{+hb, _}}:
      Ev.out.of(b, E.a(x), E.c(x), fine.low(x, fine), K.le.trans(E.top(x), E.e(x), b, fine.past(x, fine), K.le.trans(E.e(x), Nat.add(E.words(x), E.e(x)), b, L.le.up(E.words(x), E.e(x)),
        K.le.trans(Nat.add(E.words(x), E.e(x)), Gc.Regs.hp(E.r(x)), b, fine.row(x, fine), K.le.trans(Gc.Regs.hp(E.r(x)), h, b, up, hb)))))

def low.top(+x: Env, +fine: Env.fine(x), +b: Nat, +lt: Gc.Le(1n+b, 31n)) -> Gc.Le(1n+b, E.top(x)):
  K.le.trans(1n+b, 31n, E.top(x), lt, K.le.trans(31n, 32n, E.top(x), {==}, K.le.trans(32n, E.a(x), E.top(x), fine.low(x, fine), Kd.past.low(E.a(x), E.c(x), E.top(x), K.le.refl(E.top(x))))))

def live.low(+x: Env, +fine: Env.fine(x), +h: Nat, +new: Spots(), +old: Spots(), live: Live(x, h, new, old)) -> Ts.Low(new, old, E.top(x)):
  Ts.low.live(E.y(x), E.l(x), E.max(x), Hp.Regs.at(E.r(x), h), E.g(x), new, old, E.top(x), fine.start(x, fine), fine.old(x, fine), live)

def live.high(+x: Env, +fine: Env.fine(x), +h: Nat, +new: Spots(), +old: Spots(), +live: Live(x, h, new, old), +b: Nat, +hb: Gc.Le(h, b), +le: Gc.Le(1n+b, Hp.Regs.most(E.y(x), E.r(x)))) -> Gc.And(Gc.Le(4n, b), Gc.And(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n))):
  Hp.apart.hp(E.y(x), fine.layout(x, fine), Hp.Regs.at(E.r(x), h), new, old, Wr.live.fit(E.y(x), E.l(x), E.max(x), Hp.Regs.at(E.r(x), h), E.g(x), new, old, live), b, 1n,
    (%Equal.sym(Nat, Gc.Regs.hp(Hp.Regs.at(E.r(x), h)), h, hp.at(E.r(x), h)) : Gc.Le(_, b); hb),
    Inl{(%Equal.sym(Nat, Hp.Regs.most(E.y(x), Hp.Regs.at(E.r(x), h)), Hp.Regs.most(E.y(x), E.r(x)), most.at(E.y(x), E.r(x), h)) : Gc.Le(1n+b, _); le)})

def high.keeps(+m: T.Mem(), +new: Spots(), +old: Spots(), +b: Nat, +w: Nt.Wd, h: Gc.And(Gc.Le(4n, b), Gc.And(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n)))) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old):
  (lo, (n, o)) = h
  Ah.put(m, new, old, [w], b, lo, n, o)

def one.keeps(+x: Env, +fine: Env.fine(x), +h: Nat, +m: T.Mem(), +new: Spots(), +old: Spots(), +live: Live(x, h, new, old), +b: Nat, +w: Nt.Wd, f: Free(x, h, b)) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old):
  match f:
    case Inl{Tuple{_, Tuple{+lo, +lt}}}: Ts.quiet(m, new, old, E.top(x), b, w, lo, low.top(x, fine, b, lt), live.low(x, fine, h, new, old, live))
    case Inr{Tuple{+hb, +le}}: high.keeps(m, new, old, b, w, live.high(x, fine, h, new, old, live, b, hb, le))

# what is from h on is past the slots, too
def high.a(+x: Env, +fine: Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(E.r(x)), h), +b: Nat, +hb: Gc.Le(h, b)) -> Gc.Le(E.a(x), b):
  K.le.trans(E.a(x), E.e(x), b, Kd.past.low(E.a(x), E.c(x), E.e(x), fine.past(x, fine)), K.le.trans(E.e(x), Nat.add(E.words(x), E.e(x)), b, L.le.up(E.words(x), E.e(x)),
    K.le.trans(Nat.add(E.words(x), E.e(x)), Gc.Regs.hp(E.r(x)), b, fine.row(x, fine), K.le.trans(Gc.Regs.hp(E.r(x)), h, b, up, hb))))

def one.low(+x: Env, +fine: Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(E.r(x)), h), +b: Nat, f: Free(x, h, b)) -> Gc.Alt({Hd.Is.its(b) == True{} : Bool}, Gc.Le(E.a(x), b)):
  match f:
    case Inl{Tuple{+i, _}}: Inl{i}
    case Inr{Tuple{+hb, _}}: Inr{high.a(x, fine, h, up, b, hb)}

def one.four(+x: Env, +fine: Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(E.r(x)), h), +b: Nat, f: Free(x, h, b)) -> Gc.Le(4n, b):
  match f:
    case Inl{Tuple{_, Tuple{+lo, _}}}: lo
    case Inr{Tuple{+hb, _}}: K.le.trans(4n, 32n, b, {==}, K.le.trans(32n, E.a(x), b, fine.low(x, fine), high.a(x, fine, h, up, b, hb)))

# FACT: such a word can change
def mem.one(+x: Env, +fine: Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(E.r(x)), h), +m: T.Mem(), +new: Spots(), +old: Spots(), +ss: H.Seens(), +xs: T.Slots(), +live: Live(x, h, new, old), +b: Nat, +w: Nt.Wd, +f: Free(x, h, b), ok: Mem.ok(x, m, new, old, ss, xs)) ->
  Mem.ok(x, Nt.Wds.set(m, b, w), new, old, ss, xs):
  (flats, (table, (row, (keeps, lows)))) = ok
  +n = {Nt.Wds.set(m, b, w) : T.Mem()}
  +k = {one.keeps(x, fine, h, m, new, old, live, b, w, f) : Ah.Keeps(m, new, old, n, new, old)}
  (Ah.flats.put([w], m, b, E.max(x), one.four(x, fine, h, up, b, f), flats), (Ts.table.set(ss, xs, m, new, old, E.a(x), E.c(x), b, w, one.out(x, fine, h, up, b, f), k, table),
    (Equal.trans(T.Mem(), Hp.Mem.words(E.words(x), n, E.e(x)), Hp.Mem.words(E.words(x), m, E.e(x)), Nt.Bytes.words(E.all(x)), words.one(x, fine, h, up, m, b, w, f), row),
      (Ah.keeps.trans(E.m0(x), E.new0(x), E.old0(x), m, new, old, n, new, old, keeps, k), Hd.lows.trans(E.a(x), E.m0(x), m, n, lows, Hd.lows.set(E.a(x), m, b, w, one.low(x, fine, h, up, b, f)))))))

def low.free(+x: Env, +h: Nat, +b: Nat, +i: {Hd.Is.its(b) == True{} : Bool}, +lo: Gc.Le(4n, b), +lt: Gc.Le(1n+b, 31n)) -> Free(x, h, b):
  Inl{(i, (lo, lt))}

# The words of the children
# -------------------------

def kid.ok(y: Maybe<&2, Nt.Wd>, +x: Env, +fine: Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(E.r(x)), h), +m: T.Mem(), +new: Spots(), +old: Spots(), +ss: H.Seens(), +xs: T.Slots(), +live: Live(x, h, new, old), +b: Nat, +f: Free(x, h, b), ok: Mem.ok(x, m, new, old, ss, xs)) ->
  Mem.ok(x, Kd.Kid.mem(y, m, b), new, old, ss, xs):
  match y:
    case None{}: ok
    case Some{+w}: mem.one(x, fine, h, up, m, new, old, ss, xs, live, b, w, f, ok)

# FACT: the children go to the words from b on
def kids.ok(ns: List<&2, U32>, +x: Env, +fine: Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(E.r(x)), h), +bs: S.Bytes(), +m: T.Mem(), +new: Spots(), +old: Spots(), +ss: H.Seens(), +xs: T.Slots(), +live: Live(x, h, new, old), +b: Nat, +hb: Gc.Le(h, b),
  +le: Gc.Le(Nat.add(Ev.len(ns), b), Hp.Regs.most(E.y(x), E.r(x))), ok: Mem.ok(x, m, new, old, ss, xs)) -> Mem.ok(x, Kd.Kids.mem(ns, bs, xs, m, b), new, old, ss, xs):
  match ns le:
    case Nil{} _: mem.one(x, fine, h, up, m, new, old, ss, xs, live, 24n, Nt.Wd.num{By.len(bs)}, low.free(x, h, 24n, {==}, {==}, {==}), ok)
    case Con{+v, +rest} +le:
      +most = Hp.Regs.most(E.y(x), E.r(x))
      +n = Ev.len(rest)
      +bs2 = S.Plus(bs, S.Field(v))
      +y = {Kd.Here(T.At(xs, Nu.Cell(v))) : Maybe<&2, Nt.Wd>}
      +m1 = {Ev.Read.mem(v, bs, m) : T.Mem()}
      +m2 = {Kd.Kid.mem(y, m1, b) : T.Mem()}
      kids.ok(rest, x, fine, h, up, bs2, m2, new, old, ss, xs, live, 1n+b, K.le.trans(h, b, 1n+b, hb, L.le.up(1n, b)), (%Equal.sym(Nat, Nat.add(n, 1n+b), 1n+Nat.add(n, b), K.add.succ(n, b)) : Gc.Le(_, most); le),
        kid.ok(y, x, fine, h, up, m1, new, old, ss, xs, live, b, Inr{(hb, K.le.trans(1n+b, 1n+Nat.add(n, b), most, L.le.up(n, b), le))}, mem.one(x, fine, h, up, m, new, old, ss, xs, live, 24n, Nt.Wd.num{By.len(bs2)}, low.free(x, h, 24n, {==}, {==}, {==}), ok)))

# New cells
# ---------

def first.words(n: Nat, +k: Nat, +m: T.Mem(), +o: T.Mem(), +e: Nat, +le: Gc.Le(Nat.add(n, e), k), +f: Hd.First(k, m, o)) -> {Hp.Mem.words(n, o, e) == Hp.Mem.words(n, m, e) : T.Mem()}:
  match n:
    case 0n: {==}
    case 1n+(+p):
      Me.words.eq(Nt.Mem.get(o, e), Nt.Mem.get(m, e), Hp.Mem.words(p, o, 1n+e), Hp.Mem.words(p, m, 1n+e), Hd.first.at(k, e, m, o, K.le.trans(1n+e, 1n+Nat.add(p, e), k, L.le.up(p, e), le), f),
        first.words(p, k, m, o, 1n+e, (%Equal.sym(Nat, Nat.add(p, 1n+e), 1n+Nat.add(p, e), K.add.succ(p, e)) : Gc.Le(_, k); le), f))

# FACT: a run that leaves the words below h alone, and makes cells there. The value of the row is still known
def mem.first(+x: Env, +fine: Env.fine(x), +h: Nat, +up: Gc.Le(Gc.Regs.hp(E.r(x)), h), +m: T.Mem(), +new: Spots(), +old: Spots(), +ss: H.Seens(), +xs: T.Slots(), +o: T.Mem(), +new2: Spots(), +old2: Spots(), +f: Hd.First(h, m, o), +k: Ah.Keeps(m, new, old, o, new2, old2), ok: Mem.ok(x, m, new, old, ss, xs)) ->
  Mem.ok(x, o, new2, old2, ss, xs):
  (flats, (table, (words, (keeps, lows)))) = ok
  +row = {K.le.trans(Nat.add(E.words(x), E.e(x)), Gc.Regs.hp(E.r(x)), h, fine.row(x, fine), up) : Gc.Le(Nat.add(E.words(x), E.e(x)), h)}
  +eh = {K.le.trans(E.e(x), Nat.add(E.words(x), E.e(x)), h, L.le.up(E.words(x), E.e(x)), row) : Gc.Le(E.e(x), h)}
  +th = {K.le.trans(E.top(x), E.e(x), h, fine.past(x, fine), eh) : Gc.Le(E.top(x), h)}
  +ah = {Kd.past.low(E.a(x), E.c(x), h, th) : Gc.Le(E.a(x), h)}
  +one = {K.le.trans(2n, 32n, h, {==}, K.le.trans(32n, E.a(x), h, fine.low(x, fine), ah)) : Gc.Le(2n, h)}
  (Ah.flats.move(m, o, E.max(x), Hd.first.at(h, 1n, m, o, one, f), flats), (Hd.table.first(ss, xs, h, m, new, old, o, new2, old2, E.a(x), E.c(x), fine.low(x, fine), th, f, k, table),
    (Equal.trans(T.Mem(), Hp.Mem.words(E.words(x), o, E.e(x)), Hp.Mem.words(E.words(x), m, E.e(x)), Nt.Bytes.words(E.all(x)), first.words(E.words(x), h, m, o, E.e(x), row, f), words),
      (Ah.keeps.trans(E.m0(x), E.new0(x), E.old0(x), m, new, old, o, new2, old2, keeps, k), Hd.lows.trans(E.a(x), E.m0(x), m, o, lows, Hd.lows.first(E.a(x), h, m, o, ah, f))))))

# Room
# ----

# FACT: words that no cell takes
def live.up(+x: Env, +fine: Env.fine(x), +h: Nat, +new: Spots(), +old: Spots(), +i: Nat, +le: Gc.Le(h, i), +most: Gc.Le(i, Hp.Regs.most(E.y(x), E.r(x))), +live: Live(x, h, new, old)) -> Live(x, i, new, old):
  %at.at(E.r(x), h, i) : Hp.Live(E.y(x), E.l(x), E.max(x), _, E.g(x), new, old)
  Hp.up(E.y(x), fine.layout(x, fine), E.l(x), E.max(x), Hp.Regs.at(E.r(x), h), E.g(x), new, old, live, i, (%Equal.sym(Nat, Gc.Regs.hp(Hp.Regs.at(E.r(x), h)), h, hp.at(E.r(x), h)) : Gc.Le(_, i); le),
    (%Equal.sym(Nat, Hp.Regs.most(E.y(x), Hp.Regs.at(E.r(x), h)), Hp.Regs.most(E.y(x), E.r(x)), most.at(E.y(x), E.r(x), h)) : Gc.Le(i, _); most))

# A slot
# ------

def words.put(k: Nat, +j: Nat, +m: T.Mem(), +a: Nat, +c: Nat, +n: Nat, +i: Nat, +s: T.Slot(), +e: Nat, +hi: Gc.Le(1n+i, c), +far: R.Far(j, n, i), +lo: Gc.Le(32n, a), +h: Gc.Le(Nat.add(c, Nat.add(a, c)), e)) ->
  {Hp.Mem.words(k, R.Put.mem(j, m, a, c, n, i, s), e) == Hp.Mem.words(k, m, e) : T.Mem()}:
  match k:
    case 0n: {==}
    case 1n+(+p):
      +o = {R.Put.mem(j, m, a, c, n, i, s) : T.Mem()}
      Me.words.eq(Nt.Mem.get(o, e), Nt.Mem.get(m, e), Hp.Mem.words(p, o, 1n+e), Hp.Mem.words(p, m, 1n+e), Fe.put.same(j, m, a, c, n, i, s, e, hi, far, Ev.out.of(e, a, c, lo, h)),
        words.put(p, j, m, a, c, n, i, s, 1n+e, hi, far, lo, K.le.trans(Nat.add(c, Nat.add(a, c)), e, 1n+e, h, L.le.up(1n, e))))

def table.few(+ss: H.Seens(), +xs: T.Slots(), -m: T.Mem(), -new: Spots(), -old: Spots(), +a: Nat, +c: Nat, h: H.Table(ss, xs, m, new, old, a, c)) -> Gc.Le(T.Len(xs), c):
  ((_, (hc, _)), _) = h
  hc

def one.below(+a: Nat, +c: Nat, +lo: Gc.Le(32n, a)) -> Fe.Out(1n, a, c):
  Ev.out.low(1n, a, c, lo, {==})

# FACT: the slot i gets the value of s, which is that of x
def mem.put(+x: Env, +fine: Env.fine(x), +h: Nat, +m: T.Mem(), +new: Spots(), +old: Spots(), +ss: H.Seens(), +xs: T.Slots(), +live: Live(x, h, new, old), +j: Nat, +i: Nat, +s: Ts.X(), +w: T.Slot(), +hi: Gc.Le(1n+i, E.c(x)), +far: R.Far(j, T.Len(xs), i),
  +held: H.Seen.held(s, w, m, new, old), ok: Mem.ok(x, m, new, old, ss, xs)) -> Mem.ok(x, R.Put.mem(j, m, E.a(x), E.c(x), T.Len(xs), i, w), new, old, Ts.Put(ss, i, s), T.Put(xs, i, w)):
  (flats, (table, (row, (keeps, lows)))) = ok
  +a = E.a(x)
  +c = E.c(x)
  +n = {R.Put.mem(j, m, a, c, T.Len(xs), i, w) : T.Mem()}
  +lo = {fine.low(x, fine) : Gc.Le(32n, a)}
  +low = {live.low(x, fine, h, new, old, live) : Ts.Low(new, old, E.top(x))}
  (Ah.flats.move(m, n, E.max(x), Fe.put.same(j, m, a, c, T.Len(xs), i, w, 1n, hi, far, one.below(a, c, lo)), flats), (Ts.table.put(j, ss, xs, m, new, old, a, c, i, s, w, lo, hi, far, low, held, table),
    (Equal.trans(T.Mem(), Hp.Mem.words(E.words(x), n, E.e(x)), Hp.Mem.words(E.words(x), m, E.e(x)), Nt.Bytes.words(E.all(x)), words.put(E.words(x), j, m, a, c, T.Len(xs), i, w, E.e(x), hi, far, lo, fine.past(x, fine)), row),
      (Ah.keeps.trans(E.m0(x), E.new0(x), E.old0(x), m, new, old, n, new, old, keeps, Ts.quiet.put(j, m, new, old, a, c, T.Len(xs), i, w, lo, hi, far, low)),
        Hd.lows.trans(a, E.m0(x), m, n, lows, Hd.lows.put(a, j, m, a, c, T.Len(xs), i, w, hi, far, K.le.refl(a)))))))

# FACT: the slot i is free
def mem.free(+x: Env, +fine: Env.fine(x), +h: Nat, +m: T.Mem(), +new: Spots(), +old: Spots(), +ss: H.Seens(), +xs: T.Slots(), +live: Live(x, h, new, old), +t: Bool, +i: Nat, +lt: {Nat.is_lt(i, T.Len(xs)) == t : Bool}, ok: Mem.ok(x, m, new, old, ss, xs)) ->
  Mem.ok(x, Fe.Free.mem(t, xs, m, E.a(x), E.c(x), i), new, old, Ts.Free(t, ss, i), Fe.Free(t, xs, i)):
  (flats, (+table, (row, (keeps, lows)))) = ok
  +a = E.a(x)
  +c = E.c(x)
  +n = {Fe.Free.mem(t, xs, m, a, c, i) : T.Mem()}
  +lo = {fine.low(x, fine) : Gc.Le(32n, a)}
  +low = {live.low(x, fine, h, new, old, live) : Ts.Low(new, old, E.top(x))}
  +hc = {table.few(ss, xs, m, new, old, a, c, table) : Gc.Le(T.Len(xs), c)}
  (Ah.flats.move(m, n, E.max(x), Fe.free.same(t, xs, m, a, c, i, 1n, lt, hc, one.below(a, c, lo)), flats), (Ts.table.free(t, ss, xs, m, new, old, a, c, i, lo, lt, low, table),
    (Equal.trans(T.Mem(), Hp.Mem.words(E.words(x), n, E.e(x)), Hp.Mem.words(E.words(x), m, E.e(x)), Nt.Bytes.words(E.all(x)), Ev.words.free(E.words(x), t, xs, m, a, c, i, E.e(x), lt, hc, lo, fine.past(x, fine)), row),
      (Ah.keeps.trans(E.m0(x), E.new0(x), E.old0(x), m, new, old, n, new, old, keeps, Ts.quiet.free(t, xs, m, new, old, a, c, i, lo, hc, lt, low)),
        Hd.lows.trans(a, E.m0(x), m, n, lows, Hd.lows.free(a, t, xs, m, a, c, i, lt, hc, K.le.refl(a)))))))
