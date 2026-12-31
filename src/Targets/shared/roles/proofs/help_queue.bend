# roles: a helper and the calls that wait, while a row is read
# =============================================================
#
# What helper.submit and helper.cancel ask for, from Loop; and Loop again from what they give. Then the cancel of a row.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Sm
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tn
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../worker.bend as Wk
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_number.bend as Nu
import ./row_bytes.bend as Rb
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./mark.bend as Mk
import ./state.bend as Sa
import ./work_row_spec.bend as W
import ./commands_held.bend as Hd
import ./commands_evict.bend as Ev
import ./help_state.bend as Cs
import ./help_slot.bend as Sl2
import ./help_block.bend as Bk
import ./help_handle.bend as Hh
import ./help_known.bend as Kn
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../Pair/partner.bend as Pa
import ./slots_free.bend as Fe
import ./says_row.bend as Sr
import ./queue_spec.bend as Q
import ./queue_laws.bend as Ql
import ./commands_kids.bend as Kd
import ./help_read.bend as Rd
import ./help_loop.bend as Lo
import ./help_commands.bend as Co
import ./help_evict.bend as Et

# Their place
# -----------

def Pl(+s: Lo.Sta, +r: Gc.Regs, +h: Nat, +new: Cs.Spots(), +old: Cs.Spots()) -> Q.Place:
  Q.Place{Lo.S.b(s), Lo.S.a(s), Lo.S.end(s), Hp.Regs.at(r, h), Lo.S.g(s), new, old, Lo.S.cs(s), Lo.S.gs(s)}

def N() -> Nat:
  U32.to_nat(Ss.Slots.count())

def top.in(+a: Nat, +c: Nat, +k: Nat, +j: Nat, +le: Gc.Le(32n, a), +e: {Nat.add(32n, j) == Nat.add(c, Nat.add(a, c)) : Nat}, +d: Nat, h: Gc.Le(Nat.add(Nat.add(c, Nat.add(a, c)), 0n), d)) -> Gc.Le(Nat.add(j, 32n), d):
  %K.add.comm(32n, j) : Gc.Le(_, d)
  %Equal.sym(Nat, Nat.add(32n, j), Nat.add(c, Nat.add(a, c)), e) : Gc.Le(_, d)
  %K.add.zero(Nat.add(c, Nat.add(a, c))) : Gc.Le(_, d)
  h

# no cell is in the j words from 32 on
def clear.of(ps: Cs.Spots(), +a: Nat, +c: Nat, +j: Nat, +le: Gc.Le(32n, a), +e: {Nat.add(32n, j) == Nat.add(c, Nat.add(a, c)) : Nat}, h: Hp.Spots.apart(ps, 0n, Nat.add(c, Nat.add(a, c)))) -> Hp.Spots.apart(ps, 32n, j):
  match ps h:
    case Nil{} _: Unit{}
    case Con{Gc.Spot{+d, +k}, +rest} Tuple{Inl{+f}, g}: (Inl{top.in(a, c, k, j, le, e, d, f)}, clear.of(rest, a, c, j, le, e, g))
    case Con{Gc.Spot{+d, +k}, +rest} Tuple{Inr{+f}, g}: (Inr{K.le.trans(Nat.add(k, d), 0n, 32n, f, {==})}, clear.of(rest, a, c, j, le, e, g))

def clear(+a: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +le: Gc.Le(32n, a), +h: Ts.Low(new, old, Nat.add(N(), Nat.add(a, N())))) -> Gc.And(Q.Clear(a, new), Q.Clear(a, old)):
  +c = N()
  +top = Nat.add(c, Nat.add(a, c))
  +e = {K.le.sub(32n, top, K.le.trans(32n, a, top, le, Kd.past.low(a, c, top, K.le.refl(top)))) : {Nat.add(32n, Nat.sub(top, 32n)) == top : Nat}}
  (clear.of(new, a, c, Nat.sub(top, 32n), le, e, L.fst(Hp.Spots.apart(new, 0n, top), Hp.Spots.apart(old, 0n, top), h)), clear.of(old, a, c, Nat.sub(top, 32n), le, e, L.snd(Hp.Spots.apart(new, 0n, top), Hp.Spots.apart(old, 0n, top), h)))

def ok.table(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> H.Table(ss, xs, m, new, old, Cs.E.a(x), Cs.E.c(x)): (_, (tb, _)) = ok; tb
def ok.flats(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> Ah.Flats(m, Cs.E.max(x)): (f, _) = ok; f

def place.fine(+s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> Q.Place.fine(Pl(s, r, h, new, old)):
  +x = {Lo.Env(s, r, m, new, old, ss) : Cs.Env}
  +fine = {Lo.fine.env(s, r, m, new, old, ss, Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Cs.Env.fine(x)}
  +e = {Cs.fine.count(x, fine) : {Lo.S.c(s) == N() : Nat}}
  +a = Lo.S.a(s)
  +b = Lo.S.b(s)
  (clear(a, new, old, Cs.fine.low(x, fine), (%e : Ts.Low(new, old, Nat.add(_, Nat.add(a, _))); Cs.live.low(x, fine, h, new, old, Sl2.inv.live(x, h, m, new, old, ss, xs, Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l))))),
    ((%e : R.Place(a, _, Lo.S.end(s), Lo.S.g(s)); Cs.fine.place(x, fine)),
      (%e : Gc.Funs.in(Con{Wk.Fun.next(b, Ss.Slots{a, _}), Con{Wk.Fun.submit(b, Ss.Slots{a, _}), Con{Wk.Fun.cancel(b, Ss.Slots{a, _}), Ss.Slots.funs(Wk.Code.slots(b), Ss.Slots{a, _})}}}, Lo.S.gs(s)); Lo.linked.queue(s, lk))))

def knows.of(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> Q.Knows(Pl(s, r, h, new, old), t, run, qs, m):
  +x = {Lo.Env(s, r, m, new, old, ss) : Cs.Env}
  +fine = {Lo.fine.env(s, r, m, new, old, ss, Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Cs.Env.fine(x)}
  (ss, (xs, ((%Cs.fine.count(x, fine) : H.Table(ss, xs, m, new, old, Lo.S.a(s), _); ok.table(x, m, new, old, ss, xs, Sl2.inv.mem(x, h, m, new, old, ss, xs, Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)))), Co.loop.has(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l))))

def past.of(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> W.Place.past(Pl(s, r, h, new, old), Lo.S.e(s)):
  +x = {Lo.Env(s, r, m, new, old, ss) : Cs.Env}
  +f = {Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l) : Lo.Fine(s, r)}
  +fine = {Lo.fine.env(s, r, m, new, old, ss, f) : Cs.Env.fine(x)}
  (Lo.fine.low(s, r, f), (%Cs.fine.count(x, fine) : Gc.Le(Nat.add(_, Nat.add(Lo.S.a(s), _)), Lo.S.e(s)); Cs.fine.past(x, fine)))

def steps.lin(+n: Nat, +k: Nat, +j: Nat, +q: Nat, +e: {j == Nat.mul(2n, k) : Nat}, +f: Gc.Le(Nat.add(Nat.mul(4n, n), Nat.add(60n, Nat.mul(4n, j))), q)) -> Gc.Le(Nat.add(16n, Nat.mul(8n, k)), q):
  L.lin([n, k, q], L.P{L.C{16n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}}}}, L.V{2n},
    [L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}, L.P{L.C{60n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.C{0n}}}}}}}, L.V{2n}}], ((%e : Gc.Le(Nat.add(Nat.mul(4n, n), Nat.add(60n, Nat.mul(4n, _))), q); f), Unit{}), {==})

def steps.of(+s: Lo.Sta, +ec: {Lo.S.c(s) == N() : Nat}, +q: Nat, +f: Co.Fuel(s, q)) -> Gc.Le(Ql.Steps(), q):
  steps.lin(By.len(Lo.S.all(s)), Nu.Room(), Lo.S.c(s), q, Equal.trans(Nat, Lo.S.c(s), N(), Nat.mul(2n, Nu.Room()), ec, Nu.count.is()), f)

# After them
# ----------

def fine.keep(+s: Lo.Sta, r: Gc.Regs, +w: Nt.Wd, h: Lo.Fine(s, r)) -> Lo.Fine(s, Hp.Regs.keep(r, w)):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def at.keep(r: Gc.Regs, +h: Nat, +w: Nt.Wd) -> {Hp.Regs.keep(Hp.Regs.at(r, h), w) == Hp.Regs.at(Hp.Regs.keep(r, w), h) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def hp.keep(r: Gc.Regs, +w: Nt.Wd) -> {Gc.Regs.hp(Hp.Regs.keep(r, w)) == Gc.Regs.hp(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def lim.keep(r: Gc.Regs, +w: Nt.Wd) -> {Hp.Regs.lim(Hp.Regs.keep(r, w)) == Hp.Regs.lim(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def next.keep(r: Gc.Regs, +w: Nt.Wd) -> {Mk.Regs.next(Hp.Regs.keep(r, w)) == w : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def Again(+s: Lo.Sta, +p: Lo.Par, +r2: Gc.Regs, +h: Nat, +n: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +u: Pr.Talk, +run2: List<&2, H.Call>, +c2: Maybe<&2, Sm.Call>, +qs2: H.Nexts()) -> Data:
  Hp.Ex(H.Seens(), ss2 => Hp.Ex(T.Slots(), xs2 => Lo.Loop(s, p, Lo.D{r2, h, n, new, old, ss2, xs2}, u, run2, c2, qs2)))

def stays.low(+m: T.Mem(), +n: T.Mem(), +e: Nat, +j: Nat, +i: Nat, +lt: Gc.Le(1n+i, 31n), h: W.Stays(m, n, e, j)) -> {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}:
  (f, _) = h
  Hd.first.at(31n, i, m, n, lt, f)
def stays.made(+m: T.Mem(), +n: T.Mem(), +e: Nat, +j: Nat, h: W.Stays(m, n, e, j)) -> {Nt.Mem.get(n, Wk.Made.at()) == Nt.Mem.get(m, Wk.Made.at()) : Nt.Wd}: (_, (f, _)) = h; f
def stays.row(+m: T.Mem(), +n: T.Mem(), +e: Nat, +j: Nat, h: W.Stays(m, n, e, j)) -> {Hp.Mem.words(j, n, e) == Hp.Mem.words(j, m, e) : T.Mem()}: (_, (_, f)) = h; f

def J(+s: Lo.Sta) -> Nat:
  Nt.Byte.words(By.len(Lo.S.all(s)))

def roots.of(+b: Nat, +c: Maybe<&2, Sm.Call>, +c2: Maybe<&2, Sm.Call>, +r: Gc.Regs, +r2: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +n: T.Mem(), +k: Ah.Keeps(m, new, old, n, new, old), next: Ah.Holds(Sa.Stop.tree(b, c2), m, new, old, Mk.Regs.next(r2)), h: Lo.Roots(b, c, r, m, new, old)) -> Lo.Roots(b, c2, r2, n, new, old):
  (x, _) = h
  Lo.roots.keep(b, c2, r2, m, new, old, n, new, old, k, (x, next))

# FACT: Loop holds again
def again.at(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +r2: Gc.Regs, +fine2: Lo.Fine(s, r2), +up2: Gc.Le(Gc.Regs.hp(r2), h), +live2: Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), Hp.Regs.at(r2, h), Lo.S.g(s), new, old), +n: T.Mem(), +u: Pr.Talk, +talk: Sa.Work.talk(u), +run2: List<&2, H.Call>, +c2: Maybe<&2, Sm.Call>, +qs2: H.Nexts(),
  +kept: Lo.Kept(p, run2, c2, m), +next: Ah.Holds(Sa.Stop.tree(Lo.S.b(s), c2), m, new, old, Mk.Regs.next(r2)), +ss2: H.Seens(), +xs2: T.Slots(), +tb: H.Table(ss2, xs2, n, new, old, Lo.S.a(s), N()), +has: H.Worker.has(u, Lo.S.cs(s), run2, Nil{}, qs2, ss2, n), +k: Ah.Keeps(m, new, old, n, new, old), +st: W.Stays(m, n, Lo.S.e(s), J(s))) -> Lo.Loop(s, p, Lo.D{r2, h, n, new, old, ss2, xs2}, u, run2, c2, qs2):
  +b = Lo.S.b(s)
  +x = {Lo.Env(s, r, m, new, old, ss) : Cs.Env}
  +fine = {Lo.fine.env(s, r, m, new, old, ss, Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Cs.Env.fine(x)}
  +inv = {Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l) : Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs})}
  +ok = {Sl2.inv.mem(x, h, m, new, old, ss, xs, inv) : Cs.Mem.ok(x, m, new, old, ss, xs)}
  ((fine2, ((up2, live2), (Hd.evens.refl(Lo.S.k(s), ss2), (Ah.flats.move(m, n, Lo.S.max(s), stays.low(m, n, Lo.S.e(s), J(s), 1n, {==}, st), ok.flats(x, m, new, old, ss, xs, ok)),
      ((%Equal.sym(Nat, Lo.S.c(s), N(), Cs.fine.count(x, fine)) : H.Table(ss2, xs2, n, new, old, Lo.S.a(s), _); tb), (Equal.trans(T.Mem(), Hp.Mem.words(J(s), n, Lo.S.e(s)), Hp.Mem.words(J(s), m, Lo.S.e(s)), Nt.Bytes.words(Lo.S.all(s)), stays.row(m, n, Lo.S.e(s), J(s), st), Bk.rows.of(x, m, new, old, ss, xs, ok)),
        (Ah.keeps.refl(n, new, old), Hd.lows.refl(Lo.S.a(s), n)))))))),
    (has, ((talk, Lo.kept.keep(p, run2, c2, m, n, stays.made(m, n, Lo.S.e(s), J(s), st), kept)), roots.of(b, c, c2, r, r2, m, new, old, n, k, next, Co.loop.roots(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)))))

def again(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +r2: Gc.Regs, +fine2: Lo.Fine(s, r2), +up2: Gc.Le(Gc.Regs.hp(r2), h), +live2: Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), Hp.Regs.at(r2, h), Lo.S.g(s), new, old), +n: T.Mem(), +u: Pr.Talk, +talk: Sa.Work.talk(u), +run2: List<&2, H.Call>, +c2: Maybe<&2, Sm.Call>, +qs2: H.Nexts(),
  +kept: Lo.Kept(p, run2, c2, m), +next: Ah.Holds(Sa.Stop.tree(Lo.S.b(s), c2), m, new, old, Mk.Regs.next(r2)), knows: Q.Knows(Pl(s, r, h, new, old), u, run2, qs2, n), +k: Ah.Keeps(m, new, old, n, new, old), +st: W.Stays(m, n, Lo.S.e(s), J(s))) -> Again(s, p, r2, h, n, new, old, u, run2, c2, qs2):
  match knows:
    case Tuple{+ss2, Tuple{+xs2, Tuple{+tb, +has}}}: (ss2, (xs2, again.at(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, r2, fine2, up2, live2, n, u, talk, run2, c2, qs2, kept, next, ss2, xs2, tb, has, k, st)))

# The cancel of a row
# -------------------

def two.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +a: Nt.Wd, +b: Nt.Wd, +e0: {Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls) == Some{a} : Maybe<&2, Nt.Wd>}, +e1: {Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls) == Some{b} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), Cm.Exp.next()], ls) == Some{[a, b]} : Maybe<&2, T.Mem()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls), Some{a}, e0) : {Nt.Wds.cons(_, Nt.Wds.cons(Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls), Some{Nil{}})) == Some{[a, b]} : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls), Some{b}, e1) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(_, Some{Nil{}})) == Some{[a, b]} : Maybe<&2, T.Mem()>}
  {==}

# FACT: the code goes on with the next command, at the place that the word 24 has
def next.run(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +n: Nat, +e: {Nt.Mem.get(m, 24n) == Nt.Wd.num{n} : Nt.Wd}, +q: Nat, +ls: T.Mem(), +e0: {Nt.State.exp(Lo.D.state(s, Lo.D{r, h, m, new, old, ss, xs}), Rt.L(0n), ls) == Some{Nt.Wd.adr{Lo.S.e(s)}} : Maybe<&2, Nt.Wd>}) ->
  Do.Does(Co.Next(Lo.S.b(s)), q, ls, Lo.D.state(s, Lo.D{r, h, m, new, old, ss, xs}), Lo.S.gs(s), Lo.Run(s, q, n, Lo.D{r, h, m, new, old, ss, xs})):
  +a = {Nt.Wd.adr{Lo.S.e(s)} : Nt.Wd}
  +b = {Nt.Wd.num{n} : Nt.Wd}
  ([a, b], (two.args(m, Hp.Regs.at(r, h), Lo.S.g(s), ls, a, b, e0, Co.next.at(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, b, ls, e)), {==}))

# what comes of a command, from what comes of the code after its fields
def done(+s: Lo.Sta, +p: Lo.Par, +u: Pr.Talk, +left: Nat, +q: Nat, +n: Nat, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +e: Nt.Res, +room: Gc.Le(Nat.add(left, h), Hp.Regs.lim(r)), +at: {Nt.Mem.get(m, 24n) == Nt.Wd.num{n} : Nt.Wd},
  l: Again(s, p, r, h, m, new, old, u, run, c, qs), k: @+z: Nt.Res -> @j: (@+ls: T.Mem() -> Do.Does(Co.Next(Lo.S.b(s)), q, Con{Nt.Wd.adr{Lo.S.e(s)}, ls}, R.St(m, Hp.Regs.at(r, h), Lo.S.g(s)), Lo.S.gs(s), z)) -> {e == z : Nt.Res}) ->
  Co.Step(s, p, u, n, left, q, e):
  match l:
    case Tuple{+ss, Tuple{+xs, +l}}: Inr{(Lo.D{r, h, m, new, old, ss, xs}, (run, (c, (qs, (l, (room, k(Lo.Run(s, q, n, Lo.D{r, h, m, new, old, ss, xs}), +ls => next.run(s, p, r, h, m, new, old, ss, xs, u, run, c, qs, l, n, at, q, Con{Nt.Wd.adr{Lo.S.e(s)}, ls}, {==}))))))))}

# where the row is after the ticket k
def Pre2(+pre: Fs.Bytes(), +v: U32, +k: U32) -> Fs.Bytes():
  Fs.Plus(Fs.Plus(pre, Fs.Field(v)), Fs.Field(k))

def stop.none(+b: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +r: Gc.Regs) -> Ah.Holds(Sa.Stop.tree(b, None{}), m, new, old, Mk.Regs.next(Hp.Regs.keep(r, Nt.Wd.nil{}))):
  %Equal.sym(Nt.Wd, Mk.Regs.next(Hp.Regs.keep(r, Nt.Wd.nil{})), Nt.Wd.nil{}, next.keep(r, Nt.Wd.nil{})) : Ah.Holds(Sa.Stop.tree(b, None{}), m, new, old, _)
  Inl{({==}, {==})}

def live.keep(+s: Lo.Sta, +r: Gc.Regs, +h: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +live: Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), Hp.Regs.at(r, h), Lo.S.g(s), new, old)) -> Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), Hp.Regs.at(Hp.Regs.keep(r, Nt.Wd.nil{}), h), Lo.S.g(s), new, old):
  %at.keep(r, h, Nt.Wd.nil{}) : Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), _, Lo.S.g(s), new, old)
  Hp.next(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), Hp.Regs.at(r, h), Lo.S.g(s), new, old, live, Nt.Wd.nil{})

def set.keep(+n: T.Mem(), +r: Gc.Regs, +h: Nat, +g: Hp.Eng) -> {Nt.State.set(R.St(n, Hp.Regs.at(r, h), g), Nt.Reg.next(), Nt.Wd.nil{}) == R.St(n, Hp.Regs.at(Hp.Regs.keep(r, Nt.Wd.nil{}), h), g) : Nt.State}:
  %at.keep(r, h, Nt.Wd.nil{}) : {Nt.State.set(R.St(n, Hp.Regs.at(r, h), g), Nt.Reg.next(), Nt.Wd.nil{}) == R.St(n, _, g) : Nt.State}
  Hp.set.next(n, Hp.Regs.at(r, h), g, Nt.Wd.nil{})

def kept.none(p: Lo.Par, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +m: T.Mem(), h: Lo.Kept(p, run, c, m)) -> Lo.Kept(p, Nil{}, None{}, m):
  match p h:
    case Lo.P{+z, +run0, +c0} Tuple{e, _}: (e, Inr{({==}, {==})})

def roots.next(+b: Nat, +c: Maybe<&2, Sm.Call>, +r: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), h: Lo.Roots(b, c, r, m, new, old)) -> Ah.Holds(Sa.Stop.tree(b, c), m, new, old, Mk.Regs.next(r)): (_, x) = h; x

# what comes of the row when v is the run of Fun.cancel
def canceled(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +n2: Nat, +left: Nat, +room: Gc.Le(Nat.add(left, h), Hp.Regs.lim(r)), +at: {Nt.Mem.get(m, 24n) == Nt.Wd.num{n2} : Nt.Wd}, +q: Nat, +e: Nt.Res, +u: Pr.Talk, +talk: Sa.Work.talk(u), +v: Nt.Res,
  k: @+w: Nt.Wd -> @+st: Nt.State -> @+z: Nt.Res -> @+ran: {v == Nt.Res.ret{w, st} : Nt.Res} -> @j: (@+ls: T.Mem() -> Do.Does(Co.Next(Lo.S.b(s)), q, Con{Nt.Wd.adr{Lo.S.e(s)}, ls}, st, Lo.S.gs(s), z)) -> {e == z : Nt.Res},
  d: W.Canceled(Pl(s, r, h, new, old), u, run, m, Lo.S.e(s), J(s), v)) -> Co.Step(s, p, u, n2, left, q, e):
  match d:
    case Tuple{+n, Tuple{+qs2, Tuple{Inl{Tuple{+ran, +knows}}, Tuple{+keeps, +st}}}}:
      +live = {Sl2.inv.live(Lo.Env(s, r, m, new, old, ss), h, m, new, old, ss, xs, Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Cs.Live(Lo.Env(s, r, m, new, old, ss), h, new, old)}
      +up = {Sl2.inv.up(Lo.Env(s, r, m, new, old, ss), h, m, new, old, ss, xs, Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Gc.Le(Gc.Regs.hp(r), h)}
      done(s, p, u, left, q, n2, r, h, n, new, old, run, c, qs2, e, room, Equal.trans(Nt.Wd, Nt.Mem.get(n, 24n), Nt.Mem.get(m, 24n), Nt.Wd.num{n2}, stays.low(m, n, Lo.S.e(s), J(s), 24n, {==}, st), at),
        again(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, r, Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), up, live, n, u, talk, run, c, qs2, Co.loop.kept(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), roots.next(Lo.S.b(s), c, r, m, new, old, Co.loop.roots(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), knows, keeps, st),
        +z => j => k(Nt.Wd.num{0n}, R.St(n, Hp.Regs.at(r, h), Lo.S.g(s)), z, ran, j))
    case Tuple{+n, Tuple{+qs2, Tuple{Inr{Tuple{+ran, +knows}}, Tuple{+keeps, +st}}}}:
      +live = {Sl2.inv.live(Lo.Env(s, r, m, new, old, ss), h, m, new, old, ss, xs, Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Cs.Live(Lo.Env(s, r, m, new, old, ss), h, new, old)}
      +up = {Sl2.inv.up(Lo.Env(s, r, m, new, old, ss), h, m, new, old, ss, xs, Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Gc.Le(Gc.Regs.hp(r), h)}
      +r2 = {Hp.Regs.keep(r, Nt.Wd.nil{}) : Gc.Regs}
      +s0 = {Nt.State.set(R.St(n, Hp.Regs.at(r, h), Lo.S.g(s)), Nt.Reg.next(), Nt.Wd.nil{}) : Nt.State}
      done(s, p, u, left, q, n2, r2, h, n, new, old, Nil{}, None{}, qs2, e, (%Equal.sym(Nat, Hp.Regs.lim(r2), Hp.Regs.lim(r), lim.keep(r, Nt.Wd.nil{})) : Gc.Le(Nat.add(left, h), _); room),
        Equal.trans(Nt.Wd, Nt.Mem.get(n, 24n), Nt.Mem.get(m, 24n), Nt.Wd.num{n2}, stays.low(m, n, Lo.S.e(s), J(s), 24n, {==}, st), at),
        again(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, r2, fine.keep(s, r, Nt.Wd.nil{}, Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), (%Equal.sym(Nat, Gc.Regs.hp(r2), Gc.Regs.hp(r), hp.keep(r, Nt.Wd.nil{})) : Gc.Le(_, h); up), live.keep(s, r, h, new, old, live), n, u, talk, Nil{}, None{}, qs2,
          kept.none(p, run, c, m, Co.loop.kept(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), stop.none(Lo.S.b(s), m, new, old, r), knows, keeps, st),
        +z => j => k(Nt.Wd.num{0n}, R.St(n, Hp.Regs.at(r2, h), Lo.S.g(s)), z, Equal.trans(Nt.Res, v, Nt.Res.ret{Nt.Wd.num{0n}, s0}, Nt.Res.ret{Nt.Wd.num{0n}, R.St(n, Hp.Regs.at(r2, h), Lo.S.g(s))}, ran,
          Equal.cong(Nt.State, Nt.Res, y => Nt.Res.ret{Nt.Wd.num{0n}, y}, s0, R.St(n, Hp.Regs.at(r2, h), Lo.S.g(s)), set.keep(n, r, h, Lo.S.g(s)))), j))

def Heard.talk(+d: Pr.Talk, h: Maybe<&2, Pr.Heard>) -> Pr.Talk:
  match h:
    case Some{Pr.Heard{t, _}}: t
    case None{}: d

def heard.talk(+t: Pr.Talk, +u: Pr.Talk, +a: List<&2, Pr.Claim>, +b: List<&2, Pr.Claim>, e: {Some{Pr.Heard{t, a}} == Some{Pr.Heard{u, b}} : Maybe<&2, Pr.Heard>}) -> {t == u : Pr.Talk}:
  Equal.cong(Maybe<&2, Pr.Heard>, Pr.Talk, x => Heard.talk(t, x), Some{Pr.Heard{t, a}}, Some{Pr.Heard{u, b}}, e)

def talk.pick(b: Bool, +t2: Pr.Talk, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +cl2: List<&2, Pr.Claim>, +h: Sa.Work.talk(t2), e: {Bool.pick(Maybe<&2, Pr.Heard>, b, Some{Pr.Heard{t2, cl2}}, None{}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> Sa.Work.talk(u):
  match b e:
    case True{} +e: (%heard.talk(t2, u, cl2, cl, e) : Sa.Work.talk(_); h)
    case False{} e: K.none.some(Pr.Heard, Sa.Work.talk(u), Pr.Heard{u, cl}, e)

def talk.cancel(t: Pr.Talk, +k: U32, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, h: Sa.Work.talk(t), e: {Pr.Talk.cancel(t, k) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> Sa.Work.talk(u):
  match t h e:
    case Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +h e: talk.pick(Maybe.is_some(&2, Pa.Offer, Pr.Table.get(~Pa.Offer, work, k)), Pr.Talk{got, sent, lent, wait, Pr.Opens.without(open, k), Pr.Table.del(~Pa.Offer, work, k), rest, asked}, u, cl, Nil{}, h, e)

# FACT: nobody needs the call k any more
def cancel.step(+s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +k: U32, +zs: Fs.Bytes(), +at: Co.At(s, pre, 4, Rb.Name(k, zs)), +room: Gc.Le(Nat.add(By.len(Rb.Name(4, Rb.Name(k, zs))), h), Hp.Regs.lim(r)), +q: Nat, +f: Co.Fuel(s, q),
  +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +said: {Pr.Talk.cancel(t, k) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}, law_: W.Cancels()) -> Co.Step(s, p, u, By.len(Pre2(pre, 4, k)), By.len(zs), q, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})):
  +pre1 = Fs.Plus(pre, Fs.Field(4))
  +m1 = {Ev.Read.mem(4, pre, m) : T.Mem()}
  +m2 = {Ev.Read.mem(k, pre1, m1) : T.Mem()}
  +l1 = {Co.loop.read(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, 4, pre) : Lo.Loop(s, p, Lo.D{r, h, m1, new, old, ss, xs}, t, run, c, qs)}
  +l2 = {Co.loop.read(s, p, r, h, m1, new, old, ss, xs, t, run, c, qs, l1, k, pre1) : Lo.Loop(s, p, Lo.D{r, h, m2, new, old, ss, xs}, t, run, c, qs)}
  +at1 = {Et.at.next(s, pre, 4, Rb.Name(k, zs), at) : Co.At(s, pre1, k, zs)}
  +room2 = {Et.room.next(r, h, k, zs, Et.room.next(r, h, 4, Rb.Name(k, zs), room)) : Gc.Le(Nat.add(By.len(zs), h), Hp.Regs.lim(r))}
  +b = Lo.S.b(s)
  +pl = {Pl(s, r, h, new, old) : Q.Place}
  +v = {Q.Place.run(pl, q, y => Wk.Code.cancel(y), [Fs.Wd.u32(k)], m2) : Nt.Res}
  +ec = {Cs.fine.count(Lo.Env(s, r, m2, new, old, ss), Lo.fine.env(s, r, m2, new, old, ss, Co.loop.fine(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2))) : {Lo.S.c(s) == N() : Nat}}
  canceled(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2, By.len(Pre2(pre, 4, k)), By.len(zs), room2, Me.get.same(m1, 24n, Nt.Wd.num{By.len(Pre2(pre, 4, k))}), q, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs}), u, talk.cancel(t, k, u, cl, Co.loop.talk(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), said), v,
    +w => +st => +z => +ran => j => Co.command.run(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, 4, Rb.Name(k, zs), at, q, f, z, Inr{({==}, Inr{({==}, Inl{({==},
      Co.field(s, lk, p, r, h, m1, new, old, ss, xs, t, run, c, qs, l1, pre1, k, zs, at1, Nt.Ins.call{Wk.Code.cancel(b), [Rt.L(4n)], Co.Next(b)}, Rt.L(3n), q, f, Co.Ls4(s, pre, 4), {==}, {==}, z,
        ([Fs.Wd.u32(k)], (w, (st, ({==}, (ran, j([Nt.Wd.num{By.len(pre)}, Fs.Wd.u32(4), Nt.Wd.num{By.len(pre1)}, Fs.Wd.u32(k), w]))))))))})})}),
    law_(pl, place.fine(s, lk, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2), t, run, qs, m2, knows.of(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2), k, u, cl, said, Lo.S.e(s), J(s), past.of(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2), q, steps.of(s, ec, q, f)))
