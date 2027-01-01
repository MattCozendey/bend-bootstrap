# The heap of a role from one place of a run to a later one
# =========================================================
#
# What the later heap keeps: the cells, the registers but Reg.hp, and the words from the address 24 to the first cell, where a role has its
# numbers and its slots. And no place that was free gets taken away: Reg.hp only grows.

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rq
import ../../../../../Compiler/Select/proofs/walk_runs.bend as Rn
import ../closed.bend as Cl
import ../low_kept.bend as Lo
import ../low_here.bend as Lh
import ./fine.bend as Hv
import ./flat.bend as Fa

# how many words are before the first cell, from 24 on
def Count(x: Ss.Fix) -> Nat:
  Nat.sub(Rt.Layout.start(Lh.Fix.y(x)), 24n)

def Here.hp(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, r, _, _, _}:
      Gc.Regs.hp(r)

def Up(+h: Ss.Here, +i: Ss.Here) -> Data:
  Gc.Le(Here.hp(h), Here.hp(i))

def Low(+x: Ss.Fix, +h: Ss.Here, +i: Ss.Here) -> Data:
  Gc.And(Lo.Same(Count(x), Lh.Here.mem(h), Lh.Here.mem(i)), Up(h, i))

def Since(+x: Ss.Fix, +h: Ss.Here, +i: Ss.Here) -> Data:
  Hp.Ex(Nat, a => Gc.And(Ss.Here.after(a, h, i), Low(x, h, i)))

def refl(+x: Ss.Fix, +h: Ss.Here) -> Since(x, h, h):
  (0n, (Sh.after.refl(h), ({==}, K.le.refl(Here.hp(h)))))

def one(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +i: Ss.Here, after: Ss.Here.after(a, h, i), low: Low(x, h, i)) -> Since(x, h, i):
  (a, (after, low))

def join(+x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +j: Ss.Here, s: Since(x, h, i), t: Since(x, i, j)) -> Since(x, h, j):
  match s t:
    case Tuple{+a, Tuple{one, Tuple{l1, u1}}} Tuple{+b, Tuple{two, Tuple{l2, u2}}}:
      (Nat.add(a, b), (Rq.after.join(a, b, h, i, j, one, two), (Equal.trans(Lo.Ws(), Hp.Mem.words(Count(x), Lh.Here.mem(j), 24n), Hp.Mem.words(Count(x), Lh.Here.mem(i), 24n), Hp.Mem.words(Count(x), Lh.Here.mem(h), 24n), l2, l1),
        K.le.trans(Here.hp(h), Here.hp(i), Here.hp(j), u1, u2))))

# The first cell comes after them
# -------------------------------

def sub.le(+n: Nat, m: Nat, h: Gc.Le(m, n)) -> Gc.Le(Nat.add(Nat.sub(n, m), m), n):
  match n m h:
    case 0n +m0 no:
      no
    case 1n+(+n0) 0n _:
      %Equal.sym(Nat, Nat.add(n0, 0n), n0, K.add.zero(n0)) : Gc.Le(1n+_, 1n+n0)
      K.le.refl(1n+n0)
    case 1n+(+n0) 1n+(+m0) h:
      %Equal.sym(Nat, Nat.add(Nat.sub(n0, m0), 1n+m0), 1n+Nat.add(Nat.sub(n0, m0), m0), K.add.succ(Nat.sub(n0, m0), m0)) : Gc.Le(_, 1n+n0)
      sub.le(n0, m0, h)

def start.low(x: Ss.Fix, fine: Ss.Fix.fine(x)) -> Gc.Le(24n, Rt.Layout.start(Lh.Fix.y(x))):
  match x fine:
    case Ss.Fix{Rt.Layout{+start, +nursery, +spare, +slack, +pages, +grow, +input, +extra}, _, _, _, _} Tuple{Tuple{low, _}, _}:
      K.le.trans(24n, 32n, U32.to_nat(start), {==}, low)

def fits(+x: Ss.Fix, fine: Ss.Fix.fine(x)) -> Gc.Le(Nat.add(Count(x), 24n), Rt.Layout.start(Lh.Fix.y(x))):
  sub.le(Rt.Layout.start(Lh.Fix.y(x)), 24n, start.low(x, fine))

def safe(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, live: Ss.Here.live(x, h)) -> Lo.Safe(Count(x), Lh.Here.mem(h), Ss.Here.state(h)):
  Lh.safe(x, h, live, Count(x), fits(x, fine))

# all words before Reg.hp
def All(h: Ss.Here) -> Nat:
  Nat.sub(Here.hp(h), 24n)

def hp.low(x: Ss.Fix, h: Ss.Here, +fine: Ss.Fix.fine(x), +live: Ss.Here.live(x, h)) -> Gc.Le(24n, Here.hp(h)):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      K.le.trans(24n, Rt.Layout.start(y), Gc.Regs.hp(r), start.low(Ss.Fix{y, q, max, st, ps}, fine), Lh.hp.start(y, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live))))

def all.safe(x: Ss.Fix, h: Ss.Here, +fine: Ss.Fix.fine(x), +live: Ss.Here.live(x, h)) -> Lo.Safe(All(h), Lh.Here.mem(h), Ss.Here.state(h)):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next}, +g, +new, +old}:
      ((hp, ([Nt.Wd.adr{lim}, w1, w2, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], ({==},
        sub.le(hp, 24n, hp.low(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, Gc.Regs{hp, lim, w1, w2, top, full, end, next}, g, new, old}, fine, live))))), {==})

def Head.adr(ws: Lo.Ws()) -> Nat:
  match ws:
    case Con{Nt.Wd.adr{a}, _}:
      a
    case _:
      0n

def le.back(+n: Nat, m: Nat) -> Gc.Le(n, Nat.add(Nat.sub(n, m), m)):
  match n m:
    case 0n +m0:
      K.le.of_zero(Nat.add(Nat.sub(0n, m0), m0))
    case 1n+(+n0) 0n:
      %Equal.sym(Nat, Nat.add(n0, 0n), n0, K.add.zero(n0)) : Gc.Le(1n+n0, 1n+_)
      K.le.refl(1n+n0)
    case 1n+(+n0) 1n+(+m0):
      %Equal.sym(Nat, Nat.add(Nat.sub(n0, m0), 1n+m0), 1n+Nat.add(Nat.sub(n0, m0), m0), K.add.succ(Nat.sub(n0, m0), m0)) : Gc.Le(1n+n0, _)
      le.back(n0, m0)

def up.state(+h: Ss.Here, i: Ss.Here, s: Lo.Safe(All(h), Lh.Here.mem(h), Ss.Here.state(i))) -> Up(h, i):
  match i s:
    case Ss.Here{+m, Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next}, +g, _, _} Tuple{Tuple{+a, Tuple{+rest, Tuple{e, le}}}, _}:
      +gs = {[Nt.Wd.adr{hp}, Nt.Wd.adr{lim}, w1, w2, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next] : Lo.Ws()}
      %Equal.sym(Lo.Ws(), gs, Con{Nt.Wd.adr{a}, rest}, e) : Gc.Le(Here.hp(h), Head.adr(_))
      K.le.trans(Here.hp(h), Nat.add(All(h), 24n), a, le.back(Here.hp(h), 24n), le)

def of.state(+k: Nat, +m0: Lo.Ws(), i: Ss.Here, h: Lo.Safe(k, m0, Ss.Here.state(i))) -> Lo.Same(k, m0, Lh.Here.mem(i)):
  match i h:
    case Ss.Here{+m, Gc.Regs{_, _, _, _, _, _, _, _}, +g, _, _} Tuple{_, eq}:
      eq

# Runs
# ----

def zeros(n: Nat) -> Fa.Levs():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{0n, zeros(p)}

# the levels of the words of a function: none is an address
def Fun.levs(d: Maybe<&2, Nt.Fun>) -> Fa.Levs():
  match d:
    case Some{Nt.Fun{_, n, _}}:
      zeros(n)
    case None{}:
      Nil{}

def Sigs(us: Cl.Us()) -> Fa.Sigs():
  match us:
    case Nil{}:
      Nil{}
    case Con{+u, rest}:
      Con{Fa.Leveled{u, Fun.levs(Nt.Fun.find(Hv.Some.funs(), Nt.Fn.rt{u}))}, Sigs(rest)}

# but Rt.fields writes at its second word, which is so many words past the free place
def All.sigs() -> Fa.Sigs():
  Con{Fa.Leveled{Rt.Rt.fields(), [0n, 1n+Sl.Row.most(), 0n, 0n, 0n, 0n]}, Sigs(Hv.Runs())}

def program(x: Ss.Fix) -> Fa.Checks(All.sigs(), All.sigs(), Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))

def entry(d: Maybe<&2, Nt.Fun>) -> Bool:
  match d:
    case Some{Nt.Fun{_, n, c}}:
      Fa.check(c, All.sigs(), zeros(n))
    case None{}:
      True{}

def entries(us: Cl.Us(), +fs: Cl.Funs()) -> Bool:
  match us:
    case Nil{}:
      True{}
    case Con{u, rest}:
      Bool.and(entry(Nt.Fun.find(fs, Nt.Fn.rt{u})), entries(rest, fs))

def program.in(x: Ss.Fix) -> Cl.T(entries(Hv.Runs(), Ss.Fix.fs(x))):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      {==}

def entry.if(b: Bool, +v: Nat, +u: Nat, +fs: Cl.Funs(), +o: Bool, +e: {Nat.is_eq(v, u) == b : Bool}, +a: Cl.T(entry(Nt.Fun.find(fs, Nt.Fn.rt{v}))), k: Cl.T(o) -> Cl.T(entry(Nt.Fun.find(fs, Nt.Fn.rt{u}))), h: Cl.T(Bool.or(b, o))) -> Cl.T(entry(Nt.Fun.find(fs, Nt.Fn.rt{u}))):
  match b:
    case True{}:
      %K.eq.nat(v, u, e) : Cl.T(entry(Nt.Fun.find(fs, Nt.Fn.rt{_})))
      a
    case False{}:
      k(h)

def entry.at(us: Cl.Us(), +fs: Cl.Funs(), +u: Nat, +a: Cl.T(entries(us, fs)), h: Cl.T(Cl.has(us, u))) -> Cl.T(entry(Nt.Fun.find(fs, Nt.Fn.rt{u}))):
  match us:
    case Nil{}:
      K.ff(Cl.T(entry(Nt.Fun.find(fs, Nt.Fn.rt{u}))), h)
    case Con{+v, +rest}:
      +b = entry(Nt.Fun.find(fs, Nt.Fn.rt{v}))
      entry.if(Nat.is_eq(v, u), v, u, fs, Cl.has(rest, u), {==}, K.and.l(b, entries(rest, fs), a), i => entry.at(rest, fs, u, K.and.r(b, entries(rest, fs), a), i), h)

def code.if(z: Bool, +n: Nat, +m: Nat, +c: Nt.Ins, +b: Nt.Ins, +eq: {Nat.is_eq(m, n) == z : Bool}, e: {Nt.Fun.code.if(z, c) == Some{b} : Maybe<&2, Nt.Ins>}, h: Cl.T(Fa.check(c, All.sigs(), zeros(m)))) -> Cl.T(Fa.check(b, All.sigs(), zeros(n))):
  match z:
    case True{}:
      %K.some.inj(Nt.Ins, c, b, e) : Cl.T(Fa.check(_, All.sigs(), zeros(n)))
      %K.eq.nat(m, n, eq) : Cl.T(Fa.check(c, All.sigs(), zeros(_)))
      h
    case False{}:
      K.none.some(Nt.Ins, Cl.T(Fa.check(b, All.sigs(), zeros(n))), b, e)

def code.in(d: Maybe<&2, Nt.Fun>, +n: Nat, +b: Nt.Ins, e: {Nt.Fun.code(d, n) == Some{b} : Maybe<&2, Nt.Ins>}, h: Cl.T(entry(d))) -> Cl.T(Fa.check(b, All.sigs(), zeros(n))):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      code.if(Nat.is_eq(m, n), n, m, c, b, {==}, e, h)
    case None{}:
      K.none.some(Nt.Ins, Cl.T(Fa.check(b, All.sigs(), zeros(n))), b, e)

def locs.zero(+k: Nat, ws: List<&2, Nt.Wd>) -> Fa.Locs(k, zeros(List.length(&2, Nt.Wd, ws)), ws):
  match ws:
    case Nil{}:
      Unit{}
    case Con{+w, +rest}:
      (Unit{}, locs.zero(k, rest))

def runs(+k: Nat, +m0: Lo.Ws(), +x: Ss.Fix, +n: Nat, +u: Nat, +i: Cl.T(Cl.has(Hv.Runs(), u)), +ws: List<&2, Nt.Wd>, +s: Nt.State, +h: Lo.Safe(k, m0, s)) -> Lo.P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x))):
  +fs = Ss.Fix.fs(x)
  +d = Nt.Fun.find(fs, Nt.Fn.rt{u})
  +l = List.length(&2, Nt.Wd, ws)
  Lo.code(k, m0, Nt.Fun.code(d, l), c => Nt.Ins.run(n, c, ws, s, fs), +c => e =>
    Fa.goes(n, c, fs, All.sigs(), program(x), zeros(l), ws, s, k, m0, code.in(d, l, c, e, entry.at(Hv.Runs(), fs, u, program.in(x), i)), locs.zero(k, ws), h))

def next(-x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: Rn.Next(x, h, k)) -> Ss.Here.after(0n, h, k):
  (_, b) = a
  b

def helper.of(+k: Nat, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +h: Ss.Here, +safe: Lo.Safe(k, Lh.Here.mem(h), Ss.Here.state(h)), +n: Nat, +u: Nat, +has: Cl.T(Cl.has(Hv.Runs(), u)), +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here,
  e: {Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), gs) == Nt.Res.ret{w, Ss.Here.state(i)} : Nt.Res}) -> Lo.Safe(k, Lh.Here.mem(h), Ss.Here.state(i)):
  %e : Lo.P(k, Lh.Here.mem(h), _)
  %Hv.helper(gs, ag, x, n, u, ws, h, Hv.runs.in(u, has)) : Lo.P(k, Lh.Here.mem(h), _)
  runs(k, Lh.Here.mem(h), x, n, u, has, ws, Ss.Here.state(h), safe)

# FACT: a helper of the runtime
def helper(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +n: Nat, +u: Nat, +has: Cl.T(Cl.has(Hv.Runs(), u)), +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here,
  +e: {Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), gs) == Nt.Res.ret{w, Ss.Here.state(i)} : Nt.Res}) -> Low(x, h, i):
  (of.state(Count(x), Lh.Here.mem(h), i, helper.of(Count(x), gs, ag, x, h, safe(x, fine, h, live), n, u, has, ws, w, i, e)),
    up.state(h, i, helper.of(All(h), gs, ag, x, h, all.safe(x, h, fine, live), n, u, has, ws, w, i, e)))

def cell.of(+k: Nat, +h: Ss.Here, +safe: Lo.Safe(k, Lh.Here.mem(h), Ss.Here.state(h)), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here, e: {Nt.State.cell(Ss.Here.state(h), t, ws) == Nt.Made{w, Ss.Here.state(i)} : Nt.Made}) -> Lo.Safe(k, Lh.Here.mem(h), Ss.Here.state(i)):
  %e : Lo.Q(k, Lh.Here.mem(h), _)
  Lo.cell(k, Lh.Here.mem(h), Ss.Here.state(h), t, ws, safe)

# FACT: a new cell
def cell(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here, +e: {Nt.State.cell(Ss.Here.state(h), t, ws) == Nt.Made{w, Ss.Here.state(i)} : Nt.Made}) -> Low(x, h, i):
  (of.state(Count(x), Lh.Here.mem(h), i, cell.of(Count(x), h, safe(x, fine, h, live), t, ws, w, i, e)),
    up.state(h, i, cell.of(All(h), h, all.safe(x, h, fine, live), t, ws, w, i, e)))
