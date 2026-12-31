# collector: the law alloc
# ========================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_write.bend as Wr
import ./gc_cells.bend as Ce
import ./gc_fits.bend as Ft
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_funs.bend as Fu
import ./gc_major.bend as Mj
import ./gc_gather.bend as Ga
import ./gc_reserve.bend as Rs
import ./gc_steps.bend as St
import ./gc_code.bend as Co
import ./gc_collect.bend as Cl
import ./gc_bytes.bend as By
import ./gc_sim.bend as Sm
import ./gc_young.bend as Yo
import ./gc_tidy.bend as Ti
import ./gc_olds.bend as Gw
import ./gc_kept.bend as Ke
import ./gc_core.bend as Cr
import ./gc_lows.bend as Lws
import ./arr_spec.bend as A

# The word in Reg.next
# --------------------
#
# Rt.alloc puts it there again at the end, which changes nothing else.

def fit.keep(+y: Rt.Layout, r: Sp.Regs, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, -w: Nt.Wd, h: Sp.Regs.fit(y, r, new, old)) -> Sp.Regs.fit(y, Hp.Regs.keep(r, w), new, old):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} g:
      g

def end.keep(r: Sp.Regs, -w: Nt.Wd) -> {Sp.Regs.end(Hp.Regs.keep(r, w)) == Sp.Regs.end(r) : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def room.keep(r: Sp.Regs, -w: Nt.Wd, -a: Nat, h: Sp.Regs.room(r, a)) -> Sp.Regs.room(Hp.Regs.keep(r, w), a):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} g:
      g

def bounds.keep(+y: Rt.Layout, lq: Sp.Lim, r: Sp.Regs, -w: Nt.Wd, h: Sp.Lim.bounds(y, lq, r)) -> Sp.Lim.bounds(y, lq, Hp.Regs.keep(r, w)):
  match lq r h:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} _:
      Unit{}
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} g:
      g

def next.keep(r: Sp.Regs, +w: Nt.Wd) -> {[w] == [Sp.Regs.next(Hp.Regs.keep(r, w))] : List<&2, Nt.Wd>}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# how the run ends, in the words of the law
def res.keep(+y: Rt.Layout, +b: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +cs: List<&2, Sp.Spot>) ->
  {By.Last.res(y, b, w, m, r, g) == Sp.End.alloced(Sp.End.goes{[w], Hp.State.of(m, Hp.Regs.keep(By.Regs.settled(y, b, r), w), g), Hp.Regs.keep(By.Regs.settled(y, b, r), w), Nil{}, cs}, b) : Nt.Res}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# Reg.from
# --------
#
# Before the collection all cells may become young ones, and after it none may be young any
# more. The list of the cells has its mark to match.

def Staled(c: Bool, +old: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  Bool.pick(List<&2, Sp.Spot>, c, old, Yo.Plain(old))

def staled.aged(c: Bool, +old: List<&2, Sp.Spot>, +lo: Nat, +top: Nat, +f: Nat, +h: Sp.Spots.aged(old, lo, top, f)) -> Sp.Spots.aged(Staled(c, old), lo, top, Bool.pick(Nat, c, f, lo)):
  match c:
    case True{}:
      h
    case False{}:
      Yo.fit.aged(Yo.Plain(old), lo, top, Yo.plain.fit(old, lo, top, f, h))

def staled.holds(c: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +lo: Nat, +top: Nat, +f: Nat, +h: Sp.Spots.aged(old, lo, top, f), +a: Nat, hx: Sp.Holds.list(xs, m, new, old, a)) -> Sp.Holds.list(xs, m, new, Staled(c, old), a):
  match c:
    case True{}:
      hx
    case False{}:
      Yo.plain(xs, m, new, old, lo, top, Yo.plain.fit(old, lo, top, f, h), Sp.At.list{a}, hx)

def Settled(c: Bool, +top: Nat, +cs: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  Bool.pick(List<&2, Sp.Spot>, c, Yo.Plain(cs), Con{Sp.Spot{top, 0n}, Yo.Plain(cs)})

def settled.aged(c: Bool, +cs: List<&2, Sp.Spot>, +lo: Nat, +top: Nat, +f: Nat, +h: Sp.Spots.aged(cs, lo, top, f)) -> Sp.Spots.aged(Settled(c, top, cs), lo, top, Bool.pick(Nat, c, lo, top)):
  match c:
    case True{}:
      Yo.fit.aged(Yo.Plain(cs), lo, top, Yo.plain.fit(cs, lo, top, f, h))
    case False{}:
      ({==}, (K.le.refl(top), Yo.plain.fit(cs, lo, top, f, h)))

def settled.pick(c: Bool, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +lo: Nat, +top: Nat, +fit: Sp.Spots.fit(Yo.Plain(cs), lo, top), +w: Nt.Wd, hx: Sp.Holds(x, m, Nil{}, Yo.Plain(cs), w)) -> Sp.Holds(x, m, Nil{}, Settled(c, top, cs), w):
  match c:
    case True{}:
      hx
    case False{}:
      Yo.mark(x, m, Yo.Plain(cs), lo, top, fit, w, hx)

def settled.holds(c: Bool, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +lo: Nat, +top: Nat, +f: Nat, +h: Sp.Spots.aged(cs, lo, top, f), +w: Nt.Wd, hx: Sp.Holds(x, m, Nil{}, cs, w)) -> Sp.Holds(x, m, Nil{}, Settled(c, top, cs), w):
  +fit = Yo.plain.fit(cs, lo, top, f, h)
  settled.pick(c, x, m, cs, lo, top, fit, w, Yo.plain(x, m, Nil{}, cs, lo, top, fit, Sp.At.word{w}, hx))

def Regs.cells(+y: Rt.Layout, r: Sp.Regs, +cs: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  match r:
    case Sp.Regs{_, _, _, _, +top, _, _, _}:
      Settled(Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y))), top, cs)

# a room starts past all cells
def room.past(-G: Type, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +lim: Nat, e: {lim == Rt.Layout.lim(y) : Nat}, ol: Sp.Le(Rt.Layout.old(y), lim)) -> G:
  Sm.no.both(G, Rt.Layout.lim(y), Rt.Layout.old(y), Wr.lim.lt(y, fine), (%e : Sp.Le(Rt.Layout.old(y), _); ol))

def past.le(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lim: Nat, +top: Nat, +hp: Nat, o: Sp.Alt({lim == Rt.Layout.lim(y) : Nat}, Sp.Le(top, hp)), ol: Sp.Le(Rt.Layout.old(y), lim)) -> Sp.Le(top, hp):
  match o:
    case Inl{e}:
      room.past(Sp.Le(top, hp), y, fine, lim, e, ol)
    case Inr{le}:
      le

def fit.settled(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +b: Nat, r: Sp.Regs, +cs: List<&2, Sp.Spot>, f: Sp.Regs.fit(y, r, Nil{}, cs), t: Rm.Topped(y, r, cs)) -> Sp.Regs.fit(y, By.Regs.settled(y, b, r), Nil{}, Regs.cells(y, r, cs)):
  match r f t:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{Tuple{e, Tuple{fn, Tuple{ho, Tuple{_, te}}}}} Tuple{Tuple{_, Tuple{_, ages}}, _}:
      +c = Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y)))
      Inl{(e, (fn, (ho, (({==}, ({==}, settled.aged(c, cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages))), te))))}
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{Tuple{+ol, Tuple{e, Tuple{_, Tuple{x, te}}}}} Tuple{Tuple{_, Tuple{_, ages}}, o}:
      +c = Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y)))
      +s = Bool.pick(Nat, c, Rt.Layout.old(y), top)
      Inr{(ol, (e, (({==}, ({==}, Wr.aged.up(Settled(c, top, cs), Rt.Layout.old(y), top, s, hp, settled.aged(c, cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages), past.le(y, fine, lim, top, hp, o, ol)))), (x, te))))}

def holds.settled(+y: Rt.Layout, r: Sp.Regs, +cs: List<&2, Sp.Spot>, t: Rm.Topped(y, r, cs), +x: Sp.Tree, +m: List<&2, Nt.Wd>, +w: Nt.Wd, h: Sp.Holds(x, m, Nil{}, cs, w)) -> Sp.Holds(x, m, Nil{}, Regs.cells(y, r, cs), w):
  match r t:
    case Sp.Regs{_, _, +from, _, +top, _, _, _} Tuple{Tuple{_, Tuple{_, ages}}, _}:
      settled.holds(Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y))), x, m, cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages, w, h)

# the other registers stay
def end.settled(+y: Rt.Layout, +b: Nat, r: Sp.Regs) -> {Sp.Regs.end(By.Regs.settled(y, b, r)) == Sp.Regs.end(r) : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def room.settled(+y: Rt.Layout, +b: Nat, r: Sp.Regs, -a: Nat, h: Sp.Regs.room(r, a)) -> Sp.Regs.room(By.Regs.settled(y, b, r), a):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} g:
      g

def bounds.settled(+y: Rt.Layout, +b: Nat, lq: Sp.Lim, r: Sp.Regs, h: Sp.Lim.bounds(y, lq, r)) -> Sp.Lim.bounds(y, lq, By.Regs.settled(y, b, r)):
  match lq r h:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} _:
      Unit{}
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} g:
      g

# the young part and the list are in the memory
def placed.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +b: Nat, r: Sp.Regs, +cs: List<&2, Sp.Spot>, f: Sp.Regs.fit(y, r, Nil{}, cs), t: Rm.Topped(y, r, cs), +end: Nat, +ee: {Sp.Regs.end(r) == end : Nat}, +be: Sp.Le(Nat.add(Nat.add(b, b), Sp.Regs.hp(r)), end)) -> By.Placed(y, r, b, end):
  match r f t:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +next} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, te}}}}} Tuple{Tuple{ef, Tuple{_, ages}}, _}:
      ((ef, Wr.aged.from(cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages)),
        ((%ee : Sp.Le(top, _); te), K.le.trans(Nat.add(b, b), Nat.add(Nat.add(b, b), hp), end, K.le.add(Nat.add(b, b), hp), be)))
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +next} Inr{Tuple{+ol, Tuple{_, Tuple{_, Tuple{x, te}}}}} Tuple{Tuple{ef, Tuple{_, ages}}, o}:
      ((ef, Wr.aged.from(cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages)),
        (K.le.trans(top, hp, end, past.le(y, fine, lim, top, hp, o, ol), K.le.trans(hp, Nat.add(Nat.add(b, b), hp), end, L.le.up(Nat.add(b, b), hp), be)), K.le.trans(Nat.add(b, b), Nat.add(Nat.add(b, b), hp), end, K.le.add(Nat.add(b, b), hp), be)))

# the room for the bytes is in the memory
def lim.end(+a: Nat, +wb: Nat, r: Sp.Regs, +spare: Nat, +end: Nat, +room: Sp.Regs.room(r, a), +le: Sp.Le(wb, a), +most: Sp.Le(Nat.add(spare, Hp.Regs.lim(r)), end)) -> Sp.Le(Nat.add(wb, Sp.Regs.hp(r)), end):
  match r room:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} g:
      L.lin([a, wb, hp, lim, spare, end], L.P{L.V{1n}, L.V{2n}}, L.V{5n}, [L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.P{L.V{4n}, L.V{3n}}, L.V{5n}}], (g, (le, (most, Unit{}))), {==})

# Each number of steps
# --------------------

# a second call after a first one
def two.next(+p: Nat, +k1: Nat, +k2: Nat, +le: Sp.Le(k1, k2), +run: Nt.Res, +c: Nt.Res, +call: Nt.Res, +end: Nt.Res, +res: Nt.Res, h: St.Later(p, k1, run, c), g: St.Later(p, k2, call, end), goes: {call == end : Nt.Res} -> {c == res : Nt.Res},
  more: {call == Nt.Res.more{} : Nt.Res} -> {c == Nt.Res.more{} : Nt.Res}) -> St.Later(p, k2, run, res):
  match h:
    case Inl{e}:
      Cl.one.of(p, k2, run, c, call, end, res, e, g, goes, more)
    case Inr{(e, lt)}:
      Inr{(e, K.lt.le.lt(p, k1, k2, lt, le))}

# The law
# -------

def Ended(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Sp.End, e => Sigma<&1, &1, Ke.End.is(y, e, Sp.Tree.con{x, Sp.Tree.nil{}}, Sp.Alloc.words(b), lq, Hp.State.of(m, r, g), ds), u => Sigma<&1, &1, Sp.End.next(e), v =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Sp.End.alloced(e, b)))>>>

# the run up to the second call, for each number of steps
def Starts(+k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +at: Nat, +m1: List<&2, Nt.Wd>, +r1: Sp.Regs, +h: Hp.Eng) -> Type:
  @+p: Nat -> St.Later(p, 2n+k, By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, By.Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m1, r1, h), fs))

# the first call ended at the address at
def to.gather(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  +pg0: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +k: Nat, +at: Nat, +hp: Nat, +lim: Nat, +f: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +h: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat},
  +lt: Sp.Le(1n+at, end), +two: Sp.Le(2n, at), +c: Ft.Cap(Sp.Pages.most(), end), +fe: Sp.Le(f, end), +oe: Sp.Le(Rt.Layout.old(y), end), +res: {Rs.Reserve(2n+k, 1n, m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next}, h)} : Nt.Res}) ->
  St.Later(p, 2n+k, By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, By.Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]),
    Hp.State.of(Nt.Mem.put([next], m, at), Sp.Regs{hp, lim, Nt.Wd.adr{By.Stale.from(y, b, f, full)}, Nt.Wd.adr{0n}, top, full, en, next}, h), fs)):
  +s = Hp.State.of(m, r, g)
  +ls = By.Ls(b, [])
  +r1 = {Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next} : Sp.Regs}
  +r2 = {Sp.Regs{hp, lim, Nt.Wd.adr{By.Stale.from(y, b, f, full)}, Nt.Wd.adr{0n}, top, full, en, next} : Sp.Regs}
  Cl.one.of(p, 2n+k, By.Alloc(1n+p, b, s, fs), Nt.Ins.run(1n+p, By.Code.reserve(y), ls, s, fs), Rs.Reserve(p, 1n, m, r, g, fs), Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, r1, h)},
    Nt.Ins.run(1n+p, By.Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put([next], m, at), r2, h), fs), By.alloc.start(p, y, fs, Fu.alloc(y, fs, linked), b, le, small, m, r, g, Sp.Regs.end(r), En.cap.of(g, Sp.Regs.end(r), ok, pg0)),
    St.later(p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{1n}], s, fs, Nt.Wd.adr{at}, Hp.State.of(m, r1, h), res),
    x => By.alloc.goes(p, y, fs, b, m, r, g, at, hp, lim, f, to, top, full, en, next, h, end, pg, lt, two, c, fe, oe, x), x => By.alloc.more(p, y, fs, b, m, r, g, x))

# the second call ends with the word at the address to, or for want of memory
def One(+x: Sp.Tree) -> Sp.Tree:
  Sp.Tree.con{x, Sp.Tree.nil{}}

def one.same(+x: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, h: Ke.Sims(One(x), ys, ds, es)) -> Hp.Ex(Sp.Tree, x2 => {ys == One(x2) : Sp.Tree}):
  match ys h:
    case Sp.Tree.con{+x2, Sp.Tree.nil{}} _:
      (x2, {==})
    case Sp.Tree.nil{} h0:
      match h0:
    case Sp.Tree.leaf{_} h0:
      match h0:
    case Sp.Tree.cell{_, _, _} h0:
      match h0:
    case Sp.Tree.con{_, Sp.Tree.leaf{_}} Tuple{_, h0}:
      match h0:
    case Sp.Tree.con{_, Sp.Tree.con{_, _}} Tuple{_, h0}:
      match h0:
    case Sp.Tree.con{_, Sp.Tree.cell{_, _, _}} Tuple{_, h0}:
      match h0:

def one.of(-f: Nt.Wd, -max: Nat, +x: Sp.Tree, +ys: Sp.Tree, +ds: List<&2, A.Blk>, h: Ke.Flat.kept(f, max, ds, One(x), ys)) -> Hp.Ex(Sp.Tree, x2 => {ys == One(x2) : Sp.Tree}):
  (+es, (_, s)) = h
  one.same(x, ys, ds, es, s)

def ended.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +k: Nat, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +at: Nat, +m1: List<&2, Nt.Wd>, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat,
  start: Starts(k, y, fs, b, m, r, g, at, m1, r1, h), +c: Ft.Cap(Sp.Pages.most(), end), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), +ds: List<&2, A.Blk>, +fl: Lws.Low, +x2: Sp.Tree, +kp: Ke.Flat.kept(Lws.Low.flat(fl), Hp.Eng.max(g), ds, One(x), One(x2)), e: Rm.Got,
  +run: {Ti.Tidy(4n+k, at, 1n, Sp.Alloc.words(b), 0n, Hp.State.of(m1, r1, h), fs) == Rm.Got.res(e) : Nt.Res}, +got: Rm.Got.is(y, lq, fl, False{}, g, One(x2), Sp.Alloc.words(b), e)) -> Ended(y, lq, fs, m, r, g, x, b, ds):
  match e run got:
    case Rm.Got.goes{+to, +m2, +rg, +h2, +cs} +run2 Tuple{Tuple{Tuple{Tuple{lw, _}, _}, _}, Tuple{f1, Tuple{f2, Tuple{f3, Tuple{f4, Tuple{f5, Tuple{f6, Tuple{f7, Tuple{f8, Tuple{f9, Tuple{te, _}}}}}}}}}}}:
      +a = Sp.Alloc.words(b)
      +w = Nt.Mem.get(m2, to)
      +rs = By.Regs.settled(y, b, rg)
      +dc = Regs.cells(y, rg, cs)
      +rk = Hp.Regs.keep(rs, w)
      +t = Hp.State.of(m2, rk, h2)
      +en2 = Sp.Regs.end(rg)
      +c2 = En.cap.of(h2, en2, f3, f2)
      +goes = {Sp.End.goes{[w], t, rk, Nil{}, dc} : Sp.End}
      +room = lim.end(a, Nt.Byte.words(b), rg, Rt.Layout.spare(y), en2, f6, K.le.add(Nt.Byte.words(b), Nat.add(b, b)), L.snd(Sp.Le(4n, en2), Sp.Le(Hp.Regs.most(y, rg), en2), Ce.end.of(y, fine, rg, Nil{}, cs, f1)))
      +list = lim.end(a, Nat.add(b, b), rg, Rt.Layout.spare(y), en2, f6, L.le.up(Nt.Byte.words(b), Nat.add(b, b)), L.snd(Sp.Le(4n, en2), Sp.Le(Hp.Regs.most(y, rg), en2), Ce.end.of(y, fine, rg, Nil{}, cs, f1)))
      +placed = placed.of(y, fine, b, rg, cs, f1, f9, en2, {==}, list)
      (goes, ((One(x2), (({==}, (fit.keep(y, rs, Nil{}, dc, w, fit.settled(y, fine, b, rg, cs, f1, f9)), (Equal.trans(Nat, Sp.Regs.end(rk), Sp.Regs.end(rs), Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()), end.keep(rs, w), Equal.trans(Nat, Sp.Regs.end(rs), en2, Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()), end.settled(y, b, rg), f2)), En.engine.heap(h2, f3)))),
          ((holds.settled(y, rg, cs, f9, x2, m2, w, L.fst(Sp.Holds(x2, m2, Nil{}, cs, w), Unit, f5)), Unit{}), (room.keep(rs, w, a, room.settled(y, b, rg, a, f6)), (Re.max.later(g, h2, f4), ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Lws.Low.flat(fl), Lws.flat(m2, fl, lw)) : Ke.Flat.kept(_, Hp.Eng.max(g), ds, One(x), One(x2)); kp), (Cl.grants.later(y, lq, g, h2, f4, grants), bounds.keep(y, lq, rs, w, bounds.settled(y, b, lq, rg, f7))))))))),
        (next.keep(rs, w), +p => (%res.keep(y, b, w, m2, rg, h2, dc) : Sp.Runs(p, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), _);
          Cl.runs(p, 4n+k, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), By.Last.res(y, b, w, m2, rg, h2), steps,
            two.next(p, 2n+k, 4n+k, L.le.up(2n, 2n+k), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, By.Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m1, r1, h), fs), Ti.Tidy(p, at, 1n, a, 0n, Hp.State.of(m1, r1, h), fs),
              Nt.Res.ret{Nt.Wd.adr{to}, Hp.State.of(m2, rg, h2)}, By.Last.res(y, b, w, m2, rg, h2), start(p),
              St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(at, 1n, a, 0n), Hp.State.of(m1, r1, h), fs, Nt.Wd.adr{to}, Hp.State.of(m2, rg, h2), run2),
              x0 => By.found.goes(p, y, fs, b, small, end, c, at, m1, r1, h, to, m2, rg, h2, en2, f2, c2, K.le.trans(Nat.add(1n, to), Rm.Top(rg), en2, f8, te), room, Mj.fine.slack(y, fine), placed, x0), x0 => By.found.more(p, y, fs, b, small, end, c, at, m1, r1, h, x0)))
          : Sp.Runs(p, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Sp.End.alloced(goes, b))))))
    case Rm.Got.full{+m2, +rg, +h2} +run2 Tuple{gr, Tuple{no, why}}:
      +a = Sp.Alloc.words(b)
      +t = Hp.State.of(m2, rg, h2)
      (Sp.End.full{t}, (Cl.passed(y, lq, m, r, g, t, h2, Rs.eng.of(m2, rg, h2), gr, no, why), (Unit{}, +p =>
        Cl.runs(p, 4n+k, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Res.ret{Nt.Wd.none{}, t}, steps,
          two.next(p, 2n+k, 4n+k, L.le.up(2n, 2n+k), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, By.Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m1, r1, h), fs), Ti.Tidy(p, at, 1n, a, 0n, Hp.State.of(m1, r1, h), fs),
            Nt.Res.ret{Nt.Wd.none{}, t}, Nt.Res.ret{Nt.Wd.none{}, t}, start(p),
            St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(at, 1n, a, 0n), Hp.State.of(m1, r1, h), fs, Nt.Wd.none{}, t, run2),
            x0 => By.found.none(p, y, fs, b, small, end, c, at, m1, r1, h, t, x0), x0 => By.found.more(p, y, fs, b, small, end, c, at, m1, r1, h, x0))))))

def asks.one(lq: Sp.Lim, +x: Sp.Tree, +a: Nat, h: Sp.Lim.asks(lq, x, a)) -> Sp.Lim.asks(lq, One(x), a):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{+l, _} Tuple{hw, ha}:
      ((%Equal.sym(Nat, Nat.add(Sp.Tree.words(x), 0n), Sp.Tree.words(x), K.add.zero(Sp.Tree.words(x))) : Sp.Le(_, l); hw : Sp.Le(Nat.add(Sp.Tree.words(x), 0n), l)), ha)

def from.one(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +k: Nat, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +at: Nat, +m1: List<&2, Nt.Wd>, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat,
  start: Starts(k, y, fs, b, m, r, g, at, m1, r1, h), +c: Ft.Cap(Sp.Pages.most(), end), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), +gr: En.Grown(g, h), +ds: List<&2, A.Blk>,
  +e: Rm.Got, +fl: Lws.Low, +ys: Sp.Tree, +run: {Ti.Tidy(4n+k, at, 1n, Sp.Alloc.words(b), 0n, Hp.State.of(m1, r1, h), fs) == Rm.Got.res(e) : Nt.Res}, +got: Rm.Got.is(y, lq, fl, False{}, h, ys, Sp.Alloc.words(b), e), +kp: Ke.Flat.kept(Lws.Low.flat(fl), Hp.Eng.max(h), ds, One(x), ys), o: Hp.Ex(Sp.Tree, x2 => {ys == One(x2) : Sp.Tree})) -> Ended(y, lq, fs, m, r, g, x, b, ds):
  (+x2, ey0) = o
  +ey = {ey0 : {ys == One(x2) : Sp.Tree}}
  +a = Sp.Alloc.words(b)
  ended.of(y, fine, lq, fs, m, r, g, x, b, small, k, steps, at, m1, r1, h, end, start, c, grants, ds, fl, x2, (%ey : Ke.Flat.kept(Lws.Low.flat(fl), Hp.Eng.max(g), ds, One(x), _); %Re.max.later(g, h, gr) : Ke.Flat.kept(Lws.Low.flat(fl), _, ds, One(x), ys); kp), e, run,
    (%ey : Rm.Got.is(y, lq, fl, False{}, g, _, a, e); Rm.got.back(y, lq, fl, False{}, g, h, ys, a, e, gr, got)))

def from.gathered(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +k: Nat, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +at: Nat, +m1: List<&2, Nt.Wd>, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat,
  start: Starts(k, y, fs, b, m, r, g, at, m1, r1, h), +c: Ft.Cap(Sp.Pages.most(), end), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), +gr: En.Grown(g, h), +ds: List<&2, A.Blk>,
  ga: Ti.Tidied(y, 4n+k, lq, ds, h, One(x), Sp.Alloc.words(b), at, 0n, m1, r1, fs)) -> Ended(y, lq, fs, m, r, g, x, b, ds):
  (+e, (+fl, (+ys, (run, (got, (_, kp0)))))) = ga
  +kp = {kp0 : Ke.Flat.kept(Lws.Low.flat(fl), Hp.Eng.max(h), ds, One(x), ys)}
  from.one(y, fine, lq, fs, m, r, g, x, b, small, k, steps, at, m1, r1, h, end, start, c, grants, gr, ds, e, fl, ys, run, got, kp, one.of(Lws.Low.flat(fl), Hp.Eng.max(h), x, ys, ds, kp))

# Reg.from holds an address
def reserve.from(-res: Nt.Res, +at: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +h: Hp.Eng, e: {from == Nt.Wd.adr{Sp.Wd.place(from)} : Nt.Wd},
  run: {res == Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, h)} : Nt.Res}) -> {res == Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{Sp.Wd.place(from)}, to, top, full, en, next}, h)} : Nt.Res}:
  %e : {res == Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, Sp.Regs{hp, lim, _, to, top, full, en, next}, h)} : Nt.Res}
  run

def from.adr(-from: Nt.Wd, -to: Nt.Wd, -ps: List<&2, Sp.Spot>, -lo: Nat, -hi: Nat, h: Sp.Regs.aged(from, to, ps, lo, hi)) -> {from == Nt.Wd.adr{Sp.Wd.place(from)} : Nt.Wd}:
  (e, _) = h
  e

def from.reserved(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +good: Mj.Good(y, lq, fs, One(x), Sp.Alloc.words(b)), +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs),
  +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +valid: Ke.Valid(x, ds), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +k: Nat, +ok: En.Engine(g), +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))),
  +bd: Re.Bound(y, lq, g, Rs.Regs.full(r)), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), p: Rs.Pre, +pre: Rs.Pre.is(y, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  +kept: Rs.Kept(y, lq, p, 1n, m, r, g, Rs.Reserve(2n+k, 1n, m, r, g, fs))) -> Ended(y, lq, fs, m, r, g, x, b, ds):
  match r good p pre kept:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} Tuple{fine, Tuple{core, rest}} Rs.Pre{+hp, +top} Tuple{fn, Tuple{ho, Tuple{fo, Tuple{te, rt}}}} Inl{Tuple{h, Tuple{end1, Tuple{run, Tuple{pg1, Tuple{gr, Tuple{up, ge}}}}}}}:
      +a = Sp.Alloc.words(b)
      +lo = Rt.Layout.old(y)
      +r0 = {Sp.Regs{hp0, lim0, from, to, top0, full, end, next} : Sp.Regs}
      +f = Sp.Wd.place(from)
      +ages = Wr.old.aged(from, to, old, lo, top, fo)
      +keep = By.Stale.keeps(y, b, f, full)
      +m1 = Nt.Mem.put([next], m, top)
      +r1 = {Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{By.Stale.from(y, b, f, full)}, Nt.Wd.adr{0n}, 1n+top, full, end1, next} : Sp.Regs}
      +nt = K.le.trans(1n+top, Ga.Gather.arg(y, hp, 1n, top), end1, L.le.up(Nat.sub(hp, Rt.Layout.start(y)), 1n+top), ge)
      +tn = K.le.trans(top, 1n+top, end1, K.le.succ(top, top, K.le.refl(top)), nt)
      +ok1 = Re.engine.later(g, h, gr, ok)
      +c1 = En.cap.of(h, end1, ok1, pg1)
      +res = reserve.from(Rs.Reserve(2n+k, 1n, m, r0, g, fs), top, m, hp, Rt.Layout.lim(y), from, to, 1n+top, full, end1, next, h, from.adr(from, to, old, lo, top, fo), run)
      from.gathered(y, fine, lq, fs, m, r0, g, x, b, small, k, steps, top, m1, r1, h, end1,
        +p => to.gather(p, y, fs, linked, b, le, small, m, r0, g, pg, ok, k, top, hp, Rt.Layout.lim(y), f, to, 1n+top, full, end1, next, h, end1, pg1, nt, Cl.roots.two(y, fine, old, top, from, to, fo), c1, K.le.trans(f, top, end1, L.snd(Sp.Le(lo, f), Sp.Le(f, top), Wr.aged.from(old, lo, top, f, ages)), tn), K.le.trans(lo, top, end1, Wr.aged.le(old, lo, top, f, ages), tn), res),
        c1, grants, gr, ds,
        Ti.tidy.run(k, y, lq, Nt.Mem.get(m, Nt.Flat.at()), ds, fs, One(x), a, (fine, (core, rest)), top, 0n, m1, By.Stale.from(y, b, f, full), 0n, hp, full, end1, next, h, new, Staled(keep, old), pg1, ok1, Cl.much.later(g, h, k, gr, much), fn, staled.aged(keep, old, lo, top, f, ages), ho, ge, Re.bound.later(y, lq, g, h, full, gr, bd),
          Ga.rooted.later(y, lq, Nat.sub(hp, Rt.Layout.start(y)), top, full, end, end1, rt, up),
          staled.holds(keep, One(x), m1, new, old, lo, top, f, ages, top, Cl.roots.at(y, fine, m, new, old, [next], One(x), (holds, Unit{}), hp, top, fn, ho, from, to, fo)),
          Cl.roots.flat(y, fine, m, [next], old, top, from, to, fo), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), (valid, Unit{}), K.le.of_zero(full)))
    case +r0 _ _ _ Inr{Tuple{h, Tuple{t, Tuple{run, Tuple{e, Tuple{gr, Tuple{no, why}}}}}}}:
      +s = Hp.State.of(m, r0, g)
      +ls = By.Ls(b, [])
      (Sp.End.full{t}, (Cl.passed(y, lq, m, r0, g, t, h, e, gr, no, why), (Unit{}, +q =>
        Cl.runs(q, 2n+k, Hp.Eng.max(g), By.Alloc(1n+q, b, s, fs), Nt.Res.ret{Nt.Wd.none{}, t}, K.le.trans(2n+k, 4n+k, Sp.Steps(Hp.Eng.max(g)), L.le.up(2n, 2n+k), steps),
          Cl.one.of(q, 2n+k, By.Alloc(1n+q, b, s, fs), Nt.Ins.run(1n+q, By.Code.reserve(y), ls, s, fs), Rs.Reserve(q, 1n, m, r0, g, fs), Nt.Res.ret{Nt.Wd.none{}, t}, Nt.Res.ret{Nt.Wd.none{}, t},
            By.alloc.start(q, y, fs, Fu.alloc(y, fs, linked), b, le, small, m, r0, g, Sp.Regs.end(r0), En.cap.of(g, Sp.Regs.end(r0), ok, pg)), St.later(q, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{1n}], s, fs, Nt.Wd.none{}, t, run),
            x0 => By.alloc.none(q, y, fs, b, m, r0, g, t, x0), x0 => By.alloc.more(q, y, fs, b, m, r0, g, x0))))))

def ended(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +asks: Sp.Lim.asks(lq, x, Sp.Alloc.words(b)), +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +valid: Ke.Valid(x, ds), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +k: Nat, +ok: En.Engine(g), +much: Ti.Much(g, k),
  +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r), re: Rs.Reserved(y, lq, 2n+k, 1n, m, r, g, new, old, fs)) -> Ended(y, lq, fs, m, r, g, x, b, ds):
  (+p, (+pre, +kept)) = re
  from.reserved(y, lq, fs, m, r, g, x, b, le, new, old, Mj.good.of(y, lq, fs, One(x), Sp.Alloc.words(b), fine, Cr.core(y, fs, linked), Cr.few.of(lq, 1n, {==}), asks.one(lq, x, Sp.Alloc.words(b), asks), Ft.wide.up(Sp.Alloc.words(b), small)), linked, small, holds, ds, flat, valid, pg, k, ok, much, steps, Cl.bound.of(y, lq, m, r, g, fits), Cl.grants.of(y, lq, m, r, g, fits), p, pre, kept)

# k is a variable here: Bend would count its words
def ended.any(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +asks: Sp.Lim.asks(lq, x, Sp.Alloc.words(b)), +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +valid: Ke.Valid(x, ds), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +fit: Sp.Regs.fit(y, r, new, old), +fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r),
  +k: Nat, +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g)))) -> Ended(y, lq, fs, m, r, g, x, b, ds):
  ended(y, fine, lq, fs, linked, m, r, g, x, b, le, new, old, By.alloc.ask(y, fine, b, le), asks, holds, ds, flat, valid, pg, k, ok, much, steps, fits,
    Rs.reserve.run(k, y, fine, lq, fs, Cr.core(y, fs, linked), 1n, Cr.few.of(lq, 1n, {==}), m, r, g, new, old, pg, ok, Ti.enough.much(g, k, much), Cl.bound.of(y, lq, m, r, g, fits), fit, Cl.bounds.of(y, lq, m, r, g, fits)))

def ended.all(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +asks: Sp.Lim.asks(lq, x, Sp.Alloc.words(b)), +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +valid: Ke.Valid(x, ds), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +fit: Sp.Regs.fit(y, r, new, old), +fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r)) ->
  Ended(y, lq, fs, m, r, g, x, b, ds):
  ended.any(y, fine, lq, fs, linked, m, r, g, x, b, le, new, old, asks, holds, ds, flat, valid, pg, ok, fit, fits, Cl.Steps.of(g), Cl.much.of(g), Cl.steps.of(g))

# the law, for registers gs
def Law(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +x: Sp.Tree, +b: Nat, +q: Sp.Lim, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Sp.End, e => Sigma<&1, &1, Ke.End.is(y, e, One(x), Sp.Alloc.words(b), q, Nt.State{m, gs, pages, max, oks}, ds), u => Sigma<&1, &1, Sp.End.next(e), v =>
    (@+p: Nat -> Sp.Runs(p, max, By.Alloc(1n+p, b, Nt.State{m, gs, pages, max, oks}, fs), Sp.End.alloced(e, b)))>>>

def law.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  heap: Sp.Heap(y, Nt.State{m, gs, pages, max, oks}, r, new, old), +x: Sp.Tree, +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +valid: Ke.Valid(x, ds), +b: Nat, +small: Sp.Le(b, Rt.Layout.input(y)), +q: Sp.Lim, +fits: Sp.Lim.fits(y, q, Nt.State{m, gs, pages, max, oks}, r), +asks: Sp.Lim.asks(q, x, Sp.Alloc.words(b))) ->
  Law(y, fs, m, gs, pages, max, oks, x, b, q, ds):
  (+e, (+fit, (+pg, (+le, most)))) = heap
  %Equal.sym(List<&2, Nt.Wd>, gs, Sp.Regs.words(r), e) : Law(y, fs, m, _, pages, max, oks, x, b, q, ds)
  ended.all(y, fine, q, fs, linked, m, r, Hp.Eng{pages, max, oks}, x, b, small, new, old, asks, holds, ds, flat, valid, pg, (le, Ft.upto.le(max, Sp.Pages.most(), most)), fit, fits)

def Ke.alloc(y, fine, fs, linked, s, r, new, old, heap, ds, flat, x, holds, valid, b, small, q, fits, asks):
  match s heap flat holds fits:
    case Nt.State{+m, +gs, +pages, +max, +oks} +h +fl +hs +ft:
      law.of(y, fine, fs, linked, m, gs, pages, max, oks, r, new, old, h, x, hs, ds, fl, valid, b, small, q, ft, asks)
