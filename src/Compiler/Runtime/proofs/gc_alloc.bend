# collector: the law alloc
# ========================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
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
import ./arr_spec.bend as A
import ../../../Shared/proofs/split.bend as Sz
import ./gc_does.bend as Gcd
import ./gc_ops.bend as Gco
import ./gc_held.bend as Gch
import ./gc_slide.bend as Gcs
import ./gc_move.bend as Gcm
import ./gc_free.bend as Gcf
import ./terms.bend as Te

# The word in Reg.next
# --------------------
#
# Rt.alloc puts it there again at the end, which changes nothing else.

# Reg.from
# --------
#
# Before the collection all cells may become young ones, and after it none may be young any
# more. The list of the cells has its mark to match.

def Staled(c: Bool, +old: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  Bool.pick(List<&2, Sp.Spot>, c, old, Yo.Plain(old))

def Settled(c: Bool, +top: Nat, +cs: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  Bool.pick(List<&2, Sp.Spot>, c, Yo.Plain(cs), Con{Sp.Spot{top, 0n}, Yo.Plain(cs)})

def settled.aged(c: Bool, +cs: List<&2, Sp.Spot>, +lo: Nat, +top: Nat, +f: Nat, +h: Sp.Spots.aged(cs, lo, top, f)) -> Sp.Spots.aged(Settled(c, top, cs), lo, top, Bool.pick(Nat, c, lo, top)):
  match c:
    case True{}:
      Yo.fit.aged(Yo.Plain(cs), lo, top, Yo.plain.fit(cs, lo, top, f, h))
    case False{}:
      ({==}, (K.le.refl(top), Yo.plain.fit(cs, lo, top, f, h)))

def Regs.cells(+y: Rt.Layout, r: Sp.Regs, +cs: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  match r:
    case Sp.Regs{_, _, _, _, +top, _, _, _}:
      Settled(Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y))), top, cs)

def past.le(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lim: Nat, +top: Nat, +hp: Nat, o: Sp.Alt({lim == Rt.Layout.lim(y) : Nat}, Sp.Le(top, hp)), ol: Sp.Le(Rt.Layout.old(y), lim)) -> Sp.Le(top, hp):
  match o:
    case Inl{e}:
      Sm.no.both(Sp.Le(top, hp), Rt.Layout.lim(y), Rt.Layout.old(y), Wr.lim.lt(y, fine), (%e : Sp.Le(Rt.Layout.old(y), _); ol))
    case Inr{le}:
      le

def fit.settled(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +b: Nat, r: Sp.Regs, +cs: List<&2, Sp.Spot>, f: Sp.Regs.fit(y, r, Nil{}, cs), t: Rm.Topped(y, r, cs)) -> Sp.Regs.fit(y, By.Regs.settled(y, b, r), Nil{}, Regs.cells(y, r, cs)):
  match r f t:
    case Sp.Regs{_, _, +from, _, +top, _, _, _} Inl{Tuple{e, Tuple{fn, Tuple{ho, Tuple{_, te}}}}} Tuple{Tuple{_, Tuple{_, ages}}, _}:
      +c = Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y)))
      Inl{(e, (fn, (ho, (({==}, ({==}, settled.aged(c, cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages))), te))))}
    case Sp.Regs{+hp, +lim, +from, _, +top, _, _, _} Inr{Tuple{+ol, Tuple{e, Tuple{_, Tuple{x, te}}}}} Tuple{Tuple{_, Tuple{_, ages}}, o}:
      +c = Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y)))
      +s = Bool.pick(Nat, c, Rt.Layout.old(y), top)
      Inr{(ol, (e, (({==}, ({==}, Wr.aged.up(Settled(c, top, cs), Rt.Layout.old(y), top, s, hp, settled.aged(c, cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages), past.le(y, fine, lim, top, hp, o, ol)))), (x, te))))}

# the young part and the list are in the memory
def placed.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +b: Nat, r: Sp.Regs, +cs: List<&2, Sp.Spot>, f: Sp.Regs.fit(y, r, Nil{}, cs), t: Rm.Topped(y, r, cs), +end: Nat, +ee: {Sp.Regs.end(r) == end : Nat}, +be: Sp.Le(Nat.add(Nat.add(b, b), Sp.Regs.hp(r)), end)) -> By.Placed(y, r, b, end):
  match r f t:
    case Sp.Regs{+hp, _, +from, _, +top, _, _, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, te}}}}} Tuple{Tuple{ef, Tuple{_, ages}}, _}:
      ((ef, Wr.aged.from(cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages)),
        ((%ee : Sp.Le(top, _); te), K.le.trans(Nat.add(b, b), Nat.add(Nat.add(b, b), hp), end, K.le.add(Nat.add(b, b), hp), be)))
    case Sp.Regs{+hp, +lim, +from, _, +top, _, _, _} Inr{Tuple{+ol, Tuple{_, Tuple{_, Tuple{_, _}}}}} Tuple{Tuple{ef, Tuple{_, ages}}, o}:
      ((ef, Wr.aged.from(cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages)),
        (K.le.trans(top, hp, end, past.le(y, fine, lim, top, hp, o, ol), K.le.trans(hp, Nat.add(Nat.add(b, b), hp), end, L.le.up(Nat.add(b, b), hp), be)), K.le.trans(Nat.add(b, b), Nat.add(Nat.add(b, b), hp), end, K.le.add(Nat.add(b, b), hp), be)))

# the room for the bytes is in the memory
def lim.end(+a: Nat, +wb: Nat, r: Sp.Regs, +spare: Nat, +end: Nat, +room: Sp.Regs.room(r, a), +le: Sp.Le(wb, a), +most: Sp.Le(Nat.add(spare, Hp.Regs.lim(r)), end)) -> Sp.Le(Nat.add(wb, Sp.Regs.hp(r)), end):
  match r room:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} g:
      L.le([a, wb, hp, lim, spare, end], [L.f.P16(), L.F{L.V{1n}, L.V{0n}}, L.F{L.P{L.V{4n}, L.V{3n}}, L.V{5n}}], L.P{L.V{1n}, L.V{2n}}, L.V{5n}, (g, (le, (most, {==}))))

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

def from.gathered(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +k: Nat, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +at: Nat, +m1: List<&2, Nt.Wd>, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat,
  start: Starts(k, y, fs, b, m, r, g, at, m1, r1, h), +c: Ft.Cap(Sp.Pages.most(), end), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), +gr: En.Grown(g, h), +ds: List<&2, A.Blk>,
  ga: Ti.Tidied(y, 4n+k, lq, ds, h, One(x), Sp.Alloc.words(b), at, 0n, m1, r1, fs)) -> Ended(y, lq, fs, m, r, g, x, b, ds):
  (+e, (+fl, (+ys, (run, (got, kp0))))) = ga
  +t6 = By.Code.last(y)
  +t5 = By.Ls(b, [Nt.Wd.adr{at}])
  +t1 = Hp.State.of(m1, r1, h)
  +kp = {kp0 : Ke.Flat.kept(fl, Hp.Eng.max(h), ds, One(x), ys)}
  {\{Tuple: +x2 => ey0 => (+ey = {ey0 : {ys == One(x2) : Sp.Tree}}; +a = Sp.Alloc.words(b); {\{Rm.Got.goes: +to => +m2 => +rg => +h2 => +cs => run2 => (+t10 = Hp.State.of(m2, rg, h2); (+t7 = Nt.Mem.get(m2, to); (+t4 = By.Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}]); \{Tuple: fm => \{Tuple: f1 => \{Tuple: f2 => \{Tuple: f3 => \{Tuple: f4 => \{Tuple: +f5 => \{Tuple: f6 => \{Tuple: f7 => \{Tuple: f8 => \{Tuple: f9 => _ => (+a2 = Sp.Alloc.words(b); +w = t7; +rs = By.Regs.settled(y, b, rg); +dc = Regs.cells(y, rg, cs); +rk = Hp.Regs.keep(rs, w); +t = Hp.State.of(m2, rk, h2); +en2 = Sp.Regs.end(rg); +c2 = En.cap.of(h2, en2, f3, f2); +goes = {Sp.End.goes{[w], t, rk, Nil{}, dc} : Sp.End}; +room = lim.end(a2, Nt.Byte.words(b), rg, Rt.Layout.spare(y), en2, f6, K.le.add(Nt.Byte.words(b), Nat.add(b, b)), K.p2.snd(Sp.Le(4n, en2), Sp.Le(Hp.Regs.most(y, rg), en2), Ce.end.of(y, fine, rg, Nil{}, cs, f1))); +list = lim.end(a2, Nat.add(b, b), rg, Rt.Layout.spare(y), en2, f6, L.le.up(Nt.Byte.words(b), Nat.add(b, b)), K.p2.snd(Sp.Le(4n, en2), Sp.Le(Hp.Regs.most(y, rg), en2), Ce.end.of(y, fine, rg, Nil{}, cs, f1))); +placed = placed.of(y, fine, b, rg, cs, f1, f9, en2, {==}, list); (goes, ((One(x2), (({==}, ({\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => g2 => g2; \{}} : @r2: Sp.Regs -> @h3: Sp.Regs.fit(y, r2, Nil{}, dc) -> Sp.Regs.fit(y, Hp.Regs.keep(r2, w), Nil{}, dc)}(rs, fit.settled(y, fine, b, rg, cs, f1, f9)), (Equal.trans(Nat, Sp.Regs.end(rk), Sp.Regs.end(rs), Hp.mul.words(h2), {\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @r3: Sp.Regs -> {Sp.Regs.end(Hp.Regs.keep(r3, w)) == Sp.Regs.end(r3) : Nat}}(rs), (%f2 : {Sp.Regs.end(rs) == _ : Nat}; {\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @r9: Sp.Regs -> {Sp.Regs.end(By.Regs.settled(y, b, r9)) == Sp.Regs.end(r9) : Nat}}(rg))), En.engine.heap(h2, f3)))), (({\{Sp.Regs: _ => _ => from => _ => +top => _ => _ => _ => \{Tuple: \{Tuple: _ => \{Tuple: _ => ages => _ => (+fit = Yo.plain.fit(cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages); Sz.bool(Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y))), c22 => Sp.Holds(x2, m2, Nil{}, Settled(c22, top, cs), w), Yo.plain(x2, m2, Nil{}, cs, Rt.Layout.old(y), top, fit, Sp.At.word{w}, K.p2.fst(Sp.Holds(x2, m2, Nil{}, cs, w), Unit, f5)), Yo.mark(x2, m2, Yo.Plain(cs), Rt.Layout.old(y), top, fit, w, Yo.plain(x2, m2, Nil{}, cs, Rt.Layout.old(y), top, fit, Sp.At.word{w}, K.p2.fst(Sp.Holds(x2, m2, Nil{}, cs, w), Unit, f5))))); \{}}; \{}}; \{}}; \{}} : @r8: Sp.Regs -> @t2: Rm.Topped(y, r8, cs) -> Sp.Holds(x2, m2, Nil{}, Regs.cells(y, r8, cs), w)}(rg, f9), Unit{}), ({\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => g3 => g3; \{}} : @r4: Sp.Regs -> @h4: Sp.Regs.room(r4, a2) -> Sp.Regs.room(Hp.Regs.keep(r4, w), a2)}(rs, {\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => g5 => g5; \{}} : @r10: Sp.Regs -> @h6: Sp.Regs.room(r10, a2) -> Sp.Regs.room(By.Regs.settled(y, b, r10), a2)}(rg, f6)), (Re.max.later(g, h2, f4), ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), fl, fm) : Ke.Flat.kept(_, Hp.Eng.max(g), ds, One(x), One(x2)); (%ey : Ke.Flat.kept(fl, Hp.Eng.max(g), ds, One(x), _); %Re.max.later(g, h, gr) : Ke.Flat.kept(fl, _, ds, One(x), ys); kp)), (Cl.grants.later(y, lq, g, h2, f4, grants), {\{Sp.Lim.none: \{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => _ => Unit{}; \{}}; \{Sp.Lim.most: _ => _ => \{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => g4 => g4; \{}}; \{}}} : @lq2: Sp.Lim -> @r5: Sp.Regs -> @h5: Sp.Lim.bounds(y, lq2, r5) -> Sp.Lim.bounds(y, lq2, Hp.Regs.keep(r5, w))}(lq, rs, {\{Sp.Lim.none: \{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => _ => Unit{}; \{}}; \{Sp.Lim.most: _ => _ => \{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => g6 => g6; \{}}; \{}}} : @lq3: Sp.Lim -> @r11: Sp.Regs -> @h7: Sp.Lim.bounds(y, lq3, r11) -> Sp.Lim.bounds(y, lq3, By.Regs.settled(y, b, r11))}(lq, rg, f7))))))))), ({\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @r6: Sp.Regs -> {[w] == [Sp.Regs.next(Hp.Regs.keep(r6, w))] : List<&2, Nt.Wd>}}(rs), +p => (+t8 = Nt.Ins.run(1n+p, By.Code.gather(y), t5, t1, fs); (+t3 = By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs); (%{\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @r7: Sp.Regs -> {By.Last.res(y, b, w, m2, r7, h2) == Sp.End.alloced(Sp.End.goes{[w], Hp.State.of(m2, Hp.Regs.keep(By.Regs.settled(y, b, r7), w), h2), Hp.Regs.keep(By.Regs.settled(y, b, r7), w), Nil{}, dc}, b) : Nt.Res}}(rg) : Sp.Runs(p, Hp.Eng.max(g), t3, _); Cl.runs(p, 4n+k, Hp.Eng.max(g), t3, By.Last.res(y, b, w, m2, rg, h2), steps, two.next(p, 2n+k, 4n+k, L.le.up(2n, 2n+k), t3, t8, Ti.Tidy(p, at, 1n, a2, 0n, t1, fs), Nt.Res.ret{Nt.Wd.adr{to}, t10}, By.Last.res(y, b, w, m2, rg, h2), start(p), St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(at, 1n, a2, 0n), t1, fs, Nt.Wd.adr{to}, t10, run2), x0 => (+ls = t4; +t = t10; +res = By.Last.res(y, b, t7, m2, rg, h2); %Equal.trans(Nt.Res, Nt.Ins.run(1n+p, By.Code.found(y), ls, t, fs), Nt.Ins.run(1n+p, t6, ls, t, fs), res, Co.adr.goes(p, ls, 3n, Nt.Wd.none{}, t6, m2, rg, h2, fs, to, {==}), {\{Sp.Regs: +hp => lim => +from => too => +top => full => en => next => room2 => \{Tuple: \{Tuple: ef => \{Tuple: ol => +ft => \{Tuple: +te => +be => (+f = Sp.Wd.place(from); +u = By.Listed(b, f, top); +ue = L.le([Nat.add(b, b), Nat.sub(top, f), en2], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{2n}}, (be, (K.le.trans(Nat.sub(top, f), top, en2, Gcs.sub.le(top, f, ft), te), {==}))); +r0 = {Sp.Regs{hp, lim, from, too, top, full, en, next} : Sp.Regs}; +w = t7; +wb = Nt.Byte.words(b); +o = Rt.Layout.old(y); Gcd.does.ok(t6, p, t4, Hp.State.of(m2, r0, h2), fs, By.Last.res(y, b, w, m2, r0, h2), (Nt.Wd.num{u}, ((+f22 = Sp.Wd.place(from); +u2 = Nat.sub(top, f22); +ue2 = K.le.trans(u2, top, en2, Gcs.sub.le(top, f22, ft), te); +p2 = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, from); +q = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{b}, Nt.Wd.num{b}); +ep = {(%Equal.sym(Nt.Wd, from, Nt.Wd.adr{f22}, ef) : {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, _) == Some{Nt.Wd.num{u2}} : Maybe<&2, Nt.Wd>}; Gco.span(top, f22, ft, Ft.below(u2, en2, c2, ue2))) : {p2 == Some{Nt.Wd.num{u2}} : Maybe<&2, Nt.Wd>}}; +eq = {Gco.add(b, b, Ft.below(Nat.add(b, b), en2, c2, be)) : {q == Some{Nt.Wd.num{Nat.add(b, b)}} : Maybe<&2, Nt.Wd>}}; %Equal.sym(Maybe<&2, Nt.Wd>, q, Some{Nt.Wd.num{Nat.add(b, b)}}, eq) : {Nt.Exp.op.run(Nt.Op.add{}, p2, _) == Some{Nt.Wd.num{By.Listed(b, f22, top)}} : Maybe<&2, Nt.Wd>}; Gcm.with(Nt.Op.add{}, p2, Nt.Wd.num{u2}, Nt.Wd.num{Nat.add(b, b)}, Some{Nt.Wd.num{By.Listed(b, f22, top)}}, ep, Gco.add(u2, Nat.add(b, b), Ft.near(Nat.add(Nat.add(b, b), u2), en2, c2, Mj.low.two(Nat.add(b, b), u2, en2, U32.to_nat(Sp.Ask.most()), be, ue2))))), (Nt.Wd.adr{Mj.Wider(y, top, u)}, (Mj.wider.exp(y, top, u, en2, c2, Mj.fine.slack(y, fine), ue, te, K.le.trans(Rt.Layout.old(y), f, top, ol, ft)), (Nt.Wd.adr{By.Settled.from(y, top)}, (Gcf.pick.run(Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), o)), o, top), (w, (Gco.load(m2, Hp.Eng.pages(h2), en2, to, 0n, f2, f8), (Nt.Wd.adr{hp}, ({==}, (Nt.Wd.adr{Nat.add(wb, hp)}, (Gco.plus(hp, wb, Ft.below(Nat.add(wb, hp), en2, c2, room2)), (Nt.Wd.adr{hp}, ({==}, {==})))))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @r3: Sp.Regs -> @+room2: Sp.Le(Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r3)), en2) -> @+placed2: By.Placed(y, r3, b, en2) -> {Nt.Ins.run(1n+p, t6, t4, Hp.State.of(m2, r3, h2), fs) == By.Last.res(y, b, t7, m2, r3, h2) : Nt.Res}}(rg, room, placed)) : {t8 == _ : Nt.Res}; By.found.step(p, y, fs, b, small, end, c, at, m1, r1, h, Nt.Wd.adr{to}, t, x0)), x0 => By.found.more(p, y, fs, b, small, end, c, at, m1, r1, h, x0))) : Sp.Runs(p, Hp.Eng.max(g), t3, Sp.End.alloced(goes, b))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}))); \{Rm.Got.full: +m2 => +rg => +h2 => run2 => \{Tuple: gr2 => \{Tuple: no => why => (+a2 = Sp.Alloc.words(b); +t = Hp.State.of(m2, rg, h2); +t12: Nt.Res = Nt.Res.ret{Nt.Wd.none{}, t}; (Sp.End.full{t}, (Cl.passed(y, lq, m, r, g, t, h2, Rs.eng.of(m2, rg, h2), gr2, no, why), (Unit{}, +p => (+t11 = By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs); (+t9 = Nt.Ins.run(1n+p, By.Code.gather(y), t5, t1, fs); Cl.runs(p, 4n+k, Hp.Eng.max(g), t11, t12, steps, two.next(p, 2n+k, 4n+k, L.le.up(2n, 2n+k), t11, t9, Ti.Tidy(p, at, 1n, a2, 0n, t1, fs), t12, t12, start(p), St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(at, 1n, a2, 0n), t1, fs, Nt.Wd.none{}, t, run2), x0 => (+ls = By.Ls(b, [Nt.Wd.adr{at}, Nt.Wd.none{}]); %Co.none.ends(p, ls, 3n, Nt.Wd.none{}, t6, t, fs, {==}) : {t9 == _ : Nt.Res}; By.found.step(p, y, fs, b, small, end, c, at, m1, r1, h, Nt.Wd.none{}, t, x0)), x0 => By.found.more(p, y, fs, b, small, end, c, at, m1, r1, h, x0))))))))); \{}}; \{}}; \{}}} : @e2: Rm.Got -> @+run3: {Ti.Tidy(4n+k, at, 1n, Sp.Alloc.words(b), 0n, t1, fs) == Rm.Got.res(e2) : Nt.Res} -> @+got2: Rm.Got.is(y, lq, fl, False{}, g, One(x2), Sp.Alloc.words(b), e2) -> Ended(y, lq, fs, m, r, g, x, b, ds)}(e, run, (%ey : Rm.Got.is(y, lq, fl, False{}, g, _, a, e); Rm.got.back(y, lq, fl, False{}, g, h, ys, a, e, gr, got)))); \{}} : @o2: Hp.Ex(Sp.Tree, x22 => {ys == One(x22) : Sp.Tree}) -> Ended(y, lq, fs, m, r, g, x, b, ds)}(one.of(fl, Hp.Eng.max(h), x, ys, ds, kp))

def from.reserved(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +good: Mj.Good(y, lq, fs, One(x), Sp.Alloc.words(b)),
  +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +valid: Ke.Valid(x, ds), +pg: {Sp.Regs.end(r) == Hp.mul.words(g) : Nat}, +k: Nat, +ok: En.Engine(g), +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))),
  +bd: Re.Bound(y, lq, g, Rs.Regs.full(r)), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), p: Rs.Pre, +pre: Rs.Pre.is(y, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  +kept: Rs.Kept(y, lq, p, 1n, m, r, g, Rs.Reserve(2n+k, 1n, m, r, g, fs))) -> Ended(y, lq, fs, m, r, g, x, b, ds):
  match r good p pre kept:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} Tuple{+fine, Tuple{linked, rest}} Rs.Pre{+hp, +top} Tuple{+fn, Tuple{+ho, Tuple{+fo, Tuple{_, rt}}}} Inl{Tuple{+h, Tuple{+end1, Tuple{run, Tuple{pg1, Tuple{gr, Tuple{up, ge}}}}}}}:
      +t11 = By.Code.gather(y)
      +t10 = Nt.Mem.put([next], m, top)
      +t9: Nt.Wd = Nt.Wd.adr{top}
      -t6 = By.Code.staled(y)
      +t5 = Cl.roots.at(y, fine, m, new, old, [next], One(x), (holds, Unit{}), hp, top, fn, ho, from, to, fo)
      +t4 = By.Ls(b, [t9])
      +a = Sp.Alloc.words(b)
      +lo = Rt.Layout.old(y)
      +r0 = {r : Sp.Regs}
      +t12 = Hp.State.of(m, r0, g)
      +f = Sp.Wd.place(from)
      +t8: Nt.Wd = Nt.Wd.adr{By.Stale.from(y, b, f, full)}
      +t3: Sp.Regs = Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{f}, to, 1n+top, full, end1, next}
      +t1: Sp.Regs = Sp.Regs{hp, Rt.Layout.lim(y), t8, Nt.Wd.adr{0n}, 1n+top, full, end1, next}
      +ages = Wr.old.aged(from, to, old, lo, top, fo)
      +keep = By.Stale.keeps(y, b, f, full)
      +m1 = t10
      +r1 = {t1 : Sp.Regs}
      +nt = K.le.trans(1n+top, Ga.Gather.arg(y, hp, 1n, top), end1, L.le.up(Nat.sub(hp, Rt.Layout.start(y)), 1n+top), ge)
      +tn = K.trans.succ(top, end1, nt)
      +ok1 = Re.engine.later(g, h, gr, ok)
      +c1 = En.cap.of(h, end1, ok1, pg1)
      +res = {(%{\{Tuple: e2 => _ => e2; \{}} : @h2: Sp.Regs.aged(from, to, old, lo, top) -> {from == Nt.Wd.adr{Sp.Wd.place(from)} : Nt.Wd}}(fo) : {Rs.Reserve(2n+k, 1n, m, r0, g, fs) == Nt.Res.ret{t9, Hp.State.of(m, Sp.Regs{hp, Rt.Layout.lim(y), _, to, 1n+top, full, end1, next}, h)} : Nt.Res}; run) : {Rs.Reserve(2n+k, 1n, m, r0, g, fs) == Nt.Res.ret{t9, Hp.State.of(m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{Sp.Wd.place(from)}, to, 1n+top, full, end1, next}, h)} : Nt.Res}}
      from.gathered(y, fine, lq, fs, m, r0, g, x, b, small, k, steps, top, m1, r1, h, end1,
        +p => (-t7 = Nt.Ins.run(1n+p, By.Code.reserve(y), By.Ls(b, []), t12, fs); (+s2 = t12; +ls2 = By.Ls(b, []); +r12 = {t3 : Sp.Regs}; +r2 = {t1 : Sp.Regs}; Cl.one.of(p, 2n+k, By.Alloc(1n+p, b, s2, fs), Nt.Ins.run(1n+p, By.Code.reserve(y), ls2, s2, fs), Rs.Reserve(p, 1n, m, r0, g, fs), Nt.Res.ret{t9, Hp.State.of(m, r12, h)}, Nt.Ins.run(1n+p, t11, t4, Hp.State.of(t10, r2, h), fs), By.alloc.start(p, y, fs, Fu.alloc(y, fs, linked), b, le, small, m, r0, g, Sp.Regs.end(r0), En.cap.of(g, Sp.Regs.end(r0), ok, pg)), St.later(p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{1n}], s2, fs, t9, Hp.State.of(m, r12, h), res), x2 => (+ls = t4; +r1 = {t3 : Sp.Regs}; +m1 = t10; +res = Nt.Ins.run(1n+p, t11, ls, Hp.State.of(m1, t1, h), fs); +t = Hp.State.of(m, r1, h); %Equal.trans(Nt.Res, Nt.Ins.run(1n+p, By.Code.stored(y), ls, t, fs), Nt.Ins.run(1n+p, t6, ls, Hp.State.of(m1, r1, h), fs), res, {\{Sp.Regs: hp2 => lim2 => from2 => to2 => top2 => full2 => en2 => +next2 => (+r02 = {Sp.Regs{hp2, lim2, from2, to2, top2, full2, en2, next2} : Sp.Regs}; +ls2 = t4; +t2 = Hp.State.of(Nt.Wds.set(m, top, next2), r02, h); Gcd.adr.to(Some{top}, top, a => Nt.Res.word(Some{next2}, w => Nt.Res.state(Nt.State.store(Hp.State.of(m, r02, h), a, w), s2 => Nt.Ins.run(1n+p, t6, ls2, s2, fs))), Nt.Ins.run(1n+p, t6, ls2, t2, fs), {==}, Gcd.state.to(Nt.State.store(Hp.State.of(m, r02, h), top, next2), t2, s2 => Nt.Ins.run(1n+p, t6, ls2, s2, fs), Nt.Ins.run(1n+p, t6, ls2, t2, fs), Gco.store(m, r02, h, end1, top, next2, pg1, nt, Cl.roots.two(y, fine, old, top, from, to, fo)), {==}))); \{}} : @r12: Sp.Regs -> {Nt.Ins.run(1n+p, By.Code.stored(y), t4, Hp.State.of(m, r12, h), fs) == Nt.Ins.run(1n+p, t6, t4, Hp.State.of(Nt.Mem.put([Sp.Regs.next(r12)], m, top), r12, h), fs) : Nt.Res}}(r1), (+ls3 = t4; +b2 = By.Stale.from(y, b, f, full); +d = {Nt.Ins.set{Nt.Reg.to(), Rt.A(0n), t11} : Nt.Ins}; +s1 = Hp.State.of(m1, t3, h); +s22 = Hp.State.of(m1, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b2}, to, 1n+top, full, end1, next}, h); +s3 = Hp.State.of(m1, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b2}, Nt.Wd.adr{0n}, 1n+top, full, end1, next}, h); (%By.set.step(p, Nt.Reg.to(), Rt.A(0n), t11, ls3, s22, fs, Nt.Wd.adr{0n}, {==}) : {Nt.Ins.run(1n+p, t6, ls3, s1, fs) == _ : Nt.Res}; By.set.step(p, Nt.Reg.from(), Rt.Exp.stale(y, Rt.L(0n)), d, ls3, s1, fs, Nt.Wd.adr{b2}, (+e = Nat.is_eq(b, 0n); +hf = By.Stale.half(y, f); +o = Rt.Layout.old(y); %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Exp.op.run(Nt.Op.half{}, Nt.Exp.op.run(Nt.Op.add{}, Te.run.span2(f), Some{Nt.Wd.num{Rt.Layout.old(y)}}), Some{Gch.any()})), Some{Nt.Wd.adr{hf}}, (+o2 = Rt.Layout.old(y); +z = Nat.sub(f, 0n); +ze = K.le.trans(z, f, end1, Gcs.sub.le(f, 0n, K.le.of_zero(f)), K.le.trans(f, top, end1, K.p2.snd(Sp.Le(lo, f), Sp.Le(f, top), Wr.aged.from(old, lo, top, f, ages)), tn)); +x = Nat.add(o2, z); +hx = Mj.low.two(o2, z, end1, U32.to_nat(Sp.Ask.most()), K.le.trans(lo, top, end1, Wr.aged.le(old, lo, top, f, ages), tn), ze); +w2 = {Nat.add(U32.to_nat(Sp.Ask.most()), Nat.add(end1, end1)) : Nat}; +p1 = Te.run.span2(f); +p2 = Nt.Exp.op.run(Nt.Op.add{}, p1, Some{Nt.Wd.num{o2}}); +p3 = Nt.Exp.op.run(Nt.Op.half{}, p2, Some{Gch.any()}); Gcm.with.at(Nt.Op.plus{}, p3, Nt.Wd.adr{0n}, Nt.Wd.num{Nt.Nat.half(x)}, Some{Nt.Wd.adr{By.Stale.half(y, f)}}, Gcm.with(Nt.Op.half{}, p2, Nt.Wd.num{x}, Gch.any(), Some{Nt.Wd.num{Nt.Nat.half(x)}}, Gcm.with(Nt.Op.add{}, p1, Nt.Wd.num{z}, Nt.Wd.num{o2}, Some{Nt.Wd.num{x}}, Gco.span(f, 0n, K.le.of_zero(f), Ft.below(z, end1, c1, ze)), Gco.add(z, o2, Ft.near(x, end1, c1, hx))), Gco.half(x, Gch.any(), Ft.near(Nt.Nat.half(x), end1, c1, By.half.sum(x, w2, hx)))), Gco.plus(0n, Nt.Nat.half(x), Ft.near(Nat.add(Nt.Nat.half(x), 0n), end1, c1, (%Equal.sym(Nat, Nat.add(Nt.Nat.half(x), 0n), Nt.Nat.half(x), K.add.zero(Nt.Nat.half(x))) : Sp.Le(_, w2); By.half.sum(x, w2, hx))))))) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.if.run(Some{e}, Some{Nt.Wd.adr{f}}, _), Some{Nt.Wd.adr{full}}), Some{Nt.Wd.adr{f}}, Some{Nt.Wd.adr{o}}) == Some{t8} : Maybe<&2, Nt.Wd>}; %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.if.run(Some{e}, Some{Nt.Wd.adr{f}}, Some{Nt.Wd.adr{hf}}), Some{Nt.Wd.adr{Bool.pick(Nat, e, f, hf)}}, Gcf.pick.run(e, f, hf)) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.adr{full}}), Some{Nt.Wd.adr{f}}, Some{Nt.Wd.adr{o}}) == Some{t8} : Maybe<&2, Nt.Wd>}; Gcf.pick.run(By.Stale.keeps(y, b, f, full), f, o)))))) : {t7 == _ : Nt.Res}; %Co.adr.goes(p, ls, 2n, Nt.Wd.none{}, By.Code.stored(y), m, r1, h, fs, top, {==}) : {t7 == _ : Nt.Res}; St.call.step(p, Rt.Rt.reserve(), [Rt.N(1n)], By.Code.saved(y), By.Ls(b, []), t12, fs, [Nt.Wd.num{1n}], t9, t, {==}, x2)), x2 => By.alloc.more(p, y, fs, b, m, r0, g, x2)))),
        c1, grants, gr, ds,
        Ti.tidy.run(k, y, lq, Nt.Mem.get(m, Nt.Flat.at()), ds, fs, One(x), a, (fine, (linked, rest)), top, 0n, m1, By.Stale.from(y, b, f, full), 0n, hp, full, end1, next, h, new, Staled(keep, old), pg1, ok1, Cl.much.later(g, h, k, gr, much), fn, Sz.bool(keep, c => Sp.Spots.aged(Staled(c, old), lo, top, Bool.pick(Nat, c, f, lo)), ages, Yo.fit.aged(Yo.Plain(old), lo, top, Yo.plain.fit(old, lo, top, f, ages))), ho, ge, Re.bound.later(y, lq, g, h, full, gr, bd),
          Ga.rooted.later(y, lq, Nat.sub(hp, Rt.Layout.start(y)), top, full, end, end1, rt, up),
          Sz.bool(keep, c2 => Sp.Holds.list(One(x), m1, new, Staled(c2, old), top), t5, Yo.plain(One(x), m1, new, old, lo, top, Yo.plain.fit(old, lo, top, f, ages), Sp.At.list{top}, t5)),
          Cl.roots.flat(y, fine, m, [next], old, top, from, to, fo), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), (valid, Unit{}), K.le.of_zero(full)))
    case +r0 Tuple{_, Tuple{linked, _}} _ _ Inr{Tuple{h, Tuple{t, Tuple{run, Tuple{e, Tuple{gr, Tuple{no, why}}}}}}}:
      +s = Hp.State.of(m, r0, g)
      +ls = By.Ls(b, [])
      (Sp.End.full{t}, (Cl.passed(y, lq, m, r0, g, t, h, e, gr, no, why), (Unit{}, +q =>
        Cl.runs(q, 2n+k, Hp.Eng.max(g), By.Alloc(1n+q, b, s, fs), Nt.Res.ret{Nt.Wd.none{}, t}, K.le.trans(2n+k, 4n+k, Sp.Steps(Hp.Eng.max(g)), L.le.up(2n, 2n+k), steps),
          Cl.one.of(q, 2n+k, By.Alloc(1n+q, b, s, fs), Nt.Ins.run(1n+q, By.Code.reserve(y), ls, s, fs), Rs.Reserve(q, 1n, m, r0, g, fs), Nt.Res.ret{Nt.Wd.none{}, t}, Nt.Res.ret{Nt.Wd.none{}, t},
            By.alloc.start(q, y, fs, Fu.alloc(y, fs, linked), b, le, small, m, r0, g, Sp.Regs.end(r0), En.cap.of(g, Sp.Regs.end(r0), ok, pg)), St.later(q, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{1n}], s, fs, Nt.Wd.none{}, t, run),
            x0 => (+ls = By.Ls(b, [Nt.Wd.none{}]); %Co.none.ends(q, ls, 2n, Nt.Wd.none{}, By.Code.stored(y), t, fs, {==}) : {Nt.Ins.run(1n+q, By.Code.reserve(y), By.Ls(b, []), Hp.State.of(m, r0, g), fs) == _ : Nt.Res}; St.call.step(q, Rt.Rt.reserve(), [Rt.N(1n)], By.Code.saved(y), By.Ls(b, []), Hp.State.of(m, r0, g), fs, [Nt.Wd.num{1n}], Nt.Wd.none{}, t, {==}, x0)), x0 => By.alloc.more(q, y, fs, b, m, r0, g, x0))))))

# the law, for registers gs
def Law(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +x: Sp.Tree, +b: Nat, +q: Sp.Lim, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Sp.End, e => Sigma<&1, &1, Ke.End.is(y, e, One(x), Sp.Alloc.words(b), q, Nt.State{m, gs, pages, max, oks}, ds), u => Sigma<&1, &1, Sp.End.next(e), v =>
    (@+p: Nat -> Sp.Runs(p, max, By.Alloc(1n+p, b, Nt.State{m, gs, pages, max, oks}, fs), Sp.End.alloced(e, b)))>>>

def law.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.in.of(y, fs), +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  heap: Sp.Heap(y, Nt.State{m, gs, pages, max, oks}, r, new, old), +x: Sp.Tree, +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +valid: Ke.Valid(x, ds), +b: Nat, +small: Sp.Le(b, Rt.Layout.input(y)), +q: Sp.Lim, +fits: Sp.Lim.fits(y, q, Nt.State{m, gs, pages, max, oks}, r), +asks: Sp.Lim.asks(q, x, Sp.Alloc.words(b))) ->
  Law(y, fs, m, gs, pages, max, oks, x, b, q, ds):
  (+e, (+fit, (+pg, (+le, most_c)))) = heap
  +t1: Hp.Eng = Hp.Eng{pages, max, oks}
  +most = {most_c : Sigma<&2, &2, {Te.is_eq.of2(max) == True{} : Bool}, _ => {Cmp.is_le(U32.cmp(U32.from_nat(max), 65536)) == True{} : Bool}>}
  %Equal.sym(List<&2, Nt.Wd>, gs, Sp.Regs.words(r), e) : Law(y, fs, m, _, pages, max, oks, x, b, q, ds)
  {\{Tuple: p => \{Tuple: pre => kept => from.reserved(y, q, fs, m, r, t1, x, b, small, new, old, Mj.good.of(y, q, fs, One(x), Sp.Alloc.words(b), fine, linked, {==}, {\{Sp.Lim.none: _ => Unit{}; \{Sp.Lim.most: +l => _ => \{Tuple: hw => ha => ((%Equal.sym(Nat, Nat.add(Sp.Tree.words(x), 0n), Sp.Tree.words(x), K.add.zero(Sp.Tree.words(x))) : Sp.Le(_, l); hw : Sp.Le(Nat.add(Sp.Tree.words(x), 0n), l)), ha); \{}}; \{}}} : @lq2: Sp.Lim -> @h2: Sp.Lim.asks(lq2, x, Sp.Alloc.words(b)) -> Sp.Lim.asks(lq2, One(x), Sp.Alloc.words(b))}(q, asks), By.alloc.ask(y, fine, b, small)), By.alloc.ask(y, fine, b, small), holds, ds, flat, valid, pg, Cl.Steps.of(t1), (le, Ft.upto.le(max, Sp.Pages.most(), most)), Cl.much.of(t1), Cl.steps.of(t1), Cl.bound.of(y, q, m, r, t1, fits), Cl.grants.of(y, q, m, r, t1, fits), p, pre, kept); \{}}; \{}} : @re2: Rs.Reserved(y, q, 2n+Cl.Steps.of(t1), 1n, m, r, t1, new, old, fs) -> Ended(y, q, fs, m, r, t1, x, b, ds)}(Rs.reserve.run(Cl.Steps.of(t1), y, fine, q, fs, linked, 1n, {==}, m, r, t1, new, old, pg, (le, Ft.upto.le(max, Sp.Pages.most(), most)), Ti.enough.much(t1, Cl.Steps.of(t1), Cl.much.of(t1)), Cl.bound.of(y, q, m, r, t1, fits), fit, Cl.bounds.of(y, q, m, r, t1, fits)))

def Ke.alloc(y, fine, fs, linked, s, r, new, old, heap, ds, flat, x, holds, valid, b, small, q, fits, asks):
  match s heap flat holds fits:
    case Nt.State{+m, +gs, +pages, +max, +oks} +h +fl +hs +ft:
      law.of(y, fine, fs, linked, m, gs, pages, max, oks, r, new, old, h, x, hs, ds, fl, valid, b, small, q, ft, asks)
