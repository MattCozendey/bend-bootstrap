# collector: the law alloc
# ========================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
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
def res.keep(+b: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +cs: List<&2, Sp.Spot>) ->
  {By.Last.res(b, w, m, r, g) == Sp.End.alloced(Sp.End.goes{[w], Hp.State.of(m, Hp.Regs.keep(r, w), g), Hp.Regs.keep(r, w), Nil{}, cs}, b) : Nt.Res}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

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

def Ended(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat) -> Type:
  Sigma<&1, &1, Sp.End, e => Sigma<&1, &1, Sp.End.is(y, e, Sp.Tree.con{x, Sp.Tree.nil{}}, Sp.Alloc.words(b), lq, Hp.State.of(m, r, g)), u => Sigma<&1, &1, Sp.End.next(e), v =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Sp.End.alloced(e, b)))>>>

# what both calls need, and how the first one ended: at the address at
def First(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +end0: Nat, +k: Nat, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat) -> Data:
  Sp.And(Sp.Funs.in(Rt.Runtime.funs.of(y), fs), Sp.And(Sp.Le(b, Rt.Layout.input(y)), Sp.And({end0 == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat},
    Sp.And(Sp.Le(1n+at, end), Sp.And({Rs.Reserve(2n+k, 1n, m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, r1, h)} : Nt.Res}, Sp.Le(3n+k, Sp.Steps(Hp.Eng.max(g)))))))))

# the run up to the second call
def to.gather(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +end0: Nat, +ok: En.Engine(g), +k: Nat, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat,
  +first: First(y, fs, b, m, r, g, end0, k, at, r1, h, end)) ->
  St.Later(p, 2n+k, By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, By.Code.gather(), By.Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put([Sp.Regs.next(r1)], m, at), r1, h), fs)):
  (linked, (le, (pg0, (pg, (lt, (res, _)))))) = first
  +s = Hp.State.of(m, r, g)
  +ls = By.Ls(b, [])
  Cl.one.of(p, 2n+k, By.Alloc(1n+p, b, s, fs), Nt.Ins.run(1n+p, By.Code.reserve(), ls, s, fs), Rs.Reserve(p, 1n, m, r, g, fs), Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, r1, h)},
    Nt.Ins.run(1n+p, By.Code.gather(), By.Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put([Sp.Regs.next(r1)], m, at), r1, h), fs), By.alloc.start(p, y, fs, Fu.alloc(y, fs, linked), b, le, small, m, r, g, end0, En.cap.of(g, end0, ok, pg0)),
    St.later(p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{1n}], s, fs, Nt.Wd.adr{at}, Hp.State.of(m, r1, h), res), x => By.alloc.goes(p, fs, b, m, r, g, at, r1, h, end, pg, lt, x), x => By.alloc.more(p, fs, b, m, r, g, x))

# the second call ends with the word at the address to, or for want of memory
def ended.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end0: Nat, +ok: En.Engine(g), +k: Nat, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat,
  +first: First(y, fs, b, m, r, g, end0, k, at, r1, h, end), +c: Ft.Cap(Sp.Pages.most(), end), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), e: Rm.Got,
  +run: {Co.Gather(3n+k, at, 1n, Sp.Alloc.words(b), Nt.Mem.put([Sp.Regs.next(r1)], m, at), r1, h, fs) == Rm.Got.res(e) : Nt.Res}, +got: Rm.Got.is(y, lq, g, Sp.Tree.con{x, Sp.Tree.nil{}}, Sp.Alloc.words(b), e)) -> Ended(y, lq, fs, m, r, g, x, b):
  (_, (_, (_, (_, (_, (_, steps)))))) = first
  match e run got:
    case Rm.Got.goes{+to, +m2, +rg, +h2, +cs} +run2 Tuple{f1, Tuple{f2, Tuple{f3, Tuple{f4, Tuple{f5, Tuple{f6, Tuple{f7, f8}}}}}}}:
      +a = Sp.Alloc.words(b)
      +m1 = Nt.Mem.put([Sp.Regs.next(r1)], m, at)
      +w = Nt.Mem.get(m2, to)
      +rk = Hp.Regs.keep(rg, w)
      +t = Hp.State.of(m2, rk, h2)
      +en2 = Sp.Regs.end(rg)
      +c2 = En.cap.of(h2, en2, f3, f2)
      +goes = {Sp.End.goes{[w], t, rk, Nil{}, cs} : Sp.End}
      +room = lim.end(a, Nt.Byte.words(b), rg, Rt.Layout.spare(y), en2, f6, K.le.add(Nt.Byte.words(b), Nat.add(b, b)), L.snd(Sp.Le(4n, en2), Sp.Le(Hp.Regs.most(y, rg), en2), Ce.end.of(y, fine, rg, Nil{}, cs, f1)))
      (goes, ((({==}, (fit.keep(y, rg, Nil{}, cs, w, f1), (Equal.trans(Nat, Sp.Regs.end(rk), en2, Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()), end.keep(rg, w), f2), Cl.engine.split(h2, f3)))),
          (Hp.words.hold(Sp.Tree.con{x, Sp.Tree.nil{}}, m2, Nil{}, cs, to, f5), (room.keep(rg, w, a, f6), (Re.max.later(g, h2, f4), (Cl.grants.later(y, lq, g, h2, f4, grants), bounds.keep(y, lq, rg, w, f7)))))),
        (next.keep(rg, w), +p => (%res.keep(b, w, m2, rg, h2, cs) : Sp.Runs(p, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), _);
          Cl.runs(p, 3n+k, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), By.Last.res(b, w, m2, rg, h2), steps,
            two.next(p, 2n+k, 3n+k, K.le.succ(2n+k, 2n+k, K.le.refl(2n+k)), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, By.Code.gather(), By.Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m1, r1, h), fs), Co.Gather(p, at, 1n, a, m1, r1, h, fs),
              Nt.Res.ret{Nt.Wd.adr{to}, Hp.State.of(m2, rg, h2)}, By.Last.res(b, w, m2, rg, h2), to.gather(p, y, fs, b, small, m, r, g, end0, ok, k, at, r1, h, end, first),
              St.later(p, 3n+k, Nt.Fn.rt{Rt.Rt.gather()}, [Nt.Wd.adr{at}, Nt.Wd.num{1n}, Nt.Wd.num{a}], Hp.State.of(m1, r1, h), fs, Nt.Wd.adr{to}, Hp.State.of(m2, rg, h2), run2),
              x0 => By.found.goes(p, fs, b, small, end, c, at, m1, r1, h, to, m2, rg, h2, en2, f2, c2, f8, room, x0), x0 => By.found.more(p, fs, b, small, end, c, at, m1, r1, h, x0)))
          : Sp.Runs(p, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Sp.End.alloced(goes, b))))))
    case Rm.Got.full{+m2, +rg, +h2} +run2 Tuple{gr, Tuple{no, why}}:
      +a = Sp.Alloc.words(b)
      +m1 = Nt.Mem.put([Sp.Regs.next(r1)], m, at)
      +t = Hp.State.of(m2, rg, h2)
      (Sp.End.full{t}, (Cl.passed(y, lq, m, r, g, t, h2, Rs.eng.of(m2, rg, h2), gr, no, why), (Unit{}, +p =>
        Cl.runs(p, 3n+k, Hp.Eng.max(g), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Res.ret{Nt.Wd.none{}, t}, steps,
          two.next(p, 2n+k, 3n+k, K.le.succ(2n+k, 2n+k, K.le.refl(2n+k)), By.Alloc(1n+p, b, Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, By.Code.gather(), By.Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m1, r1, h), fs), Co.Gather(p, at, 1n, a, m1, r1, h, fs),
            Nt.Res.ret{Nt.Wd.none{}, t}, Nt.Res.ret{Nt.Wd.none{}, t}, to.gather(p, y, fs, b, small, m, r, g, end0, ok, k, at, r1, h, end, first),
            St.later(p, 3n+k, Nt.Fn.rt{Rt.Rt.gather()}, [Nt.Wd.adr{at}, Nt.Wd.num{1n}, Nt.Wd.num{a}], Hp.State.of(m1, r1, h), fs, Nt.Wd.none{}, t, run2),
            x0 => By.found.none(p, fs, b, small, end, c, at, m1, r1, h, t, x0), x0 => By.found.more(p, fs, b, small, end, c, at, m1, r1, h, x0))))))

def One(+x: Sp.Tree) -> Sp.Tree:
  Sp.Tree.con{x, Sp.Tree.nil{}}

def asks.one(lq: Sp.Lim, +x: Sp.Tree, +a: Nat, h: Sp.Lim.asks(lq, x, a)) -> Sp.Lim.asks(lq, One(x), a):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{+l, _} Tuple{hw, ha}:
      ((%Equal.sym(Nat, Nat.add(Sp.Tree.words(x), 0n), Sp.Tree.words(x), K.add.zero(Sp.Tree.words(x))) : Sp.Le(_, l); hw : Sp.Le(Nat.add(Sp.Tree.words(x), 0n), l)), ha)

def from.gathered(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end0: Nat, +ok: En.Engine(g), +k: Nat, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat,
  +first: First(y, fs, b, m, r, g, end0, k, at, r1, h, end), +c: Ft.Cap(Sp.Pages.most(), end), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), +gr: En.Grown(g, h),
  ga: Ga.Gathered(y, lq, 3n+k, at, 1n, Sp.Alloc.words(b), Nt.Mem.put([Sp.Regs.next(r1)], m, at), r1, h, One(x), fs)) -> Ended(y, lq, fs, m, r, g, x, b):
  (+e, (run, got)) = ga
  ended.of(y, fine, lq, fs, m, r, g, x, b, small, end0, ok, k, at, r1, h, end, first, c, grants, e, run, Rm.got.back(y, lq, g, h, One(x), Sp.Alloc.words(b), e, gr, got))

def from.reserved(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +good: Mj.Good(y, lq, fs, One(x), Sp.Alloc.words(b)),
  +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +k: Nat, +ok: En.Engine(g), +enough: Rm.Enough(g, k), +steps: Sp.Le(3n+k, Sp.Steps(Hp.Eng.max(g))),
  +bd: Re.Bound(y, lq, g, Rs.Regs.full(r)), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), p: Rs.Pre, +pre: Rs.Pre.is(y, lq, new, old, Rs.Regs.full(r), Sp.Regs.end(r), p),
  +kept: Rs.Kept(y, lq, p, 1n, m, r, g, Rs.Reserve(2n+k, 1n, m, r, g, fs))) -> Ended(y, lq, fs, m, r, g, x, b):
  match r good p pre kept:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} Tuple{fine, Tuple{linked, rest}} Rs.Pre{+hp, +top} Tuple{fn, Tuple{ho, Tuple{fo, Tuple{te, rt}}}} Inl{Tuple{h, Tuple{end1, Tuple{run, Tuple{pg1, Tuple{gr, Tuple{up, ge}}}}}}}:
      +a = Sp.Alloc.words(b)
      +r0 = {Sp.Regs{hp0, lim0, from, to, top0, full, end, next} : Sp.Regs}
      +r1 = {Sp.Regs{hp, Rt.Layout.lim(y), from, to, 1n+top, full, end1, next} : Sp.Regs}
      +nt = K.le.trans(1n+top, Ga.Gather.arg(y, hp, 1n, top), end1, L.le.up(Nat.sub(hp, Rt.Layout.start(y)), 1n+top), ge)
      +ok1 = Re.engine.later(g, h, gr, ok)
      from.gathered(y, fine, lq, fs, m, r0, g, x, b, small, end, ok, k, top, r1, h, end1, (linked, (le, (pg, (pg1, (nt, (run, steps)))))), En.cap.of(h, end1, ok1, pg1), grants, gr,
        Ga.gather.run(k, y, lq, fs, One(x), a, (fine, (linked, rest)), top, Nt.Mem.put([next], m, top), hp, from, to, full, end1, next, h, new, old, pg1, ok1, Mj.enough.later(g, h, k, gr, enough), fn, fo, ho, ge, Re.bound.later(y, lq, g, h, full, gr, bd),
          Ga.rooted.later(y, lq, Nat.sub(hp, Rt.Layout.start(y)), top, full, end, end1, rt, up),
          Cl.roots.at(y, fine, m, new, old, [next], One(x), (holds, Unit{}), hp, top, fn, ho, fo)))
    case +r0 Tuple{_, Tuple{linked, _}} _ _ Inr{Tuple{h, Tuple{t, Tuple{run, Tuple{e, Tuple{gr, Tuple{no, why}}}}}}}:
      +s = Hp.State.of(m, r0, g)
      +ls = By.Ls(b, [])
      (Sp.End.full{t}, (Cl.passed(y, lq, m, r0, g, t, h, e, gr, no, why), (Unit{}, +q =>
        Cl.runs(q, 2n+k, Hp.Eng.max(g), By.Alloc(1n+q, b, s, fs), Nt.Res.ret{Nt.Wd.none{}, t}, K.le.trans(2n+k, 3n+k, Sp.Steps(Hp.Eng.max(g)), K.le.succ(2n+k, 2n+k, K.le.refl(2n+k)), steps),
          Cl.one.of(q, 2n+k, By.Alloc(1n+q, b, s, fs), Nt.Ins.run(1n+q, By.Code.reserve(), ls, s, fs), Rs.Reserve(q, 1n, m, r0, g, fs), Nt.Res.ret{Nt.Wd.none{}, t}, Nt.Res.ret{Nt.Wd.none{}, t},
            By.alloc.start(q, y, fs, Fu.alloc(y, fs, linked), b, le, small, m, r0, g, Sp.Regs.end(r0), En.cap.of(g, Sp.Regs.end(r0), ok, pg)), St.later(q, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{1n}], s, fs, Nt.Wd.none{}, t, run),
            x0 => By.alloc.none(q, fs, b, m, r0, g, t, x0), x0 => By.alloc.more(q, fs, b, m, r0, g, x0))))))

def ended(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +asks: Sp.Lim.asks(lq, x, Sp.Alloc.words(b)), +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +k: Nat, +ok: En.Engine(g), +enough: Rm.Enough(g, k),
  +steps: Sp.Le(3n+k, Sp.Steps(Hp.Eng.max(g))), +fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r), re: Rs.Reserved(y, lq, 2n+k, 1n, m, r, g, new, old, fs)) -> Ended(y, lq, fs, m, r, g, x, b):
  (+p, (+pre, +kept)) = re
  from.reserved(y, lq, fs, m, r, g, x, b, le, new, old, Mj.good.of(y, lq, fs, One(x), Sp.Alloc.words(b), fine, linked, {==}, asks.one(lq, x, Sp.Alloc.words(b), asks), small), small, holds, pg, k, ok, enough, steps, Cl.bound.of(y, lq, m, r, g, fits), Cl.grants.of(y, lq, m, r, g, fits), p, pre, kept)

# k is a variable here: Bend would count its words
def ended.any(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +asks: Sp.Lim.asks(lq, x, Sp.Alloc.words(b)), +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +fit: Sp.Regs.fit(y, r, new, old), +fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r),
  +k: Nat, +enough: Rm.Enough(g, k), +steps: Sp.Le(3n+k, Sp.Steps(Hp.Eng.max(g)))) -> Ended(y, lq, fs, m, r, g, x, b):
  ended(y, fine, lq, fs, linked, m, r, g, x, b, le, new, old, By.alloc.ask(y, fine, b, le), asks, holds, pg, k, ok, enough, steps, fits,
    Rs.reserve.run(k, y, fine, lq, fs, linked, 1n, {==}, m, r, g, new, old, pg, ok, enough, Cl.bound.of(y, lq, m, r, g, fits), fit, Cl.bounds.of(y, lq, m, r, g, fits)))

def ended.all(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +asks: Sp.Lim.asks(lq, x, Sp.Alloc.words(b)), +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +fit: Sp.Regs.fit(y, r, new, old), +fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r)) ->
  Ended(y, lq, fs, m, r, g, x, b):
  ended.any(y, fine, lq, fs, linked, m, r, g, x, b, le, new, old, asks, holds, pg, ok, fit, fits, Cl.Steps.of(g), Cl.enough.of(g), Cl.steps.of(g))

# the law, for registers gs
def Law(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +x: Sp.Tree, +b: Nat, +q: Sp.Lim) -> Type:
  Sigma<&1, &1, Sp.End, e => Sigma<&1, &1, Sp.End.is(y, e, One(x), Sp.Alloc.words(b), q, Nt.State{m, gs, pages, max, oks}), u => Sigma<&1, &1, Sp.End.next(e), v =>
    (@+p: Nat -> Sp.Runs(p, max, By.Alloc(1n+p, b, Nt.State{m, gs, pages, max, oks}, fs), Sp.End.alloced(e, b)))>>>

def law.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  heap: Sp.Heap(y, Nt.State{m, gs, pages, max, oks}, r, new, old), +x: Sp.Tree, +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r)), +b: Nat, +small: Sp.Le(b, Rt.Layout.input(y)), +q: Sp.Lim, +fits: Sp.Lim.fits(y, q, Nt.State{m, gs, pages, max, oks}, r), +asks: Sp.Lim.asks(q, x, Sp.Alloc.words(b))) ->
  Law(y, fs, m, gs, pages, max, oks, x, b, q):
  (+e, (+fit, (+pg, (+le, most)))) = heap
  %Equal.sym(List<&2, Nt.Wd>, gs, Sp.Regs.words(r), e) : Law(y, fs, m, _, pages, max, oks, x, b, q)
  ended.all(y, fine, q, fs, linked, m, r, Hp.Eng{pages, max, oks}, x, b, small, new, old, asks, holds, pg, (le, most), fit, fits)

def Sp.alloc(y, fine, fs, linked, s, r, new, old, heap, x, holds, b, small, q, fits, asks):
  match s heap holds fits:
    case Nt.State{+m, +gs, +pages, +max, +oks} +h +hs +ft:
      law.of(y, fine, fs, linked, m, gs, pages, max, oks, r, new, old, h, x, hs, b, small, q, ft, asks)
