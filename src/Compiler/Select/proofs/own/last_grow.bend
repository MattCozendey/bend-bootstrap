# Rt.ensure in a lane whose memory may grow
# =========================================
#
# LEMMA grows: after it the memory reaches the address, or there is no more. As ensure.grows of ../done_grow.bend, for the heap of last.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Runtime/proofs/gc_mem.bend as M
import ../../../Runtime/proofs/gc_ensure.bend as En
import ../../../Runtime/proofs/gc_reach.bend as Rh
import ../../../Runtime/proofs/gc_grow.bend as Gr
import ../../../Runtime/proofs/gc_major.bend as Mj
import ../../../Runtime/proofs/gc_funs.bend as Fu
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../done_grow.bend as Dg
import ../rt_kit.bend as Rk
import ./last.bend as Ls

def Said(ok: Bool) -> Nt.Wd:
  Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{})

def Reached(+q: Gc.Lim, +ok: Bool, +e: Nat, +end: Nat) -> Data:
  Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(e, end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool}))

def Grows(+l: Ls.Lane(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +e: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  Sigma<Hp.Eng, h => Sigma<Bool, ok => Sigma<Nat, end => Gc.And(Ls.Live(l, y, q, max, Hp.Regs.ended(r, end), h, new, old), Reached(q, ok, e, end)) &
    (@+n: Nat -> Dg.Grown(max, n, Ls.Ensure(Ls.own(l), n, e, m, r, g, fs), Nt.Res.ret{Said(ok), Ow.state(Ls.own(l), m, Hp.Regs.ended(r, end), h)}))>>>

def is.ret(r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{_, _}:
      Unit
    case _:
      Empty

def ret.more(-X: Data, +w: Nt.Wd, +s: Nt.State, e: {Nt.Res.ret{w, s} == Nt.Res.more{} : Nt.Res}) -> X:
  Empty.absurd(X, (%e : is.ret(_); Unit{} : Empty))

def times(m: Nat, +w: Nat, +o: Gc.Le(1n, w)) -> Gc.Le(m, Nat.mul(m, w)):
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      L.le.both(1n, w, p, Nat.mul(p, w), o, times(p, w, o))

def twice.up(+w: Nat) -> Gc.Le(w, Nat.double(w)):
  %Li.twice(w) : Gc.Le(w, _)
  K.le.add(w, w)

def few(+max: Nat) -> Gc.Le(2n+max, Gc.Steps(max)):
  +w = Nat.mul(max, Nt.Page.words())
  K.le.trans(2n+max, 2n+w, Gc.Steps(max), K.le.mono(2n, max, w, times(max, Nt.Page.words(), {==})),
    K.le.trans(2n+w, 64n+w, Gc.Steps(max), L.le.right(2n, 64n, w, {==}), K.le.mono(64n, w, Nat.double(Nat.double(w)), K.le.trans(w, Nat.double(w), Nat.double(Nat.double(w)), twice.up(w), twice.up(Nat.double(w))))))

def sub.back(+a: Nat, +b: Nat, le: Gc.Le(a, b)) -> {Nat.add(Nat.sub(b, a), a) == b : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(b, a), a), Nat.add(a, Nat.sub(b, a)), b, K.add.comm(Nat.sub(b, a), a), K.le.sub(a, b, le))

# the runs with n and with k steps, both of which are runs of one code
def later(-c: Nt.Ins, -ls: List<&2, Nt.Wd>, -s: Nt.State, -fs: List<&2, Nt.Fun>, +max: Nat, +n: Nat, +j: Nat, +k: Nat, +e: {Nat.add(j, n) == k : Nat}, +w: Nt.Wd, +t: Nt.State, +rk: {Nt.Ins.run(k, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, +lt: Gc.Lt(n, 1n+Gc.Steps(max)),
  m: Gc.Alt({Nt.Ins.run(n, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Nt.Ins.run(Nat.add(j, n), c, ls, s, fs) == Nt.Ins.run(n, c, ls, s, fs) : Nt.Res})) -> Dg.Grown(max, n, Nt.Ins.run(n, c, ls, s, fs), Nt.Res.ret{w, t}):
  match m:
    case Inl{a}:
      Inr{(a, lt)}
    case Inr{+b}:
      Inl{Equal.trans(Nt.Res, Nt.Ins.run(n, c, ls, s, fs), Nt.Ins.run(Nat.add(j, n), c, ls, s, fs), Nt.Res.ret{w, t}, Equal.sym(Nt.Res, Nt.Ins.run(Nat.add(j, n), c, ls, s, fs), Nt.Ins.run(n, c, ls, s, fs), b),
        (%Equal.sym(Nat, Nat.add(j, n), k, e) : {Nt.Ins.run(_, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}; rk))}

def sooner(-c: Nt.Ins, -ls: List<&2, Nt.Wd>, -s: Nt.State, -fs: List<&2, Nt.Fun>, +max: Nat, +n: Nat, +j: Nat, +k: Nat, +e: {Nat.add(j, k) == n : Nat}, +w: Nt.Wd, +t: Nt.State, +rk: {Nt.Ins.run(k, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res},
  m: Gc.Alt({Nt.Ins.run(k, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Nt.Ins.run(Nat.add(j, k), c, ls, s, fs) == Nt.Ins.run(k, c, ls, s, fs) : Nt.Res})) -> Dg.Grown(max, n, Nt.Ins.run(n, c, ls, s, fs), Nt.Res.ret{w, t}):
  match m:
    case Inl{a}:
      ret.more(Dg.Grown(max, n, Nt.Ins.run(n, c, ls, s, fs), Nt.Res.ret{w, t}), w, t, (%rk : {_ == Nt.Res.more{} : Nt.Res}; a))
    case Inr{+b}:
      Inl{(%e : {Nt.Ins.run(_, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}; Equal.trans(Nt.Res, Nt.Ins.run(Nat.add(j, k), c, ls, s, fs), Nt.Ins.run(k, c, ls, s, fs), Nt.Res.ret{w, t}, b, rk))}

def any.of(+c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +max: Nat, +n: Nat, +k: Nat, +ek: Gc.Le(k, Gc.Steps(max)), +w: Nt.Wd, +t: Nt.State, +rk: {Nt.Ins.run(k, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, o: Gc.Alt(Gc.Le(k, n), Gc.Le(1n+n, k))) -> Dg.Grown(max, n, Nt.Ins.run(n, c, ls, s, fs), Nt.Res.ret{w, t}):
  match o:
    case Inl{+le}:
      sooner(c, ls, s, fs, max, n, Nat.sub(n, k), k, sub.back(k, n, le), w, t, rk, Hp.more(k, Nat.sub(n, k), c, ls, s, fs))
    case Inr{+lt}:
      +le = K.le.trans(n, 1n+n, k, K.le.succ(n, n, K.le.refl(n)), lt)
      later(c, ls, s, fs, max, n, Nat.sub(k, n), k, sub.back(n, k, le), w, t, rk, M.lt.of(n, 1n+Gc.Steps(max), K.le.trans(1n+n, k, 1n+Gc.Steps(max), lt, K.le.succ(k, Gc.Steps(max), ek))), Hp.more(n, Nat.sub(k, n), c, ls, s, fs))

def code(+l: Ls.Lane(), +n: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +e: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {Ls.Ensure(Ls.own(l), n, e, m, r, g, fs) == Nt.Ins.run(n, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Ow.state(Ls.own(l), m, r, g), fs) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.ensure()}, 1n, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Ow.state(Ls.own(l), m, r, g), fs, Fu.ensure(y, fs, linked), {==})

# the run of k steps, in the state of the lane
def run.lane(+l: Ls.Lane(), +k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +e: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, +r2: Gc.Regs, +h: Hp.Eng, +rk: {En.Ensure(k, e, m, r, g, fs) == Nt.Res.ret{w, Hp.State.of(m, r2, h)} : Nt.Res}) ->
  {Nt.Ins.run(k, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Ow.state(Ls.own(l), m, r, g), fs) == Nt.Res.ret{w, Ow.state(Ls.own(l), m, r2, h)} : Nt.Res}:
  %Ls.state.eq(l, m, r, g) : {Nt.Ins.run(k, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], _, fs) == Nt.Res.ret{w, Ow.state(Ls.own(l), m, r2, h)} : Nt.Res}
  %Ls.state.eq(l, m, r2, h) : {Nt.Ins.run(k, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{w, _} : Nt.Res}
  Equal.trans(Nt.Res, Nt.Ins.run(k, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), En.Ensure(k, e, m, r, g, fs), Nt.Res.ret{w, Hp.State.of(m, r2, h)},
    Equal.sym(Nt.Res, En.Ensure(k, e, m, r, g, fs), Nt.Ins.run(k, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), Dg.ensure.code(k, y, fs, linked, e, m, r, g)), rk)

def grows.of(+l: Ls.Lane(), +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(l, y, q, max, r, g, new, old), +e: Nat, +k: Nat, +ek: Gc.Le(k, Gc.Steps(max)), +room: Gc.Alt({Hp.Lim.is_none(q) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(max, Nt.Page.words()))),
  s: En.Ensured(y, k, e, m, r, g, fs)) -> Grows(l, y, q, max, m, r, g, new, old, e, fs):
  match s:
    case Tuple{+h, Tuple{+end, Tuple{+ok, Tuple{+rk, Tuple{+pg, Tuple{+gr, Tuple{+up, alt}}}}}}}:
      +c = Dg.Fun.code(Rt.Fun.ensure(y))
      +st = Ow.state(Ls.own(l), m, r, g)
      +r2 = Hp.Regs.ended(r, end)
      (h, (ok, (end, ((Ls.ended.live(l, y, q, max, r, g, new, old, live, end, h, pg, gr, up), Gr.reached(y, q, g, h, e, end, ok, pg, gr, Gr.roomy.of(y, q, g, max, e, Ls.granted(l, y, q, max, r, g, new, old, live), Ow.max.eq(Ls.at(l, r, Hp.Eng.pages(g)), y, q, max, r, g, new, old, Ls.block(l, y, q, max, r, g, new, old, live)), room), alt)),
        +n => (%Equal.sym(Nt.Res, Ls.Ensure(Ls.own(l), n, e, m, r, g, fs), Nt.Ins.run(n, c, [Nt.Wd.adr{e}], st, fs), code(l, n, y, fs, linked, e, m, r, g)) : Dg.Grown(max, n, _, Nt.Res.ret{Said(ok), Ow.state(Ls.own(l), m, r2, h)});
          any.of(c, [Nt.Wd.adr{e}], st, fs, max, n, k, ek, Said(ok), Ow.state(Ls.own(l), m, r2, h), run.lane(l, k, y, fs, linked, e, m, r, g, Said(ok), r2, h, rk), M.le.or(k, n)))))))

# LEMMA grows
def grows(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(l, y, q, max, r, g, new, old), +e: Nat, +room: Gc.Alt({Hp.Lim.is_none(q) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(max, Nt.Page.words())))) ->
  Grows(l, y, q, max, m, r, g, new, old, e, fs):
  +mx = {Ow.max.eq(Ls.at(l, r, Hp.Eng.pages(g)), y, q, max, r, g, new, old, Ls.block(l, y, q, max, r, g, new, old, live)) : {Hp.Eng.max(g) == max : Nat}}
  grows.of(l, y, fs, linked, q, max, m, r, g, new, old, live, e, 2n+max, few(max), room,
    Rh.ensured.eng(2n+max, y, fs, Fu.ensure(y, fs, linked), Mj.fine.grow(y, fine), e, m, r, g, Ls.end.eq(l, y, q, max, r, g, new, old, live), Ls.engine(l, y, q, max, r, g, new, old, live), (%Equal.sym(Nat, Hp.Eng.max(g), max, mx) : Gc.Le(2n+_, 2n+max); K.le.refl(2n+max))))
