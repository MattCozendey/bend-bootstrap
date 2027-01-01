# lane_room.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../lane_room.bend as Me0
import ../gc_ensure.bend as En
import ../gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../lane_regs.bend as R
import ./told_gc_reach.bend as Re0
import ../gc_room.bend as Rm
import ../../impl.bend as Rt
import ../lane_shown.bend as Sh
import ../gc_spec.bend as Sp
import ../../../../Shared/proofs/kit.bend as K
import ../gc_reach.bend as Re
import ../gc_sim.bend as Se
import ../gc_fits.bend as Ft
import ./told_gc_room.bend as Rm0
import ../gc_lin.bend as L
import ../gc_write.bend as Wr
import ../gc_does.bend as D
import ../gc_ops.bend as O
import ../gc_mem.bend as M

def Got.is(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Me0.Was, +g0: Hp.Eng, +xs: Sp.Tree, +a: Nat, e: Rm.Got) -> Data:
  match e:
    case Rm.Got.goes{+r, +m, +rg, +g, +cs}:
      Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sp.And(Me0.Since(Me0.Old(q), ks, was, xs, m, r), Sp.And(Me0.Fit(y, q, rg, Nil{}, cs), Sp.And({Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g),
        Sp.And(Sh.Sees.list(xs, m, Nil{}, cs, ks, r), Sp.And(Sp.Regs.room(rg, a), Sp.And(Sp.Lim.bounds(y, lq, rg), Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), r), Rm.Top(rg)), Sp.And(Me0.Topped(q, rg, cs), Sp.And(Sp.Le(Rm.Top(rg), Sp.Regs.end(rg)),
          Me0.Dense(dn, q, m, cs, ks, Rm.Top(rg), Sp.Tree.count(xs), r, xs)))))))))))))
    case Rm.Got.full{+m, _, +g}:
      Sp.And(En.Grown(g0, g), Sp.And(Re0.Gave(y, lq, g), Sp.And(En.Stopped(y, g0, g), Me0.Kept(ks, was, m))))

def Reach(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.Alt(
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
      Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end), Sp.Le(e, end))))))),
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Nt.Wd.none{}, Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
      Sp.And(Sp.Le(1n+Sp.Regs.end(r), e), Sp.And(En.Grown(g, h), Sp.And(Re0.Gave(y, lq, h), En.Stopped(y, g, h))))))))

def reach.none(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +h: Hp.Eng, +end: Nat, run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Nt.Wd.none{}, Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
  pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h), +up: Sp.Le(Sp.Regs.end(r), end), +lt: Sp.Le(1n+end, e), why: En.Stopped(y, g, h), room: Re0.Roomy(y, lq, g, e)) -> Reach(y, lq, k, e, m, r, g, xs, fs):
  match lq room:
    case Sp.Lim.none{} _:
      Inr{(h, (end, (run, (K.le.trans(1n+Sp.Regs.end(r), 1n+end, e, up, lt), (gr, (Unit{}, why))))))}
    case Sp.Lim.most{+l, +a0} Inl{there}:
      Se.no.both(Reach(y, Sp.Lim.most{l, a0}, k, e, m, r, g, xs, fs), end, e, lt, K.le.trans(e, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end, there, Re.grown.end(g, h, end, pg, gr)))
    case Sp.Lim.most{+l, +a0} Inr{Tuple{nil, rm}}:
      Inr{(h, (end, (run, (K.le.trans(1n+Sp.Regs.end(r), 1n+end, e, up, lt), (gr, (Re0.gave.of(y, l, a0, h, e, end, pg, lt, rm), why))))))}

def reach.alt(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +h: Hp.Eng, +end: Nat, +ok: Bool, to: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
  pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h), +up: Sp.Le(Sp.Regs.end(r), end), alt: Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, Sp.And(Sp.Le(1n+end, e), En.Stopped(y, g, h)))), room: Re0.Roomy(y, lq, g, e)) -> Reach(y, lq, k, e, m, r, g, xs, fs):
  match alt:
    case Inl{(o, le)}:
      Inl{(h, (end, ((%o : {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res}; to), (pg, (gr, (up, le))))))}
    case Inr{(o, (lt, why))}:
      reach.none(y, lq, k, e, m, r, g, xs, fs, h, end, (%o : {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res}; to), pg, gr, up, lt, why, room)

def reach.wide(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>,
  same: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == R.Res.wide(En.Ensure(k, e, m, r, g, f0), xs) : Nt.Res}, s: En.Ensured(y, k, e, m, r, g, f0), room: Re0.Roomy(y, lq, g, e)) -> Reach(y, lq, k, e, m, r, g, xs, fs):
  (+h, (+end, (+ok, (run, (pg, (gr, (+up, alt))))))) = s
  reach.alt(y, lq, k, e, m, r, g, xs, fs, h, end, ok, Equal.trans(Nt.Res, Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs), R.Res.wide(En.Ensure(k, e, m, r, g, f0), xs), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Me0.St(m, Hp.Regs.ended(r, end), h, xs)}, same,
    Equal.cong(Nt.Res, Nt.Res, z => R.Res.wide(z, xs), En.Ensure(k, e, m, r, g, f0), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)}, run)), pg, gr, up, alt, room)

def Rest.is(+y: Rt.Layout, +q: R.Places, s: Rm.Rest, +lq: Sp.Lim, +g: Hp.Eng, +cs: List<&2, Sp.Spot>, +r: Nat, +xs: Sp.Tree, +a: Nat) -> Data:
  match s:
    case Rm.Rest{+from, +to, +top, +full, +end, _}:
      Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(Ft.Cap(Sp.Pages.most(), end), Sp.And(En.Engine(g), Sp.And(Sp.Regs.aged(from, to, cs, Me0.Old(q), top), Sp.And(Sp.Le(top, end),
        Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), Sp.And(Re0.Bound(y, lq, g, full), Rm.Asks(y, lq, a, top, full, end))))))))

def Roomed(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Me0.Was, +k: Nat, +r: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.room()}, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Me0.St(m, Me0.Rest.regs(q, s), g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Sp.And(Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e), Me0.Fell(e, Me0.Short(y, q, a, s)))))

def Before(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Me0.Was, +r: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree) -> Data:
  Sp.And(R.Placed(us, q), Sp.And(Me0.Alone(lq, y, q), Sp.And(Me0.Places.fine(y, q, Sp.Regs.end(Me0.Rest.regs(q, s))), Sp.And(Sh.Sees.list(xs, m, Nil{}, cs, ks, r), Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd},
    Sp.And(Me0.Since(Me0.Old(q), ks, was, xs, m, r), Sp.And(Me0.Dense(dn, q, m, cs, ks, Rm.Rest.top(s), Sp.Tree.count(xs), r, xs), Rest.is(y, q, s, lq, g, cs, r, xs, a))))))))

def roomy(+y: Rt.Layout, +q: R.Places, lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +top: Nat, +full: Nat, +end: Nat, al: Me0.Alone(lq, y, q), pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, ot: Sp.Le(Me0.Old(q), top), b: Re0.Bound(y, lq, g, full), k: Rm.Asks(y, lq, a, top, full, end)) ->
  Re0.Roomy(y, lq, g, Nat.add(Rt.Layout.spare(y), Nat.add(a, top))):
  match lq al b k:
    case Sp.Lim.none{} _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} e +b0 +k0:
      Rm0.roomy(y, Sp.Lim.most{l, a0}, g, a, top, full, end, pg, (%Me0.places.of(y, q, e) : Sp.Le(_, top); ot : Sp.Le(Rt.Layout.old(y), top)), b0, k0)

def bounds.small(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, al: Me0.Alone(lq, y, q), +ot: Sp.Le(Me0.Old(q), top), b: Re0.Bound(y, lq, g, full),
  k: Rm.Asks(y, lq, a, top, full, end)) -> Sp.Lim.bounds(y, lq, Sp.Regs{hp, Me0.Lim(q), from, to, top, full, end, next}):
  match lq al b k:
    case Sp.Lim.none{} _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} +e +b0 +k0:
      +old = Rt.Layout.old(y)
      +lim = Rt.Layout.lim(y)
      +ot2 = {(%Me0.places.of(y, q, e) : Sp.Le(_, top); ot) : Sp.Le(old, top)}
      Rm0.bounds(y, Sp.Lim.most{l, a0}, g, a, hp, Me0.Lim(q), from, to, top, full, end, end, next, b0, k0, K.le.refl(end), (%Equal.sym(Nat, Me0.Lim(q), lim, Me0.places.lim(y, q, e)) : Sp.Le(_, Nat.add(a, top));
        K.le.trans(lim, top, Nat.add(a, top), K.le.trans(lim, old, top, K.le.trans(lim, 1n+lim, old, K.le.succ(lim, lim, K.le.refl(lim)), Wr.lim.lt(y, fine)), ot2), L.le.up(a, top))))

def room.small(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Me0.Was, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Me0.Room.fun(y)} : Maybe<&2, Nt.Fun>},
  +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, bf: Before(y, q, lq, fl, dn, ks, was, r, a, m, s, g, us, cs, xs), +le: Sp.Le(Nat.add(a, Me0.Start(q)), Me0.Lim(q))) ->
  Roomed(y, q, lq, fl, dn, ks, was, 1n+k, r, a, m, s, g, us, xs, fs):
  match s bf:
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{Tuple{+hs, +se}, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}}:
      +rg = {Sp.Regs{Me0.Start(q), Me0.Lim(q), from, to, top, full, end, next} : Sp.Regs}
      +e = {Rm.Got.goes{r, m, rg, g, cs} : Rm.Got}
      +ot = Wr.old.le(from, to, cs, Me0.Old(q), top, fit)
      +f = Ft.near(Nat.add(a, Me0.Start(q)), end, c, Rm.room.two(a, Me0.Start(q), end, U32.to_nat(Sp.Ask.most()), ask, se))
      (e, (D.fun.run(Me0.Room.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Me0.St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==}, Inr{(Me0.test.room(m, rg, g, us, q, r, a, False{}, placed, f, O.lt.no(Me0.Lim(q), Nat.add(a, Me0.Start(q)), le)), (Nt.Wd.adr{r}, ({==}, {==})))}),
        ((wf, (same, (Inl{({==}, (K.le.refl(Me0.Start(q)), (hs, (fit, te))))}, (pg, (ok, (En.grown.refl(g, Re.engine.le(g, ok)), (holds, (le, (bounds.small(y, fine, q, lq, g, a, Me0.Start(q), from, to, top, full, end, next, al, ot, b, as),
          (rn, ((fit, Inl{{==}}), (te, dense)))))))))))), Unit{})))

def room.big(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Me0.Was, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Me0.Room.fun(y)} : Maybe<&2, Nt.Fun>},
  +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, bf: Before(y, q, lq, fl, dn, ks, was, r, a, m, s, g, us, cs, xs), +lt: Sp.Le(1n+Me0.Lim(q), Nat.add(a, Me0.Start(q))),
  +sp: Sp.Le(Rt.Layout.spare(y), Sp.Regs.end(Me0.Rest.regs(q, s))), re: Reach(y, lq, k, Rm.Room.arg(y, a, Rm.Rest.top(s)), m, Me0.Rest.regs(q, s), g, us, fs)) -> Roomed(y, q, lq, fl, dn, ks, was, 1n+k, r, a, m, s, g, us, xs, fs):
  match s bf sp re:
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{Tuple{+hs, +se}, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}} +sp0 Inl{Tuple{+h, Tuple{+end2, Tuple{run, Tuple{+pg2, Tuple{+gr, Tuple{+up, +le}}}}}}}:
      +rg = {Sp.Regs{Me0.Start(q), Me0.Lim(q), from, to, top, full, end, next} : Sp.Regs}
      +rg1 = {Sp.Regs{Me0.Start(q), Me0.Lim(q), from, to, top, full, end2, next} : Sp.Regs}
      +rg2 = {Sp.Regs{top, Nat.add(a, top), from, to, top, full, end2, next} : Sp.Regs}
      +e = {Rm.Got.goes{r, m, rg2, h, cs} : Rm.Got}
      +ot = Wr.old.le(from, to, cs, Me0.Old(q), top, fit)
      +arg = Rm.Room.arg(y, a, top)
      +f = Ft.near(Nat.add(a, Me0.Start(q)), end, c, Rm.room.two(a, Me0.Start(q), end, U32.to_nat(Sp.Ask.most()), ask, se))
      (e, (D.fun.run(Me0.Room.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Me0.St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==},
          Inl{(Me0.test.room(m, rg, g, us, q, r, a, True{}, placed, f, O.lt.yes(Me0.Lim(q), Nat.add(a, Me0.Start(q)), lt)), ([Nt.Wd.adr{arg}], (Nt.Wd.num{0n}, (Me0.St(m, rg1, h, us), (Me0.room.exp(y, a, top, end, c, ask, te, sp0), (run,
            Inr{({==}, (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(a, top)}, (O.plus(top, a, Rm.room.fit(a, top, end, c, Ft.wide.up(a, ask), te)), (Nt.Wd.adr{r}, ({==}, {==})))))))}))))))}),
        ((wf, (same, (Inr{(Me0.apart.big(y, q, a, top, lt, hs, M.le.or(Me0.Start(q), top)), (K.le.trans(Me0.Old(q), top, Nat.add(a, top), ot, L.le.up(a, top)), ({==}, (fit, (K.le.trans(top, Nat.add(a, top), arg, L.le.up(a, top), L.le.up(Rt.Layout.spare(y), Nat.add(a, top))), le)))))}, (pg2, (Re.engine.later(g, h, gr, ok), (gr, (holds,
          (K.le.refl(Nat.add(a, top)), (Rm0.bounds(y, lq, g, a, top, Nat.add(a, top), from, to, top, full, end, end2, next, b, as, up, K.le.refl(Nat.add(a, top))),
            (rn, ((fit, Inr{K.le.refl(top)}), (K.le.trans(top, end, end2, te, up), dense)))))))))))), Unit{})))
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{Tuple{+hs, +se}, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}} +sp0 Inr{Tuple{+h, Tuple{+end2, Tuple{run, Tuple{+short, Tuple{+gr, Tuple{+no, +why}}}}}}}:
      +rg = {Sp.Regs{Me0.Start(q), Me0.Lim(q), from, to, top, full, end, next} : Sp.Regs}
      +rg1 = {Sp.Regs{Me0.Start(q), Me0.Lim(q), from, to, top, full, end2, next} : Sp.Regs}
      +e = {Rm.Got.full{m, rg1, h} : Rm.Got}
      +f = Ft.near(Nat.add(a, Me0.Start(q)), end, c, Rm.room.two(a, Me0.Start(q), end, U32.to_nat(Sp.Ask.most()), ask, se))
      (e, (D.fun.run(Me0.Room.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Me0.St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==},
          Inl{(Me0.test.room(m, rg, g, us, q, r, a, True{}, placed, f, O.lt.yes(Me0.Lim(q), Nat.add(a, Me0.Start(q)), lt)), ([Nt.Wd.adr{Rm.Room.arg(y, a, top)}], (Nt.Wd.none{}, (Me0.St(m, rg1, h, us), (Me0.room.exp(y, a, top, end, c, ask, te, sp0), (run,
            Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))}),
        ((gr, (no, (why, Me0.since.kept(Me0.Old(q), ks, was, xs, m, r, same)))), short)))

def Ensures(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +us: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>) -> Type:
  @+e: Nat -> @+m: List<&2, Nt.Wd> -> @+r: Sp.Regs -> @+g: Hp.Eng -> @+pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat} -> @+ok: En.Engine(g) -> @+fuel: Sp.Le(2n+Hp.Eng.max(g), k) -> @+room: Re0.Roomy(y, lq, g, e) ->
    Reach(y, lq, k, e, m, r, g, us, fs)

def room.run(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Me0.Was, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Me0.Room.fun(y)} : Maybe<&2, Nt.Fun>},
  +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, bf: Before(y, q, lq, fl, dn, ks, was, r, a, m, s, g, us, cs, xs),
  +sp: Sp.Le(Rt.Layout.spare(y), Sp.Regs.end(Me0.Rest.regs(q, s))), +enough: Sp.Le(2n+Hp.Eng.max(g), k), ens: Ensures(y, lq, k, us, fs), o: Sp.Alt(Sp.Le(Nat.add(a, Me0.Start(q)), Me0.Lim(q)), Sp.Le(1n+Me0.Lim(q), Nat.add(a, Me0.Start(q))))) -> Roomed(y, q, lq, fl, dn, ks, was, 1n+k, r, a, m, s, g, us, xs, fs):
  match s bf sp o:
    case Rm.Rest{+from, +to, +top, +full, +end, +next} b _ Inl{le}:
      room.small(k, y, fine, q, lq, fl, dn, ks, was, fs, found, r, a, ask, m, Rm.Rest{from, to, top, full, end, next}, g, us, cs, xs, b, le)
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{+pf, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}} +sp0 Inr{lt}:
      +s0 = {Rm.Rest{from, to, top, full, end, next} : Rm.Rest}
      room.big(k, y, fine, q, lq, fl, dn, ks, was, fs, found, r, a, ask, m, s0, g, us, cs, xs, (placed, (al, (pf, (holds, (wf, (same, (dense, (pg, (c, (ok, (fit, (te, (rn, (b, as)))))))))))))), lt, sp0,
        ens(Rm.Room.arg(y, a, top), m, Me0.Rest.regs(q, s0), g, pg, ok, enough, roomy(y, q, lq, g, a, top, full, end, al, pg, Wr.old.le(from, to, cs, Me0.Old(q), top, fit), b, as)))

def ensures.of(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +us: List<&2, Nt.Wd>, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(f0, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)),
  same: @+e: Nat -> @+m: List<&2, Nt.Wd> -> @+r: Sp.Regs -> @+g: Hp.Eng -> {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, us), fs) == R.Res.wide(En.Ensure(k, e, m, r, g, f0), us) : Nt.Res}) -> Ensures(y, lq, k, us, fs):
  +e => +m => +r => +g => +pg => +ok => +fuel => +room => reach.wide(y, lq, k, e, m, r, g, us, f0, fs, same(e, m, r, g), Re.ensured.eng(k, y, f0, found, some, e, m, r, g, pg, ok, fuel), room)
