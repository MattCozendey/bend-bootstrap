# lane_room.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Se
import ./plain_gc_ensure.bend as En0
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ./plain_gc_reach.bend as Re0

def Reach(+own9: Gv9.Low, +y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.Alt(
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
      Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end), Sp.Le(e, end))))))),
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Nt.Wd.none{}, Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
      Sp.And(Sp.Le(1n+Sp.Regs.end(r), e), Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h))))))))

def reach.none(+own9: Gv9.Low, +y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +h: Hp.Eng, +end: Nat, run: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Nt.Wd.none{}, Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
  pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h), +up: Sp.Le(Sp.Regs.end(r), end), +lt: Sp.Le(1n+end, e), why: En.Stopped(y, g, h), room: Re.Roomy(y, lq, g, e)) -> Reach(own9, y, lq, k, e, m, r, g, xs, fs):
  match lq room:
    case Sp.Lim.none{} _:
      Inr{(h, (end, (run, (K.le.trans(1n+Sp.Regs.end(r), 1n+end, e, up, lt), (gr, ({==}, why))))))}
    case Sp.Lim.most{+l, +a0} Inl{there}:
      Se.no.both(Reach(own9, y, Sp.Lim.most{l, a0}, k, e, m, r, g, xs, fs), end, e, lt, K.le.trans(e, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end, there, Re.grown.end(g, h, end, pg, gr)))
    case Sp.Lim.most{+l, +a0} Inr{Tuple{nil, rm}}:
      Re.stop.no(Reach(own9, y, Sp.Lim.most{l, a0}, k, e, m, r, g, xs, fs), y, g, h, e, end, pg, lt, nil, rm, why)

def reach.alt(+own9: Gv9.Low, +y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +h: Hp.Eng, +end: Nat, +ok: Bool, to: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res},
  pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h), +up: Sp.Le(Sp.Regs.end(r), end), alt: Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, Sp.And(Sp.Le(1n+end, e), En.Stopped(y, g, h)))), room: Re.Roomy(y, lq, g, e)) -> Reach(own9, y, lq, k, e, m, r, g, xs, fs):
  match alt:
    case Inl{(o, le)}:
      Inl{(h, (end, ((%o : {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res}; to), (pg, (gr, (up, le))))))}
    case Inr{(o, (lt, why))}:
      reach.none(own9, y, lq, k, e, m, r, g, xs, fs, h, end, (%o : {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), Me0.St(m, Hp.Regs.ended(r, end), h, xs)} : Nt.Res}; to), pg, gr, up, lt, why, room)

def reach.wide(+own9: Gv9.Low, +y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +xs: List<&2, Nt.Wd>, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>,
  same: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs) == R.Res.wide(En0.Ensure(own9, k, e, m, r, g, f0), xs) : Nt.Res}, s: En0.Ensured(own9, y, k, e, m, r, g, f0), room: Re.Roomy(y, lq, g, e)) -> Reach(own9, y, lq, k, e, m, r, g, xs, fs):
  (+h, (+end, (+ok, (run, (pg, (gr, (+up, alt))))))) = s
  reach.alt(own9, y, lq, k, e, m, r, g, xs, fs, h, end, ok, Equal.trans(Nt.Res, Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, xs), fs), R.Res.wide(En0.Ensure(own9, k, e, m, r, g, f0), xs), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Me0.St(m, Hp.Regs.ended(r, end), h, xs)}, same,
    Equal.cong(Nt.Res, Nt.Res, z => R.Res.wide(z, xs), En0.Ensure(own9, k, e, m, r, g, f0), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)}, run)), pg, gr, up, alt, room)

def Roomed(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Me0.Was, +k: Nat, +r: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.room()}, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Me0.St(m, Me0.Rest.regs(q, s), g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Sp.And(Me0.Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e), Me0.Fell(e, Me0.Short(y, q, a, s)))))

def test.room(+own9: Gv9.Low, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +q: R.Places, +r: Nat, +a: Nat, +b: Bool, placed: R.Placed(us, q), fit: {Nt.Nat.fits(Nat.add(a, Me0.Start(q))) == True{} : Bool},
  h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{Me0.Lim(q)}, Nt.Wd.adr{Nat.add(a, Me0.Start(q))}) == Some{b} : Maybe<&2, Bool>}) ->
  {Gv9.State.test(own9, Me0.St(m, rg, g, us), Nt.Test.lt{}, Nt.Exp.reg{Rl.Reg.lim()}, Rt.Plus(Nt.Exp.reg{Rl.Reg.start()}, Rt.L(1n)), [Nt.Wd.adr{r}, Nt.Wd.num{a}]) == Some{b} : Maybe<&2, Bool>}:
  match rg q placed fit h:
    case Sp.Regs{+hp, +l, +from, +to, +top, +full, +end, +next} R.Places{+start, +lim, +old} Tuple{e4, Tuple{e9, _}} f t:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(us, 4n), Some{Nt.Wd.adr{start}}, e4) : {Nt.Exp.test.run(Nt.Test.lt{}, Nt.Wds.get(us, 9n), Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{a}})) == Some{b} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(us, 9n), Some{Nt.Wd.adr{lim}}, e9) : {Nt.Exp.test.run(Nt.Test.lt{}, _, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{start}, Nt.Wd.num{a})) == Some{b} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{start}, Nt.Wd.num{a}), Some{Nt.Wd.adr{Nat.add(a, start)}}, O.plus(start, a, f)) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{lim}}, _) == Some{b} : Maybe<&2, Bool>}
      t

def room.small(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Me0.Was, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Me0.Room.fun(y)} : Maybe<&2, Nt.Fun>},
  +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, bf: Me0.Before(y, q, lq, fl, dn, ks, was, r, a, m, s, g, us, cs, xs), +le: Sp.Le(Nat.add(a, Me0.Start(q)), Me0.Lim(q))) ->
  Roomed(own9, y, q, lq, fl, dn, ks, was, 1n+k, r, a, m, s, g, us, xs, fs):
  match s bf:
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{Tuple{+hs, +se}, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}}:
      +rg = {Sp.Regs{Me0.Start(q), Me0.Lim(q), from, to, top, full, end, next} : Sp.Regs}
      +e = {Rm.Got.goes{r, m, rg, g, cs} : Rm.Got}
      +ot = Wr.old.le(from, to, cs, Me0.Old(q), top, fit)
      +f = Ft.near(Nat.add(a, Me0.Start(q)), end, c, Rm.room.two(a, Me0.Start(q), end, U32.to_nat(Sp.Ask.most()), ask, se))
      (e, (D0.fun.run(own9, Me0.Room.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Me0.St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==}, Inr{(test.room(own9, m, rg, g, us, q, r, a, False{}, placed, f, O.lt.no(Me0.Lim(q), Nat.add(a, Me0.Start(q)), le)), (Nt.Wd.adr{r}, ({==}, {==})))}, {==}),
        ((wf, (same, (Inl{({==}, (K.le.refl(Me0.Start(q)), (hs, (fit, te))))}, (pg, (ok, (En.grown.refl(g, Re.engine.le(g, ok)), (holds, (le, (Me0.bounds.small(y, fine, q, lq, g, a, Me0.Start(q), from, to, top, full, end, next, al, ot, b, as),
          (rn, ((fit, Inl{{==}}), (te, dense)))))))))))), Unit{})))

def room.big(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Me0.Was, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Me0.Room.fun(y)} : Maybe<&2, Nt.Fun>},
  +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, bf: Me0.Before(y, q, lq, fl, dn, ks, was, r, a, m, s, g, us, cs, xs), +lt: Sp.Le(1n+Me0.Lim(q), Nat.add(a, Me0.Start(q))),
  +sp: Sp.Le(Rt.Layout.spare(y), Sp.Regs.end(Me0.Rest.regs(q, s))), re: Reach(own9, y, lq, k, Rm.Room.arg(y, a, Rm.Rest.top(s)), m, Me0.Rest.regs(q, s), g, us, fs)) -> Roomed(own9, y, q, lq, fl, dn, ks, was, 1n+k, r, a, m, s, g, us, xs, fs):
  match s bf sp re:
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{Tuple{+hs, +se}, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}} +sp0 Inl{Tuple{+h, Tuple{+end2, Tuple{run, Tuple{+pg2, Tuple{+gr, Tuple{+up, +le}}}}}}}:
      +rg = {Sp.Regs{Me0.Start(q), Me0.Lim(q), from, to, top, full, end, next} : Sp.Regs}
      +rg1 = {Sp.Regs{Me0.Start(q), Me0.Lim(q), from, to, top, full, end2, next} : Sp.Regs}
      +rg2 = {Sp.Regs{top, Nat.add(a, top), from, to, top, full, end2, next} : Sp.Regs}
      +e = {Rm.Got.goes{r, m, rg2, h, cs} : Rm.Got}
      +ot = Wr.old.le(from, to, cs, Me0.Old(q), top, fit)
      +arg = Rm.Room.arg(y, a, top)
      +f = Ft.near(Nat.add(a, Me0.Start(q)), end, c, Rm.room.two(a, Me0.Start(q), end, U32.to_nat(Sp.Ask.most()), ask, se))
      (e, (D0.fun.run(own9, Me0.Room.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Me0.St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==},
          Inl{(test.room(own9, m, rg, g, us, q, r, a, True{}, placed, f, O.lt.yes(Me0.Lim(q), Nat.add(a, Me0.Start(q)), lt)), ([Nt.Wd.adr{arg}], (Nt.Wd.num{0n}, (Me0.St(m, rg1, h, us), (Me0.room.exp(y, a, top, end, c, ask, te, sp0), (run,
            Inr{({==}, (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(a, top)}, (O.plus(top, a, Rm.room.fit(a, top, end, c, Ft.wide.up(a, ask), te)), (Nt.Wd.adr{r}, ({==}, {==})))))))}))))))}, {==}),
        ((wf, (same, (Inr{(Me0.apart.big(y, q, a, top, lt, hs, M.le.or(Me0.Start(q), top)), (K.le.trans(Me0.Old(q), top, Nat.add(a, top), ot, L.le.up(a, top)), ({==}, (fit, (K.le.trans(top, Nat.add(a, top), arg, L.le.up(a, top), L.le.up(Rt.Layout.spare(y), Nat.add(a, top))), le)))))}, (pg2, (Re.engine.later(g, h, gr, ok), (gr, (holds,
          (K.le.refl(Nat.add(a, top)), (Rm.bounds(y, lq, g, a, top, Nat.add(a, top), from, to, top, full, end, end2, next, b, as, up, K.le.refl(Nat.add(a, top))),
            (rn, ((fit, Inr{K.le.refl(top)}), (K.le.trans(top, end, end2, te, up), dense)))))))))))), Unit{})))
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{Tuple{+hs, +se}, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}} +sp0 Inr{Tuple{+h, Tuple{+end2, Tuple{run, Tuple{+short, Tuple{+gr, Tuple{+no, +why}}}}}}}:
      +rg = {Sp.Regs{Me0.Start(q), Me0.Lim(q), from, to, top, full, end, next} : Sp.Regs}
      +rg1 = {Sp.Regs{Me0.Start(q), Me0.Lim(q), from, to, top, full, end2, next} : Sp.Regs}
      +e = {Rm.Got.full{m, rg1, h} : Rm.Got}
      +f = Ft.near(Nat.add(a, Me0.Start(q)), end, c, Rm.room.two(a, Me0.Start(q), end, U32.to_nat(Sp.Ask.most()), ask, se))
      (e, (D0.fun.run(own9, Me0.Room.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Me0.St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==},
          Inl{(test.room(own9, m, rg, g, us, q, r, a, True{}, placed, f, O.lt.yes(Me0.Lim(q), Nat.add(a, Me0.Start(q)), lt)), ([Nt.Wd.adr{Rm.Room.arg(y, a, top)}], (Nt.Wd.none{}, (Me0.St(m, rg1, h, us), (Me0.room.exp(y, a, top, end, c, ask, te, sp0), (run,
            Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))}, {==}),
        ((gr, (no, (why, Me0.since.kept(Me0.Old(q), ks, was, xs, m, r, same)))), short)))

def Ensures(+own9: Gv9.Low, +y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +us: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>) -> Type:
  @+e: Nat -> @+m: List<&2, Nt.Wd> -> @+r: Sp.Regs -> @+g: Hp.Eng -> @+pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat} -> @+ok: En.Engine(g) -> @+fuel: Sp.Le(2n+Hp.Eng.max(g), k) -> @+room: Re.Roomy(y, lq, g, e) ->
    Reach(own9, y, lq, k, e, m, r, g, us, fs)

def room.run(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Me0.Was, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Me0.Room.fun(y)} : Maybe<&2, Nt.Fun>},
  +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rm.Rest, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, bf: Me0.Before(y, q, lq, fl, dn, ks, was, r, a, m, s, g, us, cs, xs),
  +sp: Sp.Le(Rt.Layout.spare(y), Sp.Regs.end(Me0.Rest.regs(q, s))), +enough: Sp.Le(2n+Hp.Eng.max(g), k), ens: Ensures(own9, y, lq, k, us, fs), o: Sp.Alt(Sp.Le(Nat.add(a, Me0.Start(q)), Me0.Lim(q)), Sp.Le(1n+Me0.Lim(q), Nat.add(a, Me0.Start(q))))) -> Roomed(own9, y, q, lq, fl, dn, ks, was, 1n+k, r, a, m, s, g, us, xs, fs):
  match s bf sp o:
    case Rm.Rest{+from, +to, +top, +full, +end, +next} b _ Inl{le}:
      room.small(own9, k, y, fine, q, lq, fl, dn, ks, was, fs, found, r, a, ask, m, Rm.Rest{from, to, top, full, end, next}, g, us, cs, xs, b, le)
    case Rm.Rest{+from, +to, +top, +full, +end, +next} Tuple{+placed, Tuple{+al, Tuple{+pf, Tuple{+holds, Tuple{+wf, Tuple{+same, Tuple{+dense, Tuple{+pg, Tuple{+c, Tuple{+ok, Tuple{+fit, Tuple{+te, Tuple{+rn, Tuple{+b, +as}}}}}}}}}}}}}} +sp0 Inr{lt}:
      +s0 = {Rm.Rest{from, to, top, full, end, next} : Rm.Rest}
      room.big(own9, k, y, fine, q, lq, fl, dn, ks, was, fs, found, r, a, ask, m, s0, g, us, cs, xs, (placed, (al, (pf, (holds, (wf, (same, (dense, (pg, (c, (ok, (fit, (te, (rn, (b, as)))))))))))))), lt, sp0,
        ens(Rm.Room.arg(y, a, top), m, Me0.Rest.regs(q, s0), g, pg, ok, enough, Me0.roomy(y, q, lq, g, a, top, full, end, al, pg, Wr.old.le(from, to, cs, Me0.Old(q), top, fit), b, as)))

def ensures.of(+own9: Gv9.Low, +y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +us: List<&2, Nt.Wd>, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(f0, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)),
  same: @+e: Nat -> @+m: List<&2, Nt.Wd> -> @+r: Sp.Regs -> @+g: Hp.Eng -> {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Me0.St(m, r, g, us), fs) == R.Res.wide(En0.Ensure(own9, k, e, m, r, g, f0), us) : Nt.Res}) -> Ensures(own9, y, lq, k, us, fs):
  +e => +m => +r => +g => +pg => +ok => +fuel => +room => reach.wide(own9, y, lq, k, e, m, r, g, us, f0, fs, same(e, m, r, g), Re0.ensured.eng(own9, k, y, f0, found, some, e, m, r, g, pg, ok, fuel), room)
