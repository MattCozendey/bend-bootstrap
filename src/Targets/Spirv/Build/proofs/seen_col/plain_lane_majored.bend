# lane_majored.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_majored.bend as Me0
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./plain_gc_spec.bend as Sp0
import ./plain_lane_major.bend as M0
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Runtime/proofs/lane_major.bend as M
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../../Compiler/Runtime/proofs/gc_young.bend as Yo
import ./plain_lane_whole.bend as W0
import ../../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ./plain_gc_copy.bend as Cp0
import ../../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ./plain_lane_room.bend as Lm0

def copy.wrap(+own9: Gv9.Low, +f: Bool, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +m: Me0.Words(), +start: Nat, +lim: Nat, +to: Nt.Wd, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng, +us: Me0.Words(), +vs: Me0.Words(), +xs: Sp.Tree, +e2: Nat,
  +args: {Gv9.State.exps(own9, Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us), [Rt.Plus(Rt.Plus(Rt.L(3n), Rt.L(1n)), Rl.Exp.held(Rt.L(4n)))], [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}]) == Some{[Nt.Wd.adr{e2}]} : Maybe<&2, Me0.Words()>},
  +run1: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e2}], Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end1, next), h, us)} : Nt.Res}, +m1: Me0.Words(),
  +run2: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{r}, Nt.Wd.adr{t}, Nt.Wd.num{n}], Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end1, next), h, us), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m1, Me0.Regs.at(start, lim, b, to, t, full, end1, next), h, us)} : Nt.Res},
  +gr: En.Grown(g, h), rest: M0.Ends(own9, f, y, q, lq, fl, dn, ks, was, h, xs, a, vs, M.Code.scan(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Lm.St(m1, Me0.Regs.at(start, lim, b, to, t, full, end1, next), h, us), fs)) ->
  M0.Ends(own9, f, y, q, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.major(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us), fs):
  (+e, (rst, (got, fell))) = rest
  (e, ((Nt.Wd.adr{t}, ({==}, (Nt.Wd.adr{b}, ({==}, ([Nt.Wd.adr{e2}], (Nt.Wd.num{0n}, (Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end1, next), h, us), (args, (run1, Inr{({==},
    ([Nt.Wd.adr{r}, Nt.Wd.adr{t}, Nt.Wd.num{n}], (Nt.Wd.num{0n}, (Lm.St(m1, Me0.Regs.at(start, lim, b, to, t, full, end1, next), h, us), ({==}, (run2, rst))))))}))))))))), (Me0.got.back(y, q, lq, fl, dn, ks, was, g, h, xs, a, e, gr, got), fell)))

def Majored(+own9: Gv9.Low, +f: Bool, +y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +vs: Me0.Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), vs) : Nt.Res}, Sp.And(Lm.Got.is(y, q2, lq, fl, dn, ks, was, g, xs, a, e), Lm.Fell(e, f))))

def Plain(+own9: Gv9.Low, +y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +vs: Me0.Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), vs) : Nt.Res}, Lm.Got.is(y, q2, lq, fl, dn, ks, was, g, xs, a, e)))

def majored(+own9: Gv9.Low, +f: Bool, +y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +vs: Me0.Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.major()}) == Some{M.Major.fun(y)} : Maybe<&2, Nt.Fun>},
  h: M0.Ends(own9, f, y, q2, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.major(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs)) -> Majored(own9, f, y, q2, lq, fl, dn, ks, was, 1n+k, r, n, a, m, rg, g, us, vs, xs, fs):
  (+e, (run, got)) = h
  (e, (D0.fun.run(own9, M.Major.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), vs), found, {==}, run, {==}), got))

def None.ends(+own9: Gv9.Low, +m: Me0.Words(), +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +vs: Me0.Words(), +c: Nt.Ins, +k: Nat, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And(D0.Does(own9, c, k, ls, s, fs, R.Res.wide(Rm.Got.res(e), vs)), Sp.And(Lm.Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e), Me0.Is.full(e, m))))

def Stuck(+own9: Gv9.Low, +y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Sp.And(Lm.Got.is(y, q2, lq, fl, dn, ks, was, g, xs, a, e), Me0.Is.full(e, m))))

def stuck(+own9: Gv9.Low, +y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.major()}) == Some{M.Major.fun(y)} : Maybe<&2, Nt.Fun>},
  h: None.ends(own9, m, y, q2, lq, fl, dn, ks, was, g, xs, a, us, M.Code.major(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs)) -> Stuck(own9, y, q2, lq, fl, dn, ks, was, 1n+k, r, n, a, m, rg, g, us, xs, fs):
  (+e, (run, got)) = h
  (e, (D0.fun.run(own9, M.Major.fun(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==}, run, {==}), got))

def stuck.of(+own9: Gv9.Low, +y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, h: Stuck(own9, y, q2, lq, fl, dn, ks, was, k, r, n, a, m, rg, g, us, xs, fs)) -> Plain(own9, y, q2, lq, fl, dn, ks, was, k, r, n, a, m, rg, g, us, us, xs, fs):
  (+e, (run, (got, _))) = h
  (e, (run, got))

def There(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +m: Me0.Words(), +cs: Me0.Spots(), +us: Me0.Words(), +gp: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat) -> Data:
  +q2 = {R.Places{start, lim, M.Olds(z, b, o)} : R.Places}
  Sp.And(R.Placed(us, R.Places{start, lim, o}), Sp.And({Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{gp}} : Maybe<&2, Nt.Wd>}, Sp.And(Sp.And(Lm.Alone(lq, y, q2), M.Slides(us, z)), Sp.And(Lm.Places.fine(y, q2, end), Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
    Sp.And(En.Engine(g), Sp.And(Rm.Enough(g, k), Sp.And(Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), Sp.And(Sp.And(Sp.And(Sp.Le(Gv9.Lo(own9), o), Sp.Le(Gv9.Lo(own9), M.Olds(z, b, o))), Sp.And(Sp.Le(o, M.Dest(z, b, o)), Sp.Le(M.Dest(z, b, o), t))), Sp.And(Sp.Spots.aged(cs, o, t, b),
      Sp.And(Yo.Shut(Yo.Under(cs), M.Olds(z, b, o), M.Dest(z, b, o)), Sp.And(M.Fresh(dn, M.Olds(z, b, o), M.Dest(z, b, o)), Sp.And(Sp.Le(Nat.add(gp, Mk.Size(Yo.Young(cs))), Nat.sub(t, b)), Sp.And(Sp.And(Sp.Le(t, end), Sp.Le(Nat.add(Sp.Tree.count(xs), r), t)),
        Sp.And(Sp.And(M.Counted(lq, y, Yo.Young(cs), Sp.Tree.count(xs), b, o, z, t), Sp.And(Re.Bound(y, lq, g, full), Sp.And(Mj.Later(y, lq, b, a, t, end), Re.Roomy(y, lq, g, Me0.Arg(Sp.Tree.count(xs), t, b, gp))))),
          Sp.And(Sp.And(W.Outside(ks, o, Me0.Most(g)), Sp.And(Sh.Cells(ks), Sh.High(ks))), Sp.And(Lm.Since(0n, ks, was, xs, m, r), Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sh.Sees.list(xs, m, Nil{}, cs, ks, r)))))))))))))))))))

def major.reached(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: W.Fixed(y, lq, f0, fs, xs, a), +m: Me0.Words(), +cs: Me0.Spots(), +us: Me0.Words(), +gp: Nat, +g: Hp.Eng, +r: Nat, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +th: There(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, m, cs, us, gp, g, xs, a, r, b, t, full, end),
  +h: Hp.Eng, +end1: Nat, +ok1: En.Engine(h), +pg1: {end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +gr: En.Grown(g, h), +up: Sp.Le(end, end1), +le: Sp.Le(Me0.Arg(Sp.Tree.count(xs), t, b, gp), end1), rc: Sh.Reached(xs, m, Nil{}, cs, ks, Sp.At.list{r}), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, 0n, o)) ->
  M0.Ends(own9, M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, h, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Lm.St(Cp.Copied(Sp.Tree.count(xs), m, r, t), Me0.Regs.at(start, lim, b, to, t, full, end1, next), h, us), fs):
  (+placed, (+eg, ((+al, +ez), ((+hs, +se), (+pg, (+ok, (+enough, (+sp, (((+fo, +fo2), (+od, +dt)), (+ages, (+shut2, (+fr, (+held, ((+te, +rn), ((+co, (+bd, (+lt, +room))), ((+out, (+ck, +hk)), (+st, (+wf, +see)))))))))))))))))) = th
  (+js, (+cj, (+cl, (+sj, +sjs)))) = rc
  +n = Sp.Tree.count(xs)
  +m1 = Cp.Copied(n, m, r, t)
  +hi = Me0.Most(g)
  +fb = Wr.aged.from(cs, o, t, b, ages)
  +ob = L.fst(Sp.Le(o, b), Sp.Le(b, t), fb)
  +bt = L.snd(Sp.Le(o, b), Sp.Le(b, t), fb)
  +ot = K.le.trans(o, b, t, ob, bt)
  +four = K.le.trans(Gv9.Lo(own9), o, t, fo, ot)
  +fy = Yo.parts.young(cs, o, t, b, ages)
  +shut = Yo.parts.under(cs, o, t, b, ages)
  +enough1 = Mj.enough.later(g, h, k, gr, enough)
  +eh = Me0.end.most(g, h, end1, ok1, pg1, gr)
  +nt1 = K.le.trans(Nat.add(n, t), Me0.Arg(n, t, b, gp), end1, L.le.up(Me0.Held(t, b, gp), Nat.add(n, t)), le)
  +nt = K.le.trans(Nat.add(n, t), end1, hi, nt1, eh)
  +he = K.le.trans(Nat.add(Mk.Size(Yo.Young(cs)), Nat.add(n, t)), Me0.Arg(n, t, b, gp), end1, L.le.right(Mk.Size(Yo.Young(cs)), Me0.Held(t, b, gp), Nat.add(n, t), Me0.size.held(gp, Mk.Size(Yo.Young(cs)), Nat.sub(t, b), held)), le)
  +sk = W.keeps.last(cs, ks, m, m1, W.copied.keeps(m, cs, ks, n, r, t, o, b, hi, ages, out, Gv9.four(own9, t, four), ot, nt))
  +oj = W.outside.sub(js, ks, o, hi, out, sj)
  +sjj = W.keeps.last(cs, js, m, m1, W.copied.keeps(m, cs, js, n, r, t, o, b, hi, ages, oj, Gv9.four(own9, t, four), ot, nt))
  +hj = Sh.high.sub(js, ks, hk, sj)
  +cl1 = Sh.closed.stay(js, js, m, m1, sjj, L.fst(Hp.Spots.same(js, m, m1), {Hp.Mem.words(2n, m1, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : Me0.Words()}, sjj), cl)
  W0.go.roots(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, fx, us, h, b, t, full, end1, next, hi, Yo.Young(cs), Yo.Under(cs), (placed, ((al, ez), ((hs, K.le.trans(start, end, end1, se, up)), (pg1, (ok1, (enough1, (((fo, fo2), (od, dt)), ((ob, bt), ((shut, shut2), (fy, (fr, (he, ((co, (Re.bound.later(y, lq, g, h, full, gr, bd), Mj.later.up(y, lq, b, a, t, end, end1, lt, up))), ((out, eh), (ck, hk))))))))))))))),
    r, to, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Me0.pages.up(y, g, h, sp, gr), m1, js, ((cj, (cl1, sj)), (Lm.since.next(0n, 0n, ks, was, xs, m, r, m1, t, st, K.le.of_zero(t), sk, W.copied.went(xs, m, cs, ks, r, t, o, b, hi, ages, out, Gv9.four(own9, t, four), ot, nt, ck, see)), (M.flat.low(m, Hp.Mem.words(n, m, r), t, fl, Gv9.two(own9, t, four), wf),
      W.copied.sees(xs, m, cs, js, r, t, o, b, hi, ages, oj, Gv9.four(own9, o, fo), ot, nt, cj, hj, cl1, sjs)))), sk9)

def major.there(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: W.Fixed(y, lq, f0, fs, xs, a), +m: Me0.Words(), +cs: Me0.Spots(), +us: Me0.Words(), +gp: Nat, +g: Hp.Eng, +r: Nat, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +th: There(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, m, cs, us, gp, g, xs, a, r, b, t, full, end),
  +h: Hp.Eng, +end1: Nat, +run: {Sp0.Fn.run(own9, 1n+k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{Me0.Arg(Sp.Tree.count(xs), t, b, gp)}], Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end1, next), h, us)} : Nt.Res},
  +pg1: {end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +gr: En.Grown(g, h), +up: Sp.Le(end, end1), +le: Sp.Le(Me0.Arg(Sp.Tree.count(xs), t, b, gp), end1), +lr9: Sp.Le(o, r), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, 0n, o)) ->
  M0.Ends(own9, M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.major(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us), fs):
  (+fine, ((+old, +new0), (+few, (+asks, +ask)))) = fx
  (+placed, (+eg, ((+al, +ez), ((+hs, +se), (+pg, (+ok, (+enough, (+sp, (((+fo, +fo2), (+od, +dt)), (+ages, (+shut2, (+fr, (+held, ((+te, +rn), ((+co, (+bd, (+lt, +room))), ((+out, (+ck, +hk)), (+st, (+wf, +see)))))))))))))))))) = th
  +n = Sp.Tree.count(xs)
  +fb = Wr.aged.from(cs, o, t, b, ages)
  +ob = L.fst(Sp.Le(o, b), Sp.Le(b, t), fb)
  +bt = L.snd(Sp.Le(o, b), Sp.Le(b, t), fb)
  +ok1 = Re.engine.later(g, h, gr, ok)
  +c = En.cap.of(g, end, ok, pg)
  +c1 = En.cap.of(h, end1, ok1, pg1)
  +nt = K.le.trans(Nat.add(n, t), Me0.Arg(n, t, b, gp), end1, L.le.up(Me0.Held(t, b, gp), Nat.add(n, t)), le)
  +gt = K.le.trans(gp, Nat.add(gp, Mk.Size(Yo.Young(cs))), Nat.sub(t, b), K.le.add(gp, Mk.Size(Yo.Young(cs))), held)
  +rg1 = Me0.Regs.at(start, lim, b, to, t, full, end1, next)
  copy.wrap(own9, M.Near(y, a, t, M.Dest(z, b, o)), 1n+k, y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, fs, r, n, a, t, b, m, start, lim, to, full, end, end1, next, g, h, us, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), xs, Me0.Arg(n, t, b, gp), Me0.arg.exp(us, n, t, b, gp, end, c, Lm.few.ask(lq, n, few), te, bt, gt, eg), run, Cp.Copied(n, m, r, t),
    W0.lane.ret(own9, 9n, 1n+k, [Nt.Wd.adr{r}, Nt.Wd.adr{t}, Nt.Wd.num{n}], m, rg1, h, us, R.Places{start, lim, o}, placed, y, f0, fs, (old, new0), {==}, Cp.Done(n, m, rg1, h, r, t),
      Cp0.copy.run(own9, 1n+k, n, m, rg1, h, f0, Fu.copy(y, f0, old), r, t, end1, pg1, c1, (rn, nt), K.le.trans(Gv9.Lo(own9), o, t, fo, K.le.trans(o, b, t, ob, bt)), Mj.steps.below(h, k, n, end1, ok1, pg1, Mj.enough.later(g, h, k, gr, enough), K.le.trans(n, Nat.add(n, t), end1, K.le.add(n, t), nt)), K.le.trans(Gv9.Lo(own9), o, r, fo, lr9), Gv9.lane.out(own9, ks, 0n, 0n, 0n, o, Me0.Most(g), t, n, out, sk9, K.le.trans(o, b, t, ob, bt), K.le.trans(Nat.add(n, t), end1, Me0.Most(g), nt, Gv9.lane.most(g, h, end1, gr, ok1, pg1))), Gv9.lane.out(own9, ks, 0n, 0n, 0n, o, Me0.Most(g), r, n, out, sk9, lr9, K.le.trans(Nat.add(n, r), t, Me0.Most(g), rn, K.le.trans(t, end, Me0.Most(g), te, K.le.trans(end, end1, Me0.Most(g), up, Gv9.lane.most(g, h, end1, gr, ok1, pg1))))))),
    gr, major.reached(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, fx, m, cs, us, gp, g, r, b, to, t, full, end, next, th, h, end1, ok1, pg1, gr, up, le, Sh.reach(xs, m, Nil{}, cs, ks, Sp.At.list{r}, see), sk9))

def major.none(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: W.Fixed(y, lq, f0, fs, xs, a), +m: Me0.Words(), +cs: Me0.Spots(), +us: Me0.Words(), +gp: Nat, +g: Hp.Eng, +r: Nat, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +th: There(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, m, cs, us, gp, g, xs, a, r, b, t, full, end),
  +h: Hp.Eng, +end1: Nat, +run: {Sp0.Fn.run(own9, 1n+k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{Me0.Arg(Sp.Tree.count(xs), t, b, gp)}], Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us), fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end1, next), h, us)} : Nt.Res},
  +why: Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h)))) ->
  None.ends(own9, m, y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, us, M.Code.major(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Lm.St(m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us), fs):
  (_, (_, (+few, _))) = fx
  (+placed, (+eg, ((+al, +ez), ((+hs, +se), (+pg, (+ok, (+enough, (+sp, (((+fo, +fo2), (+od, +dt)), (+ages, (+shut2, (+fr, (+held, ((+te, +rn), ((+co, (+bd, (+lt, +room))), ((+out, (+ck, +hk)), (+st, (+wf, +see)))))))))))))))))) = th
  +n = Sp.Tree.count(xs)
  +bt = L.snd(Sp.Le(o, b), Sp.Le(b, t), Wr.aged.from(cs, o, t, b, ages))
  +gt = K.le.trans(gp, Nat.add(gp, Mk.Size(Yo.Young(cs))), Nat.sub(t, b), K.le.add(gp, Mk.Size(Yo.Young(cs))), held)
  +rg1 = Me0.Regs.at(start, lim, b, to, t, full, end1, next)
  (Rm.Got.full{m, rg1, h}, ((Nt.Wd.adr{t}, ({==}, (Nt.Wd.adr{b}, ({==}, ([Nt.Wd.adr{Me0.Arg(n, t, b, gp)}], (Nt.Wd.none{}, (Lm.St(m, rg1, h, us), (Me0.arg.exp(us, n, t, b, gp, end, En.cap.of(g, end, ok, pg), Lm.few.ask(lq, n, few), te, bt, gt, eg), (run,
    Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))))), (Me0.none.got(y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, h, xs, a, m, rg1, why, Lm.since.kept(0n, ks, was, xs, m, r, st)), {==})))

def major.two(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: W.Fixed(y, lq, f0, fs, xs, a), +m: Me0.Words(), +cs: Me0.Spots(), +us: Me0.Words(), +gp: Nat, +g: Hp.Eng, +r: Nat, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +th: There(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, m, cs, us, gp, g, xs, a, r, b, t, full, end),
  re: Lm0.Reach(own9, y, lq, 1n+k, Me0.Arg(Sp.Tree.count(xs), t, b, gp), m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us, fs), +lr9: Sp.Le(o, r), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, 0n, o)) -> Sp.Alt(Majored(own9, M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), xs, fs), Stuck(own9, y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us, xs, fs)):
  (+fine, ((+old, +new0), (+few, (+asks, +ask)))) = fx
  match re:
    case Inl{(+h, (+end1, (+run, (+pg1, (+gr, (+up, +le))))))}:
      Inl{majored(own9, M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, 1n+k, r, Sp.Tree.count(xs), a, m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), xs, fs, W.found.major(y, fs, new0),
        major.there(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, (fine, ((old, new0), (few, (asks, ask)))), m, cs, us, gp, g, r, b, to, t, full, end, next, th, h, end1, run, pg1, gr, up, le, lr9, sk9))}
    case Inr{(+h, (+end1, (+run, (_, +why))))}:
      Inr{stuck(own9, y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, 1n+k, r, Sp.Tree.count(xs), a, m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us, xs, fs, W.found.major(y, fs, new0),
        major.none(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, (fine, ((old, new0), (few, (asks, ask)))), m, cs, us, gp, g, r, b, to, t, full, end, next, th, h, end1, run, why))}

def major.run(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: W.Fixed(y, lq, f0, fs, xs, a), +m: Me0.Words(), +cs: Me0.Spots(), +us: Me0.Words(), +gp: Nat, +g: Hp.Eng, +r: Nat, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +th: There(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, m, cs, us, gp, g, xs, a, r, b, t, full, end), +lr9: Sp.Le(o, r), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, 0n, o)) -> Sp.Alt(Majored(own9, M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), xs, fs), Stuck(own9, y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us, xs, fs)):
  (+fine, ((+old, +new0), (+few, (+asks, +ask)))) = fx
  (+placed, (+eg, ((+al, +ez), ((+hs, +se), (+pg, (+ok, (+enough, (+sp, (((+fo, +fo2), (+od, +dt)), (+ages, (+shut2, (+fr, (+held, ((+te, +rn), ((+co, (+bd, (+lt, +room))), ((+out, (+ck, +hk)), (+st, (+wf, +see)))))))))))))))))) = th
  +rg = Me0.Regs.at(start, lim, b, to, t, full, end, next)
  major.two(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, (fine, ((old, new0), (few, (asks, ask)))), m, cs, us, gp, g, r, b, to, t, full, end, next, (placed, (eg, ((al, ez), ((hs, se), (pg, (ok, (enough, (sp, (((fo, fo2), (od, dt)), (ages, (shut2, (fr, (held, ((te, rn), ((co, (bd, (lt, room))), ((out, (ck, hk)), (st, (wf, see)))))))))))))))))),
    Lm0.ensures.of(own9, y, lq, 1n+k, us, f0, fs, Fu.ensure(y, f0, old), Mj.fine.grow(y, fine), +e => +mm => +rr => +gg => W0.lane.run(own9, 8n, 1n+k, [Nt.Wd.adr{e}], mm, rr, gg, us, R.Places{start, lim, o}, placed, y, f0, fs, (old, new0), {==}),
      Me0.Arg(Sp.Tree.count(xs), t, b, gp), m, rg, g, pg, ok, K.le.succ(2n+Hp.Eng.max(g), k, Mj.steps.max(g, k, enough)), room), lr9, sk9)

def Young.there(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +m: Me0.Words(), +cs: Me0.Spots(), +us: Me0.Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat) -> Data:
  +q = {R.Places{start, lim, o} : R.Places}
  Sp.And(R.Placed(us, q), Sp.And({Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}, Sp.And(Sp.And(Lm.Alone(lq, y, q), M.Slides(us, o)), Sp.And(Lm.Places.fine(y, q, end), Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
    Sp.And(En.Engine(g), Sp.And(Rm.Enough(g, k), Sp.And(Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), Sp.And(Sp.And(Sp.Le(Gv9.Lo(own9), o), Sp.Le(1n+Rt.Layout.start(y), o)), Sp.And(Sp.Spots.aged(cs, o, t, b), Sp.And(M.Fresh(dn, o, b), Sp.And(Sp.And(Sp.Le(t, end), Sp.Le(Nat.add(Sp.Tree.count(xs), r), t)),
      Sp.And(Sp.And(Me0.Sized(lq, Yo.Young(cs), Sp.Tree.count(xs), b, t), Sp.And(Re.Bound(y, lq, g, full), Sp.And(Mj.Later(y, lq, b, a, t, end), Re.Roomy(y, lq, g, Mj.Major.arg(Sp.Tree.count(xs), t, b))))),
        Sp.And(Sp.And(W.Outside(ks, o, Me0.Most(g)), Sp.And(Sh.Cells(ks), Sh.High(ks))), Sp.And(Lm.Since(0n, ks, was, xs, m, r), Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sh.Sees.list(xs, m, Nil{}, cs, ks, r)))))))))))))))))

def majored.plain(+own9: Gv9.Low, +f: Bool, +y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +vs: Me0.Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, h: Majored(own9, f, y, q2, lq, fl, dn, ks, was, k, r, n, a, m, rg, g, us, vs, xs, fs)) ->
  Plain(own9, y, q2, lq, fl, dn, ks, was, k, r, n, a, m, rg, g, us, vs, xs, fs):
  (+e, (run, (got, _))) = h
  (e, (run, got))

def ends.at(+own9: Gv9.Low, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +a: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, +vs: Me0.Words(), +ws: Me0.Words(), e: {vs == ws : Me0.Words()},
  h: Plain(own9, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, k, r, Sp.Tree.count(xs), a, m, rg, g, us, vs, xs, fs)) -> Plain(own9, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, k, r, Sp.Tree.count(xs), a, m, rg, g, us, ws, xs, fs):
  %e : Plain(own9, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, k, r, Sp.Tree.count(xs), a, m, rg, g, us, _, xs, fs)
  h

def young.end(+own9: Gv9.Low, +f: Bool, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +a: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, +o2: Nat, +vs: Me0.Words(), +eo: {o2 == o : Nat}, +ev: {vs == us : Me0.Words()},
  h: Sp.Alt(Majored(own9, f, y, R.Places{start, lim, o2}, lq, fl, dn, ks, was, k, r, Sp.Tree.count(xs), a, m, rg, g, us, vs, xs, fs), Stuck(own9, y, R.Places{start, lim, o2}, lq, fl, dn, ks, was, k, r, Sp.Tree.count(xs), a, m, rg, g, us, xs, fs))) ->
  Plain(own9, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, k, r, Sp.Tree.count(xs), a, m, rg, g, us, us, xs, fs):
  match h:
    case Inl{x}:
      %eo : Plain(own9, y, R.Places{start, lim, _}, lq, fl, dn, ks, was, k, r, Sp.Tree.count(xs), a, m, rg, g, us, us, xs, fs)
      ends.at(own9, y, start, lim, o2, lq, fl, dn, ks, was, k, r, a, m, rg, g, us, xs, fs, vs, us, ev, majored.plain(own9, f, y, R.Places{start, lim, o2}, lq, fl, dn, ks, was, k, r, Sp.Tree.count(xs), a, m, rg, g, us, vs, xs, fs, x))
    case Inr{x}:
      %eo : Plain(own9, y, R.Places{start, lim, _}, lq, fl, dn, ks, was, k, r, Sp.Tree.count(xs), a, m, rg, g, us, us, xs, fs)
      stuck.of(own9, y, R.Places{start, lim, o2}, lq, fl, dn, ks, was, k, r, Sp.Tree.count(xs), a, m, rg, g, us, xs, fs, x)

def major.young(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: W.Fixed(y, lq, f0, fs, xs, a), +m: Me0.Words(), +cs: Me0.Spots(), +us: Me0.Words(), +g: Hp.Eng, +r: Nat, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd,
  +th: Young.there(own9, k, y, start, lim, o, lq, fl, dn, ks, was, m, cs, us, g, xs, a, r, b, t, full, end), +lr9: Sp.Le(o, r), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, 0n, o)) -> Plain(own9, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us, us, xs, fs):
  (+placed, (+eg, ((+al, +ez), (+pf, (+pg, (+ok, (+enough, (+sp, ((+fo, +so), (+ages, (+fr, (+tr, ((+sz, (+bd, (+lt, +room))), (+outs, (+st, (+wf, +see)))))))))))))))) = th
  +n = Sp.Tree.count(xs)
  +fb = Wr.aged.from(cs, o, t, b, ages)
  +ob = L.fst(Sp.Le(o, b), Sp.Le(b, t), fb)
  +bt = L.snd(Sp.Le(o, b), Sp.Le(b, t), fb)
  +ed = Me0.dest.young(b, o)
  +eo = Me0.olds.young(b, o)
  +sd = {Equal.sym(Nat, M.Dest(o, b, o), b, ed) : {b == M.Dest(o, b, o) : Nat}}
  +so2 = {Equal.sym(Nat, M.Olds(o, b, o), o, eo) : {o == M.Olds(o, b, o) : Nat}}
  +al2 = {(%so2 : Lm.Alone(lq, y, R.Places{start, lim, _}); al) : Lm.Alone(lq, y, R.Places{start, lim, M.Olds(o, b, o)})}
  +pf2 = {(%so2 : Lm.Places.fine(y, R.Places{start, lim, _}, end); pf) : Lm.Places.fine(y, R.Places{start, lim, M.Olds(o, b, o)}, end)}
  +fo2 = {(%so2 : Sp.Le(Gv9.Lo(own9), _); fo) : Sp.Le(Gv9.Lo(own9), M.Olds(o, b, o))}
  +od = {(%sd : Sp.Le(o, _); ob) : Sp.Le(o, M.Dest(o, b, o))}
  +bt2 = {(%sd : Sp.Le(_, t); bt) : Sp.Le(M.Dest(o, b, o), t)}
  +shut2 = {(%so2 : Yo.Shut(Yo.Under(cs), _, M.Dest(o, b, o)); %sd : Yo.Shut(Yo.Under(cs), o, _); Yo.parts.under(cs, o, t, b, ages)) : Yo.Shut(Yo.Under(cs), M.Olds(o, b, o), M.Dest(o, b, o))}
  +fr2 = {(%so2 : M.Fresh(dn, _, M.Dest(o, b, o)); %sd : M.Fresh(dn, o, _); fr) : M.Fresh(dn, M.Olds(o, b, o), M.Dest(o, b, o))}
  +held = Me0.young.held(Mk.Size(Yo.Young(cs)), b, t, Mk.size.le(Yo.Young(cs), b, t, Yo.parts.young(cs, o, t, b, ages)))
  +room2 = {(%Equal.sym(Nat, Nat.sub(Nat.sub(t, b), 0n), Nat.sub(t, b), K.sub.zero(Nat.sub(t, b))) : Re.Roomy(y, lq, g, Nat.add(_, Nat.add(n, t))); room) : Re.Roomy(y, lq, g, Me0.Arg(n, t, b, 0n))}
  +ev = {(%so2 : {M.With.old(M.With.gaps(us), _) == us : Me0.Words()}; Me0.regs.young(us, start, lim, o, placed, eg)) : {M.With.old(M.With.gaps(us), M.Olds(o, b, o)) == us : Me0.Words()}}
  young.end(own9, M.Near(y, a, t, M.Dest(o, b, o)), y, start, lim, o, lq, fl, dn, ks, was, 2n+k, r, a, m, Me0.Regs.at(start, lim, b, to, t, full, end, next), g, us, xs, fs, M.Olds(o, b, o), M.With.old(M.With.gaps(us), M.Olds(o, b, o)), eo, ev,
    major.run(own9, k, y, start, lim, o, o, lq, fl, dn, ks, was, f0, fs, xs, a, fx, m, cs, us, 0n, g, r, b, to, t, full, end, next, (placed, (eg, ((al2, ez), (pf2, (pg, (ok, (enough, (sp, (((fo, fo2), (od, bt2)), (ages, (shut2, (fr2, (held, (tr, ((Me0.counted.young(y, lq, Yo.Young(cs), n, b, start, lim, o, t, ed, al, sz), (bd, (lt, room2))), (outs, (st, (wf, see)))))))))))))))))), lr9, sk9))
