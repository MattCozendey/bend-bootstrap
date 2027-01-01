# lane_halted.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend)

import Base
import ../../../../../Compiler/Runtime/proofs/lane_halted.bend as Me0
import ../seen_col/plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../seen_col/plain_lane_majored.bend as J0
import ../seen_col/plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/lane_major.bend as M
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../../Compiler/Runtime/proofs/lane_majored.bend as J
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Runtime/proofs/lane_sweep.bend as Sw
import ../../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../../Compiler/Runtime/proofs/gc_young.bend as Yo
import ../seen_col/plain_lane_gather.bend as G0
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_gather.bend as Ga
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../seen_col/plain_gc_ensure.bend as En0
import ../../../../../Compiler/Runtime/proofs/lane_gathered.bend as Gd
import ../seen_col/plain_gc_reach.bend as Re0
import ../../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../seen_col/plain_lane_scan.bend as Lc0
import ../../../../../Compiler/Runtime/proofs/lane_base.bend as Lb
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../../Compiler/Runtime/proofs/lane_scan.bend as Lc
import ../../../../../Compiler/Runtime/proofs/gc_look.bend as Lk
import ../../../../../Compiler/Runtime/proofs/gc_lows.bend as Lws

# the rule shuts no place, and the old space is where it may touch
def No(+own9: Gv9.Low, +o: Nat) -> Data:
  Sp.And({Nil{} == Gv9.Low.shut(own9) : List<&2, Sp.Spot>}, Sp.Le(Gv9.Lo(own9), o))

def fst.of(+own9: Gv9.Low, +o: Nat, h: No(own9, o)) -> Sp.Le(Gv9.Lo(own9), o):
  (_, le) = h
  le

def kin.of(+own9: Gv9.Low, +o: Nat, +ks: Me0.Spots(), +c: Nat, +sn: Nat, +e: Nat, +b: Nat, h: No(own9, o)) -> Gv9.Kin(Gv9.Low.shut(own9), ks, c, sn, e, b):
  (e0, _) = h
  %e0 : Gv9.Kin(_, ks, c, sn, e, b)
  Unit{}

def Ends(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +y: Rt.Layout, +q2: R.Places, +fl: Nt.Wd, +ks: Me0.Spots(), +was: Lm.Was, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +us: Me0.Words(), +vs: Me0.Words(), +c: Nt.Ins, +k: Nat, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Me0.Words(), ws => Sp.And(D0.Does(own9, c, k, ls, s, fs, R.Res.wide(Rm.Got.res(e), ws)), Sp.And(Lm.Got.is(y, q2, Me0.None(), fl, dn, ks, was, g, xs, a, e), Me0.Then(ex, was, e, us, vs, ws)))))

def moved.of(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +y: Rt.Layout, +q2: R.Places, +fl: Nt.Wd, +ks: Me0.Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +vs: Me0.Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, +z: Nat, +top: Nat, ai: Me0.Aimed(ex, was, y, a, z, m, top),
  h: Sp.Alt(J0.Majored(own9, M.Near(y, a, top, z), y, q2, Me0.None(), fl, dn, ks, was, k, r, n, a, m, rg, g, us, vs, xs, fs), J0.Stuck(own9, y, q2, Me0.None(), fl, dn, ks, was, k, r, n, a, m, rg, g, us, xs, fs))) ->
  Me0.Moved(ex, dn, y, q2, fl, ks, was, g, xs, a, us, vs, Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs)):
  match h:
    case Inl{Tuple{+e, Tuple{run, Tuple{got, fell}}}}:
      (e, (vs, (run, (got, Me0.then.vs(ex, was, e, y, a, z, m, top, us, vs, ai, fell)))))
    case Inr{Tuple{+e, Tuple{run, Tuple{got, f}}}}:
      (e, (us, (run, (got, Me0.then.us(ex, was, e, y, a, z, m, top, us, vs, ai, f)))))

def major.stop(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +top: Nat, +cs: Me0.Spots(), +next: Nt.Wd,
  +seen: Me0.Seen(o, z, gp, fl, ks, was, xs, r, m, top, cs), +four: Sp.Le(Gv9.Lo(own9), o), +oz: Sp.Le(o, z), +h: Hp.Eng, +end1: Nat, +held: Me0.Held(k, y, start, lim, o, h, end1), +te: Sp.Le(top, end1), +out: W.Outside(ks, o, G.Most(h)), ai: Me0.Aimed(ex, was, y, a, z, m, top), +sk9: No(own9, o), +rr9: Sp.Le(o, r)) ->
  Me0.Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, h, xs, a, us, Me0.After(us, z), Sp0.Fn.run(own9, 2n+k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Lm.St(m, J.Regs.at(start, lim, o, Nt.Wd.adr{Me0.Unto(dn, o)}, top, 0n, end1, next), h, us), fs)):
  (+fine, (+linked, (+asks, (+placed, (+eg, (+ez, (+ck, +hk))))))) = known
  ((+fc, (+sz, +zt)), (+see, (+wf, (+st, +rn)))) = seen
  (+pg, (+ok, (+enough, (+pf, +sp)))) = held
  +ed = {Equal.sym(Nat, M.Dest(z, o, o), z, Me0.dest.all(z, o)) : {z == M.Dest(z, o, o) : Nat}}
  +eo = {Equal.sym(Nat, M.Olds(z, o, o), z, Me0.olds.all(z, o)) : {z == M.Olds(z, o, o) : Nat}}
  +o2 = M.Olds(z, o, o)
  +d = M.Dest(z, o, o)
  +nu = {Equal.sym(Me0.Spots(), Yo.Under(cs), Nil{}, Me0.under.fit(cs, o, top, fc)) : {Nil{} == Yo.Under(cs) : Me0.Spots()}}
  +shut = {(%nu : Yo.Shut(_, o2, d); Equal.trans(Nat, d, z, o2, Me0.dest.all(z, o), eo)) : Yo.Shut(Yo.Under(cs), o2, d)}
  +size = {K.le.trans(Nat.add(gp, Mk.Size(Yo.Young(cs))), Nat.add(gp, Mk.Size(cs)), Nat.sub(top, o), K.le.mono(gp, Mk.Size(Yo.Young(cs)), Mk.Size(cs), G.size.young(cs)), sz) : Sp.Le(Nat.add(gp, Mk.Size(Yo.Young(cs))), Nat.sub(top, o))}
  +f4 = {(%eo : Sp.Le(Gv9.Lo(own9), _); K.le.trans(Gv9.Lo(own9), o, z, four, oz)) : Sp.Le(Gv9.Lo(own9), o2)}
  +fr = {(%eo : M.Fresh(dn, _, d); %ed : M.Fresh(dn, z, _); G.fresh.old(dn, z)) : M.Fresh(dn, o2, d)}
  +od = {(%ed : Sp.Le(o, _); oz) : Sp.Le(o, d)}
  +dt = {(%ed : Sp.Le(_, top); zt) : Sp.Le(d, top)}
  +rg = J.Regs.at(start, lim, o, Nt.Wd.adr{Me0.Unto(dn, o)}, top, 0n, end1, next)
  moved.of(own9, ex, dn, y, R.Places{start, lim, z}, fl, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, rg, h, us, Me0.After(us, z), xs, fs, z, top, ai,
    (%Me0.dest.all(z, o) : Sp.Alt(J0.Majored(own9, M.Near(y, a, top, _), y, R.Places{start, lim, z}, Me0.None(), fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, rg, h, us, Me0.After(us, z), xs, fs), J0.Stuck(own9, y, R.Places{start, lim, z}, Me0.None(), fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, rg, h, us, xs, fs));
      %Me0.olds.all(z, o) : Sp.Alt(J0.Majored(own9, M.Near(y, a, top, M.Dest(z, o, o)), y, R.Places{start, lim, _}, Me0.None(), fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, rg, h, us, M.With.old(M.With.gaps(us), _), xs, fs), J0.Stuck(own9, y, R.Places{start, lim, _}, Me0.None(), fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, rg, h, us, xs, fs));
      J0.major.run(own9, k, y, start, lim, o, z, Me0.None(), fl, dn, ks, was, Rt.Runtime.funs.of(y), fs, xs, a, (fine, ((Sw.funs.self(y), linked), asks)), m, cs, us, gp, h, r, o, Nt.Wd.adr{Me0.Unto(dn, o)}, top, 0n, end1, next,
        (placed, (eg, ((Unit{}, ez), (pf, (pg, (ok, (enough, (sp, (((four, f4), (od, dt)), (Yo.fit.aged(cs, o, top, fc), (shut, (fr, (size, ((te, rn), ((Unit{}, (Unit{}, (Unit{}, Unit{}))), ((out, (ck, hk)), (st, (wf, see)))))))))))))))))), rr9, kin.of(own9, o, ks, 0n, 0n, 0n, o, sk9))))

def Major(+own9: Gv9.Low, +dn: Bool, +k: Nat, +start: Nat, +lim: Nat, +o: Nat, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +m: Me0.Words(), +r: Nat, +n: Nat, +a: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +h: Hp.Eng) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, J.Regs.at(start, lim, o, Nt.Wd.adr{Me0.Unto(dn, o)}, top, 0n, end, next), h, us), fs)

def check.goes(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Me0.Words(), +top: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng, +ct: Sp.Le(Me0.Unto(dn, o), top), +gr: En.Grown(g, h),
  +exp: Me0.Late.exp(y, us, o, gp, a, top), +run: {G0.Ensure(own9, k, R.Places{start, lim, o}, fs, us, m, o, Me0.Unto(dn, o), top, 0n, end, next, g, Me0.Late(y, o, gp, a, top)) == Nt.Res.ret{Nt.Wd.num{0n}, Me0.Now(dn, start, lim, o, us, m, top, end1, next, h)} : Nt.Res},
  mj: Me0.Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, h, xs, a, us, Me0.After(us, z), Major(own9, dn, k, start, lim, o, fs, us, m, r, n, a, top, end1, next, h))) ->
  Ends(own9, ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, Me0.After(us, z), G.Code.check(y), k, Ga.Ls(r, n, a, 0n, o, Me0.Unto(dn, o)), Me0.Now(dn, start, lim, o, us, m, top, end, next, g), fs):
  (+e, (+ws, (go, (got, th)))) = mj
  (e, (ws, (([Nt.Wd.adr{Me0.Late(y, o, gp, a, top)}], (Nt.Wd.num{0n}, (Me0.Now(dn, start, lim, o, us, m, top, end1, next, h), (exp, (run, Inr{({==}, Inr{(O.lt.no(top, Me0.Unto(dn, o), ct), ([Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], ({==}, go)))})}))))),
    (G.got.back(y, R.Places{start, lim, z}, Me0.None(), fl, dn, ks, was, g, h, xs, a, e, gr, got), th))))

def check.less(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Me0.Words(), +top: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng, +gr: En.Grown(g, h), +eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : Me0.May()},
  +exp: Me0.Late.exp(y, us, o, gp, a, top), +run: {G0.Ensure(own9, k, R.Places{start, lim, o}, fs, us, m, o, Me0.Unto(dn, o), top, 0n, end, next, g, Me0.Late(y, o, gp, a, top)) == Nt.Res.ret{Nt.Wd.none{}, Me0.Now(dn, start, lim, o, us, m, top, end1, next, h)} : Nt.Res},
  mj: Me0.Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, h, xs, a, us, Me0.After(us, z), Major(own9, dn, k, start, lim, o, fs, us, m, r, n, a, top, end1, next, h))) ->
  Ends(own9, ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, Me0.After(us, z), G.Code.check(y), k, Ga.Ls(r, n, a, 0n, o, Me0.Unto(dn, o)), Me0.Now(dn, start, lim, o, us, m, top, end, next, g), fs):
  (+e, (+ws, (go, (got, th)))) = mj
  (e, (ws, (([Nt.Wd.adr{Me0.Late(y, o, gp, a, top)}], (Nt.Wd.none{}, (Me0.Now(dn, start, lim, o, us, m, top, end1, next, h), (exp, (run, Inl{({==}, (Nt.Wd.adr{o}, (eo, ([Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], ({==}, go)))))}))))),
    (G.got.back(y, R.Places{start, lim, z}, Me0.None(), fl, dn, ks, was, g, h, xs, a, e, gr, got), th))))

def check.alt(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +placed: R.Placed(us, R.Places{start, lim, o}), +linked: Sp.Funs.in(W.Funs(y), fs), +r: Nat, +m: Me0.Words(), +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  +exp: Me0.Late.exp(y, us, o, gp, a, top), +h: Hp.Eng, +end1: Nat, +ok1: Bool, +ct: Sp.Le(Me0.Unto(dn, o), top), +gr: En.Grown(g, h),
  +run: {En0.Ensure(own9, 2n+k, Me0.Late(y, o, gp, a, top), m, Lm.Rest.regs(R.Places{start, lim, o}, Ga.Rest.after(o, Me0.Unto(dn, o), top, 0n, end, next)), g, G.One(y)) == Nt.Res.ret{Bool.pick(Nt.Wd, ok1, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Lm.Rest.regs(R.Places{start, lim, o}, Ga.Rest.after(o, Me0.Unto(dn, o), top, 0n, end1, next)), h)} : Nt.Res},
  mj: Me0.Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, h, xs, a, us, Me0.After(us, z), Major(own9, dn, 2n+k, start, lim, o, fs, us, m, r, Sp.Tree.count(xs), a, top, end1, next, h)), alt: Me0.Alt.of(y, g, h, ok1, Me0.Late(y, o, gp, a, top), end1)) ->
  Ends(own9, ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, Me0.After(us, z), G.Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, 0n, o, Me0.Unto(dn, o)), Me0.Now(dn, start, lim, o, us, m, top, end, next, g), fs):
  match alt:
    case Inl{(e, _)}:
      +q = {R.Places{start, lim, o} : R.Places}
      +n = Sp.Tree.count(xs)
      +arg = Me0.Late(y, o, gp, a, top)
      +rg = Lm.Rest.regs(q, Ga.Rest.after(o, Me0.Unto(dn, o), top, 0n, end, next))
      +w = Hp.State.of(m, Lm.Rest.regs(q, Ga.Rest.after(o, Me0.Unto(dn, o), top, 0n, end1, next)), h)
      check.goes(own9, ex, dn, 2n+k, y, start, lim, o, z, gp, fl, ks, was, fs, us, xs, a, r, n, m, top, end, end1, next, g, h, ct, gr, exp, G0.ensure.run(own9, 2n+k, y, q, fs, M.Major.fun(y), us, placed, linked, m, o, Me0.Unto(dn, o), top, 0n, end, next, g, arg, Nt.Wd.num{0n}, end1, h,
        (%e : {En0.Ensure(own9, 2n+k, arg, m, rg, g, G.One(y)) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En0.Ensure(own9, 2n+k, arg, m, rg, g, G.One(y)) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res})), mj)
    case Inr{(e, _)}:
      +q = {R.Places{start, lim, o} : R.Places}
      +n = Sp.Tree.count(xs)
      +arg = Me0.Late(y, o, gp, a, top)
      +rg = Lm.Rest.regs(q, Ga.Rest.after(o, Me0.Unto(dn, o), top, 0n, end, next))
      +w = Hp.State.of(m, Lm.Rest.regs(q, Ga.Rest.after(o, Me0.Unto(dn, o), top, 0n, end1, next)), h)
      check.less(own9, ex, dn, 2n+k, y, start, lim, o, z, gp, fl, ks, was, fs, us, xs, a, r, n, m, top, end, end1, next, g, h, gr, W.old.get(us, start, lim, o, placed), exp, G0.ensure.run(own9, 2n+k, y, q, fs, M.Major.fun(y), us, placed, linked, m, o, Me0.Unto(dn, o), top, 0n, end, next, g, arg, Nt.Wd.none{}, end1, h,
        (%e : {En0.Ensure(own9, 2n+k, arg, m, rg, g, G.One(y)) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En0.Ensure(own9, 2n+k, arg, m, rg, g, G.One(y)) == Nt.Res.ret{Nt.Wd.none{}, w} : Nt.Res})), mj)

def check.of(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Me0.Spots(),
  +held: Me0.Held(k, y, start, lim, o, g, end), +seen: Me0.Seen(o, z, gp, fl, ks, was, xs, r, m, top, cs), +four: Sp.Le(Gv9.Lo(own9), o), +oz: Sp.Le(o, z), +te: Sp.Le(top, end), +out: W.Outside(ks, o, G.Most(g)), +ct: Sp.Le(Me0.Unto(dn, o), top), +exp: Me0.Late.exp(y, us, o, gp, a, top),
  ai: Me0.Aimed(ex, was, y, a, z, m, top), s: En0.Ensured(own9, y, 2n+k, Me0.Late(y, o, gp, a, top), m, Lm.Rest.regs(R.Places{start, lim, o}, Ga.Rest.after(o, Me0.Unto(dn, o), top, 0n, end, next)), g, G.One(y)), +sk9: No(own9, o), +rr9: Sp.Le(o, r)) ->
  Ends(own9, ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, Me0.After(us, z), G.Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, 0n, o, Me0.Unto(dn, o)), Me0.Now(dn, start, lim, o, us, m, top, end, next, g), fs):
  (+fine, (+linked, (+asks, (+placed, (+eg, (+ez, (+ck, +hk))))))) = known
  (+h, (+end1, (+ok1, (+run, (+pg1, (+gr, (+up, alt))))))) = s
  +kn = {(fine, (linked, (asks, (placed, (eg, (ez, (ck, hk))))))) : Me0.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a)}
  +mj = {major.stop(own9, ex, dn, k, y, start, lim, o, z, gp, fl, ks, was, fs, us, xs, a, kn, r, m, top, cs, next, seen, four, oz, h, end1, Me0.held.later(k, y, start, lim, o, g, end, h, end1, held, pg1, gr, up), K.le.trans(top, end, end1, te, up), Gd.grown.most(ks, o, g, h, gr, out), ai, sk9, rr9) :
    Me0.Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, h, xs, a, us, Me0.After(us, z), Major(own9, dn, 2n+k, start, lim, o, fs, us, m, r, Sp.Tree.count(xs), a, top, end1, next, h))}
  check.alt(own9, ex, dn, k, y, start, lim, o, z, gp, fl, ks, was, fs, us, xs, a, placed, linked, r, m, top, end, next, g, exp, h, end1, ok1, ct, gr, run, mj, alt)

def after.late(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Me0.Words(), +hp: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{start}} : Me0.May()},
  h: Ends(own9, ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, Me0.After(us, z), G.Code.check(y), k, Ga.Ls(r, n, a, 0n, o, Me0.Unto(dn, o)), Me0.Now(dn, start, lim, o, us, m, top, end, next, g), fs)) ->
  Ends(own9, ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, Me0.After(us, z), G.Code.after(y), k, Ga.Ls(r, n, a, 0n, o, Me0.Unto(dn, o)), G.Past(R.Places{start, lim, o}, us, m, hp, top, 0n, end, next, g), fs):
  (+e, (+ws, (run, more))) = h
  (e, (ws, ((Nt.Wd.adr{start}, (es, (Nt.Wd.adr{o}, ({==}, (Nt.Wd.adr{Me0.Unto(dn, o)}, ({==}, Inr{(O.lt.no(top, 0n, K.le.of_zero(top)), run)})))))), more)))

def after(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +hp: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Me0.Spots(),
  +held: Me0.Held(k, y, start, lim, o, g, end), +seen: Me0.Seen(o, z, gp, fl, ks, was, xs, r, m, top, cs), +four: Sp.Le(Gv9.Lo(own9), o), +oz: Sp.Le(o, z), +te: Sp.Le(top, end), +out: W.Outside(ks, o, G.Most(g)), ai: Me0.Aimed(ex, was, y, a, z, m, top), +sk9: No(own9, o), +rr9: Sp.Le(o, r)) ->
  Ends(own9, ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, Me0.After(us, z), G.Code.after(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, 0n, o, Me0.Unto(dn, o)), G.Past(R.Places{start, lim, o}, us, m, hp, top, 0n, end, next, g), fs):
  (+fine, (+linked, ((+few, (+asks, +ask)), (+placed, (+eg, (+ez, (+ck, +hk))))))) = known
  (+pg, (+ok, (+enough, (+pf, +sp)))) = held
  ((+fc, (+sz, +zt)), _) = seen
  +ot = {K.le.trans(o, z, top, oz, zt) : Sp.Le(o, top)}
  +ct = {K.le.trans(Me0.Unto(dn, o), o, top, Me0.unto.le(dn, o), ot) : Sp.Le(Me0.Unto(dn, o), top)}
  +exp = {Me0.late.exp(y, us, o, gp, a, top, end, En.cap.of(g, end, ok, pg), ask, Ga.fine.again(y, fine), te, ot, K.le.trans(gp, Nat.add(gp, Mk.Size(cs)), Nat.sub(top, o), K.le.add(gp, Mk.Size(cs)), sz), W.old.get(us, start, lim, o, placed), eg) : Me0.Late.exp(y, us, o, gp, a, top)}
  +rg = Lm.Rest.regs(R.Places{start, lim, o}, Ga.Rest.after(o, Me0.Unto(dn, o), top, 0n, end, next))
  +en = {Re0.ensured.eng(own9, 2n+k, y, G.One(y), Fu.ensure(y, G.One(y), Sw.funs.self(y)), Mj.fine.grow(y, fine), Me0.Late(y, o, gp, a, top), m, rg, g, pg, ok, K.le.trans(2n+Hp.Eng.max(g), k, 2n+k, Mj.steps.max(g, k, enough), L.le.up(2n, k))) : En0.Ensured(own9, y, 2n+k, Me0.Late(y, o, gp, a, top), m, rg, g, G.One(y))}
  after.late(own9, ex, dn, 2n+k, y, start, lim, o, z, fl, ks, was, fs, us, xs, a, r, Sp.Tree.count(xs), m, hp, top, end, next, g, G.get.start(us, R.Places{start, lim, o}, placed),
    check.of(own9, ex, dn, k, y, start, lim, o, z, gp, fl, ks, was, fs, us, xs, a, (fine, (linked, ((few, (asks, ask)), (placed, (eg, (ez, (ck, hk))))))), r, m, top, end, next, g, cs, held, seen, four, oz, te, out, ct, exp, ai, en, sk9, rr9))

def scanned(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +before: Me0.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +sk9: No(own9, o)) ->
  Lc0.Scanned(own9, 2n+k, G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g), start, hp, r, Nat.add(Sp.Tree.count(xs), r), G.Need(new, Sp.Tree.count(xs), r), new, old, ks, xs, m, us, fs):
  (_, (+linked, (_, (+placed, (_, (_, (+ck, _))))))) = known
  ((+pg, (+ok, (+enough, _))), (((+four, +os), (+hr, (+oz, +zr))), ((+fn, (+fo, +ap)), (_, (+ee, (+hx, (_, +out))))))) = before
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +e1 = G.Need(new, n, r)
  +ex = {G.need.reach(q, hp, n, r, new, fn) : Sp.Le(e1, G.Reach(q, hp, n, r))}
  +e2 = {K.le.trans(e1, G.Reach(q, hp, n, r), end, ex, ee) : Sp.Le(e1, end)}
  +f0 = G.One(y)
  +self = Sw.funs.self(y)
  +sh = {Wr.fit.le(new, start, hp, fn) : Sp.Le(start, hp)}
  +or = {K.le.trans(o, z, r, oz, zr) : Sp.Le(o, r)}
  +most = Rm.end.most(g, end, ok, pg)
  +eh = {Equal.trans(Nat, Nat.add(Nat.sub(hp, start), start), Nat.add(start, Nat.sub(hp, start)), hp, K.add.comm(Nat.sub(hp, start), start), K.le.sub(start, hp, sh)) : {Nat.add(Nat.sub(hp, start), start) == hp : Nat}}
  +off = {(%eh : Sm.Spots.out(old, start, _, r); Me0.out.of(old, o, r, r, start, Nat.sub(hp, start), fo, ap, K.le.refl(r))) : Sm.Spots.out(old, start, hp, r)}
  +hm = {K.le.trans(hp, end, G.Most(g), K.le.trans(hp, r, end, hr, K.le.trans(r, G.Reach(q, hp, n, r), end, K.le.trans(r, Nat.add(n, r), G.Reach(q, hp, n, r), L.le.up(n, r), L.le.up(Nat.sub(hp, start), Nat.add(n, r))), ee)), most) : Sp.Le(hp, G.Most(g))}
  +fuel = L.lin([hp, e1, k, r, end], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.C{4n}, L.V{4n}}, L.V{2n}}, L.F{L.V{0n}, L.V{3n}}], (e2, (Rm.enough.end(k, end, G.Most(g), enough, most), (hr, Unit{}))), {==})
  Lc0.scan.lane(own9, 2n+k, G.Scan.env(y, q, hp, 0n, end, next, g), start, hp, r, Nat.add(n, r), e1, new, old, ks, xs, m, y, q, us, placed, fs, Lb.base(y, q, f0, fs, Lm.Room.fun(y), M.Major.fun(y), self, linked),
    (pg, (En.cap.of(g, end, ok, pg), (Fu.scan(y, f0, self), (Fu.move(y, f0, self), (Fu.copy(y, f0, self), Fu.follow(y, f0, self)))))), K.le.trans(Gv9.Lo(own9), o, start, fst.of(own9, o, sk9), os), fn, hr, L.le.up(n, r),
    Sm.far.of(old, start, hp, r, e1, off), W.outside.far(ks, o, G.Most(g), start, hp, r, e1, out, os, or, hm, K.le.trans(e1, end, G.Most(g), e2, most)), ck, {==}, hx,
    K.le.refl(e1), (e2, fuel), kin.of(own9, o, ks, 0n, start, hp, r, sk9))

def scanned.more(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +before: Me0.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +ps: Me0.Spots(), +cp: Sh.Cells(ps), +op: Sm.Spots.out(ps, start, hp, r), +sk9: No(own9, o)) ->
  Lc0.Scanned(own9, 2n+k, G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g), start, hp, r, Nat.add(Sp.Tree.count(xs), r), G.Need(new, Sp.Tree.count(xs), r), new, old, Kp.app(ks, ps), xs, m, us, fs):
  (_, (+linked, (_, (+placed, (_, (_, (+ck, _))))))) = known
  ((+pg, (+ok, (+enough, _))), (((+four, +os), (+hr, (+oz, +zr))), ((+fn, (+fo, +ap)), (_, (+ee, (+hx, (_, +out))))))) = before
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +e1 = G.Need(new, n, r)
  +ex = {G.need.reach(q, hp, n, r, new, fn) : Sp.Le(e1, G.Reach(q, hp, n, r))}
  +e2 = {K.le.trans(e1, G.Reach(q, hp, n, r), end, ex, ee) : Sp.Le(e1, end)}
  +f0 = G.One(y)
  +self = Sw.funs.self(y)
  +sh = {Wr.fit.le(new, start, hp, fn) : Sp.Le(start, hp)}
  +or = {K.le.trans(o, z, r, oz, zr) : Sp.Le(o, r)}
  +most = Rm.end.most(g, end, ok, pg)
  +eh = {Equal.trans(Nat, Nat.add(Nat.sub(hp, start), start), Nat.add(start, Nat.sub(hp, start)), hp, K.add.comm(Nat.sub(hp, start), start), K.le.sub(start, hp, sh)) : {Nat.add(Nat.sub(hp, start), start) == hp : Nat}}
  +off = {(%eh : Sm.Spots.out(old, start, _, r); Me0.out.of(old, o, r, r, start, Nat.sub(hp, start), fo, ap, K.le.refl(r))) : Sm.Spots.out(old, start, hp, r)}
  +hm = {K.le.trans(hp, end, G.Most(g), K.le.trans(hp, r, end, hr, K.le.trans(r, G.Reach(q, hp, n, r), end, K.le.trans(r, Nat.add(n, r), G.Reach(q, hp, n, r), L.le.up(n, r), L.le.up(Nat.sub(hp, start), Nat.add(n, r))), ee)), most) : Sp.Le(hp, G.Most(g))}
  +fuel = L.lin([hp, e1, k, r, end], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.C{4n}, L.V{4n}}, L.V{2n}}, L.F{L.V{0n}, L.V{3n}}], (e2, (Rm.enough.end(k, end, G.Most(g), enough, most), (hr, Unit{}))), {==})
  Lc0.scan.lane(own9, 2n+k, G.Scan.env(y, q, hp, 0n, end, next, g), start, hp, r, Nat.add(n, r), e1, new, old, Kp.app(ks, ps), xs, m, y, q, us, placed, fs, Lb.base(y, q, f0, fs, Lm.Room.fun(y), M.Major.fun(y), self, linked),
    (pg, (En.cap.of(g, end, ok, pg), (Fu.scan(y, f0, self), (Fu.move(y, f0, self), (Fu.copy(y, f0, self), Fu.follow(y, f0, self)))))), K.le.trans(Gv9.Lo(own9), o, start, fst.of(own9, o, sk9), os), fn, hr, L.le.up(n, r),
    Sm.far.of(old, start, hp, r, e1, off), Lc.far.app(ks, ps, start, hp, r, e1, W.outside.far(ks, o, G.Most(g), start, hp, r, e1, out, os, or, hm, K.le.trans(e1, end, G.Most(g), e2, most)), Sm.far.of(ps, start, hp, r, e1, op)), Sh.cells.app(ks, ps, ck, cp), {==}, Sh.widen(xs, m, new, old, ks, Kp.app(ks, ps), Sh.sub.left(ks, ks, ps, Sh.sub.refl(ks)), Sp.At.list{r}, hx),
    K.le.refl(e1), (e2, fuel), kin.of(own9, o, Kp.app(ks, ps), 0n, start, hp, r, sk9))

def Scan.at(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +own: Me0.Spots(), +m2: Me0.Words(), +top: Nat) -> Data:
  +v = G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g)
  +n = Sp.Tree.count(xs)
  +z = Lc.Zone(start, hp, r, Nat.add(n, r), G.Need(new, n, r), new, own, xs, m)
  {Lc0.Lane.scan(own9, k, v, z, m, Nat.add(n, r), r, us, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.State.wide(Lk.Env.state(v, z, m2, top), us)} : Nt.Res}

def scan.mem(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +own: Me0.Spots(), +m2: Me0.Words(), +top: Nat, +own3: Me0.Spots(), +m3: Me0.Words(), +top3: Nat,
  a: Scan.at(own9, k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own, m2, top), b: Scan.at(own9, k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own3, m3, top3)) -> {m3 == m2 : Me0.Words()}:
  +v = G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g)
  +n = Sp.Tree.count(xs)
  +z = Lc.Zone(start, hp, r, Nat.add(n, r), G.Need(new, n, r), new, own, xs, m)
  +q = Lc0.Lane.scan(own9, k, v, z, m, Nat.add(n, r), r, us, fs)
  Equal.trans(Me0.Words(), m3, Lc.Res.mem(q), m2, Equal.sym(Me0.Words(), Lc.Res.mem(q), m3, Equal.cong(Nt.Res, Me0.Words(), x => Lc.Res.mem(x), q, Nt.Res.ret{Nt.Wd.num{0n}, R.State.wide(Lk.Env.state(v, z, m3, top3), us)}, b)),
    Equal.cong(Nt.Res, Me0.Words(), x => Lc.Res.mem(x), q, Nt.Res.ret{Nt.Wd.num{0n}, R.State.wide(Lk.Env.state(v, z, m2, top), us)}, a))

def Sames(+own9: Gv9.Low, ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots()) -> Data:
  match ex:
    case Lm.Aim{_, +ps, _}:
      Hp.Ex(Me0.Spots(), own => Hp.Ex(Me0.Words(), m2 => Hp.Ex(Nat, top => Sp.And(Scan.at(own9, k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own, m2, top), Hp.Spots.same(ps, m, m2)))))

def aimed.of(+own9: Gv9.Low, ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +a: Nat, +z: Nat, +own: Me0.Spots(), +m2: Me0.Words(), +top: Nat, +nt: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top),
  +run: Scan.at(own9, k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own, m2, top), pre: Me0.Stopping(ex, y, a, z, start, hp, r, Sp.Tree.count(xs)), two: Sames(own9, ex, k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new)) -> Me0.Aimed(ex, Lm.Was{m, r, 0n}, y, a, z, m2, top):
  match ex pre two:
    case Lm.Aim{+f, +ps, _} Tuple{Tuple{+t, Tuple{ef, +tn}}, _} Tuple{+own3, Tuple{+m3, Tuple{+top3, Tuple{+run3, +sm}}}}:
      ((t, (ef, K.le.trans(t, Nat.add(Sp.Tree.count(xs), r), top, tn, nt))), (%scan.mem(own9, k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own, m2, top, own3, m3, top3, run, run3) : Hp.Spots.same(ps, m, _); sm))

def Gathered(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Data:
  Me0.Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, Lm.Was{m, r, 0n}, g, xs, a, us, Me0.After(us, z), Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lm.St(m, G.Gather.regs(R.Places{start, lim, o}, o, Me0.Unto(dn, o), hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next), g, us), fs))

def gathered(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.gather()}) == Some{G.Gather.fun(y)} : Maybe<&2, Nt.Fun>},
  +es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{start}} : Me0.May()}, +m2: Me0.Words(), +top2: Nat, +run: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{r}], G.Past(R.Places{start, lim, o}, us, m, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, G.Past(R.Places{start, lim, o}, us, m2, hp, top2, 0n, end, next, g)} : Nt.Res},
  h: Ends(own9, ex, dn, y, R.Places{start, lim, z}, fl, ks, Lm.Was{m, r, 0n}, g, xs, a, us, Me0.After(us, z), G.Code.after(y), k, Ga.Ls(r, Sp.Tree.count(xs), a, 0n, o, Me0.Unto(dn, o)), G.Past(R.Places{start, lim, o}, us, m2, hp, top2, 0n, end, next, g), fs)) -> Gathered(own9, ex, dn, 1n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g):
  (+e, (+ws, (rest, more))) = h
  +q = {R.Places{start, lim, o} : R.Places}
  (e, (ws, (D0.fun.run(own9, G.Gather.fun(y), k, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lm.St(m, G.Gather.regs(q, o, Me0.Unto(dn, o), hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next), g, us), fs, R.Res.wide(Rm.Got.res(e), ws), found, {==},
    (Nt.Wd.adr{o}, ({==}, (Nt.Wd.adr{Me0.Unto(dn, o)}, ({==}, (Nt.Wd.adr{start}, (es, (Nt.Wd.adr{hp}, ({==}, ([Nt.Wd.adr{r}], (Nt.Wd.num{0n}, (G.Past(q, us, m2, hp, top2, 0n, end, next, g), ({==}, (run, rest))))))))))))), {==}), more)))

def gather.of(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +before: Me0.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old),
  +pre: Me0.Stopping(ex, y, a, z, start, hp, r, Sp.Tree.count(xs)), two: Sames(own9, ex, 2n+k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new), s: Lc0.Scanned(own9, 2n+k, G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g), start, hp, r, Nat.add(Sp.Tree.count(xs), r), G.Need(new, Sp.Tree.count(xs), r), new, old, ks, xs, m, us, fs), +sk9: No(own9, o)) ->
  Gathered(own9, ex, dn, 3n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g):
  (_, (+linked, (_, (+placed, (_, (_, (_, +hk))))))) = known
  (+held, (((+four, +os), (+hr, (+oz, +zr))), ((+fn, (+fo, +ap)), (+sz, (+ee, (_, (+wf, +out))))))) = before
  (+js, ((+cj, (+cl, +sj)), (+m2, (+top, (+ns, (+zs, (+run, ((+wl, (+hx2, (_, (+fit, (_, (+tens, (_, (_, +went)))))))), (+sm, _))))))))) = s
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +te = {K.le.trans(top, G.Need(new, n, r), end, tens, K.le.trans(G.Need(new, n, r), G.Reach(q, hp, n, r), end, G.need.reach(q, hp, n, r, new, fn), ee)) : Sp.Le(top, end)}
  +or = {K.le.trans(o, z, r, oz, zr) : Sp.Le(o, r)}
  +nt = {Wr.fit.le(ns, Nat.add(n, r), top, fit) : Sp.Le(Nat.add(n, r), top)}
  +rt = {K.le.trans(r, Nat.add(n, r), top, L.le.up(n, r), nt) : Sp.Le(r, top)}
  +cs = Kp.app(ns, old)
  +fc = {Me0.fit.app(ns, old, o, r, Nat.add(n, r), top, fit, fo, L.le.up(n, r)) : Sp.Spots.fit(cs, o, top)}
  +see = {M.sees.of(xs, m, m2, cs, js, ks, r, cj, cl, sj, hk, M.high.fit(cs, o, top, four, fc), sm, (%Equal.sym(Me0.Spots(), Kp.app(cs, js), Kp.app(ns, Kp.app(old, js)), K.app.assoc(Sp.Spot, ns, old, js)) : Sp.Holds.list(xs, m2, Nil{}, _, r); hx2)) : Sh.Sees.list(xs, m2, Nil{}, cs, ks, r)}
  +seen = {((fc, (Me0.room.cells(gp, old, ns, o, r, n, top, or, sz, fit, K.le.trans(o, r, top, or, rt)), K.le.trans(z, r, top, zr, rt))), (see, (Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, Lws.flat(m2, Lws.Low{m, 2n}, wl), wf), ((K.le.of_zero(r), (sm, went)), nt)))) : Me0.Seen(o, z, gp, fl, ks, Lm.Was{m, r, 0n}, xs, r, m2, top, cs)}
  gathered(own9, ex, dn, 2n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g, G.found.gather(y, fs, M.Major.fun(y), linked), G.get.start(us, q, placed), m2, top, run,
    after(own9, ex, dn, k, y, start, lim, o, z, gp, fl, ks, Lm.Was{m, r, 0n}, fs, us, xs, a, known, r, m2, hp, top, end, next, g, cs, held, seen, fst.of(own9, o, sk9), oz, te, out, aimed.of(own9, ex, 2n+k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, a, z, Kp.app(old, js), m2, top, nt, run, pre, two), sk9, or))

def sames.of(+own9: Gv9.Low, +ps: Me0.Spots(), +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  s: Lc0.Scanned(own9, 2n+k, G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g), start, hp, r, Nat.add(Sp.Tree.count(xs), r), G.Need(new, Sp.Tree.count(xs), r), new, old, Kp.app(ks, ps), xs, m, us, fs)) ->
  Hp.Ex(Me0.Spots(), own => Hp.Ex(Me0.Words(), m2 => Hp.Ex(Nat, top => Sp.And(Scan.at(own9, 2n+k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own, m2, top), Hp.Spots.same(ps, m, m2))))):
  (+js, (_, (+m2, (+top, (_, (_, (run, (_, ((sm, _), _))))))))) = s
  (Kp.app(old, js), (m2, (top, (run, Lc.same.right(ks, ps, m, m2, sm)))))

def sames(+own9: Gv9.Low, ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +before: Me0.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), pre: Me0.Stopping(ex, y, a, z, start, hp, r, Sp.Tree.count(xs)), +sk9: No(own9, o)) -> Sames(own9, ex, 2n+k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new):
  match ex pre:
    case Lm.Aim{_, +ps, _} Tuple{_, Tuple{+cp, +op}}:
      sames.of(own9, ps, k, y, start, lim, o, ks, us, fs, xs, r, m, hp, end, next, g, new, old, scanned.more(own9, k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, ps, cp, op, sk9))

def gather.stop(+own9: Gv9.Low, +ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +before: Me0.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +pre: Me0.Stopping(ex, y, a, z, start, hp, r, Sp.Tree.count(xs)), +sk9: No(own9, o)) -> Gathered(own9, ex, dn, 3n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g):
  gather.of(own9, ex, dn, k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, pre, sames(own9, ex, k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, pre, sk9), scanned(own9, k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, sk9), sk9)
