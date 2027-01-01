# lane_gather.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ./told_gc_reach.bend as Re0
import ../gc_ensure.bend as En
import ../gc_heap.bend as Hp
import ../lane_room.bend as Lm
import ../../../Native/impl.bend as Nt
import ../lane_regs.bend as R
import ../gc_room.bend as Rm
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ../lane_gather.bend as Me0
import ../gc_major.bend as Mj
import ./told_lane_room.bend as Lm0
import ../gc_gather.bend as Ga
import ../gc_marks.bend as Mk
import ../lane_shown.bend as Sh
import ../gc_sim.bend as Sm
import ./told_gc_gather.bend as Ga0
import ../gc_core.bend as Cr
import ../gc_does.bend as D
import ../gc_reach.bend as Re
import ../gc_ops.bend as O
import ../gc_funs.bend as Fu
import ../lane_base.bend as Lb
import ../lane_sweep.bend as Sw
import ../../../../Shared/proofs/kit.bend as K
import ../gc_mem.bend as Mm
import ../gc_lin.bend as L
import ../gc_write.bend as Wr
import ../gc_young.bend as Yo
import ../lane_scan.bend as Lc
import ../gc_keep.bend as Kp
import ../gc_lows.bend as Lws
import ../lane_major.bend as M

def Held(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +full: Nat, +g: Hp.Eng, +end: Nat) -> Data:
  Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(Rm.Enough(g, k), Sp.And(Lm.Places.fine(y, q, end), Sp.And(Sp.Le(Rt.Layout.spare(y), end), Re0.Bound(y, lq, g, full))))))

def Major.at(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +top: Nat, +full: Nat, +g0: Hp.Eng, +b: Nat, +g: Hp.Eng, +end: Nat, +cs: Me0.Spots()) -> Data:
  Sp.And(Held(k, y, q, lq, full, g, end), Sp.And(En.Grown(g0, g), Sp.And(Sp.Le(top, end), Sp.And(Me0.Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), Sp.And(Mj.Later(y, lq, b, a, top, end), Re0.Roomy(y, lq, g, Mj.Major.arg(Sp.Tree.count(xs), top, b)))))))

def Majored(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Lm0.Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e)))

def Majors(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +c: Nat, +full: Nat, +next: Nt.Wd, +g0: Hp.Eng) -> Type:
  @+m: Me0.Words() -> @+top: Nat -> @+b: Nat -> @+g: Hp.Eng -> @+end: Nat -> @+cs: Me0.Spots() -> @+at: Major.at(k, y, q, lq, fl, dn, ks, was, xs, a, r, m, top, full, g0, b, g, end, cs) ->
    Majored(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next)), g)

def Before(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots()) -> Data:
  +used = Nat.sub(hp, Lm.Start(q))
  Sp.And(Held(k, y, q, lq, full, g, end), Sp.And(Sp.And(Sp.Le(4n, Lm.Start(q)), Sp.And(Sp.Spots.fit(new, Lm.Start(q), hp), Sp.And(Sp.Spots.aged(old, Lm.Old(q), r, b), Sp.Le(hp, Lm.Old(q))))),
    Sp.And(Sp.Le(Nat.add(used, Nat.add(Sp.Tree.count(xs), r)), end), Sp.And(Sp.And(Ga.Rooted(y, lq, used, r, full, end), Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old)))), Sp.And(Sp.Le(v, full), Sp.And(Sh.Sees.list(xs, m, new, old, ks, r),
      Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sp.And(Me0.Whole(dn, Lm.Old(q), v, b, c), Sm.Spots.far(ks, Lm.Start(q), hp, Lm.Old(q), Me0.Most(g))))))))))

def Gathered(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +v: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, v), Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Lm0.Got.is(y, q, lq, fl, dn, ks, Lm.Was{m, r, 0n}, g, xs, a, e)))

def Gathers(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat) -> Type:
  @+known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a) -> @+r: Nat -> @+m: Me0.Words() -> @+v: Nat -> @+b: Nat -> @+c: Nat -> @+hp: Nat -> @+full: Nat -> @+end: Nat -> @+next: Nt.Wd -> @+g: Hp.Eng -> @+new: Me0.Spots() -> @+old: Me0.Spots() ->
    @+before: Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old) -> @mj: Majors(k, y, q, lq, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, fs, us, xs, a, r, c, full, next, g) ->
      Gathered(3n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, Me0.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g)

def roomy.all(+y: Rt.Layout, +q: R.Places, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +used: Nat, +top: Nat, +full: Nat, +end: Nat, al: Lm.Alone(lq, y, q), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, b: Re0.Bound(y, lq, g, full), k: Ga.Rooted(y, lq, used, r, full, end),
  few: Cr.Few(lq, n), fu: Me0.Few(lq, y, used), +ft: Sp.Le(top, Nat.add(used, Nat.add(n, r))), +ot: Sp.Le(Lm.Old(q), top)) -> Re0.Roomy(y, lq, g, Mj.Major.arg(n, top, Lm.Old(q))):
  match lq al b k few fu:
    case Sp.Lim.none{} _ _ _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} +e +b0 +k0 +w0 +f0:
      %Equal.sym(Nat, Lm.Old(q), Rt.Layout.old(y), Lm.places.of(y, q, e)) : Re0.Roomy(y, Sp.Lim.most{l, a0}, g, Mj.Major.arg(n, top, _))
      Ga0.roomy.major(y, Sp.Lim.most{l, a0}, g, n, r, used, top, full, end, pg, b0, k0, w0, f0, ft, (%Lm.places.of(y, q, e) : Sp.Le(_, top); ot))

def roomy.young(+y: Rt.Layout, +q: R.Places, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +a: Nat, +b: Nat, +top: Nat, +end: Nat, al: Lm.Alone(lq, y, q), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +h: Sp.Le(Me0.Late(y, Lm.Old(q), a, top), end), few: Cr.Few(lq, n),
  +lb: Sp.Le(Lm.Old(q), b), +bt: Sp.Le(b, top)) -> Re0.Roomy(y, lq, g, Mj.Major.arg(n, top, b)):
  match lq al few:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} +e +w0:
      Ga0.roomy.young(y, Sp.Lim.most{l, a0}, g, n, a, b, top, end, pg, (%Lm.places.of(y, q, e) : Sp.Le(Me0.Late(y, _, a, top), end); h), w0, (%Lm.places.of(y, q, e) : Sp.Le(_, b); lb), bt)

def Ends(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +vs: Me0.Words(), +c: Nt.Ins, +k: Nat, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And(D.Does(c, k, ls, s, fs, R.Res.wide(Rm.Got.res(e), vs)), Lm0.Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e)))

def got.back(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +g: Hp.Eng, +h: Hp.Eng, +xs: Sp.Tree, +a: Nat, e: Rm.Got, +gr: En.Grown(g, h), got: Lm0.Got.is(y, q, lq, fl, dn, ks, was, h, xs, a, e)) -> Lm0.Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e):
  match e got:
    case Rm.Got.goes{+r, +m, +rg, +k, +cs} Tuple{fm, Tuple{st, Tuple{f, Tuple{p, Tuple{ok, Tuple{gk, rest}}}}}}:
      (fm, (st, (f, (p, (ok, (Re.grown.join(g, h, k, gr, gk), rest))))))
    case Rm.Got.full{_, _, +k} Tuple{gk, Tuple{no, Tuple{why, st}}}:
      (Re.grown.join(g, h, k, gr, gk), (no, (Re.stopped.join(y, g, h, k, gr, why), st)))

def after.room(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : Maybe<&2, Nt.Wd>}, +lt: Sp.Le(1n+top, v), rm: Lm0.Roomed(y, q, lq, fl, dn, ks, was, k, r, a, m, Ga.Rest.after(b, c, top, full, end, next), g, us, xs, fs)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.after(y), k, Ga.Ls(r, n, a, v, b, c), Me0.Past(q, us, m, hp, top, full, end, next, g), fs):
  (+e, (run, (got, _))) = rm
  (e, ((Nt.Wd.adr{Lm.Start(q)}, (es, (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, Inl{(O.lt.yes(top, v, lt), ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, run)))})))))), got))

def after.late(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : Maybe<&2, Nt.Wd>}, +le: Sp.Le(v, top), h: Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.check(y), k, Ga.Ls(r, n, a, v, b, c), Me0.Now(q, us, m, b, c, top, full, end, next, g), fs)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.after(y), k, Ga.Ls(r, n, a, v, b, c), Me0.Past(q, us, m, hp, top, full, end, next, g), fs):
  (+e, (run, got)) = h
  (e, ((Nt.Wd.adr{Lm.Start(q)}, (es, (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, Inr{(O.lt.no(top, v, le), run)})))))), got))

def check.room(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng,
  exp: Me0.Late.exp(y, us, Lm.Old(q), a, top), run: {Me0.Ensure(k, q, fs, us, m, b, c, top, full, end, next, g, Me0.Late(y, Lm.Old(q), a, top)) == Nt.Res.ret{Nt.Wd.num{0n}, Me0.Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}, +lt: Sp.Le(1n+top, c), +gr: En.Grown(g, h),
  rm: Lm0.Roomed(y, q, lq, fl, dn, ks, was, k, r, a, m, Ga.Rest.after(b, c, top, full, end1, next), h, us, xs, fs)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.check(y), k, Ga.Ls(r, n, a, v, b, c), Me0.Now(q, us, m, b, c, top, full, end, next, g), fs):
  (+e, (go, (got, _))) = rm
  (e, (([Nt.Wd.adr{Me0.Late(y, Lm.Old(q), a, top)}], (Nt.Wd.num{0n}, (Me0.Now(q, us, m, b, c, top, full, end1, next, h), (exp, (run, Inr{({==}, Inl{(O.lt.yes(top, c, lt), ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, go)))})}))))),
    got.back(y, q, lq, fl, dn, ks, was, g, h, xs, a, e, gr, got)))

def check.young(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng,
  exp: Me0.Late.exp(y, us, Lm.Old(q), a, top), run: {Me0.Ensure(k, q, fs, us, m, b, c, top, full, end, next, g, Me0.Late(y, Lm.Old(q), a, top)) == Nt.Res.ret{Nt.Wd.num{0n}, Me0.Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}, +le: Sp.Le(c, top), +gr: En.Grown(g, h),
  mj: Majored(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end1, next)), h)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.check(y), k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Me0.Now(q, us, m, b, c, top, full, end, next, g), fs):
  (+e, (go, got)) = mj
  (e, (([Nt.Wd.adr{Me0.Late(y, Lm.Old(q), a, top)}], (Nt.Wd.num{0n}, (Me0.Now(q, us, m, b, c, top, full, end1, next, h), (exp, (run, Inr{({==}, Inr{(O.lt.no(top, c, le), ([Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], ({==}, go)))})}))))),
    got.back(y, q, lq, fl, dn, ks, was, g, h, xs, a, e, gr, got)))

def check.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng,
  eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{Lm.Old(q)}} : Maybe<&2, Nt.Wd>}, exp: Me0.Late.exp(y, us, Lm.Old(q), a, top), run: {Me0.Ensure(k, q, fs, us, m, b, c, top, full, end, next, g, Me0.Late(y, Lm.Old(q), a, top)) == Nt.Res.ret{Nt.Wd.none{}, Me0.Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}, +gr: En.Grown(g, h),
  mj: Majored(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, m, Lm.Rest.regs(q, Ga.Rest.after(Lm.Old(q), c, top, full, end1, next)), h)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.check(y), k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Me0.Now(q, us, m, b, c, top, full, end, next, g), fs):
  (+e, (go, got)) = mj
  (e, (([Nt.Wd.adr{Me0.Late(y, Lm.Old(q), a, top)}], (Nt.Wd.none{}, (Me0.Now(q, us, m, b, c, top, full, end1, next, h), (exp, (run, Inl{({==}, (Nt.Wd.adr{Lm.Old(q)}, (eo, ([Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], ({==}, go)))))}))))),
    got.back(y, q, lq, fl, dn, ks, was, g, h, xs, a, e, gr, got)))

def ensures(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +placed: R.Placed(us, q), +linked: Sp.Funs.in(Lb.Lane.funs(y, Lm.Room.fun(y), major), fs)) -> Lm0.Ensures(y, lq, k, us, fs):
  Lm0.ensures.of(y, lq, k, us, Me0.One(y), fs, Fu.ensure(y, Me0.One(y), Sw.funs.self(y)), Mj.fine.grow(y, fine), +e => +m => +r => +g => Me0.ensure.wide(k, y, q, fs, major, us, placed, linked, e, m, r, g))

def held.later(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +full: Nat, +g: Hp.Eng, +end: Nat, +h: Hp.Eng, +end1: Nat, +held: Held(k, y, q, lq, full, g, end), +pg1: {end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +gr: En.Grown(g, h), +up: Sp.Le(end, end1)) -> Held(k, y, q, lq, full, h, end1):
  (_, (ok, (enough, ((s1, s2), (sp, bd))))) = held
  (pg1, (Re.engine.later(g, h, gr, ok), (Mj.enough.later(g, h, k, gr, enough), ((s1, K.le.trans(Lm.Start(q), end, end1, s2, up)), (K.le.trans(Rt.Layout.spare(y), end, end1, sp, up), Re0.bound.later(y, lq, g, h, full, gr, bd))))))

def roomed(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Me0.Spots(),
  +held: Held(k, y, q, lq, full, g, end), +seen: Me0.Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +te: Sp.Le(top, end), dense: Lm.Dense(dn, q, m, cs, ks, top, Sp.Tree.count(xs), r, xs), asks: Rm.Asks(y, lq, a, top, full, end)) ->
  Lm0.Roomed(y, q, lq, fl, dn, ks, was, 2n+k, r, a, m, Ga.Rest.after(b, c, top, full, end, next), g, us, xs, fs):
  (+fine, (+linked, ((_, (_, +ask)), (+placed, (_, ((+al, _), _)))))) = known
  (+pg, (+ok, (+enough, (+pf, (+sp, +bd))))) = held
  ((+ages, _), (+hx, (+wf, (+st, (_, +rn))))) = seen
  Lm0.room.run(1n+k, y, fine, q, lq, fl, dn, ks, was, fs, Me0.found.room(y, fs, major, linked), r, a, ask, m, Ga.Rest.after(b, c, top, full, end, next), g, us, cs, xs,
    (placed, (al, (pf, (hx, (wf, (st, (dense, (pg, (En.cap.of(g, end, ok, pg), (ok, (({==}, ({==}, ages)), (te, (rn, (bd, asks)))))))))))))),
    sp, K.le.succ(2n+Hp.Eng.max(g), k, Mj.steps.max(g, k, enough)), ensures(1n+k, y, fine, q, lq, fs, major, us, placed, linked), Mm.le.or(Nat.add(a, Lm.Start(q)), Lm.Lim(q)))

def there(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +b: Nat, +top: Nat, +full: Nat, +cs: Me0.Spots(),
  +seen: Me0.Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +h: Hp.Eng, +end1: Nat, +held: Held(k, y, q, lq, full, h, end1), +le: Sp.Le(Me0.Late(y, Lm.Old(q), a, top), end1)) -> Sp.And(Mj.Later(y, lq, b, a, top, end1), Re0.Roomy(y, lq, h, Mj.Major.arg(Sp.Tree.count(xs), top, b))):
  (_, (_, ((+few, _), (_, (_, ((+al, _), _)))))) = known
  ((+ages, _), _) = seen
  (+pg1, _) = held
  +old = Lm.Old(q)
  +fr = Wr.aged.from(cs, old, top, b, ages)
  +lb = L.fst(Sp.Le(old, b), Sp.Le(b, top), fr)
  +bt = L.snd(Sp.Le(old, b), Sp.Le(b, top), fr)
  (Me0.ready.later(y, lq, b, a, top, end1, Me0.ready.of(y, q, lq, a, top, end1, al, le, K.le.trans(old, b, top, lb, bt))), roomy.young(y, q, lq, h, Sp.Tree.count(xs), a, b, top, end1, al, pg1, le, few, lb, bt))

def there.room(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +next: Nt.Wd, +cs: Me0.Spots(),
  +seen: Me0.Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +wh: Me0.Whole(dn, Lm.Old(q), v, b, c), +h: Hp.Eng, +end1: Nat, +held: Held(k, y, q, lq, full, h, end1), +te: Sp.Le(top, end1), +le: Sp.Le(Me0.Late(y, Lm.Old(q), a, top), end1), +lt: Sp.Le(1n+top, c)) ->
  Lm0.Roomed(y, q, lq, fl, dn, ks, was, 2n+k, r, a, m, Ga.Rest.after(b, c, top, full, end1, next), h, us, xs, fs):
  (_, (_, (_, (_, (_, ((+al, _), _)))))) = known
  ((+ages, _), _) = seen
  +ot = Wr.aged.le(cs, Lm.Old(q), top, b, ages)
  roomed(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, b, c, top, full, end1, next, h, cs, held, seen, te, Me0.whole.far(dn, q, v, b, c, m, cs, ks, top, Sp.Tree.count(xs), r, xs, wh, lt, ot), Me0.ready.asks(y, lq, a, top, full, end1, Me0.ready.of(y, q, lq, a, top, end1, al, le, ot)))

def check.there(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Me0.Spots(),
  +seen: Me0.Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +wh: Me0.Whole(dn, Lm.Old(q), v, b, c), +exp: Me0.Late.exp(y, us, Lm.Old(q), a, top), +h: Hp.Eng, +end1: Nat, +held: Held(k, y, q, lq, full, h, end1), +gr: En.Grown(g, h), +te: Sp.Le(top, end1), +le: Sp.Le(Me0.Late(y, Lm.Old(q), a, top), end1),
  +run: {Me0.Ensure(2n+k, q, fs, us, m, b, c, top, full, end, next, g, Me0.Late(y, Lm.Old(q), a, top)) == Nt.Res.ret{Nt.Wd.num{0n}, Me0.Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}, mj: Majors(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g), o: Sp.Alt(Sp.Le(c, top), Sp.Le(1n+top, c))) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Me0.Now(q, us, m, b, c, top, full, end, next, g), fs):
  match o:
    case Inl{far}:
      check.young(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, m, v, b, c, top, full, end, end1, next, g, h, exp, run, far, gr,
        mj(m, top, b, h, end1, cs, (held, (gr, (te, (seen, there(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, b, top, full, cs, seen, h, end1, held, le)))))))
    case Inr{+lt}:
      check.room(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, Sp.Tree.count(xs), m, v, b, c, top, full, end, end1, next, g, h, exp, run, lt, gr, there.room(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, v, b, c, top, full, next, cs, seen, wh, h, end1, held, te, le, lt))

def check.less(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Me0.Spots(),
  +seen: Me0.Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +te: Sp.Le(top, end), +used: Nat, +us0: Me0.Used(y, lq, used, r, Sp.Tree.count(xs), top, full, end), +exp: Me0.Late.exp(y, us, Lm.Old(q), a, top), +h: Hp.Eng, +end1: Nat, +held: Held(k, y, q, lq, full, h, end1), +gr: En.Grown(g, h), +up: Sp.Le(end, end1),
  +run: {Me0.Ensure(2n+k, q, fs, us, m, b, c, top, full, end, next, g, Me0.Late(y, Lm.Old(q), a, top)) == Nt.Res.ret{Nt.Wd.none{}, Me0.Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}, mj: Majors(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Me0.Now(q, us, m, b, c, top, full, end, next, g), fs):
  (_, (_, ((+few, _), (+placed, (_, ((+al, _), _)))))) = known
  ((+ages, _), _) = seen
  (+rt, (+fu, +ft)) = us0
  (+pg1, (_, (_, (_, (_, +bd1))))) = held
  +o = Lm.Old(q)
  check.all(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, m, v, b, c, top, full, end, end1, next, g, h, Me0.get.old(us, q, placed), exp, run, gr,
    mj(m, top, o, h, end1, Yo.Plain(cs), (held, (gr, (K.le.trans(top, end, end1, te, up), (Me0.seen.all(q, fl, dn, ks, was, xs, r, m, b, top, cs, seen), (Me0.later.all(y, q, lq, a, top, end1, al),
      roomy.all(y, q, lq, h, Sp.Tree.count(xs), r, used, top, full, end1, al, pg1, bd1, Ga.rooted.later(y, lq, used, r, full, end, end1, rt, up), few, fu, ft, Wr.aged.le(cs, o, top, b, ages)))))))))

def check.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Me0.Spots(),
  +held: Held(k, y, q, lq, full, g, end), +seen: Me0.Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +wh: Me0.Whole(dn, Lm.Old(q), v, b, c), +te: Sp.Le(top, end), +used: Nat, +us0: Me0.Used(y, lq, used, r, Sp.Tree.count(xs), top, full, end), +exp: Me0.Late.exp(y, us, Lm.Old(q), a, top),
  s: En.Ensured(y, 2n+k, Me0.Late(y, Lm.Old(q), a, top), m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next)), g, Me0.One(y)), mj: Majors(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Me0.Now(q, us, m, b, c, top, full, end, next, g), fs):
  (_, (+linked, (_, (+placed, _)))) = known
  (+h, (+end1, (+ok1, (+run, (+pg1, (+gr, (+up, alt))))))) = s
  match alt:
    case Inl{(e, le)}:
      +arg = Me0.Late(y, Lm.Old(q), a, top)
      +rg = Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next))
      +w = Hp.State.of(m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end1, next)), h)
      check.there(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, v, b, c, top, full, end, next, g, cs, seen, wh, exp, h, end1, held.later(k, y, q, lq, full, g, end, h, end1, held, pg1, gr, up), gr, K.le.trans(top, end, end1, te, up), le,
        Me0.ensure.run(2n+k, y, q, fs, major, us, placed, linked, m, b, c, top, full, end, next, g, arg, Nt.Wd.num{0n}, end1, h,
          (%e : {En.Ensure(2n+k, arg, m, rg, g, Me0.One(y)) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+k, arg, m, rg, g, Me0.One(y)) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res})), mj, Mm.le.or(c, top))
    case Inr{(e, _)}:
      +arg = Me0.Late(y, Lm.Old(q), a, top)
      +rg = Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next))
      +w = Hp.State.of(m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end1, next)), h)
      check.less(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, v, b, c, top, full, end, next, g, cs, seen, te, used, us0, exp, h, end1, held.later(k, y, q, lq, full, g, end, h, end1, held, pg1, gr, up), gr, up,
        Me0.ensure.run(2n+k, y, q, fs, major, us, placed, linked, m, b, c, top, full, end, next, g, arg, Nt.Wd.none{}, end1, h,
          (%e : {En.Ensure(2n+k, arg, m, rg, g, Me0.One(y)) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+k, arg, m, rg, g, Me0.One(y)) == Nt.Res.ret{Nt.Wd.none{}, w} : Nt.Res})), mj)

def check.go(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Me0.Spots(),
  +held: Held(k, y, q, lq, full, g, end), +seen: Me0.Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +wh: Me0.Whole(dn, Lm.Old(q), v, b, c), +te: Sp.Le(top, end), +used: Nat, +us0: Me0.Used(y, lq, used, r, Sp.Tree.count(xs), top, full, end), mj: Majors(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Me0.Now(q, us, m, b, c, top, full, end, next, g), fs):
  (+fine, (_, ((_, (_, +ask)), (+placed, (+gaps, _))))) = known
  (+pg, (+ok, (+enough, _))) = held
  ((+ages, _), _) = seen
  +o = Lm.Old(q)
  check.of(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, v, b, c, top, full, end, next, g, cs, held, seen, wh, te, used, us0,
    Me0.late.exp(y, us, o, a, top, end, En.cap.of(g, end, ok, pg), ask, Ga.fine.again(y, fine), te, Wr.aged.le(cs, o, top, b, ages), Me0.get.old(us, q, placed), gaps),
    Re.ensured.eng(2n+k, y, Me0.One(y), Fu.ensure(y, Me0.One(y), Sw.funs.self(y)), Mj.fine.grow(y, fine), Me0.Late(y, o, a, top), m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next)), g, pg, ok, K.le.trans(2n+Hp.Eng.max(g), k, 2n+k, Mj.steps.max(g, k, enough), L.le.up(2n, k))), mj)

def after(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Me0.Spots(),
  +held: Held(k, y, q, lq, full, g, end), +seen: Me0.Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +wh: Me0.Whole(dn, Lm.Old(q), v, b, c), +te: Sp.Le(top, end), +used: Nat, +us0: Me0.Used(y, lq, used, r, Sp.Tree.count(xs), top, full, end), +vf: Sp.Le(v, full), mj: Majors(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g),
  o: Sp.Alt(Sp.Le(v, top), Sp.Le(1n+top, v))) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Me0.Code.after(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Me0.Past(q, us, m, hp, top, full, end, next, g), fs):
  match known o:
    case Tuple{+fine, Tuple{+linked, Tuple{+asks, Tuple{+placed, +rest}}}} Inl{le}:
      after.late(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, Sp.Tree.count(xs), m, v, b, c, hp, top, full, end, next, g, Me0.get.start(us, q, placed), le,
        check.go(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, (fine, (linked, (asks, (placed, rest)))), r, m, v, b, c, top, full, end, next, g, cs, held, seen, wh, te, used, us0, mj))
    case Tuple{+fine, Tuple{+linked, Tuple{Tuple{+few, Tuple{+asks, +ask}}, Tuple{+placed, +rest}}}} Inr{+lt}:
      after.room(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, Sp.Tree.count(xs), m, v, b, c, hp, top, full, end, next, g, Me0.get.start(us, q, placed), lt,
        roomed(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, (fine, (linked, ((few, (asks, ask)), (placed, rest)))), r, m, b, c, top, full, end, next, g, cs, held, seen, te, Me0.whole.limit(dn, q, v, b, c, m, cs, ks, top, Sp.Tree.count(xs), r, xs, wh, lt),
          Lm.asked.room(y, lq, a, top, full, end, asks, K.le.trans(1n+top, v, full, lt, vf))))

def scanned(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +before: Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) ->
  Lc.Scanned(2n+k, Me0.Scan.env(y, q, hp, full, end, next, g), Lm.Start(q), hp, r, Nat.add(Sp.Tree.count(xs), r), Me0.Need(new, Sp.Tree.count(xs), r), new, old, ks, xs, m, us, fs):
  (_, (+linked, (_, (+placed, (_, (_, (+ck, _))))))) = known
  ((+pg, (+ok, (+enough, _))), ((+four, (+fn, (+fo, +ho))), (+ee, (_, (_, (+hx, (_, (_, +fk)))))))) = before
  +n = Sp.Tree.count(xs)
  +lo = Lm.Start(q)
  +o = Lm.Old(q)
  +e1 = Me0.Need(new, n, r)
  +ex = Me0.need.reach(q, hp, n, r, new, fn)
  +e2 = K.le.trans(e1, Me0.Reach(q, hp, n, r), end, ex, ee)
  +f0 = Me0.One(y)
  +self = Sw.funs.self(y)
  +or = Wr.aged.le(old, o, r, b, fo)
  +hr = K.le.trans(hp, o, r, ho, or)
  +most = Rm.end.most(g, end, ok, pg)
  +se = Rm.enough.end(k, end, Me0.Most(g), enough, most)
  +fuel = L.lin([hp, e1, k, r, end], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.C{4n}, L.V{4n}}, L.V{2n}}, L.F{L.V{0n}, L.V{3n}}], (e2, (se, (hr, Unit{}))), {==})
  Lc.scan.lane(2n+k, Me0.Scan.env(y, q, hp, full, end, next, g), lo, hp, r, Nat.add(n, r), e1, new, old, ks, xs, m, y, q, us, placed, fs, Lb.base(y, q, f0, fs, Lm.Room.fun(y), major, self, linked),
    (pg, (En.cap.of(g, end, ok, pg), (Fu.scan(y, f0, self), (Fu.move(y, f0, self), (Fu.copy(y, f0, self), Fu.follow(y, f0, self)))))), four, fn, hr, L.le.up(n, r),
    Sm.far.of(old, lo, hp, r, e1, Yo.aged.over(old, o, r, b, fo, lo, hp, r, ho, K.le.refl(r))), Me0.far.less(ks, lo, hp, o, r, Me0.Most(g), e1, or, K.le.trans(e1, end, Me0.Most(g), e2, most), fk), ck, {==}, hx,
    K.le.refl(e1), (e2, fuel))

def got.words(+z: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +m: Me0.Words(), +r: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, e: Rm.Got, h: Lm0.Got.is(y, q, lq, fl, dn, ks, Lm.Was{m, r, z}, g, xs, a, e)) -> Lm0.Got.is(y, q, lq, fl, dn, ks, Lm.Was{m, r, 0n}, g, xs, a, e):
  match e h:
    case Rm.Got.goes{_, _, _, _, _} g0:
      g0
    case Rm.Got.full{_, _, _} g0:
      g0

def gathered(+z: Nat, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.gather()}) == Some{Me0.Gather.fun(y)} : Maybe<&2, Nt.Fun>},
  es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : Maybe<&2, Nt.Wd>}, +m2: Me0.Words(), +top2: Nat, +run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{r}], Me0.Past(q, us, m, hp, top, full, end, next, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Me0.Past(q, us, m2, hp, top2, full, end, next, g)} : Nt.Res},
  h: Ends(y, q, lq, fl, dn, ks, Lm.Was{m, r, z}, g, xs, a, us, Me0.Code.after(y), k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Me0.Past(q, us, m2, hp, top2, full, end, next, g), fs)) -> Gathered(1n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, Me0.Gather.regs(q, b, c, hp, top, full, end, next), g):
  (+e, (rest, got)) = h
  (e, (D.fun.run(Me0.Gather.fun(y), k, Ga.Gather.words(r, Sp.Tree.count(xs), a, v), Lm.St(m, Me0.Gather.regs(q, b, c, hp, top, full, end, next), g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==},
    (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, (Nt.Wd.adr{Lm.Start(q)}, (es, (Nt.Wd.adr{hp}, ({==}, ([Nt.Wd.adr{r}], (Nt.Wd.num{0n}, (Me0.Past(q, us, m2, hp, top2, full, end, next, g), ({==}, (run, rest)))))))))))))), got.words(z, y, q, lq, fl, dn, ks, m, r, g, xs, a, e, got)))

def gather.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: Me0.Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +before: Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old), mj: Majors(k, y, q, lq, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, fs, us, xs, a, r, c, full, next, g),
  s: Lc.Scanned(2n+k, Me0.Scan.env(y, q, hp, full, end, next, g), Lm.Start(q), hp, r, Nat.add(Sp.Tree.count(xs), r), Me0.Need(new, Sp.Tree.count(xs), r), new, old, ks, xs, m, us, fs)) ->
  Gathered(3n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, Me0.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  (_, (+linked, (_, (+placed, (_, ((+al, _), (_, +hk))))))) = known
  (+held, ((+four, (+fn, (+fo, +ho))), (+ee, ((+rt, +wi), (+vf, (_, (+wf, (+wh, _)))))))) = before
  (+js, ((+cj, (+cl, +sj)), (+m2, (+top, (+ns, (+zs, (+run, ((+wl, (+hx2, (_, (+fit, (_, (+tens, (_, (_, +went)))))))), (+sm, _))))))))) = s
  +n = Sp.Tree.count(xs)
  +o = Lm.Old(q)
  +te = K.le.trans(top, Me0.Need(new, n, r), Me0.Reach(q, hp, n, r), tens, Me0.need.reach(q, hp, n, r, new, fn))
  +st = Wr.fit.le(new, Lm.Start(q), hp, fn)
  +or = Wr.aged.le(old, o, r, b, fo)
  +cs = Kp.app(ns, old)
  +fo4 = K.le.trans(4n, Lm.Start(q), o, four, K.le.trans(Lm.Start(q), hp, o, st, ho))
  +hc = M.high.app(ns, old, M.high.fit(ns, Nat.add(n, r), top, K.le.trans(4n, r, Nat.add(n, r), K.le.trans(4n, o, r, fo4, or), L.le.up(n, r)), fit), Me0.high.aged(old, o, r, b, fo4, fo))
  +see = M.sees.of(xs, m, m2, cs, js, ks, r, cj, cl, sj, hk, hc, sm, (%Equal.sym(Me0.Spots(), Kp.app(cs, js), Kp.app(ns, Kp.app(old, js)), K.app.assoc(Sp.Spot, ns, old, js)) : Sp.Holds.list(xs, m2, Nil{}, _, r); hx2))
  +seen = {((Wr.aged.app(ns, old, o, r, Nat.add(n, r), top, b, fit, fo, L.le.up(n, r)), (Yo.size.new(ns, old, o, n, r, b, top, fit, fo), Me0.size.scan(ns, new, old, Nat.add(n, r), top, fit, tens))), (see, (Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, Lws.flat(m2, Lws.Low{m, 2n}, wl), wf), ((or, (sm, went)), (Me0.whole.fresh(dn, o, v, b, c, wh), Wr.fit.le(ns, Nat.add(n, r), top, fit)))))) : Me0.Seen(o, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, xs, r, m2, b, top, cs)}
  gathered(Nat.add(Mk.Size(new), Mk.Size(old)), 2n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, m, v, b, c, hp, Nat.add(n, r), full, end, next, g, Me0.found.gather(y, fs, major, linked), Me0.get.start(us, q, placed), m2, top, run,
    after(k, y, q, lq, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, fs, major, us, xs, a, known, r, m2, v, b, c, hp, top, full, end, next, g, cs, held, seen, wh, K.le.trans(top, Me0.Reach(q, hp, n, r), end, te, ee), Nat.sub(hp, Lm.Start(q)), (rt, (Me0.few.of(lq, y, q, hp, al, ho, st), te)), vf, mj, Mm.le.or(v, top)))

def gather.lane(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat) -> Gathers(k, y, q, lq, fl, dn, ks, fs, major, us, xs, a):
  +known => +r => +m => +v => +b => +c => +hp => +full => +end => +next => +g => +new => +old => +before => mj =>
    gather.of(k, y, q, lq, fl, dn, ks, fs, major, us, xs, a, known, r, m, v, b, c, hp, full, end, next, g, new, old, before, mj, scanned(k, y, q, lq, fl, dn, ks, fs, major, us, xs, a, known, r, m, v, b, c, hp, full, end, next, g, new, old, before))
