# lane_tidied.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../lane_tidied.bend as Me0
import ./told_lane_room.bend as Lm0
import ../gc_heap.bend as Hp
import ../gc_kept.bend as Ke
import ../lane_room.bend as Lm
import ../../../Native/impl.bend as Nt
import ../lane_regs.bend as R
import ../gc_room.bend as Rm
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ../gc_tidy.bend as Ti
import ../arr_spec.bend as A
import ../arr_state.bend as As
import ../gc_olds.bend as Go
import ../gc_went.bend as Gw
import ../lane_olds.bend as Lo
import ../lane_shown.bend as Sh
import ../arr_heap.bend as Ah
import ../arr_heal.bend as He
import ../../../../Shared/proofs/kit.bend as K
import ../lane_whole.bend as W
import ../gc_list.bend as Li
import ../gc_mem.bend as Mm
import ../lane_sweep.bend as Sw
import ../arr_mem.bend as Am
import ../gc_ensure.bend as En
import ../gc_fits.bend as Ft
import ../lane_gather.bend as G
import ../gc_keep.bend as Kp
import ../gc_lin.bend as L
import ../lane_base.bend as Lb
import ../gc_reach.bend as Re
import ../arr_sweep.bend as Sa
import ../gc_does.bend as D
import ../lane_tidy.bend as Lt
import ../gc_gather.bend as Ga
import ./told_lane_gather.bend as G0
import ../gc_marks.bend as Mk
import ../gc_young.bend as Yo
import ./told_lane_gathered.bend as Gd0
import ../gc_funs.bend as Fu
import ../lane_major.bend as M
import ../gc_major.bend as Mj

def Kept(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +max: Nat, +ds: Me0.Blks(), +ks: Me0.Spots(), +us: Me0.Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m: Me0.Words(), +r: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Nt.Wd, f => Hp.Ex(Sp.Tree, ys => Sp.And({res == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Sp.And(Lm0.Got.is(y, q, lq, f, False{}, ks, Lm.Was{m, r, 0n}, g, ys, a, e), Ke.Flat.kept(f, max, ds, xs, ys))))))

def Tidied(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ds: Me0.Blks(), +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Kept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m, r, Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(r, Sp.Tree.count(xs), a, u), Lm.St(m, rg, g, us), fs))

def Full(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +f: Nt.Wd, +ks: Me0.Spots(), +m0: Me0.Words(), +r0: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Me0.Spots()) -> Data:
  Lm0.Got.is(y, q, lq, f, True{}, ks, Lm.Was{m0, r0, 0n}, g, xs, a, Rm.Got.goes{r, m, rg, h, cs})

def swept.goes(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +f: Nt.Wd, +ks: Me0.Spots(), +us: Me0.Words(), +m0: Me0.Words(), +r0: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: Me0.Blks(), +r: Nat, +m: Me0.Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Me0.Spots(), got: Full(y, q, lq, f, ks, m0, r0, g, xs, a, r, m, rg, h, cs),
  +n: Me0.Words(), +ans: List<&2, Bool>, +es: Me0.Blks(), +dr: As.Drops(Hp.Eng.oks(h), ans), flat: A.Flat.is(Nt.Mem.get(n, Nt.Flat.at()), es, Hp.Eng.max(g)), +st2: Sh.Stays(ks, m, n), +w: Nt.Wd, af: Lo.After(xs, m, n, cs, ks, ds, es, Sp.At.list{r}, w)) ->
  Kept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m0, r0, Nt.Res.ret{Nt.Wd.adr{r}, Lm.St(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}, us)}):
  (_, ((+or, (st, went)), (fit, (pg, (ok, (gr, (_, (room, (lims, (le, (topped, (te, _)))))))))))) = got
  (+ys, (hy, (+sm, wt))) = af
  +e = {Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), Go.sims.count(xs, ys, ds, es, sm)) : {Sp.Tree.count(xs) == Sp.Tree.count(ys) : Nat}}
  (Rm.Got.goes{r, n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}, cs}, (Nt.Mem.get(n, Nt.Flat.at()), (ys, ({==},
    (({==}, ((or, (Lm.stays.trans(ks, m0, m, n, st, st2), Gw.trans(ys, m0, r0, m, r, n, r, Lo.went.sims(xs, ys, ds, es, m0, r0, m, r, sm, went), (Nil{}, wt)))),
      (fit, (pg, (Ti.engine.swept(h, ans, ok), (Ti.grown.swept(g, h, ans, gr, dr), (hy, (room, (lims, ((%e : Sp.Le(Nat.add(_, r), Rm.Top(rg)); le), (topped, (te, Unit{})))))))))))),
      (es, (flat, sm)))))))

def Swept(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +max: Nat, +ds: Me0.Blks(), +ks: Me0.Spots(), +us: Me0.Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m0: Me0.Words(), +r0: Nat, +r: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Nt.State, v => Sp.And({res == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}, Kept(y, q, lq, max, ds, ks, us, g, xs, a, m0, r0, Nt.Res.ret{Nt.Wd.adr{r}, v})))

def swept.end(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +f: Nt.Wd, +ks: Me0.Spots(), +us: Me0.Words(), +m0: Me0.Words(), +r0: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: Me0.Blks(), +r: Nat, +m: Me0.Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Me0.Spots(), +got: Full(y, q, lq, f, ks, m0, r0, g, xs, a, r, m, rg, h, cs),
  +ck: Sh.Cells(ks), +hk: Sh.High(ks), +ag: Hp.Ex(Nat, b => Sp.Spots.aged(cs, Lm.Old(q), Rm.Top(rg), b)), +o: Nat, +two: Sp.Le(2n, o), +top: Sp.Le(2n, Rm.Top(rg)), +be: W.Outside(ks, 2n+o, Rm.Top(rg)), +in: Sp.And(Sp.Le(Lm.Old(q), r), Sp.Le(Nat.add(Sp.Tree.count(xs), r), Rm.Top(rg))), +mo: Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())),
  +k: Nat, +ek: {Nat.add(k, Lm.Old(q)) == Rm.Top(rg) : Nat}, +res: Nt.Res, +t: Nt.State, +es: Me0.Blks(), +run: {res == Nt.Res.ret{Nt.Wd.num{0n}, R.State.wide(t, us)} : Nt.Res}, +flat: A.Flat.is(Nt.State.flat(t), es, Hp.Eng.max(g)),
  +sv: He.Sames(ds, es, Hp.Mem.words(k, m, Lm.Old(q)), Hp.Mem.words(k, Sp.State.mem(t), Lm.Old(q))), +pa: Ah.Past(Rm.Top(rg), m, Sp.State.mem(t)), ps: Ti.Parts(o, m, rg, h, t)) -> Swept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m0, r0, r, res):
  (_, (_, (_, (_, (_, (_, (+see, _))))))) = got
  (+b, +ag0) = ag
  (+n, (+ans, (+et, (+low, dr0)))) = ps
  +dr = {dr0 : As.Drops(Hp.Eng.oks(h), ans)}
  +lo = Lm.Old(q)
  +hi = Rm.Top(rg)
  +fn = Nt.Mem.get(n, Nt.Flat.at())
  +fl = {(%et : A.Flat.is(Nt.State.flat(_), es, Hp.Eng.max(g)); flat) : A.Flat.is(fn, es, Hp.Eng.max(g))}
  +cl = {((ek, (%et : He.Sames(ds, es, Hp.Mem.words(k, m, lo), Hp.Mem.words(k, Sp.State.mem(_), lo)); sv)), (Ti.frame.stay(o, m, n, two, low), (mo, fl))) : Go.Swept(ds, es, fn, Hp.Eng.max(g), m, n, k, lo, hi)}
  +st = {Me0.shown.stay(ks, o, hi, m, n, two, top, hk, be, low, (%et : Ah.Past(hi, m, Sp.State.mem(_)); pa)) : Sh.Stays(ks, m, n)}
  (Lm.St(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}, us), ((%et : {res == Nt.Res.ret{Nt.Wd.num{0n}, R.State.wide(_, us)} : Nt.Res}; run),
    swept.goes(y, q, lq, f, ks, us, m0, r0, g, xs, a, ds, r, m, rg, h, cs, got, n, ans, es, dr, fl, st, Nt.Wd.none{},
      Lo.after(xs, m, n, cs, ks, ds, es, fn, Hp.Eng.max(g), k, lo, hi, cl, ck, st, Go.within.aged(cs, lo, hi, b, hi, K.le.refl(hi), ag0), Nt.Wd.none{}, Sp.At.list{r}, see, in))))

def swept.of(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +f: Nt.Wd, +ks: Me0.Spots(), +us: Me0.Words(), +m0: Me0.Words(), +r0: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: Me0.Blks(), +r: Nat, +m: Me0.Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Me0.Spots(), +got: Full(y, q, lq, f, ks, m0, r0, g, xs, a, r, m, rg, h, cs),
  +ck: Sh.Cells(ks), +hk: Sh.High(ks), +ag: Hp.Ex(Nat, b => Sp.Spots.aged(cs, Lm.Old(q), Rm.Top(rg), b)), +o: Nat, +eo: {2n+o == Lm.Old(q) : Nat}, +two: Sp.Le(2n, o), +top: Sp.Le(2n, Rm.Top(rg)), +be: W.Outside(ks, 2n+o, Rm.Top(rg)), +in: Sp.And(Sp.Le(Lm.Old(q), r), Sp.Le(Nat.add(Sp.Tree.count(xs), r), Rm.Top(rg))), +mo: Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())),
  +k: Nat, +ek: {Nat.add(k, Lm.Old(q)) == Rm.Top(rg) : Nat}, +res: Nt.Res, td: Sw.Swept(ds, Hp.Mem.words(k, m, Lm.Old(q)), o, Rm.Top(rg), Hp.Eng.max(g), Hp.State.of(m, rg, h), us, res)) -> Swept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m0, r0, r, res):
  (+t, (+es, (+ns, (run, (+mv, (flat, (+en, sv0))))))) = td
  +old = Lm.Old(q)
  +vs = Hp.Mem.words(k, m, old)
  +e1 = {(%eo : {Hp.Mem.words(Mm.len(vs), Sp.State.mem(t), _) == ns : Me0.Words()}; en) : {Hp.Mem.words(Mm.len(vs), Sp.State.mem(t), old) == ns : Me0.Words()}}
  +e2 = {(%Li.len.words(k, m, old) : {Hp.Mem.words(_, Sp.State.mem(t), old) == ns : Me0.Words()}; e1) : {Hp.Mem.words(k, Sp.State.mem(t), old) == ns : Me0.Words()}}
  swept.end(y, q, lq, f, ks, us, m0, r0, g, xs, a, ds, r, m, rg, h, cs, got, ck, hk, ag, o, two, top, be, in, mo, k, ek, res, t, es, run, flat, (%Equal.sym(Me0.Words(), Hp.Mem.words(k, Sp.State.mem(t), old), ns, e2) : He.Sames(ds, es, vs, _); sv0), Ah.shift.past(o, Rm.Top(rg), Hp.State.of(m, rg, h), t, mv), Ti.parts.of(o, Rm.Top(rg), m, rg, h, t, mv))

def swept.run(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +old: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +ks: Me0.Spots(), +us: Me0.Words(), +placed: R.Placed(us, R.Places{start, lim, old}), +fs: List<&2, Nt.Fun>, +room: Nt.Fun, +major: Nt.Fun, +linked: Sp.Funs.in(Lb.Lane.funs(y, room, major), fs),
  +m0: Me0.Words(), +r0: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: Me0.Blks(), +k: Nat, +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +w0: A.Is(Nt.Flat.ws(fl), 0n, Nt.Wd.num{A.Dir.end(ds)}), +ck: Sh.Cells(ks), +hk: Sh.High(ks), +be: W.Outside(ks, old, G.Most(g)), +four: Sp.Le(4n, old),
  +r: Nat, +m: Me0.Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Me0.Spots(), +got: Full(y, R.Places{start, lim, old}, lq, fl, ks, m0, r0, g, xs, a, r, m, rg, h, cs)) ->
  Swept(y, R.Places{start, lim, old}, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m0, r0, r, Sa.Sweep.run(3n+k, Lm.St(m, rg, h, us), fs)):
  (+fm, (_, (_, (+pg, (+ok, (+gr, (_, (_, (_, (_, (+topped, (+te, (+zs, (+sz, (+ez, (+or, (+rh, parts))))))))))))))))) = got
  +q = {R.Places{start, lim, old} : R.Places}
  +n = Sp.Tree.count(zs)
  +vs = Hp.Mem.words(n, m, old)
  +s = Hp.State.of(m, rg, h)
  +pw = Nt.Page.words()
  +max = Hp.Eng.max(g)
  +em = Re.max.later(g, h, gr)
  +mo = Ti.engine.most(h, ok)
  +el = Re.engine.le(h, ok)
  +len = Li.len.words(n, m, old)
  +tp = {(%pg : Sp.Le(Rm.Top(rg), _); te) : Sp.Le(Rm.Top(rg), Nat.mul(Hp.Eng.pages(h), pw))}
  +tm = {(%em : Sp.Le(Rm.Top(rg), Nat.mul(_, pw)); K.le.trans(Rm.Top(rg), Nat.mul(Hp.Eng.pages(h), pw), Nat.mul(Hp.Eng.max(h), pw), tp, L.le.mul(Hp.Eng.pages(h), Hp.Eng.max(h), pw, el))) : Sp.Le(Rm.Top(rg), Nat.mul(max, pw))}
  +nm = {K.le.trans(n, Rm.Top(rg), Nat.mul(max, pw), (%ez : Sp.Le(n, _); K.le.add(n, old)), tm) : Sp.Le(n, Nat.mul(max, pw))}
  +ln = {(%Equal.sym(Nat, Mm.len(vs), n, len) : Sp.Le(_, Nat.mul(max, pw)); nm) : Sp.Le(Mm.len(vs), Nat.mul(max, pw))}
  +e2 = {(%Equal.sym(Nat, Mm.len(vs), n, len) : {Nat.add(_, old) == Rm.Top(rg) : Nat}; ez) : {Nat.add(Mm.len(vs), old) == Rm.Top(rg) : Nat}}
  +wv = {(%Equal.sym(Nat, Mm.len(vs), n, len) : {Hp.Mem.words(_, m, old) == vs : Me0.Words()}; {==}) : {Hp.Mem.words(Mm.len(vs), m, old) == vs : Me0.Words()}}
  +tw = K.le.trans(2n, 4n, old, {==}, four)
  +o = Nat.sub(old, 2n)
  +eo = {K.le.sub(2n, old, tw) : {2n+o == old : Nat}}
  +wo = {(%Equal.sym(Nat, 2n+o, old, eo) : {Hp.Mem.words(Mm.len(vs), m, _) == vs : Me0.Words()}; wv) : {Hp.Mem.words(Mm.len(vs), m, 2n+o) == vs : Me0.Words()}}
  +eq = {(%Equal.sym(Nat, 2n+o, old, eo) : {Nat.add(Mm.len(vs), _) == Rm.Top(rg) : Nat}; e2) : {Nat.add(Mm.len(vs), 2n+o) == Rm.Top(rg) : Nat}}
  +mx = {(%em : Sp.Le(_, U32.to_nat(Sp.Pages.most())); mo) : Sp.Le(max, U32.to_nat(Sp.Pages.most()))}
  +ot = K.le.trans(old, r, Rm.Top(rg), or, K.le.trans(r, Nat.add(Sp.Tree.count(xs), r), Rm.Top(rg), L.le.up(Sp.Tree.count(xs), r), rh))
  +cap = En.cap.of(h, Sp.Regs.end(rg), ok, pg)
  +fit = Me0.fits.old(old, Ft.below(old, Sp.Regs.end(rg), cap, K.le.trans(old, Rm.Top(rg), Sp.Regs.end(rg), ot, te)))
  swept.of(y, q, lq, fl, ks, us, m0, r0, g, xs, a, ds, r, m, rg, h, cs, got, ck, hk, Me0.topped.aged(q, rg, cs, topped), o, eo, Me0.less.two(o, (%Equal.sym(Nat, 2n+o, old, eo) : Sp.Le(4n, _); four)), K.le.trans(2n, old, Rm.Top(rg), tw, ot), (%Equal.sym(Nat, 2n+o, old, eo) : W.Outside(ks, _, Rm.Top(rg)); Me0.outside.less(ks, old, G.Most(g), Rm.Top(rg), tm, be)), (or, rh), mx, n, ez, Sa.Sweep.run(3n+k, Lm.St(m, rg, h, us), fs),
    Sw.sweep.lane(2n+k, y, fine, q, fit, us, placed, fs, room, major, linked, o, Rm.Top(rg), Hp.Eng.pages(h), max, ds, vs, s, G.eight(m, rg, h), Nt.Flat.ws(fl), Nt.Flat.pages(fl),
      ((Equal.trans(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), fl, Nt.Wd.flat{Nt.Flat.ws(fl), Nt.Flat.pages(fl)}, fm, Ti.real(fl, A.Dir.end(ds), K.le.trans(1n, 8n, A.Dir.end(ds), {==}, Am.end.low(ds)), w0)),
        (w0, ((wo, (eq, ({==}, (em, (%Equal.sym(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), fl, fm) : A.Flat.is(_, ds, max); flat))))), Go.old.fine(zs, xs, ds, valid, m, Kp.app(cs, ks), old, parts, Sh.sees.gc(zs, m, Nil{}, cs, ks, ck, Sp.At.list{old}, sz))))),
        ((mx, (K.le.trans(Hp.Eng.pages(h), Hp.Eng.max(h), U32.to_nat(Sp.Pages.most()), el, mo), (tp, (Ti.top.of(rg), Equal.trans(Nat, 2n+o, old, Rt.Layout.old(Sw.Layout.at(y, old)), eo, Equal.sym(Nat, Rt.Layout.old(Sw.Layout.at(y, old)), old, Sw.layout.old(y, old, fit))))))),
          (Me0.pages.fit(), Ti.fuel.le(Mm.len(vs), Nat.mul(max, pw), k, much, ln))))))

def Bodied(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ds: Me0.Blks(), +ks: Me0.Spots(), +us: Me0.Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Res, res => Sp.And(D.Does(Lt.Code(), k, Ti.Words(r, Sp.Tree.count(xs), a, u), s, fs, res), Kept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m, r, res)))

def swept.body(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +old: Nat, +lq: Sp.Lim, +ds: Me0.Blks(), +ks: Me0.Spots(), +us: Me0.Words(), +placed: R.Placed(us, R.Places{start, lim, old}), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Me0.Words(), +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +fs: List<&2, Nt.Fun>, +fl: Nt.Wd,
  +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +t8: Sp.Le(8n, A.Flat.end(fl)), +big: Ti.Big(fl, Lt.Pages(), ds), +r2: Nat, +t: Nt.State, +run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, old}, us, m, old, old, hp, top, full, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, t} : Nt.Res},
  sw: Swept(y, R.Places{start, lim, old}, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m, r, r2, Sa.Sweep.run(k, t, fs))) -> Bodied(k, y, R.Places{start, lim, old}, lq, ds, ks, us, g, xs, a, r, u, m, Lt.Now(R.Places{start, lim, old}, us, m, b, c, hp, top, full, end, next, g), fs):
  (+v, (+sr, got)) = sw
  (Nt.Res.ret{Nt.Wd.adr{r2}, v}, (Lt.big.swept(R.Places{start, lim, old}, us, placed, k, r, Sp.Tree.count(xs), a, u, m, hp, b, c, top, full, end, next, g, fs, fl, hf, Me0.pages.fit(), t8, ds, big, r2, t, v, run, sr), got))

def big.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +old: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +ks: Me0.Spots(), +us: Me0.Words(), +placed: R.Placed(us, R.Places{start, lim, old}), +fs: List<&2, Nt.Fun>, +room: Nt.Fun, +major: Nt.Fun, +linked: Sp.Funs.in(Lb.Lane.funs(y, room, major), fs),
  +m: Me0.Words(), +r: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +u: Nat, +ds: Me0.Blks(), +k: Nat, +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +big: Ti.Big(fl, Lt.Pages(), ds), +ck: Sh.Cells(ks), +hk: Sh.High(ks), +be: W.Outside(ks, old, G.Most(g)), +four: Sp.Le(4n, old),
  +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, e: Rm.Got, +run: {Sp.Fn.run(3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, old}, us, m, old, old, hp, top, full, end, next, g), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res},
  +got: Lm0.Got.is(y, R.Places{start, lim, old}, lq, fl, True{}, ks, Lm.Was{m, r, 0n}, g, xs, a, e)) ->
  Bodied(3n+k, y, R.Places{start, lim, old}, lq, ds, ks, us, g, xs, a, r, u, m, Lt.Now(R.Places{start, lim, old}, us, m, b, c, hp, top, full, end, next, g), fs):
  match e run got:
    case Rm.Got.goes{+r2, +m2, +rg, +h, +cs} +run2 +got2:
      swept.body(3n+k, y, start, lim, old, lq, ds, ks, us, placed, g, xs, a, r, u, m, hp, b, c, top, full, end, next, fs, fl, hf, Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), big, r2, Lm.St(m2, rg, h, us), run2,
        swept.run(y, fine, start, lim, old, lq, fl, ks, us, placed, fs, room, major, linked, m, r, g, xs, a, ds, k, much, flat, valid, Ti.big.zero(fl, Lt.Pages(), ds, big), ck, hk, be, four, r2, m2, rg, h, cs, got2))
    case Rm.Got.full{+m2, +rg, +h} +run2 +got2:
      +q = {R.Places{start, lim, old} : R.Places}
      +t = Lm.St(m2, rg, h, us)
      (Nt.Res.ret{Nt.Wd.none{}, t}, (Lt.big.full(q, us, placed, 3n+k, r, Sp.Tree.count(xs), a, u, m, hp, b, c, top, full, end, next, g, fs, fl, hf, Me0.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), ds, big, t, run2),
        (Rm.Got.full{m2, rg, h}, (fl, (xs, ({==}, (got2, (ds, (flat, Go.sims.refl(xs, ds, valid))))))))))

def bodied(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +old: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +ks: Me0.Spots(), +us: Me0.Words(), +placed: R.Placed(us, R.Places{start, lim, old}), +fs: List<&2, Nt.Fun>, +room: Nt.Fun, +major: Nt.Fun, +linked: Sp.Funs.in(Lb.Lane.funs(y, room, major), fs),
  +m: Me0.Words(), +r: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +u: Nat, +ds: Me0.Blks(), +k: Nat, +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +ck: Sh.Cells(ks), +hk: Sh.High(ks), +be: W.Outside(ks, old, G.Most(g)), +four: Sp.Le(4n, old),
  +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd,
  one: G0.Gathered(3n+k, y, R.Places{start, lim, old}, lq, fl, False{}, ks, fs, us, xs, a, r, u, m, G.Gather.regs(R.Places{start, lim, old}, b, c, hp, top, full, end, next), g),
  all: G0.Gathered(3n+k, y, R.Places{start, lim, old}, lq, fl, True{}, ks, fs, us, xs, a, r, 0n, m, G.Gather.regs(R.Places{start, lim, old}, old, old, hp, top, full, end, next), g),
  o: Sp.Alt(Ti.Small(fl, Lt.Pages()), Ti.Big(fl, Lt.Pages(), ds))) ->
  Bodied(3n+k, y, R.Places{start, lim, old}, lq, ds, ks, us, g, xs, a, r, u, m, Lt.Now(R.Places{start, lim, old}, us, m, b, c, hp, top, full, end, next, g), fs):
  match one all o:
    case Tuple{+e, Tuple{+run, +got}} _ Inl{sm}:
      +res = R.Res.wide(Rm.Got.res(e), us)
      (res, (Lt.small.does(R.Places{start, lim, old}, us, 3n+k, r, Sp.Tree.count(xs), a, u, m, hp, b, c, top, full, end, next, g, fs, res, fl, hf, Me0.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), sm, run),
        (e, (fl, (xs, ({==}, (got, (ds, (flat, Go.sims.refl(xs, ds, valid))))))))))
    case _ Tuple{+e, Tuple{+run, +got}} Inr{big0}:
      +big = {big0 : Ti.Big(fl, Lt.Pages(), ds)}
      big.of(y, fine, start, lim, old, lq, fl, ks, us, placed, fs, room, major, linked, m, r, g, xs, a, u, ds, k, much, flat, valid, hf, big, ck, hk, be, four, hp, b, c, top, full, end, next, e, run, got)

def before.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +ks: Me0.Spots(), +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), bf: G0.Before(k, y, q, lq, fl, False{}, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) ->
  G0.Before(k, y, q, lq, fl, True{}, ks, xs, r, m, 0n, Lm.Old(q), Lm.Old(q), hp, full, end, g, new, Yo.Plain(old)):
  (held, ((four, (fn, (+fo, ho))), (ee, ((rt, win), (_, (hx, (wf, (_, fk)))))))) = bf
  +o = Lm.Old(q)
  +ps = Yo.Plain(old)
  +fp = Yo.plain.fit(old, o, r, b, fo)
  (held, ((four, (fn, (Yo.fit.aged(ps, o, r, fp), ho))), (ee, ((rt, (%Equal.sym(Nat, Mk.Size(ps), Mk.Size(old), G.size.plain(old)) : Lm.Within(lq, Nat.add(Mk.Size(new), _)); win)),
    (K.le.of_zero(full), (G.unmark(xs, m, new, old, ps, ks, G.cells.fit(ps, o, r, fp), G.under.plain(old), Sp.At.list{r}, hx), (wf, (({==}, ({==}, {==})), fk))))))))

def tidied.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ds: Me0.Blks(), +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy()}) == Some{Lt.Tidy.fun()} : Maybe<&2, Nt.Fun>},
  h: Bodied(k, y, q, lq, ds, ks, us, g, xs, a, r, u, m, Lm.St(m, rg, g, us), fs)) -> Tidied(1n+k, y, q, lq, ds, ks, fs, us, xs, a, r, u, m, rg, g):
  (+res, (does, got)) = h
  %Equal.sym(Nt.Res, Sp.Fn.run(1n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(r, Sp.Tree.count(xs), a, u), Lm.St(m, rg, g, us), fs), res, D.fun.run(Lt.Tidy.fun(), k, Ti.Words(r, Sp.Tree.count(xs), a, u), Lm.St(m, rg, g, us), fs, res, found, {==}, does)) : Kept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m, r, _)
  got

def tidy.go(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +ds: Me0.Blks(), +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: G.Known(y, R.Places{start, lim, o}, lq, fs, M.Major.fun(y), us, ks, xs, a), +r: Nat, +m: Me0.Words(), +u: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +so: Sp.Le(1n+Rt.Layout.start(y), o), +before: G0.Before(k, y, R.Places{start, lim, o}, lq, fl, False{}, ks, xs, r, m, u, b, c, hp, full, end, g, new, old), +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds)) ->
  Tidied(4n+k, y, R.Places{start, lim, o}, lq, ds, ks, fs, us, xs, a, r, u, m, G.Gather.regs(R.Places{start, lim, o}, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  (+fine, (+linked, (_, (+placed, (_, (_, (+ck, +hk))))))) = known
  (_, (_, (_, (_, (_, (_, (+wf, _))))))) = before
  +n = Sp.Tree.count(xs)
  +rm = Lm.Room.fun(y)
  +mj = M.Major.fun(y)
  +st = Rt.Layout.start(y)
  +four = K.le.trans(4n, 1n+st, o, K.le.trans(4n, st, 1n+st, Mj.fine.start(y, fine), L.le.up(1n, st)), so)
  tidied.of(3n+k, y, R.Places{start, lim, o}, lq, ds, ks, fs, us, xs, a, r, u, m, G.Gather.regs(R.Places{start, lim, o}, b, c, hp, Nat.add(n, r), full, end, next), g, Lt.found.tidy(y, fine, fs, rm, mj, linked),
    (%Me0.now.is(R.Places{start, lim, o}, us, m, b, c, hp, Nat.add(n, r), full, end, next, g) : Bodied(3n+k, y, R.Places{start, lim, o}, lq, ds, ks, us, g, xs, a, r, u, m, _, fs);
      bodied(y, fine, start, lim, o, lq, fl, ks, us, placed, fs, rm, mj, linked, m, r, g, xs, a, u, ds, k, much, flat, valid, wf, ck, hk, Gd0.outside.at(k, y, start, lim, o, lq, fl, False{}, ks, xs, r, m, u, b, c, hp, full, end, g, new, old, before), four, hp, b, c, Nat.add(n, r), full, end, next,
      Gd0.gather.lane(k, y, R.Places{start, lim, o}, lq, fl, False{}, ks, fs, us, xs, a, known, r, m, u, b, c, hp, full, end, next, g, new, old, sp, so, before),
      Gd0.gather.lane(k, y, R.Places{start, lim, o}, lq, fl, True{}, ks, fs, us, xs, a, known, r, m, 0n, o, o, hp, full, end, next, g, new, Yo.Plain(old), sp, so, before.all(k, y, R.Places{start, lim, o}, lq, fl, ks, xs, r, m, u, b, c, hp, full, end, g, new, old, before)),
      Ti.due(fl, Lt.Pages(), Fu.words.some(Rt.Sweep.pages(), {==}), ds, Hp.Eng.max(g), flat))))

def tidy.lane(+k: Nat, +y: Rt.Layout, q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +ds: Me0.Blks(), +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: G.Known(y, q, lq, fs, M.Major.fun(y), us, ks, xs, a), +r: Nat, +m: Me0.Words(), +u: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +so: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G0.Before(k, y, q, lq, fl, False{}, ks, xs, r, m, u, b, c, hp, full, end, g, new, old), +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds)) ->
  Tidied(4n+k, y, q, lq, ds, ks, fs, us, xs, a, r, u, m, G.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  match q known so before:
    case R.Places{+start, +lim, +o} +kn +so0 +bf:
      tidy.go(k, y, start, lim, o, lq, fl, ds, ks, fs, us, xs, a, kn, r, m, u, b, c, hp, full, end, next, g, new, old, sp, so0, bf, much, flat, valid)
