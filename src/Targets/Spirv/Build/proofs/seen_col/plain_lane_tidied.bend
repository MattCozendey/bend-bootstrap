# lane_tidied.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_tidied.bend as Me0
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./plain_arr_sweep.bend as Sa0
import ./plain_lane_sweep.bend as Sw0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../../Compiler/Runtime/proofs/gc_olds.bend as Go
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../../Compiler/Runtime/proofs/lane_base.bend as Lb
import ../../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as Mm
import ../../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Runtime/proofs/lane_sweep.bend as Sw
import ../../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/lane_tidy.bend as Lt
import ./plain_lane_tidy.bend as Lt0
import ../../../../../Compiler/Runtime/proofs/gc_gather.bend as Ga
import ./plain_lane_gather.bend as G0
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/gc_young.bend as Yo
import ./plain_lane_gathered.bend as Gd0
import ../../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../../../Compiler/Runtime/proofs/lane_major.bend as M

def Tidied(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ds: Me0.Blks(), +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Me0.Kept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m, r, Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(r, Sp.Tree.count(xs), a, u), Lm.St(m, rg, g, us), fs))

def swept.run(+own9: Gv9.Low, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +old: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +ks: Me0.Spots(), +us: Me0.Words(), +placed: R.Placed(us, R.Places{start, lim, old}), +fs: List<&2, Nt.Fun>, +room: Nt.Fun, +major: Nt.Fun, +linked: Sp.Funs.in(Lb.Lane.funs(y, room, major), fs),
  +m0: Me0.Words(), +r0: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: Me0.Blks(), +k: Nat, +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +w0: A.Is(Nt.Flat.ws(fl), 0n, Nt.Wd.num{A.Dir.end(ds)}), +ck: Sh.Cells(ks), +hk: Sh.High(ks), +be: W.Outside(ks, old, G.Most(g)), +four: Sp.Le(Gv9.Lo(own9), old),
  +r: Nat, +m: Me0.Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Me0.Spots(), +got: Me0.Full(y, R.Places{start, lim, old}, lq, fl, ks, m0, r0, g, xs, a, r, m, rg, h, cs), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, old)) ->
  Me0.Swept(y, R.Places{start, lim, old}, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m0, r0, r, Sa0.Sweep.run(own9, 3n+k, Lm.St(m, rg, h, us), fs)):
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
  +tw = four
  +o = Nat.sub(old, 2n)
  +eo = {K.le.sub(2n, old, Gv9.two(own9, old, four)) : {2n+o == old : Nat}}
  +wo = {(%Equal.sym(Nat, 2n+o, old, eo) : {Hp.Mem.words(Mm.len(vs), m, _) == vs : Me0.Words()}; wv) : {Hp.Mem.words(Mm.len(vs), m, 2n+o) == vs : Me0.Words()}}
  +eq = {(%Equal.sym(Nat, 2n+o, old, eo) : {Nat.add(Mm.len(vs), _) == Rm.Top(rg) : Nat}; e2) : {Nat.add(Mm.len(vs), 2n+o) == Rm.Top(rg) : Nat}}
  +mx = {(%em : Sp.Le(_, U32.to_nat(Sp.Pages.most())); mo) : Sp.Le(max, U32.to_nat(Sp.Pages.most()))}
  +ot = K.le.trans(old, r, Rm.Top(rg), or, K.le.trans(r, Nat.add(Sp.Tree.count(xs), r), Rm.Top(rg), L.le.up(Sp.Tree.count(xs), r), rh))
  +cap = En.cap.of(h, Sp.Regs.end(rg), ok, pg)
  +fit = Me0.fits.old(old, Ft.below(old, Sp.Regs.end(rg), cap, K.le.trans(old, Rm.Top(rg), Sp.Regs.end(rg), ot, te)))
  Me0.swept.of(y, q, lq, fl, ks, us, m0, r0, g, xs, a, ds, r, m, rg, h, cs, got, ck, hk, Me0.topped.aged(q, rg, cs, topped), o, eo, Me0.less.two(o, Gv9.four(own9, 2n+o, (%Equal.sym(Nat, 2n+o, old, eo) : Sp.Le(Gv9.Lo(own9), _); four))), Gv9.two(own9, Rm.Top(rg), K.le.trans(Gv9.Lo(own9), old, Rm.Top(rg), tw, ot)), (%Equal.sym(Nat, 2n+o, old, eo) : W.Outside(ks, _, Rm.Top(rg)); Me0.outside.less(ks, old, G.Most(g), Rm.Top(rg), tm, be)), (or, rh), mx, n, ez, Sa0.Sweep.run(own9, 3n+k, Lm.St(m, rg, h, us), fs), Sw0.sweep.lane(own9, 2n+k, y, fine, q, fit, us, placed, fs, room, major, linked, o, Rm.Top(rg), Hp.Eng.pages(h), max, ds, vs, s, G.eight(m, rg, h), Nt.Flat.ws(fl), Nt.Flat.pages(fl),
      ((Equal.trans(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), fl, Nt.Wd.flat{Nt.Flat.ws(fl), Nt.Flat.pages(fl)}, fm, Ti.real(fl, A.Dir.end(ds), K.le.trans(1n, 8n, A.Dir.end(ds), {==}, Am.end.low(ds)), w0)),
        (w0, ((wo, (eq, ({==}, (em, (%Equal.sym(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), fl, fm) : A.Flat.is(_, ds, max); flat))))), Go.old.fine(zs, xs, ds, valid, m, Kp.app(cs, ks), old, parts, Sh.sees.gc(zs, m, Nil{}, cs, ks, ck, Sp.At.list{old}, sz))))),
        ((mx, (K.le.trans(Hp.Eng.pages(h), Hp.Eng.max(h), U32.to_nat(Sp.Pages.most()), el, mo), (tp, (Ti.top.of(rg), Equal.trans(Nat, 2n+o, old, Rt.Layout.old(Sw.Layout.at(y, old)), eo, Equal.sym(Nat, Rt.Layout.old(Sw.Layout.at(y, old)), old, Sw.layout.old(y, old, fit))))))),
          (Me0.pages.fit(), Ti.fuel.le(Mm.len(vs), Nat.mul(max, pw), k, much, ln)))), (%Equal.sym(Nat, 2n+o, old, eo) : Sp.Le(Gv9.Lo(own9), _); four), (%Equal.sym(Nat, 2n+o, old, eo) : Gv9.Till(own9, _, Rm.Top(rg)); Gv9.lane.till(own9, ks, 0n, 0n, old, Rm.Top(rg), Me0.outside.less(ks, old, G.Most(g), Rm.Top(rg), tm, be), sk9))))

def Bodied(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ds: Me0.Blks(), +ks: Me0.Spots(), +us: Me0.Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Res, res => Sp.And(D0.Does(own9, Lt.Code(), k, Ti.Words(r, Sp.Tree.count(xs), a, u), s, fs, res), Me0.Kept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m, r, res)))

def swept.body(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +old: Nat, +lq: Sp.Lim, +ds: Me0.Blks(), +ks: Me0.Spots(), +us: Me0.Words(), +placed: R.Placed(us, R.Places{start, lim, old}), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Me0.Words(), +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +fs: List<&2, Nt.Fun>, +fl: Nt.Wd,
  +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +t8: Sp.Le(8n, A.Flat.end(fl)), +big: Ti.Big(fl, Lt.Pages(), ds), +r2: Nat, +t: Nt.State, +run: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, old}, us, m, old, old, hp, top, full, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, t} : Nt.Res},
  sw: Me0.Swept(y, R.Places{start, lim, old}, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m, r, r2, Sa0.Sweep.run(own9, k, t, fs))) -> Bodied(own9, k, y, R.Places{start, lim, old}, lq, ds, ks, us, g, xs, a, r, u, m, Lt.Now(R.Places{start, lim, old}, us, m, b, c, hp, top, full, end, next, g), fs):
  (+v, (+sr, got)) = sw
  (Nt.Res.ret{Nt.Wd.adr{r2}, v}, (Lt0.big.swept(own9, R.Places{start, lim, old}, us, placed, k, r, Sp.Tree.count(xs), a, u, m, hp, b, c, top, full, end, next, g, fs, fl, hf, Me0.pages.fit(), t8, ds, big, r2, t, v, run, sr), got))

def big.of(+own9: Gv9.Low, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +old: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +ks: Me0.Spots(), +us: Me0.Words(), +placed: R.Placed(us, R.Places{start, lim, old}), +fs: List<&2, Nt.Fun>, +room: Nt.Fun, +major: Nt.Fun, +linked: Sp.Funs.in(Lb.Lane.funs(y, room, major), fs),
  +m: Me0.Words(), +r: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +u: Nat, +ds: Me0.Blks(), +k: Nat, +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +big: Ti.Big(fl, Lt.Pages(), ds), +ck: Sh.Cells(ks), +hk: Sh.High(ks), +be: W.Outside(ks, old, G.Most(g)), +four: Sp.Le(Gv9.Lo(own9), old),
  +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, e: Rm.Got, +run: {Sp0.Fn.run(own9, 3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, old}, us, m, old, old, hp, top, full, end, next, g), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res},
  +got: Lm.Got.is(y, R.Places{start, lim, old}, lq, fl, True{}, ks, Lm.Was{m, r, 0n}, g, xs, a, e), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, old)) ->
  Bodied(own9, 3n+k, y, R.Places{start, lim, old}, lq, ds, ks, us, g, xs, a, r, u, m, Lt.Now(R.Places{start, lim, old}, us, m, b, c, hp, top, full, end, next, g), fs):
  match e run got:
    case Rm.Got.goes{+r2, +m2, +rg, +h, +cs} +run2 +got2:
      swept.body(own9, 3n+k, y, start, lim, old, lq, ds, ks, us, placed, g, xs, a, r, u, m, hp, b, c, top, full, end, next, fs, fl, hf, Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), big, r2, Lm.St(m2, rg, h, us), run2,
        swept.run(own9, y, fine, start, lim, old, lq, fl, ks, us, placed, fs, room, major, linked, m, r, g, xs, a, ds, k, much, flat, valid, Ti.big.zero(fl, Lt.Pages(), ds, big), ck, hk, be, four, r2, m2, rg, h, cs, got2, sk9))
    case Rm.Got.full{+m2, +rg, +h} +run2 +got2:
      +q = {R.Places{start, lim, old} : R.Places}
      +t = Lm.St(m2, rg, h, us)
      (Nt.Res.ret{Nt.Wd.none{}, t}, (Lt0.big.full(own9, q, us, placed, 3n+k, r, Sp.Tree.count(xs), a, u, m, hp, b, c, top, full, end, next, g, fs, fl, hf, Me0.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), ds, big, t, run2),
        (Rm.Got.full{m2, rg, h}, (fl, (xs, ({==}, (got2, (ds, (flat, Go.sims.refl(xs, ds, valid))))))))))

def bodied(+own9: Gv9.Low, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +old: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +ks: Me0.Spots(), +us: Me0.Words(), +placed: R.Placed(us, R.Places{start, lim, old}), +fs: List<&2, Nt.Fun>, +room: Nt.Fun, +major: Nt.Fun, +linked: Sp.Funs.in(Lb.Lane.funs(y, room, major), fs),
  +m: Me0.Words(), +r: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +u: Nat, +ds: Me0.Blks(), +k: Nat, +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +ck: Sh.Cells(ks), +hk: Sh.High(ks), +be: W.Outside(ks, old, G.Most(g)), +four: Sp.Le(Gv9.Lo(own9), old),
  +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd,
  one: G0.Gathered(own9, 3n+k, y, R.Places{start, lim, old}, lq, fl, False{}, ks, fs, us, xs, a, r, u, m, G.Gather.regs(R.Places{start, lim, old}, b, c, hp, top, full, end, next), g),
  all: G0.Gathered(own9, 3n+k, y, R.Places{start, lim, old}, lq, fl, True{}, ks, fs, us, xs, a, r, 0n, m, G.Gather.regs(R.Places{start, lim, old}, old, old, hp, top, full, end, next), g),
  o: Sp.Alt(Ti.Small(fl, Lt.Pages()), Ti.Big(fl, Lt.Pages(), ds)), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, old)) ->
  Bodied(own9, 3n+k, y, R.Places{start, lim, old}, lq, ds, ks, us, g, xs, a, r, u, m, Lt.Now(R.Places{start, lim, old}, us, m, b, c, hp, top, full, end, next, g), fs):
  match one all o:
    case Tuple{+e, Tuple{+run, +got}} _ Inl{sm}:
      +res = R.Res.wide(Rm.Got.res(e), us)
      (res, (Lt0.small.does(own9, R.Places{start, lim, old}, us, 3n+k, r, Sp.Tree.count(xs), a, u, m, hp, b, c, top, full, end, next, g, fs, res, fl, hf, Me0.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), sm, run),
        (e, (fl, (xs, ({==}, (got, (ds, (flat, Go.sims.refl(xs, ds, valid))))))))))
    case _ Tuple{+e, Tuple{+run, +got}} Inr{big0}:
      +big = {big0 : Ti.Big(fl, Lt.Pages(), ds)}
      big.of(own9, y, fine, start, lim, old, lq, fl, ks, us, placed, fs, room, major, linked, m, r, g, xs, a, u, ds, k, much, flat, valid, hf, big, ck, hk, be, four, hp, b, c, top, full, end, next, e, run, got, sk9)

def before.all(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +ks: Me0.Spots(), +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), bf: G0.Before(own9, k, y, q, lq, fl, False{}, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) ->
  G0.Before(own9, k, y, q, lq, fl, True{}, ks, xs, r, m, 0n, Lm.Old(q), Lm.Old(q), hp, full, end, g, new, Yo.Plain(old)):
  (held, ((four, (fn, (+fo, ho))), (ee, ((rt, win), (_, (hx, (wf, (_, fk)))))))) = bf
  +o = Lm.Old(q)
  +ps = Yo.Plain(old)
  +fp = Yo.plain.fit(old, o, r, b, fo)
  (held, ((four, (fn, (Yo.fit.aged(ps, o, r, fp), ho))), (ee, ((rt, (%Equal.sym(Nat, Mk.Size(ps), Mk.Size(old), G.size.plain(old)) : Lm.Within(lq, Nat.add(Mk.Size(new), _)); win)),
    (K.le.of_zero(full), (G.unmark(xs, m, new, old, ps, ks, G.cells.fit(ps, o, r, fp), G.under.plain(old), Sp.At.list{r}, hx), (wf, (({==}, ({==}, {==})), fk))))))))

def tidied.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ds: Me0.Blks(), +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy()}) == Some{Lt.Tidy.fun()} : Maybe<&2, Nt.Fun>},
  h: Bodied(own9, k, y, q, lq, ds, ks, us, g, xs, a, r, u, m, Lm.St(m, rg, g, us), fs)) -> Tidied(own9, 1n+k, y, q, lq, ds, ks, fs, us, xs, a, r, u, m, rg, g):
  (+res, (does, got)) = h
  %Equal.sym(Nt.Res, Sp0.Fn.run(own9, 1n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(r, Sp.Tree.count(xs), a, u), Lm.St(m, rg, g, us), fs), res, D0.fun.run(own9, Lt.Tidy.fun(), k, Ti.Words(r, Sp.Tree.count(xs), a, u), Lm.St(m, rg, g, us), fs, res, found, {==}, does, {==})) : Me0.Kept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m, r, _)
  got

def tidy.go(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +ds: Me0.Blks(), +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: G.Known(y, R.Places{start, lim, o}, lq, fs, M.Major.fun(y), us, ks, xs, a), +r: Nat, +m: Me0.Words(), +u: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +so: Sp.Le(1n+Rt.Layout.start(y), o), +before: G0.Before(own9, k, y, R.Places{start, lim, o}, lq, fl, False{}, ks, xs, r, m, u, b, c, hp, full, end, g, new, old), +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, hp, o)) ->
  Tidied(own9, 4n+k, y, R.Places{start, lim, o}, lq, ds, ks, fs, us, xs, a, r, u, m, G.Gather.regs(R.Places{start, lim, o}, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  (+fine, (+linked, (_, (+placed, (_, (_, (+ck, +hk))))))) = known
  (_, ((+lo9, (+fn9, (_, +ho9))), (_, (_, (_, (_, (+wf, _))))))) = before
  +n = Sp.Tree.count(xs)
  +rm = Lm.Room.fun(y)
  +mj = M.Major.fun(y)
  +st = Rt.Layout.start(y)
  +four = K.le.trans(Gv9.Lo(own9), start, o, lo9, K.le.trans(start, hp, o, Wr.fit.le(new, start, hp, fn9), ho9))
  tidied.of(own9, 3n+k, y, R.Places{start, lim, o}, lq, ds, ks, fs, us, xs, a, r, u, m, G.Gather.regs(R.Places{start, lim, o}, b, c, hp, Nat.add(n, r), full, end, next), g, Lt.found.tidy(y, fine, fs, rm, mj, linked),
    (%Me0.now.is(R.Places{start, lim, o}, us, m, b, c, hp, Nat.add(n, r), full, end, next, g) : Bodied(own9, 3n+k, y, R.Places{start, lim, o}, lq, ds, ks, us, g, xs, a, r, u, m, _, fs);
      bodied(own9, y, fine, start, lim, o, lq, fl, ks, us, placed, fs, rm, mj, linked, m, r, g, xs, a, u, ds, k, much, flat, valid, wf, ck, hk, Gd0.outside.at(own9, k, y, start, lim, o, lq, fl, False{}, ks, xs, r, m, u, b, c, hp, full, end, g, new, old, before), four, hp, b, c, Nat.add(n, r), full, end, next,
      Gd0.gather.lane(own9, k, y, R.Places{start, lim, o}, lq, fl, False{}, ks, fs, us, xs, a, known, r, m, u, b, c, hp, full, end, next, g, new, old, sp, so, before, sk9),
      Gd0.gather.lane(own9, k, y, R.Places{start, lim, o}, lq, fl, True{}, ks, fs, us, xs, a, known, r, m, 0n, o, o, hp, full, end, next, g, new, Yo.Plain(old), sp, so, before.all(own9, k, y, R.Places{start, lim, o}, lq, fl, ks, xs, r, m, u, b, c, hp, full, end, g, new, old, before), sk9),
      Ti.due(fl, Lt.Pages(), Fu.words.some(Rt.Sweep.pages(), {==}), ds, Hp.Eng.max(g), flat), Gv9.kin.less(Gv9.Low.shut(own9), ks, 0n, hp, o, 0n, 0n, o, K.le.refl(0n), K.le.of_zero(hp), K.le.refl(o), sk9))))

def tidy.lane(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +ds: Me0.Blks(), +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: G.Known(y, q, lq, fs, M.Major.fun(y), us, ks, xs, a), +r: Nat, +m: Me0.Words(), +u: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +so: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G0.Before(own9, k, y, q, lq, fl, False{}, ks, xs, r, m, u, b, c, hp, full, end, g, new, old), +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, hp, Lm.Old(q))) ->
  Tidied(own9, 4n+k, y, q, lq, ds, ks, fs, us, xs, a, r, u, m, G.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  match q known so before:
    case R.Places{+start, +lim, +o} +kn +so0 +bf:
      tidy.go(own9, k, y, start, lim, o, lq, fl, ds, ks, fs, us, xs, a, kn, r, m, u, b, c, hp, full, end, next, g, new, old, sp, so0, bf, much, flat, valid, sk9)
