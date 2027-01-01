# lane_reserve.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../lane_reserve.bend as Me0
import ../gc_ensure.bend as En
import ../gc_heap.bend as Hp
import ../lane_room.bend as Lm
import ../../../Native/impl.bend as Nt
import ../lane_regs.bend as R
import ./told_gc_reach.bend as Re0
import ../gc_reserve.bend as Rs
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ./told_gc_reserve.bend as Rs0
import ../gc_gather.bend as Ga
import ./told_lane_room.bend as Lm0
import ../gc_does.bend as D
import ../gc_fits.bend as Ft
import ../gc_ops.bend as O
import ../gc_funs.bend as Fu
import ../gc_major.bend as Mj
import ../gc_room.bend as Rm
import ../lane_whole.bend as W
import ../gc_write.bend as Wr

def Kept(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +p: Rs.Pre, +n: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +res: Nt.Res) -> Data:
  Sp.Alt(
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({res == Nt.Res.ret{Nt.Wd.adr{Rs.Pre.top(p)}, Lm.St(m, Me0.Regs.kept(q, p, n, r, end), h, us)} : Nt.Res},
      Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end), Sp.Le(Me0.Arg(Lm.Start(q), Rs.Pre.hp(p), n, Rs.Pre.top(p)), end))))))),
    Hp.Ex(Hp.Eng, h => Hp.Ex(Sp.Regs, rg => Sp.And({res == Nt.Res.ret{Nt.Wd.none{}, Lm.St(m, rg, h, us)} : Nt.Res}, Sp.And(En.Grown(g, h), Sp.And(Re0.Gave(y, lq, h), En.Stopped(y, g, h)))))))

def roomy(+y: Rt.Layout, +q: R.Places, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +hp: Nat, +full: Nat, +end: Nat, al: Lm.Alone(lq, y, q), few: Lm.Few(lq, n), pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, b: Re0.Bound(y, lq, g, full), k: Ga.Rooted(y, lq, Nat.sub(hp, Lm.Start(q)), r, full, end),
  +fine: Sp.Layout.fine(y), +st: Sp.Le(Lm.Start(q), hp), +ho: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), +or: Sp.Le(Lm.Old(q), r)) -> Re0.Roomy(y, lq, g, Me0.Arg(Lm.Start(q), hp, n, r)):
  match lq al few pg b k:
    case Sp.Lim.none{} _ _ _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} +e +few0 +pg0 +b0 +k0:
      +es = {Equal.cong(R.Places, Nat, p => Lm.Start(p), q, R.Places.of(y), e) : {Lm.Start(q) == Rt.Layout.start(y) : Nat}}
      %Equal.sym(Nat, Lm.Start(q), Rt.Layout.start(y), es) : Re0.Roomy(y, Sp.Lim.most{l, a0}, g, Me0.Arg(_, hp, n, r))
      Rs0.roomy.reserve(y, Sp.Lim.most{l, a0}, g, n, r, hp, full, end, pg0, b0, (%es : Ga.Rooted(y, Sp.Lim.most{l, a0}, Nat.sub(hp, _), r, full, end); k0), few0,
        (%es : Sp.Le(Nat.sub(hp, _), Rt.Layout.nursery(y)); Me0.used.le(y, fine, q, hp, e, st, ho)), (%Lm.places.of(y, q, e) : Sp.Le(_, r); or))

def from.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +us: Me0.Words(), +es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : Me0.May()}, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve.from()}) == Some{Me0.From.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Me0.Words(),
  +hp: Nat, +hp0: Nat, +lim0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +top0: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +te: Sp.Le(top, end), +sh: Sp.Le(Lm.Start(q), hp), +he: Sp.Le(hp, end),
  re: Lm0.Reach(y, lq, k, Me0.Arg(Lm.Start(q), hp, n, top), m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us, fs)) ->
  Kept(y, q, lq, Rs.Pre{hp, top}, n, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, us, Me0.From(1n+k, n, m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us, fs)):
  match re:
    case Inl{(+h, (+end1, (+run, (pg1, (gr, (up, le))))))}:
      Inl{(h, (end1, (D.fun.run(Me0.From.fun(), k, [Nt.Wd.num{n}], Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us), fs, Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, Nat.add(n, top), full, end1, next}, h, us)}, found, {==},
          (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(n, top)}, (O.plus(top, n, Me0.sum.fit(n, top, end, c, few, te)), ([Nt.Wd.adr{Me0.Arg(Lm.Start(q), hp, n, top)}], (Nt.Wd.num{0n}, (Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, h, us), (Me0.from.exp(us, Lm.Start(q), hp, n, top, end, es, c, few, te, sh, he), (run,
            Inr{({==}, (Nt.Wd.adr{Nat.add(n, top)}, ({==}, (Nt.Wd.adr{top}, ({==}, {==})))))})))))))))), (pg1, (gr, (up, le))))))}
    case Inr{(+h, (+end1, (+run, (_, why))))}:
      Inr{(h, (Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, (D.fun.run(Me0.From.fun(), k, [Nt.Wd.num{n}], Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us), fs, Nt.Res.ret{Nt.Wd.none{}, Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, h, us)}, found, {==},
          (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(n, top)}, (O.plus(top, n, Me0.sum.fit(n, top, end, c, few, te)), ([Nt.Wd.adr{Me0.Arg(Lm.Start(q), hp, n, top)}], (Nt.Wd.none{}, (Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, h, us), (Me0.from.exp(us, Lm.Start(q), hp, n, top, end, es, c, few, te, sh, he), (run,
            Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))})))))))))), why)))}

def from.run(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Me0.Words(), +placed: R.Placed(us, q), +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: W.Linked(y, f0, fs), +n: Nat, +few: Lm.Few(lq, n), +m: Me0.Words(), p: Rs.Pre, r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, k), +b: Re0.Bound(y, lq, g, Rs.Regs.full(r)), +pre: Me0.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), +hi: Sp.Le(Rs.Pre.hp(p), Sp.Regs.end(r))) ->
  Kept(y, q, lq, p, n, m, r, g, us, Me0.From(1n+k, n, m, Me0.Pre.regs(q, p, r), g, us, fs)):
  (+lold, +lnew) = linked
  match p r pg b pre hi:
    case Rs.Pre{+hp, +top} Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} +pg0 +b0 Tuple{+fn, Tuple{+ho, Tuple{+fo, Tuple{+te, +rt}}}} +he:
      +c = En.cap.of(g, end, ok, pg0)
      +sh = Wr.fit.le(new, Lm.Start(q), hp, fn)
      +ot = Wr.old.le(from, to, old, Lm.Old(q), top, fo)
      from.of(k, y, q, lq, us, Me0.get.start(us, q, placed), fs, Me0.found.from(y, fs, lnew), n, m, hp, hp0, lim0, from, to, top, top0, full, end, next, g, c, Lm.few.ask(lq, n, few), te, sh, he,
        Lm0.ensures.of(y, lq, k, us, f0, fs, Fu.ensure(y, f0, lold), Mj.fine.grow(y, fine), +e => +mm => +rr => +gg => W.lane.run(8n, k, [Nt.Wd.adr{e}], mm, rr, gg, us, q, placed, y, f0, fs, (lold, lnew), {==}),
          Me0.Arg(Lm.Start(q), hp, n, top), m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, pg0, ok, Mj.steps.max(g, k, enough), roomy(y, q, lq, g, n, top, hp, full, end, al, few, pg0, b0, rt, fine, sh, ho, ot)))

def Reserved(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +k: Nat, +n: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +new: Me0.Spots(), +old: Me0.Spots(), +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rs.Pre, p => Sp.And(Me0.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), Kept(y, q, lq, p, n, m, r, g, us, Me0.Reserve(k, n, m, r, g, us, fs))))

def reserved(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Me0.Words(), +placed: R.Placed(us, q), +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: W.Linked(y, f0, fs), +n: Nat, +few: Lm.Few(lq, n), +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, k), +b: Re0.Bound(y, lq, g, Rs.Regs.full(r)), +bo: Me0.Before(y, q),
  h: Hp.Ex(Rs.Pre, p => Sp.And(Me0.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), {Me0.Reserve(2n+k, n, m, r, g, us, fs) == Me0.From(1n+k, n, m, Me0.Pre.regs(q, p, r), g, us, fs) : Nt.Res}))) -> Reserved(y, q, lq, 2n+k, n, m, r, g, us, new, old, fs):
  (+p, (+pre, run)) = h
  (p, (pre, (%Equal.sym(Nt.Res, Me0.Reserve(2n+k, n, m, r, g, us, fs), Me0.From(1n+k, n, m, Me0.Pre.regs(q, p, r), g, us, fs), run) : Kept(y, q, lq, p, n, m, r, g, us, _);
    from.run(k, y, fine, q, lq, al, us, placed, f0, fs, linked, n, few, m, p, r, g, new, old, pg, ok, enough, b, pre, Me0.nursery.end(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p, bo, pre)))))
