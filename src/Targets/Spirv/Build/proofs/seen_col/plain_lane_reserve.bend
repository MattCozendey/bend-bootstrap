# lane_reserve.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_reserve.bend as Me0
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ./plain_gc_does.bend as D0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ./plain_lane_room.bend as Lm0
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ./plain_lane_whole.bend as W0
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../../Compiler/Runtime/proofs/lane_whole.bend as W

def From(+own9: Gv9.Low, +k: Nat, +n: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.reserve.from()}, [Nt.Wd.num{n}], Lm.St(m, rg, g, us), fs)

def Reserve(+own9: Gv9.Low, +k: Nat, +n: Nat, +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{n}], Lm.St(m, rg, g, us), fs)

def test.lim(+own9: Gv9.Low, +m: Me0.Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Me0.Words(), +q: R.Places, +n: Nat, +b: Bool, el: {Nt.Wds.get(us, 9n) == Some{Nt.Wd.adr{Lm.Lim(q)}} : Me0.May()}, e: {Nat.is_eq(l, Lm.Lim(q)) == b : Bool}) ->
  {Gv9.State.test(own9, Lm.St(m, Sp.Regs{hp, l, from, to, top, full, end, next}, g, us), Nt.Test.eq{}, Rt.Reg(Nt.Reg.lim()), Nt.Exp.reg{Rl.Reg.lim()}, [Nt.Wd.num{n}]) == Some{b} : Maybe<&2, Bool>}:
  %Equal.sym(Me0.May(), Nt.Wds.get(us, 9n), Some{Nt.Wd.adr{Lm.Lim(q)}}, el) : {Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{l}}, _) == Some{b} : Maybe<&2, Bool>}
  O.some(Bool, Nat.is_eq(l, Lm.Lim(q)), b, e)

def run.nursery(+own9: Gv9.Low, +k: Nat, +us: Me0.Words(), +q: R.Places, +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Me0.Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Me0.Words(),
  +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +e: {lim == Lm.Lim(q) : Nat}) ->
  {Reserve(own9, 1n+k, n, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, us, fs) == From(own9, k, n, m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us, fs) : Nt.Res}:
  +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
  +res = From(own9, k, n, m, rg, g, us, fs)
  %e : {Reserve(own9, 1n+k, n, m, rg, g, us, fs) == From(own9, k, n, m, Sp.Regs{hp, _, from, to, top, full, end, next}, g, us, fs) : Nt.Res}
  D0.fun.run(own9, Me0.Reserve.fun(), k, [Nt.Wd.num{n}], Lm.St(m, rg, g, us), fs, res, found, {==}, Inl{(test.lim(own9, m, hp, lim, from, to, top, full, end, next, g, us, q, n, True{}, Me0.get.lim(us, q, placed), (%Equal.sym(Nat, lim, Lm.Lim(q), e) : {Nat.is_eq(_, Lm.Lim(q)) == True{} : Bool}; K.eq.refl(Lm.Lim(q)))),
    ([Nt.Wd.num{n}], ({==}, {==})))}, {==})

def run.room(+own9: Gv9.Low, +k: Nat, +us: Me0.Words(), +q: R.Places, +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Me0.Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Me0.Words(),
  +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +ne: {Nat.is_eq(lim, Lm.Lim(q)) == False{} : Bool}) ->
  {Reserve(own9, 1n+k, n, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, us, fs) == From(own9, k, n, m, Sp.Regs{Lm.Start(q), Lm.Lim(q), from, to, hp, full, end, next}, g, us, fs) : Nt.Res}:
  +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
  +st = Lm.Start(q)
  D0.fun.run(own9, Me0.Reserve.fun(), k, [Nt.Wd.num{n}], Lm.St(m, rg, g, us), fs, From(own9, k, n, m, Sp.Regs{st, Lm.Lim(q), from, to, hp, full, end, next}, g, us, fs), found, {==}, Inr{(test.lim(own9, m, hp, lim, from, to, top, full, end, next, g, us, q, n, False{}, Me0.get.lim(us, q, placed), ne),
      (Nt.Wd.adr{hp}, ({==}, (Nt.Wd.adr{st}, (Me0.get.start(us, q, placed), (Nt.Wd.adr{Lm.Lim(q)}, (Me0.get.lim(us, q, placed), ([Nt.Wd.num{n}], ({==}, {==})))))))))}, {==})

def pre.nursery(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Me0.Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Me0.Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Me0.Words(),
  +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +e: {lim == Lm.Lim(q) : Nat}, +fn: Sp.Spots.fit(new, Lm.Start(q), hp), +ho: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), +fo: Sp.Regs.aged(from, to, old, Lm.Old(q), top), +te: Sp.Le(top, end),
  +b: Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end, next})) ->
  Hp.Ex(Rs.Pre, p => Sp.And(Me0.Pre.is(y, q, lq, new, old, from, to, full, end, p), {Reserve(own9, 1n+k, n, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, us, fs) == From(own9, k, n, m, Me0.Pre.regs(q, p, Sp.Regs{hp, lim, from, to, top, full, end, next}), g, us, fs) : Nt.Res})):
  +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
  (Rs.Pre{hp, top}, ((fn, (ho, (fo, (te, Me0.rooted.nursery(y, fine, q, lq, hp, lim, from, to, top, full, end, next, al, b, Wr.fit.le(new, Lm.Start(q), hp, fn), ho))))), run.nursery(own9, k, us, q, placed, fs, found, n, m, hp, lim, from, to, top, full, end, next, g, e)))

def pre.room(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Me0.Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Me0.Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Me0.Words(),
  +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ne: {Nat.is_eq(lim, Lm.Lim(q)) == False{} : Bool}, +hs: Sp.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), +en: {new == Nil{} : Me0.Spots()}, +fo: Sp.Regs.aged(from, to, old, Lm.Old(q), hp),
  +x: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), lim)), +te: Sp.Le(Nat.add(Rt.Layout.spare(y), lim), end), +b: Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end, next})) ->
  Hp.Ex(Rs.Pre, p => Sp.And(Me0.Pre.is(y, q, lq, new, old, from, to, full, end, p), {Reserve(own9, 1n+k, n, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, us, fs) == From(own9, k, n, m, Me0.Pre.regs(q, p, Sp.Regs{hp, lim, from, to, top, full, end, next}), g, us, fs) : Nt.Res})):
  +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
  +st = Lm.Start(q)
  (Rs.Pre{st, hp}, (((%Equal.sym(Me0.Spots(), new, Nil{}, en) : Sp.Spots.fit(_, st, st); K.le.refl(st)), (hs, (fo, (K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), end, x, te), Me0.rooted.room(y, fine, q, lq, hp, lim, from, to, top, full, end, next, al, b, hs, x))))),
    run.room(own9, k, us, q, placed, fs, found, n, m, hp, lim, from, to, top, full, end, next, g, ne)))

def from.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +us: Me0.Words(), +es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : Me0.May()}, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve.from()}) == Some{Me0.From.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Me0.Words(),
  +hp: Nat, +hp0: Nat, +lim0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +top0: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, U32.to_nat(Sp.Ask.most())), +te: Sp.Le(top, end), +sh: Sp.Le(Lm.Start(q), hp), +he: Sp.Le(hp, end),
  re: Lm0.Reach(own9, y, lq, k, Me0.Arg(Lm.Start(q), hp, n, top), m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us, fs)) ->
  Me0.Kept(y, q, lq, Rs.Pre{hp, top}, n, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, us, From(own9, 1n+k, n, m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us, fs)):
  match re:
    case Inl{(+h, (+end1, (+run, (pg1, (gr, (up, le))))))}:
      Inl{(h, (end1, (D0.fun.run(own9, Me0.From.fun(), k, [Nt.Wd.num{n}], Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us), fs, Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, Nat.add(n, top), full, end1, next}, h, us)}, found, {==},
          (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(n, top)}, (O.plus(top, n, Me0.sum.fit(n, top, end, c, few, te)), ([Nt.Wd.adr{Me0.Arg(Lm.Start(q), hp, n, top)}], (Nt.Wd.num{0n}, (Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, h, us), (Me0.from.exp(us, Lm.Start(q), hp, n, top, end, es, c, few, te, sh, he), (run,
            Inr{({==}, (Nt.Wd.adr{Nat.add(n, top)}, ({==}, (Nt.Wd.adr{top}, ({==}, {==})))))}))))))))), {==}), (pg1, (gr, (up, le))))))}
    case Inr{(+h, (+end1, (+run, (_, why))))}:
      Inr{(h, (Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, (D0.fun.run(own9, Me0.From.fun(), k, [Nt.Wd.num{n}], Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, us), fs, Nt.Res.ret{Nt.Wd.none{}, Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, h, us)}, found, {==},
          (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(n, top)}, (O.plus(top, n, Me0.sum.fit(n, top, end, c, few, te)), ([Nt.Wd.adr{Me0.Arg(Lm.Start(q), hp, n, top)}], (Nt.Wd.none{}, (Lm.St(m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end1, next}, h, us), (Me0.from.exp(us, Lm.Start(q), hp, n, top, end, es, c, few, te, sh, he), (run,
            Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))))), {==}), why)))}

def from.run(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Me0.Words(), +placed: R.Placed(us, q), +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: W.Linked(y, f0, fs), +n: Nat, +few: Lm.Few(lq, n), +m: Me0.Words(), p: Rs.Pre, r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, k), +b: Re.Bound(y, lq, g, Rs.Regs.full(r)), +pre: Me0.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), +hi: Sp.Le(Rs.Pre.hp(p), Sp.Regs.end(r))) ->
  Me0.Kept(y, q, lq, p, n, m, r, g, us, From(own9, 1n+k, n, m, Me0.Pre.regs(q, p, r), g, us, fs)):
  (+lold, +lnew) = linked
  match p r pg b pre hi:
    case Rs.Pre{+hp, +top} Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} +pg0 +b0 Tuple{+fn, Tuple{+ho, Tuple{+fo, Tuple{+te, +rt}}}} +he:
      +c = En.cap.of(g, end, ok, pg0)
      +sh = Wr.fit.le(new, Lm.Start(q), hp, fn)
      +ot = Wr.old.le(from, to, old, Lm.Old(q), top, fo)
      from.of(own9, k, y, q, lq, us, Me0.get.start(us, q, placed), fs, Me0.found.from(y, fs, lnew), n, m, hp, hp0, lim0, from, to, top, top0, full, end, next, g, c, Lm.few.ask(lq, n, few), te, sh, he,
        Lm0.ensures.of(own9, y, lq, k, us, f0, fs, Fu.ensure(y, f0, lold), Mj.fine.grow(y, fine), +e => +mm => +rr => +gg => W0.lane.run(own9, 8n, k, [Nt.Wd.adr{e}], mm, rr, gg, us, q, placed, y, f0, fs, (lold, lnew), {==}),
          Me0.Arg(Lm.Start(q), hp, n, top), m, Sp.Regs{hp, Lm.Lim(q), from, to, top, full, end, next}, g, pg0, ok, Mj.steps.max(g, k, enough), Me0.roomy(y, q, lq, g, n, top, hp, full, end, al, few, pg0, b0, rt, fine, sh, ho, ot)))

def Reserved(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +k: Nat, +n: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +new: Me0.Spots(), +old: Me0.Spots(), +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rs.Pre, p => Sp.And(Me0.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), Me0.Kept(y, q, lq, p, n, m, r, g, us, Reserve(own9, k, n, m, r, g, us, fs))))

def reserved(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Me0.Words(), +placed: R.Placed(us, q), +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: W.Linked(y, f0, fs), +n: Nat, +few: Lm.Few(lq, n), +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, k), +b: Re.Bound(y, lq, g, Rs.Regs.full(r)), +bo: Me0.Before(y, q),
  h: Hp.Ex(Rs.Pre, p => Sp.And(Me0.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), {Reserve(own9, 2n+k, n, m, r, g, us, fs) == From(own9, 1n+k, n, m, Me0.Pre.regs(q, p, r), g, us, fs) : Nt.Res}))) -> Reserved(own9, y, q, lq, 2n+k, n, m, r, g, us, new, old, fs):
  (+p, (+pre, run)) = h
  (p, (pre, (%Equal.sym(Nt.Res, Reserve(own9, 2n+k, n, m, r, g, us, fs), From(own9, 1n+k, n, m, Me0.Pre.regs(q, p, r), g, us, fs), run) : Me0.Kept(y, q, lq, p, n, m, r, g, us, _);
    from.run(own9, k, y, fine, q, lq, al, us, placed, f0, fs, linked, n, few, m, p, r, g, new, old, pg, ok, enough, b, pre, Me0.nursery.end(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p, bo, pre)))))
