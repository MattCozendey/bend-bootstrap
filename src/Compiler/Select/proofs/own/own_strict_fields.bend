# strict_fields.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../strict_fields.bend as Me9
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../done_spec.bend as Ds
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../rel.bend as Re
import ../../../Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../../Shared/proofs/nums.bend as Nu
import ./sim_heap.bend as ShQ
import ./rt_fields.bend as RfQ
import ../rt_fields.bend as Rf
import ../rt_kit.bend as Rk
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/gc_mem.bend as M
import ../../../Flow/spec.bend as Fs
import ./rt_kit.bend as RkQ
import ../../impl.bend as Sl
import ../sim_run.bend as Sr
import ../../../Runtime/proofs/gc_ops.bend as O
import ../../../../Book/impl.bend as Bk
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ./rt_links.bend as RlQ
import ./sim_val.bend as SvQ
import ../rt_links.bend as Rl
import ../sim_pt.bend as Sp
import ./own_rt_fields.bend as RfN
import ../rt_split.bend as Rs
import ./rt_split.bend as RsQ
import ../sim_val.bend as Sv
import ../sim_good.bend as Sg
import ./sim_seen.bend as SkQ
import ../sim_seen.bend as Sk
import ../../../../Shared/shared.bend as Sd

def Ok(+own9: Dp9.Deep(), +x: Ss.Fix, h: Me9.Given) -> Data:
  match h:
    case Me9.Given{+h0, +a, +k}:
      Gc.And(SsQ.Here.live(Dp9.own(own9), x, h0), Gc.And(Ds.Here.spare(x, h0), Ds.Here.apart(h0, a, k)))

def Same(+own9: Dp9.Deep(), h: Me9.Given, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  match h:
    case Me9.Given{Ss.Here{_, _, _, +new, +old}, +a, +k}:
      Gc.And(Ow.Keeps(Dp9.own(own9), m, new, old, n, new, old), {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>})

def Filled(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Me9.Given, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val) -> Data:
  match h:
    case Me9.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +k}:
      Gc.And(SsQ.Here.live(Dp9.own(own9), x, Ss.Here{m, Hp.Regs.at(r, e), g, new, old}), Gc.And(Same(own9, Me9.Given{Ss.Here{m0, r, g, new, old}, a, k}, m0, m), Ow.Holds.list(Dp9.own(own9), Re.Val.tree(vs, True{}), m, new, old, Me9.Place())))

def same.trans(+own9: Dp9.Deep(), h: Me9.Given, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, one: Same(own9, h, m, n), two: Same(own9, h, n, o)) -> Same(own9, h, m, o):
  match h one two:
    case Me9.Given{Ss.Here{_, _, _, +new, +old}, +a, +k} Tuple{ka, wa} Tuple{kb, wb}:
      (Ow.keeps.trans(Dp9.own(own9), m, new, old, n, new, old, o, new, old, ka, kb), Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, o, a), Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), wb, wa))

def Fill(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Me9.Given, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +u: Fl.Val, +v: Nt.Wd) -> Data:
  +b = Nat.add(Fl.Val.length(vs), Me9.Place())
  +n = Nt.Mem.put([v], m, b)
  Gc.And({Nt.State.store(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e)), b, v) == Some{SsQ.Here.state(Dp9.own(own9), Me9.At(h, n, e))} : Maybe<&2, Nt.State>}, Gc.And(Filled(own9, x, h, n, e, Fl.Val.snoc(vs, u)), Same(own9, h, m, n)))

def end.low(+own9: Dp9.Deep(), +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old), +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r))) -> Gc.Le(Nu.n24(), Ow.Top(g)):
  +end = Ow.Top(g)
  +hp = Gc.Regs.hp(r)
  K.le.trans(Nu.n24(), hp, end, Dp9.low(own9, y, layout, q, max, r, g, new, old, live), K.le.trans(hp, Hp.Regs.most(y, r), end, Me9.past.of(hp, Hp.Regs.most(y, r), spare), L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ow.top.of(Dp9.own(own9), y, layout, q, max, r, g, new, old, live))))

def at.end(+own9: Dp9.Deep(), +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +e: Nat, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old), +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r))) -> Gc.Le(Nu.n24(), Ow.Top(g)):
  end.low(own9, y, layout, q, max, r, g, new, old, live0, spare)

def fill.at(+own9: Dp9.Deep(), +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +live0: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old),
  +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), +far: Me9.Far(Gc.Regs.hp(r), a, k), +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd, +hv: Ow.Holds(Dp9.own(own9), Re.Tree.of(u), m, new, old, v),
  +live: Ow.Live(Dp9.own(own9), y, q, max, Hp.Regs.at(r, e), g, new, old), +flats: Ow.Flats(Dp9.own(own9), m, max), +same0: Same(own9, Me9.Given{Ss.Here{m0, r, g, new, old}, a, k}, m0, m), +hl: Ow.Holds.list(Dp9.own(own9), Re.Val.tree(vs, True{}), m, new, old, Me9.Place())) -> Fill(own9, Ss.Fix{y, q, max, st, ps}, Me9.Given{Ss.Here{m0, r, g, new, old}, a, k}, m, e, vs, u, v):
  +h = {Me9.Given{Ss.Here{m0, r, g, new, old}, a, k} : Me9.Given}
  +l = Fl.Val.length(vs)
  +b = Nat.add(l, Me9.Place())
  +r1 = Hp.Regs.at(r, e)
  +n = Nt.Mem.put([v], m, b)
  +xs = Re.Val.tree(vs, True{})
  +low = Me9.place.low(l, few)
  +own = Dp9.put(own9, y, layout, q, max, r, g, new, old, live0, m, v, b, Me9.place.four(l), low)
  +hp1 = Me9.far.low(Gc.Regs.hp(r), a, k, Dp9.low(own9, y, layout, q, max, r, g, new, old, live0), far)
  +own2 = {(own, M.put.high([v], k, m, b, a, K.le.trans(1n+b, Nu.n24(), a, low, hp1))) : Same(own9, h, m, n)}
  +same = M.put.low([v], Gc.Tree.count(xs), m, b, Me9.Place(), (%Equal.sym(Nat, Gc.Tree.count(xs), l, Rf.tree.count(vs, good)) : Gc.Le(Nat.add(_, Me9.Place()), b); K.le.refl(b)))
  (Ow.store(Dp9.own(own9), y, q, max, m, r1, g, new, old, live, b, v, M.lt.of(b, Ow.Top(g), K.le.trans(1n+b, Nu.n24(), Ow.Top(g), low, at.end(own9, y, layout, q, max, r, e, g, new, old, live0, spare))), Rk.not.flat(b, Me9.place.four(l))),
    ((ShQ.live.in(Dp9.own(own9), y, q, max, st, ps, n, r1, g, new, old, live, Ow.flats.next(Dp9.own(own9), m, new, old, n, new, old, max, own, flats, Ah.flats.put([v], m, b, max, Me9.place.four(l), Ow.flats.arr(Dp9.own(own9), m, max, flats)))), (same.trans(own9, h, m0, m, n, same0, own2),
      RfQ.list.snoc(Dp9.own(own9), vs, u, n, new, old, Me9.Place(), good, Ow.keep.list(Dp9.own(own9), xs, m, new, old, n, new, old, own, Me9.Place(), same, hl),
        (%Equal.sym(Nt.Wd, Nt.Mem.get(n, b), v, M.get.same(m, b, v)) : Ow.Holds(Dp9.own(own9), Re.Tree.of(u), n, new, old, _); Ow.keep(Dp9.own(own9), Re.Tree.of(u), m, new, old, n, new, old, own, v, hv))))), own2))

def fill(+own9: Dp9.Deep(), x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), h: Me9.Given, +live0: Ok(own9, x, h), +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd,
  +hv: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, e), Re.Tree.of(u), v), fl: Filled(own9, x, h, m, e, vs)) -> Fill(own9, x, h, m, e, vs, u, v):
  match x fine h live0 fl:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Me9.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +k} Tuple{+lv, Tuple{+spare, +far}} Tuple{+live, Tuple{+same, hl}}:
      fill.at(own9, y, layout, q, max, st, ps, m0, r, g, new, old, a, k, ShQ.live.out(Dp9.own(own9), y, q, max, st, ps, m0, r, g, new, old, lv), spare, far, m, e, vs, good, few, u, v, hv, ShQ.live.out(Dp9.own(own9), y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live), ShQ.live.flats(Dp9.own(own9), y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live), same, hl)

def Fields(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> Nt.Res:
  SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.fields(), Me9.Args(t, a, i, k, d), c)

def fields.start(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> {Fields(own9, x, n, t, a, i, k, d, c) == RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.fields()}, 6n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Rf.fields.found(x), {==})

def rest.if(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Ins, +f: Nt.Ins, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h: {Nt.Test.run(o, t, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {RfQ.Runs(Dp9.own(own9), x, n, Rt.If1(o, Rt.L(0n), e, f), Me9.Args(t, a, i, k, d), c) == RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(b, e, f), Me9.Args(t, a, i, k, d), c) : Nt.Res}:
  Sr.run.if(n, b, o, Rt.L(0n), Sl.Exp.any(), e, f, Me9.Args(t, a, i, k, d), SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ.test.one(Dp9.own(own9), c, o, Rt.L(0n), Me9.Args(t, a, i, k, d), t, b, RkQ.exp.loc(Dp9.own(own9), c, 0n, Me9.Args(t, a, i, k, d), t, {==}), h))

def odd.run(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> {RfQ.Runs(Dp9.own(own9), x, n, Rt.Ins.odd(), Me9.Args(t, a, i, k, d), c) == Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  +ls = Me9.Args(t, a, i, k, d)
  Sr.run.ret(n, Rt.Op1(Nt.Op.odd{}, Rt.L(3n)), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.odd{k}, RkQ.exp.op(Dp9.own(own9), c, Nt.Op.odd{}, Rt.L(3n), Sl.Exp.any(), ls, Nt.Wd.lab{k}, Nt.Wd.none{}, Some{Nt.Wd.odd{k}}, RkQ.exp.loc(Dp9.own(own9), c, 3n, ls, Nt.Wd.lab{k}, {==}), RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.none{}, ls), {==}))

def last.run(+own9: Dp9.Deep(), i: Nat, +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +few: Gc.Le(i, 15n), +fits: {Nt.Nat.fits8(a) == True{} : Bool}) -> {RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.end(), Me9.Args(t, a, i, k, d), c) == Nt.Res.ret{Rf.Pack.word(i, k, d, a), SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  match i:
    case 0n:
      +ls = Me9.Args(t, a, 0n, k, d)
      Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.end(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}}, ls, c), Nt.Res.ret{Nt.Wd.ctor{k}, SsQ.Here.state(Dp9.own(own9), c)},
        RfQ.num.if(Dp9.own(own9), x, n, True{}, 2n, 0n, 0n, Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}}, Rf.Fields.last(), ls, c, {==}, {==}),
        Sr.run.ret(n, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.ctor{k}, RkQ.exp.op(Dp9.own(own9), c, Nt.Op.build{}, Rt.L(3n), Rt.N(0n), ls, Nt.Wd.lab{k}, Nt.Wd.num{0n}, Some{Nt.Wd.ctor{k}}, RkQ.exp.loc(Dp9.own(own9), c, 3n, ls, Nt.Wd.lab{k}, {==}), RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, ls), {==})))
    case 1n+(+p):
      +ls = Me9.Args(t, a, 1n+p, k, d)
      +q = {Nt.Cell.ctor{k, 1n+p} : Nt.Cell}
      +new = {Nt.Wd.ptr{q, False{}, a, False{}} : Nt.Wd}
      +e = Rt.Eq(Rt.L(4n), Rt.N(1n), Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)})
      +made = RkQ.exp.op(Dp9.own(own9), c, Nt.Op.build{}, Rt.L(3n), Rt.L(2n), ls, Nt.Wd.lab{k}, Nt.Wd.num{1n+p}, Some{Nt.Wd.ptr{q, False{}, 0n, False{}}}, RkQ.exp.loc(Dp9.own(own9), c, 3n, ls, Nt.Wd.lab{k}, {==}), RkQ.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.num{1n+p}, {==}), Rf.build.fits(k, p, few))
      Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.end(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.last(), ls, c), Nt.Res.ret{Nt.Wd.ptr{q, d, a, False{}}, SsQ.Here.state(Dp9.own(own9), c)}, RfQ.num.if(Dp9.own(own9), x, n, False{}, 2n, 1n+p, 0n, Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}}, Rf.Fields.last(), ls, c, {==}, {==}),
        Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.last(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, e, Nt.Wds.snoc(ls, new), c), Nt.Res.ret{Nt.Wd.ptr{q, d, a, False{}}, SsQ.Here.state(Dp9.own(own9), c)},
          Sr.run.let(n, Nt.Exp.op{Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n)}, e, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), new,
            RkQ.exp.op(Dp9.own(own9), c, Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n), ls, Nt.Wd.ptr{q, False{}, 0n, False{}}, Nt.Wd.adr{a}, Some{new}, made, RkQ.exp.loc(Dp9.own(own9), c, 1n, ls, Nt.Wd.adr{a}, {==}), O.move(q, False{}, 0n, False{}, a, fits))),
          RfQ.data.end(Dp9.own(own9), x, n, d, q, a, c, t, Nt.Wd.adr{a}, Nt.Wd.num{1n+p}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, fits)))

def fields.last(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +few: Gc.Le(i, 15n), +fits: {Nt.Nat.fits8(a) == True{} : Bool}, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(own9, x, n, t, a, i, k, d, c) == Nt.Res.ret{Rf.Pack.word(i, k, d, a), SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(own9, x, n, t, a, i, k, d, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Rf.Pack.word(i, k, d, a), SsQ.Here.state(Dp9.own(own9), c)}, fields.start(own9, x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.end(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Rf.Pack.word(i, k, d, a), SsQ.Here.state(Dp9.own(own9), c)}, rest.if(own9, x, n, True{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1), last.run(own9, i, x, n, t, a, k, d, c, few, fits)))

def fields.full(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == True{} : Bool}) -> {Fields(own9, x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(own9, x, n, t, a, i, k, d, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)}, fields.start(own9, x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.more(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)}, rest.if(own9, x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.more(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rt.Ins.odd(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)}, RfQ.num.if(Dp9.own(own9), x, n, True{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Me9.Args(t, a, i, k, d), c, {==}, h2), odd.run(own9, x, n, t, a, i, k, d, c))))

def fields.one(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(own9, x, n, t, a, i, k, d, c) == RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, a, i, k, d), c) : Nt.Res}:
  Equal.trans(Nt.Res, Fields(own9, x, n, t, a, i, k, d, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, a, i, k, d), c), fields.start(own9, x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.more(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, a, i, k, d), c), rest.if(own9, x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.more(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.live(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, a, i, k, d), c), RfQ.num.if(Dp9.own(own9), x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Me9.Args(t, a, i, k, d), c, {==}, h2), rest.if(own9, x, n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3))))

def fields.none(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h5: {Nt.Test.run(Nt.Test.is_ctor{}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Fields(own9, x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(own9, x, n, t, a, i, k, d, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)}, fields.start(own9, x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.more(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)}, rest.if(own9, x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.more(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.live(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)}, RfQ.num.if(Dp9.own(own9), x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Me9.Args(t, a, i, k, d), c, {==}, h2), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.live(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.q2(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)}, rest.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.q2(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.split(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)}, rest.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.Eq(Rt.L(5n), Rt.N(0n), Rf.Fields.take(), Rf.Fields.split()), Rf.Fields.split(), t, a, i, k, d, c, h4), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.split(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rt.Ins.odd(), Me9.Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)}, rest.if(own9, x, n, False{}, Nt.Test.is_ctor{}, Rf.Fields.open(), Rt.Ins.odd(), t, a, i, k, d, c, h5), odd.run(own9, x, n, t, a, i, k, d, c)))))))

def fields.two(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  h4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, h5: {Nt.Test.run(Nt.Test.is_ctor{}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Fields(own9, x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  +ls = Me9.Args(t, a, i, k, d)
  +e = {Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}
  +call = {Rf.Fields.open() : Nt.Ins}
  Equal.trans(Nt.Res, Fields(own9, x, n, t, a, i, k, d, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), ls, c), e, fields.start(own9, x, n, t, a, i, k, d, c),
    Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.more(), ls, c), e, rest.if(own9, x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1),
      Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.more(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.live(), ls, c), e, RfQ.num.if(Dp9.own(own9), x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), ls, c, {==}, h2),
        Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.live(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.q2(), ls, c), e, rest.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3),
          Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.q2(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Rt.Eq(Rt.L(5n), Rt.N(0n), Rf.Fields.take(), Rf.Fields.split()), ls, c), e, rest.if(own9, x, n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.Eq(Rt.L(5n), Rt.N(0n), Rf.Fields.take(), Rf.Fields.split()), Rf.Fields.split(), t, a, i, k, d, c, h4),
            Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rt.Eq(Rt.L(5n), Rt.N(0n), Rf.Fields.take(), Rf.Fields.split()), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.split(), ls, c), e, RfQ.num.if(Dp9.own(own9), x, n, False{}, 5n, 1n, 0n, Rf.Fields.take(), Rf.Fields.split(), ls, c, {==}, {==}),
              Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.split(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Rt.Ins.odd(), ls, c), e, rest.if(own9, x, n, False{}, Nt.Test.is_ctor{}, call, Rt.Ins.odd(), t, a, i, k, d, c, h5), odd.run(own9, x, n, t, a, i, k, d, c))))))))

def fields.ctor(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h5: {Nt.Test.run(Nt.Test.is_ctor{}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(own9, x, n, t, a, i, k, d, c) == RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(t, a, i, k, d), c) : Nt.Res}:
  Equal.trans(Nt.Res, Fields(own9, x, n, t, a, i, k, d, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(t, a, i, k, d), c), fields.start(own9, x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.code(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.more(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(t, a, i, k, d), c), rest.if(own9, x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.more(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.live(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(t, a, i, k, d), c), RfQ.num.if(Dp9.own(own9), x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Me9.Args(t, a, i, k, d), c, {==}, h2), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.live(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.q2(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(t, a, i, k, d), c), rest.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.q2(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.split(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(t, a, i, k, d), c), rest.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.Eq(Rt.L(5n), Rt.N(0n), Rf.Fields.take(), Rf.Fields.split()), Rf.Fields.split(), t, a, i, k, d, c, h4), rest.if(own9, x, n, True{}, Nt.Test.is_ctor{}, Rf.Fields.open(), Rt.Ins.odd(), t, a, i, k, d, c, h5))))))

def take.run(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +v: Nt.Wd, +c2: Ss.Here, e: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(t, a, i, k, d)) == Some{v} : Maybe<&2, Nt.Wd>}, +fits: {Nt.Nat.fits(Nat.add(i, a)) == True{} : Bool},
  hs: {Nt.State.store(SsQ.Here.state(Dp9.own(own9), c), Nat.add(i, a), v) == Some{SsQ.Here.state(Dp9.own(own9), c2)} : Maybe<&2, Nt.State>}) -> {RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, a, i, k, d), c) == RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.jump(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v], c2) : Nt.Res}:
  +ls = Me9.Args(t, a, i, k, d)
  +ls7 = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v] : List<&2, Nt.Wd>}
  +to = Rt.Plus(Rt.L(1n), Rt.L(2n))
  +sum = RkQ.exp.op(Dp9.own(own9), c, Nt.Op.plus{}, Rt.L(1n), Rt.L(2n), ls7, Nt.Wd.adr{a}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, a)}}, RkQ.exp.loc(Dp9.own(own9), c, 1n, ls7, Nt.Wd.adr{a}, {==}), RkQ.exp.loc(Dp9.own(own9), c, 2n, ls7, Nt.Wd.num{i}, {==}), O.plus(a, i, fits))
  Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, a, i, k, d), c), RfQ.Runs(Dp9.own(own9), x, n, Nt.Ins.store{to, 0n, Rt.L(6n), Rf.Fields.jump()}, ls7, c), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.jump(), ls7, c2),
    Sr.run.let(n, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Ins.store{to, 0n, Rt.L(6n), Rf.Fields.jump()}, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), v, e),
    Rk.run.store(n, to, 0n, Rt.L(6n), Rf.Fields.jump(), ls7, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nat.add(i, a), v, SsQ.Here.state(Dp9.own(own9), c2),
      (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), to, ls7), Some{Nt.Wd.adr{Nat.add(i, a)}}, sum) : {Nt.Wd.plus(_, 0n) == Some{Nat.add(i, a)} : Maybe<&2, Nat>}; {==} : {Nt.Wd.plus(Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), to, ls7), 0n) == Some{Nat.add(i, a)} : Maybe<&2, Nat>}),
      RkQ.exp.loc(Dp9.own(own9), c, 6n, ls7, v, {==}), hs))

def jump.run(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +v: Nt.Wd, +t2: Nt.Wd, +b: Bool, +few: Gc.Le(1n+i, 15n), e: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}, ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {RfQ.Runs(Dp9.own(own9), x, 1n+n, Rf.Fields.jump(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v], c) == Fields(own9, x, n, t2, a, 1n+i, k, Bool.and(d, b), c) : Nt.Res}:
  +ls = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v] : List<&2, Nt.Wd>}
  +f = {Nt.Wd.num{Rf.Flag(Bool.and(d, b))} : Nt.Wd}
  +dat = Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, ls), Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), Bool.pick(Nt.Exp, b, Rt.L(4n), Rt.N(0n)), ls), Some{f},
    RkQ.exp.pick(Dp9.own(own9), c, b, Nt.Test.data{}, Rt.L(6n), Rt.L(4n), Rt.N(0n), ls, RkQ.test.one(Dp9.own(own9), c, Nt.Test.data{}, Rt.L(6n), ls, v, b, RkQ.exp.loc(Dp9.own(own9), c, 6n, ls, v, {==}), ht)), RfQ.flag.exp(Dp9.own(own9), b, d, c, t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, v))
  +sum = RkQ.exp.op(Dp9.own(own9), c, Nt.Op.add{}, Rt.L(2n), Rt.N(1n), ls, Nt.Wd.num{i}, Nt.Wd.num{1n}, Some{Nt.Wd.num{1n+i}}, RkQ.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.num{i}, {==}), RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{1n}, ls), O.add(i, 1n, Ft.fits.le(1n+i, 15, few)))
  +e6 = RkQ.exps.con(Dp9.own(own9), c, Rt.L(5n), Nil{}, ls, Nt.Wd.num{1n}, Nil{}, RkQ.exp.loc(Dp9.own(own9), c, 5n, ls, Nt.Wd.num{1n}, {==}), RkQ.exps.nil(Dp9.own(own9), c, ls))
  +e5 = RkQ.exps.con(Dp9.own(own9), c, Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, [Rt.L(5n)], ls, f, [Nt.Wd.num{1n}], dat, e6)
  +e4 = RkQ.exps.con(Dp9.own(own9), c, Rt.L(3n), [Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Nt.Wd.lab{k}, [f, Nt.Wd.num{1n}], RkQ.exp.loc(Dp9.own(own9), c, 3n, ls, Nt.Wd.lab{k}, {==}), e5)
  +e3 = RkQ.exps.con(Dp9.own(own9), c, Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, [Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Nt.Wd.num{1n+i}, [Nt.Wd.lab{k}, f, Nt.Wd.num{1n}], sum, e4)
  +e2 = RkQ.exps.con(Dp9.own(own9), c, Rt.L(1n), [Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Nt.Wd.adr{a}, [Nt.Wd.num{1n+i}, Nt.Wd.lab{k}, f, Nt.Wd.num{1n}], RkQ.exp.loc(Dp9.own(own9), c, 1n, ls, Nt.Wd.adr{a}, {==}), e3)
  Sr.run.jump(n, Nt.Fn.rt{Rt.Rt.fields()}, [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(1n), Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Me9.Args(t2, a, 1n+i, k, Bool.and(d, b)),
    RkQ.exps.con(Dp9.own(own9), c, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.L(1n), Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, t2, [Nt.Wd.adr{a}, Nt.Wd.num{1n+i}, Nt.Wd.lab{k}, f, Nt.Wd.num{1n}], e, e2))

def Pack.says(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Me9.Given, c: Maybe<&2, Fl.Val>, +m: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match c:
    case Some{+vs}:
      Gc.And(Filled(own9, x, h, m, e, vs), Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.Le(Fl.Val.length(vs), 15n)))
    case None{}:
      Filled(own9, x, h, m, e, Fl.Val.nil{})

def Packed(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Me9.Given, +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nat, e => Gc.And({r == Nt.Res.ret{Rf.Pack.of(c, k, Me9.Place()), SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e))} : Nt.Res}, Pack.says(own9, x, h, c, m, e)))))

def packed.step(+own9: Dp9.Deep(), -x: Ss.Fix, -h: Me9.Given, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, +r: Nt.Res, +q: Nt.Res, +e: {r == q : Nt.Res}, g: Packed(own9, x, h, k, c, b, n, q)) -> Packed(own9, x, h, k, c, 1n+b, 1n+n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(Equal.trans(Nt.Res, r, q, Nt.Res.more{}, e, m), lt)}
    case Inr{(+m, (+e1, (g1, s)))}:
      Inr{(m, (e1, (Equal.trans(Nt.Res, r, q, Nt.Res.ret{Rf.Pack.of(c, k, Me9.Place()), SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e1))}, e, g1), s)))}

def packed.more(+own9: Dp9.Deep(), -x: Ss.Fix, -h: Me9.Given, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, +a: Nat, +b: Nat, +le: Gc.Le(a, b), +n: Nat, -r: Nt.Res, g: Packed(own9, x, h, k, c, a, n, r)) -> Packed(own9, x, h, k, c, b, n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, a, b, lt, le))}
    case Inr{o}:
      Inr{o}

def filled.none(+own9: Dp9.Deep(), -x: Ss.Fix, h: Me9.Given, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(own9, x, h, m, e, vs)) -> Filled(own9, x, h, m, e, Fl.Val.nil{}):
  match h f:
    case Me9.Given{Ss.Here{_, _, _, _, _}, _, _} Tuple{a, Tuple{b, _}}:
      (a, (b, Unit{}))

def round.none(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Me9.Given, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +t: Nt.Wd, +v: Nt.Wd,
  +way: {Fields(own9, x, 0n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == RfQ.Runs(Dp9.own(own9), x, 0n, Rf.Fields.take(), Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)) : Nt.Res}, +ld: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e)), Nat.add(Fl.Val.length(vs), Me9.Place()), v) == Some{SsQ.Here.state(Dp9.own(own9), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e))} : Maybe<&2, Nt.State>}) -> {Fields(own9, x, 0n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Nt.Res.more{} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(own9, x, 0n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), RfQ.Runs(Dp9.own(own9), x, 0n, Rf.Fields.take(), Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)), Nt.Res.more{}, way,
    take.run(own9, x, 0n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), v, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e), ld, Me9.num.fits(Fl.Val.length(vs), few), st))

def round.run(+own9: Dp9.Deep(), +p: Nat, +x: Ss.Fix, +h: Me9.Given, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +way: {Fields(own9, x, 1n+p, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == RfQ.Runs(Dp9.own(own9), x, 1n+p, Rf.Fields.take(), Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)) : Nt.Res}, +ld: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e)), Nat.add(Fl.Val.length(vs), Me9.Place()), v) == Some{SsQ.Here.state(Dp9.own(own9), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}) -> {Fields(own9, x, 1n+p, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Fields(own9, x, p, t2, Me9.Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e)) : Nt.Res}:
  +l = Fl.Val.length(vs)
  +d = Fl.Val.is_data.go(vs, True{})
  +c2 = Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e)
  %Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(vs, u)), 1n+l, Rf.snoc.length(vs, u, good)) : {Fields(own9, x, 1n+p, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Fields(own9, x, p, t2, Me9.Place(), _, k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), c2) : Nt.Res}
  %Equal.sym(Bool, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Bool.and(d, Fl.Val.is_data(u)), Rf.snoc.data(vs, u, good)) : {Fields(own9, x, 1n+p, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Fields(own9, x, p, t2, Me9.Place(), 1n+l, k, _, c2) : Nt.Res}
  Equal.trans(Nt.Res, Fields(own9, x, 1n+p, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), RfQ.Runs(Dp9.own(own9), x, 1n+p, Rf.Fields.take(), Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)), Fields(own9, x, p, t2, Me9.Place(), 1n+l, k, Bool.and(d, Fl.Val.is_data(u)), c2), way,
    Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, 1n+p, Rf.Fields.take(), Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)), RfQ.Runs(Dp9.own(own9), x, 1n+p, Rf.Fields.jump(), [t, Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, v], c2), Fields(own9, x, p, t2, Me9.Place(), 1n+l, k, Bool.and(d, Fl.Val.is_data(u)), c2),
      take.run(own9, x, 1n+p, t, Me9.Place(), l, k, d, Me9.At(h, m, e), v, c2, ld, Me9.num.fits(l, few), st),
      jump.run(own9, x, p, t, Me9.Place(), l, k, d, c2, v, t2, Fl.Val.is_data(u), few, ld2, ht)))

def round.go(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +h: Me9.Given, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +ld: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e)), Nat.add(Fl.Val.length(vs), Me9.Place()), v) == Some{SsQ.Here.state(Dp9.own(own9), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}, +b: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)) : Nt.Res},
  ih: @+p: Nat -> Packed(own9, x, h, k, c, b, p, Fields(own9, x, p, t2, Me9.Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e)))) -> Packed(own9, x, h, k, c, 1n+b, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  match n way:
    case 0n w0:
      Inl{(round.none(own9, x, h, k, m, e, vs, few, t, v, w0, ld, st), {==})}
    case 1n+(+p) w1:
      packed.step(own9, x, h, k, c, b, p, Fields(own9, x, 1n+p, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), Fields(own9, x, p, t2, Me9.Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e)), round.run(own9, p, x, h, k, m, e, vs, good, few, u, t, v, w1, ld, st, t2, ht, ld2), ih(p))

def LinksAt(+own9: Dp9.Deep(), h: Me9.Given, +v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat) -> Data:
  match h:
    case Me9.Given{Ss.Here{_, _, _, +new, +old}, _, _}:
      RlQ.Links(Dp9.own(own9), v, t, m, new, old, lo, hi)

def pair.first(+own9: Dp9.Deep(), h: Me9.Given, +m: List<&2, Nt.Wd>, +e: Nat, +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +ls: List<&2, Nt.Wd>, w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +up: Gc.Le(2n+j, Me9.End(h))) ->
  {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Con{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, ls}) == Some{wa} : Maybe<&2, Nt.Wd>}:
  match h:
    case Me9.Given{Ss.Here{_, +r, +g, _, _}, _, _}:
      Rf.load.yes(m, Hp.Eng.pages(g), j, wa, K.le.trans(1n+j, 2n+j, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), up), Equal.cong(List<&2, Nt.Wd>, Nt.Wd, l => Rf.Wds.first(l), Hp.Mem.words(2n, m, j), [wa, wb], w))

def pair.second(+own9: Dp9.Deep(), h: Me9.Given, +m: List<&2, Nt.Wd>, +e: Nat, +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +ls: List<&2, Nt.Wd>, w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +up: Gc.Le(2n+j, Me9.End(h))) ->
  {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 1n}, Con{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, ls}) == Some{wb} : Maybe<&2, Nt.Wd>}:
  match h:
    case Me9.Given{Ss.Here{_, +r, +g, _, _}, _, _}:
      Rf.load.yes(m, Hp.Eng.pages(g), 1n+j, wb, up, Equal.cong(List<&2, Nt.Wd>, Nt.Wd, l => Rf.Wds.second(l), Hp.Mem.words(2n, m, j), [wa, wb], w))

def Open(+own9: Dp9.Deep(), +h: Me9.Given, +u: Fl.Val, +v2: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +e: Nat, +lo: Nat, +hi: Nat) -> Data:
  Hp.Ex(Bool, d => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, wa => Hp.Ex(Nt.Wd, wb => Gc.And({t == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}} : Nt.Wd},
    Gc.And({Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, Gc.And(Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), Gc.And(SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, e), Re.Tree.of(u), wa), LinksAt(own9, h, v2, wb, m, lo, hi)))))))))

def links.open(+own9: Dp9.Deep(), h: Me9.Given, +u: Fl.Val, +v2: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +e: Nat, +lo: Nat, +hi: Nat, ln: LinksAt(own9, h, Fl.Val.tup{Bk.Quan.Q1{}, u, v2}, t, m, lo, hi)) -> Open(own9, h, u, v2, t, m, e, lo, hi):
  match h ln:
    case Me9.Given{Ss.Here{_, _, _, _, _}, _, _} Tuple{d, Tuple{j, Tuple{wa, Tuple{wb, Tuple{et, Tuple{w, Tuple{range, Tuple{ha, more}}}}}}}}:
      (d, (j, (wa, (wb, (et, (w, (range, (ha, more))))))))

def links.next(+own9: Dp9.Deep(), h: Me9.Given, +v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +ws: List<&2, Nt.Wd>, +b: Nat, +low: Gc.Le(Nat.add(M.len(ws), b), lo), same: Same(own9, h, m, Nt.Mem.put(ws, m, b)), ln: LinksAt(own9, h, v, t, m, lo, hi)) -> LinksAt(own9, h, v, t, Nt.Mem.put(ws, m, b), lo, hi):
  match h same:
    case Me9.Given{Ss.Here{_, _, _, +new, +old}, _, _} Tuple{+keeps, _}:
      RlQ.links.put(Dp9.own(own9), v, t, m, new, old, lo, hi, hi, ws, b, Inr{low}, K.le.refl(hi), keeps, ln)

def made.fill(+own9: Dp9.Deep(), +n: Nat, +x: Ss.Fix, +h: Me9.Given, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +rest: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nu.n24(), lo), +up: Gc.Le(hi, Me9.End(h)), +b: Nat, -c: Maybe<&2, Fl.Val>,
  +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +range: Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), +ha: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, e), Re.Tree.of(u), wa), +more: LinksAt(own9, h, Fl.Val.chain(rest), wb, m, lo, hi), +fi: Fill(own9, x, h, m, e, vs, u, wa),
  ih: @+p: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> LinksAt(own9, h, Fl.Val.chain(rest), t2, m2, lo, hi) -> Filled(own9, x, h, m2, e, Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, b, p, Fields(own9, x, p, t2, Me9.Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, e)))) -> Packed(own9, x, h, k, c, 1n+b, n, Fields(own9, x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  (st, (fl2, same)) = fi
  +t = {Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}} : Nt.Wd}
  +a = Nat.add(Fl.Val.length(vs), Me9.Place())
  +free = Me9.below.le(Fl.Val.length(vs), lo, few, low)
  +top = K.le.trans(2n+j, hi, Me9.End(h), L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), up)
  +w2 = Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Me9.Place())), j), Hp.Mem.words(2n, m, j), [wa, wb], Rl.far.words([wa], m, a, lo, hi, j, Inr{free}, L.fst(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)), w)
  +more2 = links.next(own9, h, Fl.Val.chain(rest), wb, m, lo, hi, [wa], a, free, same, more)
  round.go(own9, n, x, h, k, m, e, vs, good, few, u, t, wa, pair.first(own9, h, m, e, d, j, wa, wb, [Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}], w, top), st, wb, Rf.data.word(u, wa, tu, gu, SvQ.tree.word(Dp9.own(own9), Re.Tree.of(u), Me9.At(h, m, e), wa, Sp.tree.value(u), ha)),
    pair.second(own9, h, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Me9.Place())), e, d, j, wa, wb, [Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, wa], w2, top), b, c, fields.one(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few), {==}), +p => ih(p, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Me9.Place())), wb, more2, fl2))

def made.step(+own9: Dp9.Deep(), +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +live0: Ok(own9, x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, e, vs), +u: Fl.Val, +rest: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nu.n24(), lo), +up: Gc.Le(hi, Me9.End(h)), +b: Nat, -c: Maybe<&2, Fl.Val>, +t: Nt.Wd,
  +o: Open(own9, h, u, Fl.Val.chain(rest), t, m, e, lo, hi), ih: @+p: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> LinksAt(own9, h, Fl.Val.chain(rest), t2, m2, lo, hi) -> Filled(own9, x, h, m2, e, Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, b, p, Fields(own9, x, p, t2, Me9.Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, e)))) -> Packed(own9, x, h, k, c, 1n+b, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  (d, (j, (wa, (wb, (et, (w, (range, (ha, more)))))))) = o
  %Equal.sym(Nt.Wd, t, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, et) : Packed(own9, x, h, k, c, 1n+b, n, Fields(own9, x, n, _, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
  made.fill(own9, n, x, h, k, m, e, vs, good, few, u, rest, tu, gu, lo, hi, low, up, b, c, d, j, wa, wb, w, range, ha, more, fill(own9, x, fine, h, live0, m, e, vs, good, few, u, wa, ha, fl), ih)

def end.run(+own9: Dp9.Deep(), +n: Nat, +x: Ss.Fix, +h: Me9.Given, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, e, vs), +some: Gc.Le(Fl.Val.length(vs), 15n), +b: Nat, +t: Nt.Wd, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) ->
  Packed(own9, x, h, k, Rf.Total(vs, Some{Fl.Val.nil{}}), b, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  %Equal.sym(Maybe<&2, Fl.Val>, Rf.Total(vs, Some{Fl.Val.nil{}}), Some{vs}, Rf.total.last(vs, good)) : Packed(own9, x, h, k, _, b, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
  Inr{(m, (e, (fields.last(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), some, Me9.place.fits(x, h), h1), (fl, (good, some)))))}

def odd.packed(+own9: Dp9.Deep(), +n: Nat, +x: Ss.Fix, +h: Me9.Given, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +fl: Filled(own9, x, h, m, e, vs), +b: Nat, +r: Nt.Res, eq: {r == Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, e))} : Nt.Res}) -> Packed(own9, x, h, k, None{}, b, n, r):
  Inr{(m, (e, (eq, filled.none(own9, x, h, m, e, vs, fl))))}

def made.full(+own9: Dp9.Deep(), +n: Nat, +x: Ss.Fix, +h: Me9.Given, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +fl: Filled(own9, x, h, m, e, vs), +u: Fl.Val, +rest: Fl.Val, +lo: Nat, +hi: Nat, +b: Nat, +t: Nt.Wd, +sum: {Nat.add(Fl.Val.length(vs), 0n) == 15n : Nat}, +o: Open(own9, h, u, Fl.Val.chain(rest), t, m, e, lo, hi)) ->
  Packed(own9, x, h, k, None{}, b, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  (d, (j, (wa, (wb, (et, _))))) = o
  %Equal.sym(Nt.Wd, t, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, et) : Packed(own9, x, h, k, None{}, b, n, Fields(own9, x, n, _, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
  odd.packed(own9, n, x, h, k, m, e, vs, fl, b, Fields(own9, x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), fields.full(own9, x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), {==}, Rf.full.of(Fl.Val.length(vs), sum)))

def chain.none(+own9: Dp9.Deep(), h: Me9.Given, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, ln: LinksAt(own9, h, Fl.Val.chain(Fl.Val.nil{}), t, m, lo, hi)) -> {t == Nt.Wd.lab{Rf.Unit.name()} : Nt.Wd}:
  match h:
    case Me9.Given{Ss.Here{_, _, _, _, _}, _, _}:
      ln

def made.run(+own9: Dp9.Deep(), rest: Fl.Val, p: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +live0: Ok(own9, x, h), +room: Gc.Le(Nu.n24(), Me9.Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, e, vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +gr: Ss.T(Re.Val.is_good(rest, Re.Place.fields{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nu.n24(), lo), +up: Gc.Le(hi, Me9.End(h)), +t: Nt.Wd, +ln: LinksAt(own9, h, Fl.Val.chain(rest), t, m, lo, hi)) ->
  Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(rest), p), rest)), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  match rest p:
    case Fl.Val.nil{} +p0:
      +et = chain.none(own9, h, t, m, lo, hi, ln)
      %Equal.sym(Bool, Nat.is_le(0n, p0), True{}, K.le.of_zero(p0)) : Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(_, Fl.Val.nil{})), p0, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
      end.run(own9, n, x, h, k, m, e, vs, good, fl, Rf.all.of(Fl.Val.length(vs), p0, sum), p0, t, (%Equal.sym(Nt.Wd, t, Nt.Wd.lab{Rf.Unit.name()}, et) : {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))
    case Fl.Val.con{+u, +r2} 0n:
      made.full(own9, n, x, h, k, m, e, vs, fl, u, r2, lo, hi, 0n, t, sum, links.open(own9, h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln))
    case Fl.Val.con{+u, +r2} 1n+(+p2):
      +ok = Nat.is_le(Fl.Val.length(r2), p2)
      %Rf.total.next(ok, vs, u, r2, good) : Packed(own9, x, h, k, _, 1n+p2, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
      +one = K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), Rk.field.term(u, r2, gr), Rk.field.good(u, r2, gr)), {==})
      made.step(own9, n, x, fine, h, live0, k, m, e, vs, good, Rf.few.of(Fl.Val.length(vs), p2, sum), fl, u, r2, Rk.field.term(u, r2, gr), Rk.field.good(u, r2, gr), lo, hi, low, up, p2, Rf.Total(Fl.Val.snoc(vs, u), Fl.Fields.ctor(ok, r2)), t, links.open(own9, h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln),
        +q => +m2 => +t2 => +ln2 => +fl2 => made.run(own9, r2, p2, q, x, fine, h, live0, room, k, m2, e, Fl.Val.snoc(vs, u), Rf.snoc.good(vs, u, good, one), fl2, Rf.sum.next(vs, u, good, p2, sum), Rk.field.rest(u, r2, gr), lo, hi, low, up, t2, ln2))
    case Fl.Val.lab{+k0} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.lab{k0}), p), Fl.Val.lab{k0})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)
    case Fl.Val.rfl{} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.rfl{}), p), Fl.Val.rfl{})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)
    case Fl.Val.opq{} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.opq{}), p), Fl.Val.opq{})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)
    case Fl.Val.tup{+q0, +a0, +b0} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.tup{q0, a0, b0}), p), Fl.Val.tup{q0, a0, b0})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)
    case Fl.Val.ctor{+k0, +vs0} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.ctor{k0, vs0}), p), Fl.Val.ctor{k0, vs0})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)
    case Fl.Val.nat{+n0} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.nat{n0}), p), Fl.Val.nat{n0})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)
    case Fl.Val.u32{+u0} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.u32{u0}), p), Fl.Val.u32{u0})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)
    case Fl.Val.word{+n0, +w0} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.word{n0, w0}), p), Fl.Val.word{n0, w0})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)
    case Fl.Val.odd{+k0} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.odd{k0}), p), Fl.Val.odd{k0})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)
    case Fl.Val.fun{+f0, +vs0} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.fun{f0, vs0}), p), Fl.Val.fun{f0, vs0})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)
    case Fl.Val.exp{+f0, +vs0} _:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.exp{f0, vs0}), p), Fl.Val.exp{f0, vs0})), p, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))), gr)

def Gone(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Me9.Given, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Nt.Wd, t => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, e2 => Gc.And({r == Nt.Res.ret{t, SsQ.Here.state(Dp9.own(own9), Me9.At(h, m2, e2))} : Nt.Res},
    Gc.And(Filled(own9, x, h, m2, e2, vs), Gc.And(LinksAt(own9, h, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t, m2, Me9.Here.top(h), e2), Gc.Le(e2, Me9.End(h)))))))))

def gone.pair(+own9: Dp9.Deep(), +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +live0: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old),
  +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), +far: Me9.Far(Gc.Regs.hp(r), a, k), +m: List<&2, Nt.Wd>, +same0: Same(own9, Me9.Given{Ss.Here{m0, r, g, new, old}, a, k}, m0, m), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +hl: Ow.Holds.list(Dp9.own(own9), Re.Val.tree(vs, True{}), m, new, old, Me9.Place()),
  +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +n: Nat, +r0: Nt.Res, +t: Nt.Wd, c: Ss.Here, +e1: {r0 == Nt.Res.ret{t, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}, +ln1: RlQ.Linked(Dp9.own(own9), Ss.Fix{y, q, max, st, ps}, 0n, Ss.Here{m, Hp.Regs.at(r, Gc.Regs.hp(r)), g, new, old}, c, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t)) ->
  Gone(own9, Ss.Fix{y, q, max, st, ps}, Me9.Given{Ss.Here{m0, r, g, new, old}, a, k}, vs, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0):
  match c ln1:
    case Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{+lc, Tuple{Tuple{+ka, Tuple{+eg, Tuple{+b, Tuple{+er, _}}}}, Tuple{Tuple{+low, +nd}, Tuple{Tuple{+wr, _}, +links}}}}:
      +h = {Me9.Given{Ss.Here{m0, r, g, new, old}, a, k} : Me9.Given}
      +hp = Gc.Regs.hp(r)
      +hc = Gc.Regs.hp(rc)
      +xs = Re.Val.tree(vs, True{})
      +e4 = Rf.hp.last(r, hp, b, rc, er)
      +low2 = {(%Rk.at.hp(r, hp) : Gc.Le(_, hc); low) : Gc.Le(hp, hc)}
      +nd2 = {(%Rk.at.hp(r, hp) : Gc.Le(hc, Nat.add(Nu.n32(), _)); nd) : Gc.Le(hc, Nat.add(Nu.n32(), hp))}
      +wr2 = {(%Rk.at.hp(r, hp) : Rl.Wrote(m, mc, _, hc); wr) : Rl.Wrote(m, mc, hp, hc)}
      +most = K.le.trans(hc, Nat.add(Nu.n32(), hp), Hp.Regs.most(y, r), nd2, spare)
      +live3 = Ow.up(Dp9.own(own9), y, layout, q, max, r, g, new, old, live0, hc, low2, most)
      +kn = RlQ.keeps.narrow(Dp9.own(own9), m, new, old, mc, nc, oc, ka)
      +own = {(kn, Rl.wrote.words(m, mc, hp, hc, wr2, a, k, Me9.far.side(hp, hc, a, k, nd2, far))) : Same(own9, h, m, mc)}
      +same = Rl.wrote.words(m, mc, hp, hc, wr2, Me9.Place(), Gc.Tree.count(xs), Inl{(%Equal.sym(Nat, Gc.Tree.count(xs), Fl.Val.length(vs), Rf.tree.count(vs, good)) : Gc.Le(Nat.add(_, Me9.Place()), hp); Me9.fields.low(Fl.Val.length(vs), few, hp, Dp9.low(own9, y, layout, q, max, r, g, new, old, live0)))})
      +end = L.snd(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r), Ow.Top(g)), Ow.top.of(Dp9.own(own9), y, layout, q, max, r, g, new, old, live0))
      Inr{(t, (mc, (hc, (Equal.trans(Nt.Res, r0, Nt.Res.ret{t, Ow.state(Dp9.own(own9), mc, rc, gc)}, Nt.Res.ret{t, Ow.state(Dp9.own(own9), mc, Hp.Regs.at(r, hc), g)}, e1, RfN.state.at(own9, t, mc, rc, gc, Hp.Regs.at(r, hc), g, e4, eg)),
        ((ShQ.live.in(Dp9.own(own9), y, q, max, st, ps, mc, Hp.Regs.at(r, hc), g, new, old, live3, ShQ.live.flats(Dp9.own(own9), y, q, max, st, ps, mc, rc, gc, nc, oc, lc)), (same.trans(own9, h, m0, m, mc, same0, own), Ow.keep.list(Dp9.own(own9), xs, m, new, old, mc, new, old, kn, Me9.Place(), same, hl))),
          ((%Rk.at.hp(r, hp) : RlQ.Links(Dp9.own(own9), Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t, mc, new, old, _, hc); links), (%Ow.pages(g) : Gc.Le(hc, _); K.le.trans(hc, Hp.Regs.most(y, r), Ow.Top(g), most, end))))))))}

def gone.at(+own9: Dp9.Deep(), +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +live0: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old),
  +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), +far: Me9.Far(Gc.Regs.hp(r), a, k), +m: List<&2, Nt.Wd>, +same0: Same(own9, Me9.Given{Ss.Here{m0, r, g, new, old}, a, k}, m0, m), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +hl: Ow.Holds.list(Dp9.own(own9), Re.Val.tree(vs, True{}), m, new, old, Me9.Place()),
  +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +n: Nat, +r0: Nt.Res, c1: RsQ.Chained(Dp9.own(own9), Ss.Fix{y, q, max, st, ps}, Ss.Here{m, Hp.Regs.at(r, Gc.Regs.hp(r)), g, new, old}, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0)) -> Gone(own9, Ss.Fix{y, q, max, st, ps}, Me9.Given{Ss.Here{m0, r, g, new, old}, a, k}, vs, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0):
  match c1:
    case Inl{s}:
      Inl{s}
    case Inr{Tuple{+t, Tuple{+c, Tuple{+e1, +ln1}}}}:
      gone.pair(own9, y, layout, q, max, st, ps, m0, r, g, new, old, a, k, live0, spare, far, m, same0, vs, good, few, hl, k2, vs2, n, r0, t, c, e1, ln1)

def split.top(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +m: List<&2, Nt.Wd>) -> {RsQ.Split(Dp9.own(own9), x, n, w, Me9.At(Me9.Given{Ss.Here{m0, r, g, new, old}, a, k}, m, Me9.Here.top(Me9.Given{Ss.Here{m0, r, g, new, old}, a, k}))) == RsQ.Split(Dp9.own(own9), x, n, w, Ss.Here{m, Hp.Regs.at(r, Gc.Regs.hp(r)), g, new, old}) : Nt.Res}:
  {==}

def gone.run(+own9: Dp9.Deep(), x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), h: Me9.Given, +live0: Ok(own9, x, h), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: {Rs.Is.one(Sv.Val.word(v, a)) == False{} : Bool}, +n: Nat) ->
  Gone(own9, x, h, vs, k2, vs2, Rs.Split.steps(x), n, RsQ.Split(Dp9.own(own9), x, n, Sv.Val.word(v, a), Me9.At(h, m, Me9.Here.top(h)))):
  match x fine h live0 fl:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, +named} Me9.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a0, +k0} Tuple{+lv, Tuple{+spare, +far}} Tuple{+live, Tuple{+same, +hl}}:
      +x1 = {Ss.Fix{y, q, max, st, ps} : Ss.Fix}
      +h1 = {Ss.Here{m, Hp.Regs.at(r, Gc.Regs.hp(r)), g, new, old} : Ss.Here}
      +one = RfQ.says.some(Dp9.own(own9), x1, h1, k2, vs2, Sv.Val.word(v, a), n, RsQ.Split(Dp9.own(own9), x1, n, Sv.Val.word(v, a), h1), Fl.Val.view(v), ev, no,
        RsQ.split.value(Dp9.own(own9), v, a, x1, (layout, named), n, h1, live, Me9.at.fits(y, r, spare), term, gv, other, hw, Inl{no}))
      %Equal.sym(Nt.Res, RsQ.Split(Dp9.own(own9), x1, n, Sv.Val.word(v, a), Me9.At(Me9.Given{Ss.Here{m0, r, g, new, old}, a0, k0}, m, Me9.Here.top(Me9.Given{Ss.Here{m0, r, g, new, old}, a0, k0}))), RsQ.Split(Dp9.own(own9), x1, n, Sv.Val.word(v, a), h1), split.top(own9, x1, n, Sv.Val.word(v, a), m0, r, g, new, old, a0, k0, m)) : Gone(own9, x1, Me9.Given{Ss.Here{m0, r, g, new, old}, a0, k0}, vs, k2, vs2, Rs.Split.steps(x1), n, _)
      gone.at(own9, y, layout, q, max, st, ps, m0, r, g, new, old, a0, k0, ShQ.live.out(Dp9.own(own9), y, q, max, st, ps, m0, r, g, new, old, lv), spare, far, m, same, vs, good, few, hl, k2, vs2, n, RsQ.Split(Dp9.own(own9), x1, n, Sv.Val.word(v, a), h1), one)

def filled.live(+own9: Dp9.Deep(), -x: Ss.Fix, h: Me9.Given, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(own9, x, h, m, e, vs)) -> SsQ.Here.live(Dp9.own(own9), x, Me9.At(h, m, e)):
  match h f:
    case Me9.Given{Ss.Here{_, _, _, _, _}, _, _} Tuple{a, _}:
      a

def holds.same(+own9: Dp9.Deep(), h: Me9.Given, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +e: Nat, +z: Gc.Tree, +w: Nt.Wd, same: Same(own9, h, m, n), +hw: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, e), z, w)) -> SsQ.Here.holds(Dp9.own(own9), Me9.At(h, n, e), z, w):
  match h same:
    case Me9.Given{Ss.Here{_, _, _, +new, +old}, _, _} Tuple{+keeps, _}:
      Ow.keep(Dp9.own(own9), z, m, new, old, n, new, old, keeps, w, hw)

def pair.last(+own9: Dp9.Deep(), +n: Nat, +x: Ss.Fix, +h: Me9.Given, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +v: Nt.Wd, +ld: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}]}) == Some{v} : Maybe<&2, Nt.Wd>}, +hv: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), v),
  +st: {Nt.State.store(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h))), Nat.add(Fl.Val.length(vs), Me9.Place()), v) == Some{SsQ.Here.state(Dp9.own(own9), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), Me9.Here.top(h)))} : Maybe<&2, Nt.State>}, +fl2: Filled(own9, x, h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), Me9.Here.top(h), Fl.Val.snoc(vs, u)), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  o: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 1n}, Con{t, [Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, v]}) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(Dp9.own(own9), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), Me9.Here.top(h)), Re.Tree.of(b), y))), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(own9, x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, bd, q, Fields(own9, x, q, t2, Me9.Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) -> Packed(own9, x, h, k, c, 1n+bd, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (+t2, (ld2, +h2)) = o
  round.go(own9, n, x, h, k, m, Me9.Here.top(h), vs, good, few, u, t, v, ld, st, t2, Rf.data.word(u, v, tu, gu, SvQ.tree.word(Dp9.own(own9), Re.Tree.of(u), Me9.At(h, m, Me9.Here.top(h)), v, Sp.tree.value(u), hv)), ld2, bd, c, way, +q => ih(q, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), t2, h2, fl2))

def pair.first.go(+own9: Dp9.Deep(), +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  +v: Nt.Wd, +ld: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}]}) == Some{v} : Maybe<&2, Nt.Wd>}, +hv: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), v), +fi: Fill(own9, x, h, m, Me9.Here.top(h), vs, u, v), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(own9, x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, bd, q, Fields(own9, x, q, t2, Me9.Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) -> Packed(own9, x, h, k, c, 1n+bd, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (st, (fl2, same)) = fi
  +ls = {Con{t, [Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, v]} : List<&2, Nt.Wd>}
  +c2 = Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), Me9.Here.top(h))
  pair.last(own9, n, x, h, k, m, vs, good, few, u, b, tu, gu, t, v, ld, hv, st, fl2, bd, c, way,
    ShQ.load(Dp9.own(own9), x, fine, c2, filled.live(own9, x, h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), Me9.Here.top(h), Fl.Val.snoc(vs, u), fl2), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(b)), t, holds.same(own9, h, m, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Place())), Me9.Here.top(h), Re.Tree.of(Fl.Val.tup{q0, u, b}), t, same, hw), 1n, Re.Tree.of(b), {==}, Sp.tree.value(b), Rt.L(0n), ls, RkQ.exp.loc(Dp9.own(own9), c2, 0n, ls, t, {==})), ih)

def pair.open(+own9: Dp9.Deep(), +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +live0: Ok(own9, x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  o: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}]}) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), y))), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(own9, x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, bd, q, Fields(own9, x, q, t2, Me9.Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) -> Packed(own9, x, h, k, c, 1n+bd, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (+v, (ld, +hv)) = o
  pair.first.go(own9, n, x, fine, h, k, m, vs, good, few, q0, u, b, tu, gu, t, hw, bd, c, way, v, ld, hv, fill(own9, x, fine, h, live0, m, Me9.Here.top(h), vs, good, few, u, v, hv, fl), ih)

def pair.step(+own9: Dp9.Deep(), +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +live0: Ok(own9, x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.take(), Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}, ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(own9, x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, bd, q, Fields(own9, x, q, t2, Me9.Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) ->
  Packed(own9, x, h, k, c, 1n+bd, n, Fields(own9, x, n, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  +ls = {Con{t, [Nt.Wd.adr{Me9.Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}]} : List<&2, Nt.Wd>}
  pair.open(own9, n, x, fine, h, live0, k, m, vs, good, fl, few, q0, u, b, tu, gu, t, hw, bd, c, way,
    ShQ.load(Dp9.own(own9), x, fine, Me9.At(h, m, Me9.Here.top(h)), filled.live(own9, x, h, m, Me9.Here.top(h), vs, fl), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(b)), t, hw, 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), Rt.L(0n), ls, RkQ.exp.loc(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), 0n, ls, t, {==})), ih)

def back.run(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +t2: Nt.Wd) -> {RfQ.Runs(Dp9.own(own9), x, 1n+n, Rf.Fields.back(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, t2], c) == Fields(own9, x, n, t2, a, i, k, d, c) : Nt.Res}:
  +ls = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, t2] : List<&2, Nt.Wd>}
  Sr.run.jump(n, Nt.Fn.rt{Rt.Rt.fields()}, Con{Rt.L(6n), Con{Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}}}, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Me9.Args(t2, a, i, k, d), RkQ.exps.con(Dp9.own(own9), c, Rt.L(6n), Con{Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}}, ls, t2, Con{Nt.Wd.adr{a}, Con{Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{Nt.Wd.num{Rf.Flag(d)}, Con{Nt.Wd.num{1n}, Nil{}}}}}}, RkQ.exp.loc(Dp9.own(own9), c, 6n, ls, t2, {==}), RkQ.exps.con(Dp9.own(own9), c, Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}, ls, Nt.Wd.adr{a}, Con{Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{Nt.Wd.num{Rf.Flag(d)}, Con{Nt.Wd.num{1n}, Nil{}}}}}, RkQ.exp.loc(Dp9.own(own9), c, 1n, ls, Nt.Wd.adr{a}, {==}), RkQ.exps.con(Dp9.own(own9), c, Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}, ls, Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{Nt.Wd.num{Rf.Flag(d)}, Con{Nt.Wd.num{1n}, Nil{}}}}, RkQ.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.num{i}, {==}), RkQ.exps.con(Dp9.own(own9), c, Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}, ls, Nt.Wd.lab{k}, Con{Nt.Wd.num{Rf.Flag(d)}, Con{Nt.Wd.num{1n}, Nil{}}}, RkQ.exp.loc(Dp9.own(own9), c, 3n, ls, Nt.Wd.lab{k}, {==}), RkQ.exps.con(Dp9.own(own9), c, Rt.L(4n), Con{Rt.L(5n), Nil{}}, ls, Nt.Wd.num{Rf.Flag(d)}, Con{Nt.Wd.num{1n}, Nil{}}, RkQ.exp.loc(Dp9.own(own9), c, 4n, ls, Nt.Wd.num{Rf.Flag(d)}, {==}), RkQ.exps.con(Dp9.own(own9), c, Rt.L(5n), Nil{}, ls, Nt.Wd.num{1n}, Nil{}, RkQ.exp.loc(Dp9.own(own9), c, 5n, ls, Nt.Wd.num{1n}, {==}), RkQ.exps.nil(Dp9.own(own9), c, ls))))))))

def call.run(+own9: Dp9.Deep(), +q: Nat, +x: Ss.Fix, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +r: Nt.Res, e: {RsQ.Split(Dp9.own(own9), x, q, t, c) == r : Nt.Res}) -> {RfQ.Runs(Dp9.own(own9), x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Me9.Args(t, a, i, k, d), c) == Me9.After(x, 1n+q, Me9.Args(t, a, i, k, d), r) : Nt.Res}:
  +ls = Me9.Args(t, a, i, k, d)
  Sr.run.call(q, Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back(), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), [t], r, RkQ.exps.con(Dp9.own(own9), c, Rt.L(0n), Nil{}, ls, t, Nil{}, RkQ.exp.loc(Dp9.own(own9), c, 0n, ls, t, {==}), RkQ.exps.nil(Dp9.own(own9), c, ls)), e)

def ctor.after(+own9: Dp9.Deep(), +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +live0: Ok(own9, x, h), +room: Gc.Le(Nu.n24(), Me9.Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +g2: Ss.T(Re.Val.is_good(vs2, Re.Place.fields{})), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +t: Nt.Wd, +way: {Fields(own9, x, 1n+q, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == RfQ.Runs(Dp9.own(own9), x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  gone: Gone(own9, x, h, vs, k2, vs2, Rs.Split.steps(x), q, RsQ.Split(Dp9.own(own9), x, q, t, Me9.At(h, m, Me9.Here.top(h))))) -> Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Rf.Bound(x, 1n+p2), 1n+q, Fields(own9, x, 1n+q, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match gone:
    case Inl{Tuple{+e, lt}}:
      Inl{(Equal.trans(Nt.Res, Fields(own9, x, 1n+q, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), RfQ.Runs(Dp9.own(own9), x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Nt.Res.more{}, way, call.run(own9, q, x, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Nt.Res.more{}, e)), Rf.steps.more(x, q, 1n+p2, lt))}
    case Inr{Tuple{+t2, Tuple{+m2, Tuple{+e2, Tuple{+e, Tuple{+fl2, Tuple{+links, up}}}}}}}:
      +r = {Nt.Res.ret{t2, SsQ.Here.state(Dp9.own(own9), Me9.At(h, m2, e2))} : Nt.Res}
      +next = Fields(own9, x, q, t2, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m2, e2))
      +one = {Equal.trans(Nt.Res, Fields(own9, x, 1n+q, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), RfQ.Runs(Dp9.own(own9), x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), next, way, Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Me9.After(x, 1n+q, Me9.Args(t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), r), next,
        call.run(own9, q, x, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), r, e), back.run(own9, x, q, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m2, e2), t2))) : {Fields(own9, x, 1n+q, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == next : Nt.Res}}
      packed.more(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), 2n+p2, Rf.Bound(x, 1n+p2), Rf.steps.le(x, p2), 1n+q, Fields(own9, x, 1n+q, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), packed.step(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), 1n+p2, q, Fields(own9, x, 1n+q, t, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), next, one,
        made.run(own9, Fl.Val.con{Fl.Val.lab{k2}, vs2}, 1n+p2, q, x, fine, h, live0, room, k, m2, e2, vs, good, fl2, sum, g2, Me9.Here.top(h), e2, room, up, t2, links)))

def ctor.call(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +live0: Ok(own9, x, h), +room: Gc.Le(Nu.n24(), Me9.Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: {Rs.Is.one(Sv.Val.word(v, a)) == False{} : Bool},
  way: {Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == RfQ.Runs(Dp9.own(own9), x, n, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Me9.Args(Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}) -> Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Rf.Bound(x, 1n+p2), n, Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match n way:
    case 0n w0:
      Inl{(w0, {==})}
    case 1n+(+q) +w1:
      +some = K.le.trans(Fl.Val.length(vs), 1n+Fl.Val.length(vs), 15n, K.le.succ(Fl.Val.length(vs), Fl.Val.length(vs), K.le.refl(Fl.Val.length(vs))), Rf.few.of(Fl.Val.length(vs), p2, sum))
      ctor.after(own9, q, x, fine, h, live0, room, k, m, vs, good, k2, vs2, (%ev : Ss.T(Sg.Fields.good(_)); Sg.view.good(v, gv)), p2, sum, Sv.Val.word(v, a), w1, gone.run(own9, x, fine, h, live0, m, vs, good, some, fl, v, a, term, gv, other, hw, k2, vs2, ev, no, q))

def open.if(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +b: Bool, +w: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, known: Sk.Is.known(w), ex: {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, w), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(w, a, i, k, d), c) == RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(b, Rf.Fields.free(), Rf.Fields.call()), Me9.Args(w, a, i, k, d), c) : Nt.Res}:
  +ls = Me9.Args(w, a, i, k, d)
  Sr.run.if(n, b, Nt.Test.exact{Sl.Name.leaf(), 1n}, Sl.Exp.tree(Rt.L(0n)), Sl.Exp.any(), Rf.Fields.free(), Rf.Fields.call(), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x),
    RkQ.test.one(Dp9.own(own9), c, Nt.Test.exact{Sl.Name.leaf(), 1n}, Sl.Exp.tree(Rt.L(0n)), ls, Sk.Seen(Sl.Tree.leaf{}, w), b, SkQ.seen.exp(Dp9.own(own9), Sl.Tree.leaf{}, c, Rt.L(0n), ls, w, RkQ.exp.loc(Dp9.own(own9), c, 0n, ls, w, {==}), known), ex))

def ctor.run(+own9: Dp9.Deep(), b: Bool, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +live0: Ok(own9, x, h), +room: Gc.Le(Nu.n24(), Me9.Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}
  +known: Sk.Is.known(Sv.Val.word(v, a)), +ex: {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
  way: {Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}) -> Packed(own9, x, h, k, Rf.Total(vs, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2}))), Rf.Bound(x, 1n+p2), n, Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match b ex:
    case True{} +ex1:
      odd.packed(own9, n, x, h, k, m, Me9.Here.top(h), vs, fl, Rf.Bound(x, 1n+p2), Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Equal.trans(Nt.Res, Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)))}, way,
        Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.free(), Me9.Args(Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)))}, open.if(own9, x, n, True{}, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), known, ex1),
          Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.free(), Me9.Args(Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), RfQ.Runs(Dp9.own(own9), x, n, Rt.Ins.odd(), Me9.Args(Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)))}, RfQ.num.if(Dp9.own(own9), x, n, False{}, 5n, 1n, 0n, Rf.Fields.arr(), Rt.Ins.odd(), Me9.Args(Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h)), {==}, {==}), odd.run(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))))))
    case False{} +ex1:
      ctor.call(own9, n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, other, hw, k2, vs2, ev, Me9.one.no(Sk.Wd.is_arr(Sv.Val.word(v, a)), Sv.Val.word(v, a), {==}, ex1), Equal.trans(Nt.Res, Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.open(), Me9.Args(Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), RfQ.Runs(Dp9.own(own9), x, n, Rf.Fields.call(), Me9.Args(Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), way, open.if(own9, x, n, False{}, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), known, ex1)))

def other.more(+own9: Dp9.Deep(), c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +live0: Ok(own9, x, h), +room: Gc.Le(Nu.n24(), Me9.Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}, +h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +ex: {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Ds.View.leaf(c)} : Maybe<&2, Bool>},
  h5: {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{Rf.Is.some(c)} : Maybe<&2, Bool>}) -> Packed(own9, x, h, k, Rf.Total(vs, Ds.Fields.open(c, 1n+p2)), Rf.Bound(x, 1n+p2), n, Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match c ex h5:
    case None{} _ g5:
      odd.packed(own9, n, x, h, k, m, Me9.Here.top(h), vs, fl, Rf.Bound(x, 1n+p2), Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), fields.none(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p2, sum)), Rf.quan.no(v, Bk.Quan.Q1{}, a, term, other), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, other), g5))
    case Some{Fl.View{+k2, +vs2}} +ex1 g5:
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 1n+p2), Nat.is_le(1n+Fl.Val.length(vs2), 1n+p2), Rf.lt.is(Fl.Val.length(vs2), 1n+p2)) : Packed(own9, x, h, k, Rf.Total(vs, Bool.pick(Maybe<&2, Fl.Val>, Ds.View.leaf(Some{Fl.View{k2, vs2}}), None{}, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2}))), Rf.Bound(x, 1n+p2), n, Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      ctor.run(own9, Ds.View.leaf(Some{Fl.View{k2, vs2}}), n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, label, other, hw, k2, vs2, ev, Sk.known(v, a, term), ex1, fields.ctor(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p2, sum)), Rf.quan.no(v, Bk.Quan.Q1{}, a, term, other), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, other), g5))

def other.at(+own9: Dp9.Deep(), p: Nat, c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +live0: Ok(own9, x, h), +room: Gc.Le(Nu.n24(), Me9.Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}) -> Packed(own9, x, h, k, Rf.Total(vs, Ds.Fields.open(c, p)), Rf.Bound(x, p), n, Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match p c:
    case 0n +c1:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Rf.Unit.name())}, Some{False{}}, Sv.test.lab(v, Rf.Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Rf.Unit.name()), False{}, Rf.lab.no(v, Rf.Unit.name(), label)))
      %Me9.open.full(c1) : Packed(own9, x, h, k, Rf.Total(vs, _), Rf.Bound(x, 0n), n, Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      odd.packed(own9, n, x, h, k, m, Me9.Here.top(h), vs, fl, Rf.Bound(x, 0n), Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), fields.full(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, Rf.full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p2) +c1:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Rf.Unit.name())}, Some{False{}}, Sv.test.lab(v, Rf.Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Rf.Unit.name()), False{}, Rf.lab.no(v, Rf.Unit.name(), label)))
      +h5 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.ctor(v)}, Some{Rf.Is.some(c1)}, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.ctor(v), Rf.Is.some(c1), Equal.trans(Bool, Sv.Is.ctor(v), Rf.Is.some(Fl.Val.view(v)), Rf.Is.some(c1), Rf.ctor.view(v, term), Equal.cong(Maybe<&2, Fl.View>, Bool, o => Rf.Is.some(o), Fl.Val.view(v), c1, ev))))
      other.more(own9, c1, n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, label, other, hw, ev, h1, (%ev : {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Ds.View.leaf(_)} : Maybe<&2, Bool>}; Me9.exact.leaf(v, a, term)), h5)

def lab.run(+own9: Dp9.Deep(), b: Bool, p: Nat, +n: Nat, +x: Ss.Fix, +h: Me9.Given, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +k0: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k0, Rf.Unit.name()) == b : Bool}) -> Packed(own9, x, h, k, Rf.Total(vs, Fl.Fields.end(b)), Rf.Bound(x, p), n, Fields(own9, x, n, Nt.Wd.lab{k0}, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match b p:
    case True{} +p0:
      end.run(own9, n, x, h, k, m, Me9.Here.top(h), vs, good, fl, Rf.all.of(Fl.Val.length(vs), p0, sum), Rf.Bound(x, p0), Nt.Wd.lab{k0}, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Rf.Unit.name()), True{}, e))
    case False{} 0n:
      odd.packed(own9, n, x, h, k, m, Me9.Here.top(h), vs, fl, Rf.Bound(x, 0n), Fields(own9, x, n, Nt.Wd.lab{k0}, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), fields.full(own9, x, n, Nt.Wd.lab{k0}, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Rf.Unit.name()), False{}, e), Rf.full.of(Fl.Val.length(vs), sum)))
    case False{} 1n+(+p2):
      odd.packed(own9, n, x, h, k, m, Me9.Here.top(h), vs, fl, Rf.Bound(x, 1n+p2), Fields(own9, x, n, Nt.Wd.lab{k0}, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), fields.none(own9, x, n, Nt.Wd.lab{k0}, Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Rf.Unit.name()), False{}, e), M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p2, sum)), {==}, {==}, {==}))

def fields.at(+own9: Dp9.Deep(), p: Nat, v: Fl.Val, +a: Sv.Ad, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Me9.Given, +live0: Ok(own9, x, h), +room: Gc.Le(Nu.n24(), Me9.Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +hw: SsQ.Here.holds(Dp9.own(own9), Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a))) -> Packed(own9, x, h, k, Rf.Total(vs, Ds.Strict.fields(p, v)), Rf.Bound(x, p), n, Fields(own9, x, n, Sv.Val.word(v, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match p v:
    case 0n Fl.Val.lab{+k0}:
      lab.run(own9, Sd.Name.is_eq(k0, Rf.Unit.name()), 0n, n, x, h, k, m, vs, good, fl, sum, k0, {==})
    case 1n+(+p1) Fl.Val.lab{+k0}:
      lab.run(own9, Sd.Name.is_eq(k0, Rf.Unit.name()), 1n+p1, n, x, h, k, m, vs, good, fl, sum, k0, {==})
    case 0n Fl.Val.tup{+q0, +a0, +b0}:
      odd.packed(own9, n, x, h, k, m, Me9.Here.top(h), vs, fl, Rf.Bound(x, 0n), Fields(own9, x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), fields.full(own9, x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, Rf.full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q0{}, +a0, +b0}:
      odd.packed(own9, n, x, h, k, m, Me9.Here.top(h), vs, fl, Rf.Bound(x, 1n+p1), Fields(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), fields.none(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}, {==}))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      %Rf.total.map(Ds.Strict.fields(p1, b0), vs, a0, good) : Packed(own9, x, h, k, _, Rf.Bound(x, 1n+p1), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      pair.step(own9, n, x, fine, h, live0, k, m, vs, good, fl, Rf.few.of(Fl.Val.length(vs), p1, sum), Bk.Quan.Q1{}, a0, b0, Rf.tup.a(a0, b0, gv), Rf.tup.ga(a0, b0, gv), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), hw, Rf.Bound(x, p1), Rf.Total(Fl.Val.snoc(vs, a0), Ds.Strict.fields(p1, b0)),
        fields.one(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p1, sum)), {==}),
        +q => +m2 => +t2 => +h2 => +fl2 => RfQ.by.word(Dp9.own(own9), b0, t2, Me9.At(h, m2, Me9.Here.top(h)), w => Packed(own9, x, h, k, Rf.Total(Fl.Val.snoc(vs, a0), Ds.Strict.fields(p1, b0)), Rf.Bound(x, p1), q, Fields(own9, x, q, w, Me9.Place(), Fl.Val.length(Fl.Val.snoc(vs, a0)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, a0), True{}), Me9.At(h, m2, Me9.Here.top(h)))), SvQ.tree.word(Dp9.own(own9), Re.Tree.of(b0), Me9.At(h, m2, Me9.Here.top(h)), t2, Sp.tree.value(b0), h2), h2,
          +j => +hj => fields.at(own9, p1, b0, j, q, x, fine, h, live0, room, k, m2, Fl.Val.snoc(vs, a0), Rf.snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.Val.is_good(a0, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(a0), Re.Val.is_good(a0, Re.Place.value{}), Rf.tup.a(a0, b0, gv), Rf.tup.ga(a0, b0, gv)), {==})), fl2, Rf.sum.next(vs, a0, good, p1, sum), Rf.tup.b(a0, b0, gv), Rf.tup.gb(a0, b0, gv), hj)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q2{}, +a0, +b0}:
      odd.packed(own9, n, x, h, k, m, Me9.Here.top(h), vs, fl, Rf.Bound(x, 1n+p1), Fields(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), fields.two(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}, {==}))
    case +p0 Fl.Val.rfl{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.rfl{}), Ds.Fields.open(Fl.Val.view(Fl.Val.rfl{}), p0), Me9.strict.view(p0, Fl.Val.rfl{}, {==}, {==})) : Packed(own9, x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.rfl{}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      other.at(own9, p0, Fl.Val.view(Fl.Val.rfl{}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.rfl{}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.opq{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.opq{}), Ds.Fields.open(Fl.Val.view(Fl.Val.opq{}), p0), Me9.strict.view(p0, Fl.Val.opq{}, {==}, {==})) : Packed(own9, x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.opq{}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      other.at(own9, p0, Fl.Val.view(Fl.Val.opq{}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.opq{}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.ctor{+k0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.ctor{k0, vs0}), Ds.Fields.open(Fl.Val.view(Fl.Val.ctor{k0, vs0}), p0), Me9.strict.view(p0, Fl.Val.ctor{k0, vs0}, {==}, {==})) : Packed(own9, x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.ctor{k0, vs0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      other.at(own9, p0, Fl.Val.view(Fl.Val.ctor{k0, vs0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.ctor{k0, vs0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.nat{+n0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.nat{n0}), Ds.Fields.open(Fl.Val.view(Fl.Val.nat{n0}), p0), Me9.strict.view(p0, Fl.Val.nat{n0}, {==}, {==})) : Packed(own9, x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.nat{n0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      other.at(own9, p0, Fl.Val.view(Fl.Val.nat{n0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.nat{n0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.u32{+u0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.u32{u0}), Ds.Fields.open(Fl.Val.view(Fl.Val.u32{u0}), p0), Me9.strict.view(p0, Fl.Val.u32{u0}, {==}, {==})) : Packed(own9, x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.u32{u0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      other.at(own9, p0, Fl.Val.view(Fl.Val.u32{u0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.u32{u0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.word{+n0, +w0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.word{n0, w0}), Ds.Fields.open(Fl.Val.view(Fl.Val.word{n0, w0}), p0), Me9.strict.view(p0, Fl.Val.word{n0, w0}, {==}, {==})) : Packed(own9, x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.word{n0, w0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      other.at(own9, p0, Fl.Val.view(Fl.Val.word{n0, w0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.word{n0, w0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.odd{+k0}:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Ds.Strict.fields(p0, Fl.Val.odd{k0})), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.odd{k0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))), term)
    case +p0 Fl.Val.fun{+f0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.fun{f0, vs0}), Ds.Fields.open(Fl.Val.view(Fl.Val.fun{f0, vs0}), p0), Me9.strict.view(p0, Fl.Val.fun{f0, vs0}, {==}, {==})) : Packed(own9, x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.fun{f0, vs0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      other.at(own9, p0, Fl.Val.view(Fl.Val.fun{f0, vs0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.fun{f0, vs0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.exp{+f0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.exp{f0, vs0}), Ds.Fields.open(Fl.Val.view(Fl.Val.exp{f0, vs0}), p0), Me9.strict.view(p0, Fl.Val.exp{f0, vs0}, {==}, {==})) : Packed(own9, x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.exp{f0, vs0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      other.at(own9, p0, Fl.Val.view(Fl.Val.exp{f0, vs0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.exp{f0, vs0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.nil{}:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Ds.Strict.fields(p0, Fl.Val.nil{})), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.nil{}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))), term)
    case +p0 Fl.Val.con{+a0, +b0}:
      K.ff(Packed(own9, x, h, k, Rf.Total(vs, Ds.Strict.fields(p0, Fl.Val.con{a0, b0})), Rf.Bound(x, p0), n, Fields(own9, x, n, Sv.Val.word(Fl.Val.con{a0, b0}, a), Me9.Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))), term)
