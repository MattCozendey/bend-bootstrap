# done_slot.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../done_slot.bend as Me9
import ./own_done_put.bend as PN
import ../../../Runtime/impl.bend as Rt
import ../../../Native/impl.bend as Nt
import ../done_later.bend as Dl
import ../turn_bytes.bend as By
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ./last.bend as Ls
import ../done_put.bend as P
import ../done_bytes.bend as Db
import ./sim_spec.bend as SsQ
import ./rt_kit.bend as RkQ
import ../sim_spec.bend as Ss
import ./rt_fields.bend as RfQ
import ../sim_run.bend as Sr
import ../rt_kit.bend as Rk
import ./own_done_later.bend as DlN
import ./sim_heap.bend as ShQ
import ../../../Runtime/proofs/gc_mem.bend as M
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../../../../Shared/proofs/kit.bend as K

def at.fits(+own9: Ls.Lane(), bs: List<&2, Word(8n)>, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +a: Nat, bound: Dl.Bound(bs, a, Gc.Regs.end(r))) -> {Nt.Nat.fits8(Me9.At(bs, a)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      PN.to.eight(own9, y, q, max, r, g, new, old, live, a, Me9.first.in(By.len(rest), a, Gc.Regs.end(r), bound))

def len.fits(+own9: Ls.Lane(), bs: List<&2, Word(8n)>, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +a: Nat, +low: Gc.Le(1n, a), bound: Dl.Bound(bs, a, Gc.Regs.end(r))) -> {Nt.Nat.fits(By.len(bs)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      PN.count.fits(own9, y, q, max, r, g, new, old, live, By.len(rest), a, low, (%Equal.sym(Nat, 1n+P.To(By.len(rest), a), Nat.add(Nt.Byte.words(1n+By.len(rest)), a), Db.place.next(By.len(rest), a)) : Gc.Le(_, Gc.Regs.end(r)); bound))

def at.exp(+own9: Ls.Lane(), bs: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, +a: Nat, +st1: Nt.Wd, +w4: Nt.Wd) ->
  {Nt.State.exp(Ow.state(Ls.own(own9), m, r, g), Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Me9.Args(w, a, By.len(bs), st1, w4)) == Some{Nt.Wd.adr{Me9.At(bs, a)}} : Maybe<&2, Nt.Wd>}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def slot.run(+own9: Ls.Lane(), +bs: List<&2, Word(8n)>, +h: Ss.Here, +w: Nt.Wd, +a: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +f8: {Nt.Nat.fits8(Me9.At(bs, a)) == True{} : Bool}, +f: {Nt.Nat.fits(By.len(bs)) == True{} : Bool},
  +at: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), h), Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Me9.Args(w, a, By.len(bs), st1, w4)) == Some{Nt.Wd.adr{Me9.At(bs, a)}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(SsQ.Here.state(Ls.own(own9), h), Me9.Slot.exp(), Me9.Args(w, a, By.len(bs), st1, w4)) == Some{Nt.Wd.slot{Me9.At(bs, a), By.len(bs)}} : Maybe<&2, Nt.Wd>}:
  RkQ.exp.op(Ls.own(own9), h, Nt.Op.slot{}, Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Rt.L(2n), Me9.Args(w, a, By.len(bs), st1, w4), Nt.Wd.adr{Me9.At(bs, a)}, Nt.Wd.num{By.len(bs)}, Some{Nt.Wd.slot{Me9.At(bs, a), By.len(bs)}},
    at, RkQ.exp.loc(Ls.own(own9), h, 2n, Me9.Args(w, a, By.len(bs), st1, w4), Nt.Wd.num{By.len(bs)}, {==}), Me9.slot.op(Me9.At(bs, a), By.len(bs), f8, f))

def nil.run(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +ls: List<&2, Nt.Wd>, h: Ss.Here, k: Ss.Here, +v: Nt.Wd, +st1: Nt.Wd, he: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), h), Me9.Slot.exp(), ls) == Some{v} : Maybe<&2, Nt.Wd>}, hs: {Nt.State.store(SsQ.Here.state(Ls.own(own9), h), 0n, v) == Some{SsQ.Here.state(Ls.own(own9), k)} : Maybe<&2, Nt.State>},
  l3: {Nt.Wds.get(ls, 3n) == Some{st1} : Maybe<&2, Nt.Wd>}) -> {RfQ.Runs(Ls.own(own9), x, p0, Me9.Nil.code(), ls, h) == Nt.Res.ret{st1, SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}:
  match h k:
    case Ss.Here{+m, +r, +g, _, _} Ss.Here{+m2, +r2, +g2, +new2, +old2}:
      Equal.trans(Nt.Res, Nt.Ins.run(p0, Me9.Nil.code(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x)), Nt.Ins.run(p0, Nt.Ins.ret{Rt.L(3n)}, ls, Ow.state(Ls.own(own9), m2, r2, g2), Ss.Fix.fs(x)), Nt.Res.ret{st1, Ow.state(Ls.own(own9), m2, r2, g2)},
        Rk.run.store(p0, Rt.A(0n), 0n, Me9.Slot.exp(), Nt.Ins.ret{Rt.L(3n)}, ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), 0n, v, Ow.state(Ls.own(own9), m2, r2, g2), {==}, he, hs),
        Sr.run.ret(p0, Rt.L(3n), ls, Ow.state(Ls.own(own9), m2, r2, g2), Ss.Fix.fs(x), st1, RkQ.exp.loc(Ls.own(own9), Ss.Here{m2, r2, g2, new2, old2}, 3n, ls, st1, l3)))

def next.zero(+own9: Ls.Lane(), z: Maybe<&2, Gc.Tree>, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: List<&2, Nt.Wd>, +keep: Ow.Keeps(Ls.own(own9), m, new, old, n, new, old), h: DlN.Here.next(own9, Ss.Here{m, r, g, new, old}, z)) -> DlN.Here.next(own9, Ss.Here{n, r, g, new, old}, z):
  match z r:
    case Some{+t} Gc.Regs{_, _, _, _, _, _, _, +next}:
      Ow.keep(Ls.own(own9), t, m, new, old, n, new, old, keep, next, h)
    case None{} Gc.Regs{_, _, _, _, _, _, _, _}:
      Unit{}

def nil.goes(+own9: Ls.Lane(), +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +z: Maybe<&2, Gc.Tree>, +next: DlN.Here.next(own9, Ss.Here{m, r, g, new, old}, z), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Hp.Ex(Ss.Here, k => Gc.And({RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Nil.code(), Me9.Args(w, a, By.len(bs), st1, w4), Ss.Here{m, r, g, new, old}) == Nt.Res.ret{st1, SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}, Gc.And({Nt.State.read(SsQ.Here.state(Ls.own(own9), k)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ls.Here.live(own9, Ss.Fix{y, q, max, st, ps}, k), DlN.Here.next(own9, k, z))))):
  +end = Gc.Regs.end(r)
  +sw = {Nt.Wd.slot{Me9.At(bs, a), By.len(bs)} : Nt.Wd}
  +m2 = Nt.Wds.set(m, 0n, sw)
  +low = {(%free : Gc.Le(4n, _); Ls.low(own9, y, q, max, r, g, new, old, live)) : Gc.Le(4n, a)}
  +one = K.le.trans(1n, 4n, a, {==}, low)
  +f8 = at.fits(own9, bs, y, q, max, r, g, new, old, live, a, bound)
  +ee = Ls.end.low(own9, y, fine, q, max, r, g, new, old, live)
  +kp = Ls.zero(own9, y, q, max, r, g, new, old, live, m, sw, Me9.two.same(m, sw))
  +k = {Ss.Here{m2, r, g, new, old} : Ss.Here}
  (k, (nil.run(own9, Ss.Fix{y, q, max, st, ps}, n, Me9.Args(w, a, By.len(bs), st1, w4), Ss.Here{m, r, g, new, old}, k, sw, st1, slot.run(own9, bs, Ss.Here{m, r, g, new, old}, w, a, st1, w4, f8, len.fits(own9, bs, y, q, max, r, g, new, old, live, a, one, bound), at.exp(own9, bs, m, r, g, w, a, st1, w4)),
      Ls.store(own9, y, q, max, m, r, g, new, old, live, 0n, sw, M.lt.of(0n, end, K.le.trans(1n, 4n, end, {==}, ee)), {==}), {==}),
    (Db.read.all(m2, Hp.Eng.pages(g), end, Me9.At(bs, a), bs, Ls.end.eq(own9, y, q, max, r, g, new, old, live), M.get.same(m, 0n, sw), f8, Me9.at.bound(bs, a, end, bound), Me9.at.words(bs, m, sw, a, one, ws)),
      (Ls.live.in(own9, y, q, max, st, ps, m2, r, g, new, old, live, Ow.flats.next(Ls.own(own9), m, new, old, m2, new, old, max, kp, flats, Ah.flats.move(m, m2, max, Me9.two.same(m, sw), Ow.flats.arr(Ls.own(own9), m, max, flats)))), next.zero(own9, z, m, r, g, new, old, m2, kp, next)))))
