# own_done_slot.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../../Compiler/Select/proofs/done_slot.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../seen/own_rt_kit.bend as RkQ0
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../seen/own_rt_fields.bend as RfQ0
import ../seen/plain_rt_kit.bend as Rk0
import ../seen/plain_sim_run.bend as Sr0
import ../../../../../Compiler/Select/proofs/own/own_done_slot.bend as Me0
import ./own_last.bend as Ls0
import ./plain_done_bytes.bend as Db0
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../../Compiler/Select/proofs/own/own_done_later.bend as DlN
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M

def at.exp(+own9: Ls.Lane(), bs: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, +a: Nat, +st1: Nt.Wd, +w4: Nt.Wd) ->
  {Gv9.State.exp(Ls.own(own9), Ow.state(Ls.own(own9), m, r, g), Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Me9.Args(w, a, By.len(bs), st1, w4)) == Some{Nt.Wd.adr{Me9.At(bs, a)}} : Maybe<&2, Nt.Wd>}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def slot.run(+own9: Ls.Lane(), +bs: List<&2, Word(8n)>, +h: Ss.Here, +w: Nt.Wd, +a: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +f8: {Nt.Nat.fits8(Me9.At(bs, a)) == True{} : Bool}, +f: {Nt.Nat.fits(By.len(bs)) == True{} : Bool},
  +at: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), h), Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Me9.Args(w, a, By.len(bs), st1, w4)) == Some{Nt.Wd.adr{Me9.At(bs, a)}} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), h), Me9.Slot.exp(), Me9.Args(w, a, By.len(bs), st1, w4)) == Some{Nt.Wd.slot{Me9.At(bs, a), By.len(bs)}} : Maybe<&2, Nt.Wd>}:
  RkQ0.exp.op(Ls.own(own9), h, Nt.Op.slot{}, Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), Rt.A(0n), Rt.L(1n)}, Rt.L(2n), Me9.Args(w, a, By.len(bs), st1, w4), Nt.Wd.adr{Me9.At(bs, a)}, Nt.Wd.num{By.len(bs)}, Some{Nt.Wd.slot{Me9.At(bs, a), By.len(bs)}},
    at, RkQ0.exp.loc(Ls.own(own9), h, 2n, Me9.Args(w, a, By.len(bs), st1, w4), Nt.Wd.num{By.len(bs)}, {==}), Me9.slot.op(Me9.At(bs, a), By.len(bs), f8, f))

def nil.run(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +ls: List<&2, Nt.Wd>, h: Ss.Here, k: Ss.Here, +v: Nt.Wd, +st1: Nt.Wd, he: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), h), Me9.Slot.exp(), ls) == Some{v} : Maybe<&2, Nt.Wd>}, hs: {Gv9.State.store(Ls.own(own9), SsQ.Here.state(Ls.own(own9), h), 0n, v) == Some{SsQ.Here.state(Ls.own(own9), k)} : Maybe<&2, Nt.State>},
  l3: {Nt.Wds.get(ls, 3n) == Some{st1} : Maybe<&2, Nt.Wd>}) -> {RfQ0.Runs(Ls.own(own9), x, p0, Me9.Nil.code(), ls, h) == Nt.Res.ret{st1, SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}:
  match h k:
    case Ss.Here{+m, +r, +g, _, _} Ss.Here{+m2, +r2, +g2, +new2, +old2}:
      Equal.trans(Nt.Res, Gv9.Ins.run(Ls.own(own9), p0, Me9.Nil.code(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x)), Gv9.Ins.run(Ls.own(own9), p0, Nt.Ins.ret{Rt.L(3n)}, ls, Ow.state(Ls.own(own9), m2, r2, g2), Ss.Fix.fs(x)), Nt.Res.ret{st1, Ow.state(Ls.own(own9), m2, r2, g2)},
        Rk0.run.store(Ls.own(own9), p0, Rt.A(0n), 0n, Me9.Slot.exp(), Nt.Ins.ret{Rt.L(3n)}, ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), 0n, v, Ow.state(Ls.own(own9), m2, r2, g2), {==}, he, hs),
        Sr0.run.ret(Ls.own(own9), p0, Rt.L(3n), ls, Ow.state(Ls.own(own9), m2, r2, g2), Ss.Fix.fs(x), st1, RkQ0.exp.loc(Ls.own(own9), Ss.Here{m2, r2, g2, new2, old2}, 3n, ls, st1, l3)))

def nil.goes(+own9: Ls.Lane(), +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +z: Maybe<&2, Gc.Tree>, +next: DlN.Here.next(own9, Ss.Here{m, r, g, new, old}, z), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Hp.Ex(Ss.Here, k => Gc.And({RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Nil.code(), Me9.Args(w, a, By.len(bs), st1, w4), Ss.Here{m, r, g, new, old}) == Nt.Res.ret{st1, SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}, Gc.And({Nt.State.read(SsQ.Here.state(Ls.own(own9), k)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ls.Here.live(own9, Ss.Fix{y, q, max, st, ps}, k), DlN.Here.next(own9, k, z))))):
  +end = Gc.Regs.end(r)
  +sw = {Nt.Wd.slot{Me9.At(bs, a), By.len(bs)} : Nt.Wd}
  +m2 = Nt.Wds.set(m, 0n, sw)
  +low = {(%free : Gc.Le(4n, _); Ls.low(own9, y, q, max, r, g, new, old, live)) : Gc.Le(4n, a)}
  +one = K.le.trans(1n, 4n, a, {==}, low)
  +f8 = Me0.at.fits(own9, bs, y, q, max, r, g, new, old, live, a, bound)
  +ee = Ls.end.low(own9, y, fine, q, max, r, g, new, old, live)
  +kp = Ls.zero(own9, y, q, max, r, g, new, old, live, m, sw, Me9.two.same(m, sw))
  +k = {Ss.Here{m2, r, g, new, old} : Ss.Here}
  (k, (nil.run(own9, Ss.Fix{y, q, max, st, ps}, n, Me9.Args(w, a, By.len(bs), st1, w4), Ss.Here{m, r, g, new, old}, k, sw, st1, slot.run(own9, bs, Ss.Here{m, r, g, new, old}, w, a, st1, w4, f8, Me0.len.fits(own9, bs, y, q, max, r, g, new, old, live, a, one, bound), at.exp(own9, bs, m, r, g, w, a, st1, w4)),
      Ls0.store(own9, y, q, max, m, r, g, new, old, live, 0n, sw, M.lt.of(0n, end, K.le.trans(1n, 4n, end, {==}, ee)), {==}), {==}),
    (Db0.read.all(Ls.own(own9), m2, Hp.Eng.pages(g), end, Me9.At(bs, a), bs, Ls.end.eq(own9, y, q, max, r, g, new, old, live), M.get.same(m, 0n, sw), f8, Me9.at.bound(bs, a, end, bound), Me9.at.words(bs, m, sw, a, one, ws)),
      (Ls.live.in(own9, y, q, max, st, ps, m2, r, g, new, old, live, Ow.flats.next(Ls.own(own9), m, new, old, m2, new, old, max, kp, flats, Ah.flats.move(m, m2, max, Me9.two.same(m, sw), Ow.flats.arr(Ls.own(own9), m, max, flats)))), Me0.next.zero(own9, z, m, r, g, new, old, m2, kp, next)))))
