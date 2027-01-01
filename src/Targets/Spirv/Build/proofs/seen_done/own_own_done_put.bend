# own_done_put.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../seen/own_sim_spec.bend as SsQ0
import ../../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/done_put.bend as Me9
import ../seen/own_rt_fields.bend as RfQ0
import ../seen/plain_sim_run.bend as Sr0
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_last.bend as Ls0
import ../../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../../Compiler/Select/proofs/own/own_done_later.bend as DlN
import ../../../../../Compiler/Select/proofs/own/own_done_put.bend as Me0
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Shared/proofs/kit.bend as K

def Round(+own9: Ls.Lane(), +x: Ss.Fix, n: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Nt.Res:
  match n:
    case 0n:
      Nt.Res.more{}
    case 1n+(+p):
      SsQ0.Helper.run(Ls.own(own9), x, p, Rt.Rt.output(), ws, h)

def exps.next(+own9: Ls.Lane(), +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, fits: {Nt.Nat.fits(1n+n) == True{} : Bool}) ->
  {Gv9.State.exps(Ls.own(own9), Ow.state(Ls.own(own9), m, r, g), Me9.Go.exps(), Me9.Args(w, a, n, st1, w4, w5, w6, b, tl)) == Some{Me9.Next(w6, a, 1n+n, st1)} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Bool, Nt.Nat.fits(1n+n), True{}, fits) : {Nt.Wds.cons(Some{w6}, Nt.Wds.cons(Some{Nt.Wd.adr{a}}, Nt.Wds.cons(Nt.Op.fit(_, Nt.Wd.num{1n+n}), Nt.Wds.cons(Some{st1}, Some{Nil{}})))) == Some{Me9.Next(w6, a, 1n+n, st1)} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def go.run(+own9: Ls.Lane(), p0: Nat, +x: Ss.Fix, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>, h: Ss.Here, +fits: {Nt.Nat.fits(1n+n) == True{} : Bool}) ->
  {RfQ0.Runs(Ls.own(own9), x, p0, Me9.Go.ins(), Me9.Args(w, a, n, st1, w4, w5, w6, b, tl), h) == Round(own9, x, p0, Me9.Next(w6, a, 1n+n, st1), h) : Nt.Res}:
  match p0 h:
    case 0n Ss.Here{_, _, _, _, _}:
      {==}
    case 1n+(+p) Ss.Here{+m, +r, +g, _, _}:
      Sr0.run.jump(Ls.own(own9), p, Nt.Fn.rt{Rt.Rt.output()}, Me9.Go.exps(), Me9.Args(w, a, n, st1, w4, w5, w6, b, tl), Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), Me9.Next(w6, a, 1n+n, st1), exps.next(own9, w, a, n, st1, w4, w5, w6, b, tl, m, r, g, fits))

def put.run(+own9: Ls.Lane(), p0: Nat, +x: Ss.Fix, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>, h: Ss.Here, +k: Ss.Here, e: {Gv9.State.put(Ls.own(own9), SsQ.Here.state(Ls.own(own9), h), Nt.Place.of(n, a), b) == Some{SsQ.Here.state(Ls.own(own9), k)} : Maybe<&2, Nt.State>}) ->
  {RfQ0.Runs(Ls.own(own9), x, p0, Rt.Output.put(), Me9.Args(w, a, n, st1, w4, w5, w6, b, tl), h) == RfQ0.Runs(Ls.own(own9), x, p0, Me9.Go.ins(), Me9.Args(w, a, n, st1, w4, w5, w6, b, tl), k) : Nt.Res}:
  match p0 h:
    case 0n Ss.Here{+m, +r, +g, _, _}:
      Me9.res.state(Gv9.State.put(Ls.own(own9), Ow.state(Ls.own(own9), m, r, g), Nt.Place.of(n, a), b), SsQ.Here.state(Ls.own(own9), k), s2 => Gv9.Ins.run(Ls.own(own9), 0n, Me9.Go.ins(), Me9.Args(w, a, n, st1, w4, w5, w6, b, tl), s2, Ss.Fix.fs(x)), e)
    case 1n+(+p) Ss.Here{+m, +r, +g, _, _}:
      Me9.res.state(Gv9.State.put(Ls.own(own9), Ow.state(Ls.own(own9), m, r, g), Nt.Place.of(n, a), b), SsQ.Here.state(Ls.own(own9), k), s2 => Gv9.Ins.run(Ls.own(own9), 1n+p, Me9.Go.ins(), Me9.Args(w, a, n, st1, w4, w5, w6, b, tl), s2, Ss.Fix.fs(x)), e)

def put.state(+own9: Ls.Lane(), p: Nt.Place, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +m: List<&2, Nt.Wd>, +b: Word(8n), +v: Nt.Wd, raw: {Nt.Raw.put(Db.Place.i(p), Nt.Mem.get(m, Db.Place.a(p)), b) == Some{v} : Maybe<&2, Nt.Wd>}, +lt: Gc.Le(1n+Db.Place.a(p), Gc.Regs.end(r)), +low: Gc.Le(4n, Db.Place.a(p))) ->
  {Gv9.State.put(Ls.own(own9), Ow.state(Ls.own(own9), m, r, g), p, b) == Some{Ow.state(Ls.own(own9), Nt.Wds.set(m, Db.Place.a(p), v), r, g)} : Maybe<&2, Nt.State>}:
  match p:
    case Nt.Place{+c, +i}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Raw.put(i, Nt.Mem.get(m, c), b), Some{v}, raw) : {Gv9.State.put.of(Ls.own(own9), _, Ow.state(Ls.own(own9), m, r, g), c) == Some{Ow.state(Ls.own(own9), Nt.Wds.set(m, c, v), r, g)} : Maybe<&2, Nt.State>}
      Ls0.store(own9, y, q, max, m, r, g, new, old, live, c, v, M.lt.of(c, Gc.Regs.end(r), lt), Rk.not.flat(c, low))

def Done(+own9: Ls.Lane(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), +n: Nat, +w6: Nt.Wd, +st1: Nt.Wd, +r0: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => Gc.And({r0 == Round(own9, x, n, Me9.Next(w6, a, 1n+By.len(bs), st1), k) : Nt.Res}, Gc.And(Ls.Here.live(own9, x, k), Gc.And(DlN.Later(own9, h, k), Dl.Here.bytes(k, a, Db.snoc(bs, b))))))

def put.done(+own9: Ls.Lane(), +p0: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +lt: Gc.Le(1n+Me9.To(By.len(bs), a), Gc.Regs.end(r)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>,
  put: Db.Put(Nt.Place.of(By.len(bs), a), b, m, Db.snoc(bs, b), a)) -> Done(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, p0, w6, st1, RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, p0, Rt.Output.put(), Me9.Args(w, a, By.len(bs), st1, w4, w5, w6, b, tl), Ss.Here{m, r, g, new, old})):
  match put:
    case Tuple{+v, Tuple{+raw, words}}:
      +n = By.len(bs)
      +c = Me9.To(n, a)
      +from = {(%Equal.sym(Nat, Ls.Free(own9, r, y), a, free) : Gc.Le(_, c); Db.place.low(n, a)) : Gc.Le(Ls.Free(own9, r, y), c)}
      +low = {(%free : Gc.Le(4n, _); Ls.low(own9, y, q, max, r, g, new, old, live)) : Gc.Le(4n, a)}
      +c4 = {K.le.trans(4n, a, c, low, Db.place.low(n, a)) : Gc.Le(4n, c)}
      +kp = Ls.put(own9, y, q, max, r, g, new, old, live, m, v, c, from, lt)
      +n2 = Nt.Wds.set(m, c, v)
      +fits = Me0.count.fits(own9, y, q, max, r, g, new, old, live, n, a, K.le.trans(1n, 4n, a, {==}, low), lt)
      +k = {Ss.Here{n2, r, g, new, old} : Ss.Here}
      (k, (Equal.trans(Nt.Res, RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, p0, Rt.Output.put(), Me9.Args(w, a, By.len(bs), st1, w4, w5, w6, b, tl), Ss.Here{m, r, g, new, old}), RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, p0, Me9.Go.ins(), Me9.Args(w, a, By.len(bs), st1, w4, w5, w6, b, tl), k), Round(own9, Ss.Fix{y, q, max, st, ps}, p0, Me9.Next(w6, a, 1n+By.len(bs), st1), k),
          put.run(own9, p0, Ss.Fix{y, q, max, st, ps}, w, a, By.len(bs), st1, w4, w5, w6, b, tl, Ss.Here{m, r, g, new, old}, k, put.state(own9, Nt.Place.of(n, a), y, q, max, r, g, new, old, live, m, b, v, raw, lt, c4)),
          go.run(own9, p0, Ss.Fix{y, q, max, st, ps}, w, a, By.len(bs), st1, w4, w5, w6, b, tl, k, fits)),
        (Ls.live.in(own9, y, q, max, st, ps, n2, r, g, new, old, live, Ow.flats.next(Ls.own(own9), m, new, old, n2, new, old, max, kp, flats, Ah.flats.put([v], m, c, max, c4, Ow.flats.arr(Ls.own(own9), m, max, flats)))), ((n2, (Gc.Regs.end(r), (g, (Equal.cong(Gc.Regs, Ss.Here, s => Ss.Here{n2, s, g, new, old}, r, Hp.Regs.ended(r, Gc.Regs.end(r)), Dl.ended.self(r)),
          kp)))),
          (words, Me9.bound.snoc(bs, b, a, Gc.Regs.end(r), (%Db.place.next(n, a) : Gc.Le(_, Gc.Regs.end(r)); lt)))))))
