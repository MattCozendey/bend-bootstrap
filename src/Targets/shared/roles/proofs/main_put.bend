# Writing a byte, in a main
# =========================
#
# done_put.bend for the functions gs of a main. The words l stay too

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/done_put.bend as Own
import ./closed.bend as Cl
import ./any/sim_spec.bend as Ss9
import ./main_run.bend as Mr

# the next round, which takes one step for the call
def Round(+gs: Cl.Funs(), +x: Ss.Fix, n: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Nt.Res:
  match n:
    case 0n:
      Nt.Res.more{}
    case 1n+(+p):
      Ss9.Helper.run(gs, x, p, Rt.Rt.output(), ws, h)

def go.run(+gs: Cl.Funs(), p0: Nat, +x: Ss.Fix, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>, h: Ss.Here, +fits: {Nt.Nat.fits(1n+n) == True{} : Bool}) ->
  {Mr.Runs(gs, p0, Own.Go.ins(), Own.Args(w, a, n, st1, w4, w5, w6, b, tl), h) == Round(gs, x, p0, Own.Next(w6, a, 1n+n, st1), h) : Nt.Res}:
  match p0 h:
    case 0n Ss.Here{_, _, _, _, _}:
      {==}
    case 1n+(+p) Ss.Here{+m, +r, +g, _, _}:
      Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.output()}, Own.Go.exps(), Own.Args(w, a, n, st1, w4, w5, w6, b, tl), Hp.State.of(m, r, g), gs, Own.Next(w6, a, 1n+n, st1), Own.exps.next(w, a, n, st1, w4, w5, w6, b, tl, m, r, g, fits))

# The write
# ---------

def put.run(+gs: Cl.Funs(), p0: Nat, +x: Ss.Fix, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>, h: Ss.Here, +k: Ss.Here, e: {Nt.State.put(Ss.Here.state(h), Nt.Place.of(n, a), b) == Some{Ss.Here.state(k)} : Maybe<&2, Nt.State>}) ->
  {Mr.Runs(gs, p0, Rt.Output.put(), Own.Args(w, a, n, st1, w4, w5, w6, b, tl), h) == Mr.Runs(gs, p0, Own.Go.ins(), Own.Args(w, a, n, st1, w4, w5, w6, b, tl), k) : Nt.Res}:
  match p0 h:
    case 0n Ss.Here{+m, +r, +g, _, _}:
      Own.res.state(Nt.State.put(Hp.State.of(m, r, g), Nt.Place.of(n, a), b), Ss.Here.state(k), s2 => Nt.Ins.run(0n, Own.Go.ins(), Own.Args(w, a, n, st1, w4, w5, w6, b, tl), s2, gs), e)
    case 1n+(+p) Ss.Here{+m, +r, +g, _, _}:
      Own.res.state(Nt.State.put(Hp.State.of(m, r, g), Nt.Place.of(n, a), b), Ss.Here.state(k), s2 => Nt.Ins.run(1n+p, Own.Go.ins(), Own.Args(w, a, n, st1, w4, w5, w6, b, tl), s2, gs), e)

# after the byte b comes the next round, in the heap k
def Done(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +l: Mr.Lw, +bs: List<&2, Word(8n)>, +b: Word(8n), +n: Nat, +w6: Nt.Wd, +st1: Nt.Wd, +r0: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => Gc.And({r0 == Round(gs, x, n, Own.Next(w6, a, 1n+By.len(bs), st1), k) : Nt.Res}, Gc.And(Ss.Here.live(x, k), Gc.And(Mr.Later(h, k, l), Dl.Here.bytes(k, a, Db.snoc(bs, b))))))

def put.done(+gs: Cl.Funs(), +p0: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +l: Mr.Lw, +un: Mr.Under(l, a), +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +lt: Gc.Le(1n+Own.To(By.len(bs), a), Gc.Regs.end(r)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>,
  put: Db.Put(Nt.Place.of(By.len(bs), a), b, m, Db.snoc(bs, b), a)) -> Done(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, l, bs, b, p0, w6, st1, Mr.Runs(gs, p0, Rt.Output.put(), Own.Args(w, a, By.len(bs), st1, w4, w5, w6, b, tl), Ss.Here{m, r, g, new, old})):
  match put:
    case Tuple{+v, Tuple{+raw, words}}:
      +n = By.len(bs)
      +c = Own.To(n, a)
      +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
      +from = {(%Equal.sym(Nat, Hp.Regs.free(y, r), a, free) : Gc.Le(_, c); Db.place.low(n, a)) : Gc.Le(Hp.Regs.free(y, r), c)}
      +low = {L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), Hp.apart.free(y, fine, r, new, old, fit, a, 1n, (%Equal.sym(Nat, Hp.Regs.free(y, r), a, free) : Gc.Le(_, a); K.le.refl(a)))) : Gc.Le(4n, a)}
      +ap = Hp.apart.free(y, fine, r, new, old, fit, c, 1n, from)
      +c4 = {L.fst(Gc.Le(4n, c), Gc.And(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n)), ap) : Gc.Le(4n, c)}
      +ab = L.snd(Gc.Le(4n, c), Gc.And(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n)), ap)
      +n2 = Nt.Wds.set(m, c, v)
      +fits = Own.count.fits(y, q, max, r, g, new, old, live, n, a, K.le.trans(1n, 4n, a, {==}, low), lt)
      +k = {Ss.Here{n2, r, g, new, old} : Ss.Here}
      (k, (Equal.trans(Nt.Res, Mr.Runs(gs, p0, Rt.Output.put(), Own.Args(w, a, By.len(bs), st1, w4, w5, w6, b, tl), Ss.Here{m, r, g, new, old}), Mr.Runs(gs, p0, Own.Go.ins(), Own.Args(w, a, By.len(bs), st1, w4, w5, w6, b, tl), k), Round(gs, Ss.Fix{y, q, max, st, ps}, p0, Own.Next(w6, a, 1n+By.len(bs), st1), k),
          put.run(gs, p0, Ss.Fix{y, q, max, st, ps}, w, a, By.len(bs), st1, w4, w5, w6, b, tl, Ss.Here{m, r, g, new, old}, k, Own.put.state(Nt.Place.of(n, a), y, q, max, r, g, new, old, live, m, b, v, raw, lt, c4)),
          go.run(gs, p0, Ss.Fix{y, q, max, st, ps}, w, a, By.len(bs), st1, w4, w5, w6, b, tl, k, fits)),
        (Sh.live.in(y, q, max, st, ps, n2, r, g, new, old, live, Ah.flats.put([v], m, c, max, c4, flats)), (((n2, (Gc.Regs.end(r), (g, (Equal.cong(Gc.Regs, Ss.Here, s => Ss.Here{n2, s, g, new, old}, r, Hp.Regs.ended(r, Gc.Regs.end(r)), Dl.ended.self(r)),
          Ah.put(m, new, old, [v], c, L.fst(Gc.Le(4n, c), Gc.And(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n)), ap), L.fst(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n), ab), L.snd(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n), ab)))))), Mr.set.words(l, m, r, g, new, old, a, c, v, un, Db.place.low(n, a))),
          (words, Own.bound.snoc(bs, b, a, Gc.Regs.end(r), (%Db.place.next(n, a) : Gc.Le(_, Gc.Regs.end(r)); lt)))))))
