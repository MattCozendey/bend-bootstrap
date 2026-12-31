# done_grow.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../done_grow.bend as Me9
import ./sim_spec.bend as SsQ
import ./rt_fields.bend as RfQ
import ../../../Runtime/impl.bend as Rt
import ../sim_spec.bend as Ss
import ../done_put.bend as P
import ../../../Native/impl.bend as Nt
import ../../impl.bend as Sl
import ../sim_run.bend as Sr
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./last.bend as Ls
import ./rt_kit.bend as RkQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_ops.bend as O
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_good.bend as Sg
import ./own_done_put.bend as PN
import ./own_done_later.bend as DlN
import ../turn_bytes.bend as By
import ../../../../Shared/proofs/kit.bend as K
import ./last_grow.bend as Lg
import ../done_later.bend as Dl
import ../done_bytes.bend as Db
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../sim_rstart.bend as Rs
import ../../../Runtime/proofs/gc_mem.bend as M
import ../../../Runtime/proofs/gc_lin.bend as L

def then.yes(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, k: Ss.Here) -> {Me9.Then(x, p0, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Nt.Wd.num{0n}, SsQ.Here.state(Ls.own(own9), k)}) == RfQ.Runs(Ls.own(own9), x, p0, Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k) : Nt.Res}:
  match k:
    case Ss.Here{+m, +r, +g, _, _}:
      Sr.run.if(p0, False{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), {==})

def then.no(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, k: Ss.Here) -> {Me9.Then(x, p0, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Ls.own(own9), k)}) == Nt.Res.ret{Nt.Status.memory(), SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}:
  match k:
    case Ss.Here{+m, +r, +g, _, _}:
      +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.none{}])
      Equal.trans(Nt.Res, Nt.Ins.run(p0, Me9.Grown.code(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x)), Nt.Ins.run(p0, Rt.Ret(Nt.Status.memory()), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Status.memory(), Ow.state(Ls.own(own9), m, r, g)},
        Sr.run.if(p0, True{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), {==}),
        Sr.run.ret(p0, Rt.W(Nt.Status.memory()), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), Nt.Status.memory(), {==}))

def grow.none(+own9: Ls.Lane(), +x: Ss.Fix, +ls: List<&2, Nt.Wd>, h: Ss.Here) -> {RfQ.Runs(Ls.own(own9), x, 0n, Me9.Grow.ins(), ls, h) == Nt.Res.more{} : Nt.Res}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def grow.call(+own9: Ls.Lane(), +x: Ss.Fix, +p: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fits: {Nt.Nat.fits(1n+c) == True{} : Bool}) ->
  {RfQ.Runs(Ls.own(own9), x, 1n+p, Me9.Grow.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == Me9.Then(x, 1n+p, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ls.Ensure(Ls.own(own9), p, 1n+c, m, r, g, Ss.Fix.fs(x))) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr.run.call(p, Rt.Rt.ensure(), [Rt.Plus(Rt.L(8n), Rt.N(1n))], Me9.Grown.code(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), [Nt.Wd.adr{1n+c}], Ls.Ensure(Ls.own(own9), p, 1n+c, m, r, g, Ss.Fix.fs(x)),
    RkQ.exps.con(Ls.own(own9), Ss.Here{m, r, g, new, old}, Rt.Plus(Rt.L(8n), Rt.N(1n)), Nil{}, ls, Nt.Wd.adr{1n+c}, Nil{}, O.plus(c, 1n, fits), RkQ.exps.nil(Ls.own(own9), Ss.Here{m, r, g, new, old}, ls)), {==})

def exp.end(+own9: Ls.Lane(), +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Ow.state(Ls.own(own9), m, r, g), Rt.Reg(Nt.Reg.end()), ls) == Some{Nt.Wd.adr{Gc.Regs.end(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def room.no(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ge: Gc.Le(Gc.Regs.end(r), c)) ->
  {RfQ.Runs(Ls.own(own9), x, p0, Me9.Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == RfQ.Runs(Ls.own(own9), x, p0, Me9.Grow.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr.run.if(p0, False{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Me9.Grow.ins(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x),
    RkQ.test.two(Ls.own(own9), Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls, Nt.Wd.adr{c}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{False{}}, {==}, exp.end(own9, m, r, g, ls), O.lt.no(c, Gc.Regs.end(r), ge)))

def room.yes(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +lt: Gc.Le(1n+c, Gc.Regs.end(r))) ->
  {RfQ.Runs(Ls.own(own9), x, p0, Me9.Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == RfQ.Runs(Ls.own(own9), x, p0, Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr.run.if(p0, True{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Me9.Grow.ins(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x),
    RkQ.test.two(Ls.own(own9), Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls, Nt.Wd.adr{c}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{True{}}, {==}, exp.end(own9, m, r, g, ls), O.lt.yes(c, Gc.Regs.end(r), lt)))

def put.let(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +h: Ss.Here, +fits: {Nt.Nat.fits(1n+P.To(n, a)) == True{} : Bool}) -> {RfQ.Runs(Ls.own(own9), x, p0, Me9.Put.code(), P.Args(w, a, n, st1, w4, w5, w6, b, Nil{}), h) == RfQ.Runs(Ls.own(own9), x, p0, Me9.Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(n, a)}]), h) : Nt.Res}:
  +c = P.To(n, a)
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, Nil{})
  Sr.run.let(p0, Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Me9.Room.ins(), ls, SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x), Nt.Wd.adr{c},
    RkQ.exp.op(Ls.own(own9), h, Nt.Op.at{}, Rt.L(1n), Rt.L(2n), ls, Nt.Wd.adr{a}, Nt.Wd.num{n}, Some{Nt.Wd.adr{c}}, RkQ.exp.loc(Ls.own(own9), h, 1n, ls, Nt.Wd.adr{a}, {==}), RkQ.exp.loc(Ls.own(own9), h, 2n, ls, Nt.Wd.num{n}, {==}), Me9.at.op(a, n, Sg.fits.less(c, 1n+c, Sg.le.one(c), fits))))

def Puts(+own9: Ls.Lane(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), +n: Nat, +w6: Nt.Wd, +st1: Nt.Wd, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(2n, Gc.Steps(Ss.Fix.max(x))), n, r0), Gc.Alt(Ls.Full(Ss.Fix.q(x), r0), PN.Done(own9, x, h, a, bs, b, n, w6, st1, r0)))

def done.later(+own9: Ls.Lane(), -x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), -n: Nat, -w6: Nt.Wd, -st1: Nt.Wd, -r0: Nt.Res, +later: DlN.Later(own9, h, i), d: PN.Done(own9, x, i, a, bs, b, n, w6, st1, r0)) -> PN.Done(own9, x, h, a, bs, b, n, w6, st1, r0):
  match d:
    case Tuple{+k, Tuple{e, Tuple{live, Tuple{+two, bytes}}}}:
      (k, (e, (live, (DlN.later.trans(own9, h, i, k, later, two), bytes))))

def ended.later(+own9: Ls.Lane(), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +end: Nat, +i: Hp.Eng) -> DlN.Later(own9, Ss.Here{m, r, g, new, old}, Ss.Here{m, Hp.Regs.ended(r, end), i, new, old}):
  (m, (end, (i, ({==}, Ow.keeps.refl(Ls.own(own9), m, new, old)))))

def yes.puts(+own9: Ls.Lane(), +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +n: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +r1: Nt.Res, e: {r1 == Nt.Res.ret{Nt.Wd.num{0n}, SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}, later: DlN.Later(own9, h, k),
  d: PN.Done(own9, x, k, a, bs, b, n, w6, st1, RfQ.Runs(Ls.own(own9), x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k))) -> Puts(own9, x, h, a, bs, b, n, w6, st1, Me9.Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), r1)):
  +ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  +r2 = RfQ.Runs(Ls.own(own9), x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k)
  %Equal.sym(Nt.Res, r1, Nt.Res.ret{Nt.Wd.num{0n}, SsQ.Here.state(Ls.own(own9), k)}, e) : Puts(own9, x, h, a, bs, b, n, w6, st1, Me9.Then(x, n, ls, _))
  %Equal.sym(Nt.Res, Me9.Then(x, n, ls, Nt.Res.ret{Nt.Wd.num{0n}, SsQ.Here.state(Ls.own(own9), k)}), r2, then.yes(own9, x, n, w, a, By.len(bs), st1, w4, w5, w6, b, c, k)) : Puts(own9, x, h, a, bs, b, n, w6, st1, _)
  Inr{Inr{done.later(own9, x, h, k, a, bs, b, n, w6, st1, r2, later, d)}}

def grown.any(+own9: Ls.Lane(), ok: Bool, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +n: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +end: Nat, alt: Lg.Reached(Ss.Fix.q(x), ok, 1n+c, end), later: DlN.Later(own9, h, k),
  yes: @le: Gc.Le(1n+c, end) -> PN.Done(own9, x, k, a, bs, b, n, w6, st1, RfQ.Runs(Ls.own(own9), x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k))) -> Puts(own9, x, h, a, bs, b, n, w6, st1, Me9.Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), SsQ.Here.state(Ls.own(own9), k)})):
  match ok alt:
    case True{} Inl{Tuple{_, le}}:
      yes.puts(own9, x, h, k, n, a, bs, w, st1, w4, w5, w6, b, c, Nt.Res.ret{Nt.Wd.num{0n}, SsQ.Here.state(Ls.own(own9), k)}, {==}, later, yes(le))
    case True{} Inr{Tuple{e, _}}:
      K.ft(Puts(own9, x, h, a, bs, b, n, w6, st1, Me9.Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, True{}, Nt.Wd.num{0n}, Nt.Wd.none{}), SsQ.Here.state(Ls.own(own9), k)})), e)
    case False{} Inl{Tuple{e, _}}:
      K.ff(Puts(own9, x, h, a, bs, b, n, w6, st1, Me9.Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, False{}, Nt.Wd.num{0n}, Nt.Wd.none{}), SsQ.Here.state(Ls.own(own9), k)})), e)
    case False{} Inr{Tuple{_, no}}:
      Inr{Inl{((SsQ.Here.state(Ls.own(own9), k), then.no(own9, x, n, w, a, By.len(bs), st1, w4, w5, w6, b, c, k)), no)}}

def grown.goes(+own9: Ls.Lane(), +ok: Bool, +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng, +live2: Ls.Live(own9, y, q, max, Hp.Regs.ended(r, end), i, new, old),
  alt: Lg.Reached(q, ok, 1n+P.To(By.len(bs), a), end), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Me9.Then(Ss.Fix{y, q, max, st, ps}, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ow.state(Ls.own(own9), m, Hp.Regs.ended(r, end), i)})):
  +r2 = Hp.Regs.ended(r, end)
  +k = {Ss.Here{m, r2, i, new, old} : Ss.Here}
  +same = {{==} : {SsQ.Here.state(Ls.own(own9), k) == Ow.state(Ls.own(own9), m, r2, i) : Nt.State}}
  %same : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Me9.Then(Ss.Fix{y, q, max, st, ps}, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), _}))
  grown.any(own9, ok, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, k, n, a, bs, w, st1, w4, w5, w6, b, P.To(By.len(bs), a), end, alt, ended.later(own9, m, r, g, new, old, end, i),
    le => PN.put.done(own9, n, y, fine, q, max, st, ps, m, r2, i, new, old, live2, flats, a, Equal.trans(Nat, Ls.Free(own9, r2, y), Ls.Free(own9, r, y), a, Ls.ended.free(own9, r, y, end), free), bs, ws,
      (%Equal.sym(Nat, Gc.Regs.end(r2), end, Dl.ended.end(r, end)) : Gc.Le(1n+P.To(By.len(bs), a), _); le), w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.num{0n}], Db.put.byte(bs, b, m, a, ws)))

def grow.end(+own9: Ls.Lane(), +ok: Bool, +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng,
  facts: Gc.And(Ls.Live(own9, y, q, max, Hp.Regs.ended(r, end), i, new, old), Lg.Reached(q, ok, 1n+P.To(By.len(bs), a), end)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n),
  +r1: Nt.Res, any: Me9.Grown(max, p, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ow.state(Ls.own(own9), m, Hp.Regs.ended(r, end), i)})) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Me9.Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), r1)):
  match facts any:
    case Tuple{+live2, alt} Inl{e}:
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ow.state(Ls.own(own9), m, Hp.Regs.ended(r, end), i)}, e) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Me9.Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      grown.goes(own9, ok, 1n+p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, end, i, live2, alt, w, st1, w4, w5, w6, b)
    case Tuple{_, _} Inr{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Me9.Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      Inl{({==}, lt)}

def grow.split(+own9: Ls.Lane(), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), s: Lg.Grows(own9, y, q, max, m, r, g, new, old, 1n+P.To(By.len(bs), a), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Me9.Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ls.Ensure(Ls.own(own9), p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))):
  match s:
    case Tuple{+i, Tuple{+ok, Tuple{+end, Tuple{facts, runs}}}}:
      grow.end(own9, ok, p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, end, i, facts, w, st1, w4, w5, w6, b, Ls.Ensure(Ls.own(own9), p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
        runs(p))

# the end of the memory for one byte more
def to.le(+n: Nat, +a: Nat) -> Gc.Le(1n+P.To(n, a), Nat.add(1n+n, a)):
  %Equal.sym(Nat, 1n+P.To(n, a), Nat.add(Nt.Byte.words(1n+n), a), Db.place.next(n, a)) : Gc.Le(_, Nat.add(1n+n, a))
  L.le.right(Nt.Byte.words(1n+n), 1n+n, a, Me9.words.le(1n+n))

def grow.goes(+own9: Ls.Lane(), n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +need: Ls.Need.of(y, q, max, a, 1n+By.len(bs)), +fits: {Nt.Nat.fits(1n+P.To(By.len(bs), a)) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})):
  match n:
    case 0n:
      Inl{(grow.none(own9, Ss.Fix{y, q, max, st, ps}, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), {==})}
    case 1n+(+p):
      %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, 1n+p, Me9.Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Me9.Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ls.Ensure(Ls.own(own9), p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), grow.call(own9, Ss.Fix{y, q, max, st, ps}, p, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, fits)) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, _)
      grow.split(own9, p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, w, st1, w4, w5, w6, b,
        Lg.grows(own9, y, fine, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rs.linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, 1n+P.To(By.len(bs), a), Ls.need.room(y, q, max, a, 1n+By.len(bs), 1n+P.To(By.len(bs), a), to.le(By.len(bs), a), need)))

def room.goes(+own9: Ls.Lane(), +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +need: Ls.Need.of(y, q, max, a, 1n+By.len(bs)), +fits: {Nt.Nat.fits(1n+P.To(By.len(bs), a)) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), o: Gc.Alt(Gc.Le(Gc.Regs.end(r), P.To(By.len(bs), a)), Gc.Le(1n+P.To(By.len(bs), a), Gc.Regs.end(r)))) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})):
  match o:
    case Inl{+ge}:
      %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), room.no(own9, Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, ge)) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
      grow.goes(own9, n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, need, fits, w, st1, w4, w5, w6, b)
    case Inr{+lt}:
      %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), room.yes(own9, Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, lt)) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
      Inr{Inr{PN.put.done(own9, n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, lt, w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}], Db.put.byte(bs, b, m, a, ws))}}

def put.goes(+own9: Ls.Lane(), +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +need: Ls.Need.of(y, q, max, a, 1n+By.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old})):
  +two = P.to.near(bs, a, Gc.Regs.end(r), (%free : Gc.Le(_, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))); Ls.two(own9, y, q, max, r, g, new, old, live)), bound)
  +fits = PN.to.fits(own9, y, q, max, r, g, new, old, live, P.To(By.len(bs), a), two)
  %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old}), RfQ.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), put.let(own9, Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, Ss.Here{m, r, g, new, old}, fits)) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
  room.goes(own9, n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, need, fits, w, st1, w4, w5, w6, b, M.le.or(Gc.Regs.end(r), P.To(By.len(bs), a)))
