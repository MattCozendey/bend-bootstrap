# own_done_grow.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ./plain_done_grow.bend as Me90
import ../seen/own_rt_fields.bend as RfQ0
import ../seen/plain_sim_run.bend as Sr0
import ../../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/done_put.bend as P
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/done_grow.bend as Me9
import ./own_last.bend as Ls0
import ../seen/own_rt_kit.bend as RkQ0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ./own_own_done_put.bend as PN0
import ../../../../../Compiler/Select/proofs/own/own_done_later.bend as DlN
import ../../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/own/last_grow.bend as Lg
import ../../../../../Compiler/Select/proofs/own/own_done_grow.bend as Me0
import ../../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ./own_last_grow.bend as Lg0
import ../../../../../Compiler/Select/proofs/sim_rstart.bend as Rs
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Select/proofs/own/own_done_put.bend as PN

def then.yes(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, k: Ss.Here) -> {Me90.Then(Ls.own(own9), x, p0, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Nt.Wd.num{0n}, SsQ.Here.state(Ls.own(own9), k)}) == RfQ0.Runs(Ls.own(own9), x, p0, Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k) : Nt.Res}:
  match k:
    case Ss.Here{+m, +r, +g, _, _}:
      Sr0.run.if(Ls.own(own9), p0, False{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), {==})

def then.no(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, k: Ss.Here) -> {Me90.Then(Ls.own(own9), x, p0, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Ls.own(own9), k)}) == Nt.Res.ret{Nt.Status.memory(), SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}:
  match k:
    case Ss.Here{+m, +r, +g, _, _}:
      +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.none{}])
      Equal.trans(Nt.Res, Gv9.Ins.run(Ls.own(own9), p0, Me9.Grown.code(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x)), Gv9.Ins.run(Ls.own(own9), p0, Rt.Ret(Nt.Status.memory()), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Status.memory(), Ow.state(Ls.own(own9), m, r, g)},
        Sr0.run.if(Ls.own(own9), p0, True{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), {==}),
        Sr0.run.ret(Ls.own(own9), p0, Rt.W(Nt.Status.memory()), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), Nt.Status.memory(), {==}))

def grow.none(+own9: Ls.Lane(), +x: Ss.Fix, +ls: List<&2, Nt.Wd>, h: Ss.Here) -> {RfQ0.Runs(Ls.own(own9), x, 0n, Me9.Grow.ins(), ls, h) == Nt.Res.more{} : Nt.Res}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def grow.call(+own9: Ls.Lane(), +x: Ss.Fix, +p: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fits: {Nt.Nat.fits(1n+c) == True{} : Bool}) ->
  {RfQ0.Runs(Ls.own(own9), x, 1n+p, Me9.Grow.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == Me90.Then(Ls.own(own9), x, 1n+p, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ls0.Ensure(Ls.own(own9), Ls.own(own9), p, 1n+c, m, r, g, Ss.Fix.fs(x))) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr0.run.call(Ls.own(own9), p, Rt.Rt.ensure(), [Rt.Plus(Rt.L(8n), Rt.N(1n))], Me9.Grown.code(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x), [Nt.Wd.adr{1n+c}], Ls0.Ensure(Ls.own(own9), Ls.own(own9), p, 1n+c, m, r, g, Ss.Fix.fs(x)),
    RkQ0.exps.con(Ls.own(own9), Ss.Here{m, r, g, new, old}, Rt.Plus(Rt.L(8n), Rt.N(1n)), Nil{}, ls, Nt.Wd.adr{1n+c}, Nil{}, O.plus(c, 1n, fits), RkQ0.exps.nil(Ls.own(own9), Ss.Here{m, r, g, new, old}, ls)), {==})

def exp.end(+own9: Ls.Lane(), +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Gv9.State.exp(Ls.own(own9), Ow.state(Ls.own(own9), m, r, g), Rt.Reg(Nt.Reg.end()), ls) == Some{Nt.Wd.adr{Gc.Regs.end(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def room.no(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ge: Gc.Le(Gc.Regs.end(r), c)) ->
  {RfQ0.Runs(Ls.own(own9), x, p0, Me9.Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == RfQ0.Runs(Ls.own(own9), x, p0, Me9.Grow.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr0.run.if(Ls.own(own9), p0, False{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Me9.Grow.ins(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x),
    RkQ0.test.two(Ls.own(own9), Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls, Nt.Wd.adr{c}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{False{}}, {==}, exp.end(own9, m, r, g, ls), O.lt.no(c, Gc.Regs.end(r), ge)))

def room.yes(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +lt: Gc.Le(1n+c, Gc.Regs.end(r))) ->
  {RfQ0.Runs(Ls.own(own9), x, p0, Me9.Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == RfQ0.Runs(Ls.own(own9), x, p0, Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr0.run.if(Ls.own(own9), p0, True{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Me9.Grow.ins(), ls, Ow.state(Ls.own(own9), m, r, g), Ss.Fix.fs(x),
    RkQ0.test.two(Ls.own(own9), Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls, Nt.Wd.adr{c}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{True{}}, {==}, exp.end(own9, m, r, g, ls), O.lt.yes(c, Gc.Regs.end(r), lt)))

def put.let(+own9: Ls.Lane(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +h: Ss.Here, +fits: {Nt.Nat.fits(1n+P.To(n, a)) == True{} : Bool}) -> {RfQ0.Runs(Ls.own(own9), x, p0, Me9.Put.code(), P.Args(w, a, n, st1, w4, w5, w6, b, Nil{}), h) == RfQ0.Runs(Ls.own(own9), x, p0, Me9.Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(n, a)}]), h) : Nt.Res}:
  +c = P.To(n, a)
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, Nil{})
  Sr0.run.let(Ls.own(own9), p0, Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Me9.Room.ins(), ls, SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x), Nt.Wd.adr{c},
    RkQ0.exp.op(Ls.own(own9), h, Nt.Op.at{}, Rt.L(1n), Rt.L(2n), ls, Nt.Wd.adr{a}, Nt.Wd.num{n}, Some{Nt.Wd.adr{c}}, RkQ0.exp.loc(Ls.own(own9), h, 1n, ls, Nt.Wd.adr{a}, {==}), RkQ0.exp.loc(Ls.own(own9), h, 2n, ls, Nt.Wd.num{n}, {==}), Me9.at.op(a, n, Sg.fits.less(c, 1n+c, Sg.le.one(c), fits))))

def Puts(+own9: Ls.Lane(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), +n: Nat, +w6: Nt.Wd, +st1: Nt.Wd, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(2n, Gc.Steps(Ss.Fix.max(x))), n, r0), Gc.Alt(Ls.Full(Ss.Fix.q(x), r0), PN0.Done(own9, x, h, a, bs, b, n, w6, st1, r0)))

def done.later(+own9: Ls.Lane(), -x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), -n: Nat, -w6: Nt.Wd, -st1: Nt.Wd, -r0: Nt.Res, +later: DlN.Later(own9, h, i), d: PN0.Done(own9, x, i, a, bs, b, n, w6, st1, r0)) -> PN0.Done(own9, x, h, a, bs, b, n, w6, st1, r0):
  match d:
    case Tuple{+k, Tuple{e, Tuple{live, Tuple{+two, bytes}}}}:
      (k, (e, (live, (DlN.later.trans(own9, h, i, k, later, two), bytes))))

def yes.puts(+own9: Ls.Lane(), +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +n: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +r1: Nt.Res, e: {r1 == Nt.Res.ret{Nt.Wd.num{0n}, SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}, later: DlN.Later(own9, h, k),
  d: PN0.Done(own9, x, k, a, bs, b, n, w6, st1, RfQ0.Runs(Ls.own(own9), x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k))) -> Puts(own9, x, h, a, bs, b, n, w6, st1, Me90.Then(Ls.own(own9), x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), r1)):
  +ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  +r2 = RfQ0.Runs(Ls.own(own9), x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k)
  %Equal.sym(Nt.Res, r1, Nt.Res.ret{Nt.Wd.num{0n}, SsQ.Here.state(Ls.own(own9), k)}, e) : Puts(own9, x, h, a, bs, b, n, w6, st1, Me90.Then(Ls.own(own9), x, n, ls, _))
  %Equal.sym(Nt.Res, Me90.Then(Ls.own(own9), x, n, ls, Nt.Res.ret{Nt.Wd.num{0n}, SsQ.Here.state(Ls.own(own9), k)}), r2, then.yes(own9, x, n, w, a, By.len(bs), st1, w4, w5, w6, b, c, k)) : Puts(own9, x, h, a, bs, b, n, w6, st1, _)
  Inr{Inr{done.later(own9, x, h, k, a, bs, b, n, w6, st1, r2, later, d)}}

def grown.any(+own9: Ls.Lane(), ok: Bool, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +n: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +end: Nat, alt: Lg.Reached(Ss.Fix.q(x), ok, 1n+c, end), later: DlN.Later(own9, h, k),
  yes: @le: Gc.Le(1n+c, end) -> PN0.Done(own9, x, k, a, bs, b, n, w6, st1, RfQ0.Runs(Ls.own(own9), x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k))) -> Puts(own9, x, h, a, bs, b, n, w6, st1, Me90.Then(Ls.own(own9), x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), SsQ.Here.state(Ls.own(own9), k)})):
  match ok alt:
    case True{} Inl{Tuple{_, le}}:
      yes.puts(own9, x, h, k, n, a, bs, w, st1, w4, w5, w6, b, c, Nt.Res.ret{Nt.Wd.num{0n}, SsQ.Here.state(Ls.own(own9), k)}, {==}, later, yes(le))
    case True{} Inr{Tuple{e, _}}:
      K.ft(Puts(own9, x, h, a, bs, b, n, w6, st1, Me90.Then(Ls.own(own9), x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, True{}, Nt.Wd.num{0n}, Nt.Wd.none{}), SsQ.Here.state(Ls.own(own9), k)})), e)
    case False{} Inl{Tuple{e, _}}:
      K.ff(Puts(own9, x, h, a, bs, b, n, w6, st1, Me90.Then(Ls.own(own9), x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, False{}, Nt.Wd.num{0n}, Nt.Wd.none{}), SsQ.Here.state(Ls.own(own9), k)})), e)
    case False{} Inr{Tuple{_, no}}:
      Inr{Inl{((SsQ.Here.state(Ls.own(own9), k), then.no(own9, x, n, w, a, By.len(bs), st1, w4, w5, w6, b, c, k)), no)}}

def grown.goes(+own9: Ls.Lane(), +ok: Bool, +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng, +live2: Ls.Live(own9, y, q, max, Hp.Regs.ended(r, end), i, new, old),
  alt: Lg.Reached(q, ok, 1n+P.To(By.len(bs), a), end), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Me90.Then(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ow.state(Ls.own(own9), m, Hp.Regs.ended(r, end), i)})):
  +r2 = Hp.Regs.ended(r, end)
  +k = {Ss.Here{m, r2, i, new, old} : Ss.Here}
  +same = {{==} : {SsQ.Here.state(Ls.own(own9), k) == Ow.state(Ls.own(own9), m, r2, i) : Nt.State}}
  %same : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Me90.Then(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), _}))
  grown.any(own9, ok, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, k, n, a, bs, w, st1, w4, w5, w6, b, P.To(By.len(bs), a), end, alt, Me0.ended.later(own9, m, r, g, new, old, end, i),
    le => PN0.put.done(own9, n, y, fine, q, max, st, ps, m, r2, i, new, old, live2, flats, a, Equal.trans(Nat, Ls.Free(own9, r2, y), Ls.Free(own9, r, y), a, Ls.ended.free(own9, r, y, end), free), bs, ws,
      (%Equal.sym(Nat, Gc.Regs.end(r2), end, Dl.ended.end(r, end)) : Gc.Le(1n+P.To(By.len(bs), a), _); le), w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.num{0n}], Db.put.byte(bs, b, m, a, ws)))

def grow.end(+own9: Ls.Lane(), +ok: Bool, +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng,
  facts: Gc.And(Ls.Live(own9, y, q, max, Hp.Regs.ended(r, end), i, new, old), Lg.Reached(q, ok, 1n+P.To(By.len(bs), a), end)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n),
  +r1: Nt.Res, any: Me9.Grown(max, p, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ow.state(Ls.own(own9), m, Hp.Regs.ended(r, end), i)})) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Me90.Then(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), r1)):
  match facts any:
    case Tuple{+live2, alt} Inl{e}:
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ow.state(Ls.own(own9), m, Hp.Regs.ended(r, end), i)}, e) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Me90.Then(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      grown.goes(own9, ok, 1n+p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, end, i, live2, alt, w, st1, w4, w5, w6, b)
    case Tuple{_, _} Inr{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Me90.Then(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      Inl{({==}, lt)}

def grow.split(+own9: Ls.Lane(), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), s: Lg0.Grows(own9, y, q, max, m, r, g, new, old, 1n+P.To(By.len(bs), a), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Me90.Then(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ls0.Ensure(Ls.own(own9), Ls.own(own9), p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))):
  match s:
    case Tuple{+i, Tuple{+ok, Tuple{+end, Tuple{facts, runs}}}}:
      grow.end(own9, ok, p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, end, i, facts, w, st1, w4, w5, w6, b, Ls0.Ensure(Ls.own(own9), Ls.own(own9), p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
        runs(p))

def grow.goes(+own9: Ls.Lane(), n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +need: Ls.Need.of(y, q, max, a, 1n+By.len(bs)), +fits: {Nt.Nat.fits(1n+P.To(By.len(bs), a)) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})):
  match n:
    case 0n:
      Inl{(grow.none(own9, Ss.Fix{y, q, max, st, ps}, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), {==})}
    case 1n+(+p):
      %Equal.sym(Nt.Res, RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, 1n+p, Me9.Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Me90.Then(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ls0.Ensure(Ls.own(own9), Ls.own(own9), p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), grow.call(own9, Ss.Fix{y, q, max, st, ps}, p, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, fits)) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, _)
      grow.split(own9, p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, w, st1, w4, w5, w6, b,
        Lg0.grows(own9, y, fine, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rs.linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, 1n+P.To(By.len(bs), a), Ls.need.room(y, q, max, a, 1n+By.len(bs), 1n+P.To(By.len(bs), a), Me0.to.le(By.len(bs), a), need)))

def room.goes(+own9: Ls.Lane(), +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +need: Ls.Need.of(y, q, max, a, 1n+By.len(bs)), +fits: {Nt.Nat.fits(1n+P.To(By.len(bs), a)) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), o: Gc.Alt(Gc.Le(Gc.Regs.end(r), P.To(By.len(bs), a)), Gc.Le(1n+P.To(By.len(bs), a), Gc.Regs.end(r)))) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})):
  match o:
    case Inl{+ge}:
      %Equal.sym(Nt.Res, RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), room.no(own9, Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, ge)) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
      grow.goes(own9, n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, need, fits, w, st1, w4, w5, w6, b)
    case Inr{+lt}:
      %Equal.sym(Nt.Res, RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), room.yes(own9, Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, lt)) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
      Inr{Inr{PN0.put.done(own9, n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, lt, w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}], Db.put.byte(bs, b, m, a, ws))}}

def put.goes(+own9: Ls.Lane(), +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(own9, y, q, max, r, g, new, old), +flats: Ow.Flats(Ls.own(own9), m, max), +a: Nat, +free: {Ls.Free(own9, r, y) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +need: Ls.Need.of(y, q, max, a, 1n+By.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old})):
  +two = P.to.near(bs, a, Gc.Regs.end(r), (%free : Gc.Le(_, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))); Ls.two(own9, y, q, max, r, g, new, old, live)), bound)
  +fits = PN.to.fits(own9, y, q, max, r, g, new, old, live, P.To(By.len(bs), a), two)
  %Equal.sym(Nt.Res, RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old}), RfQ0.Runs(Ls.own(own9), Ss.Fix{y, q, max, st, ps}, n, Me9.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), put.let(own9, Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, Ss.Here{m, r, g, new, old}, fits)) : Puts(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
  room.goes(own9, n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, need, fits, w, st1, w4, w5, w6, b, M.le.or(Gc.Regs.end(r), P.To(By.len(bs), a)))
