# The memory for one byte more (done_grow.bend of Compiler/Select/proofs)
# ======================================================================
#
# The copy for any list gs that has the functions of end_funs.bend. A script made it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/proofs/sim_rstart.bend as Rs
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_put.bend as P
import ./closed.bend as Cl
import ./end_funs.bend as Fd
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ./end_put.bend as Pn

# the code after a call that ends with r1, in a run of n steps
def Then(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, r1: Nt.Res) -> Nt.Res:
  Nt.Res.then(r1, v => s2 => Nt.Ins.run(n, Dg.Grown.code(), Nt.Wds.snoc(ls, v), s2, gs))

# the memory reaches the byte
def then.yes(+gs: Cl.Funs(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, k: Ss.Here) -> {Then(gs, x, p0, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}) == Fd.Runs(gs, x, p0, Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k) : Nt.Res}:
  match k:
    case Ss.Here{+m, +r, +g, _, _}:
      Sr.run.if(p0, False{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), Hp.State.of(m, r, g), gs, {==})

# it does not
def then.no(+gs: Cl.Funs(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, k: Ss.Here) -> {Then(gs, x, p0, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)}) == Nt.Res.ret{Nt.Status.memory(), Ss.Here.state(k)} : Nt.Res}:
  match k:
    case Ss.Here{+m, +r, +g, _, _}:
      +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.none{}])
      Equal.trans(Nt.Res, Nt.Ins.run(p0, Dg.Grown.code(), ls, Hp.State.of(m, r, g), gs), Nt.Ins.run(p0, Rt.Ret(Nt.Status.memory()), ls, Hp.State.of(m, r, g), gs), Nt.Res.ret{Nt.Status.memory(), Hp.State.of(m, r, g)},
        Sr.run.if(p0, True{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), ls, Hp.State.of(m, r, g), gs, {==}),
        Sr.run.ret(p0, Rt.W(Nt.Status.memory()), ls, Hp.State.of(m, r, g), gs, Nt.Status.memory(), {==}))

def grow.none(+gs: Cl.Funs(), +x: Ss.Fix, +ls: List<&2, Nt.Wd>, h: Ss.Here) -> {Fd.Runs(gs, x, 0n, Dg.Grow.ins(), ls, h) == Nt.Res.more{} : Nt.Res}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def grow.call(+gs: Cl.Funs(), +x: Ss.Fix, +ag: Fd.Same(x, gs), +p: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fits: {Nt.Nat.fits(1n+c) == True{} : Bool}) ->
  {Fd.Runs(gs, x, 1n+p, Dg.Grow.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == Then(gs, x, 1n+p, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), En.Ensure(p, 1n+c, m, r, g, Ss.Fix.fs(x))) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr.run.call(p, Rt.Rt.ensure(), [Rt.Plus(Rt.L(8n), Rt.N(1n))], Dg.Grown.code(), ls, Hp.State.of(m, r, g), gs, [Nt.Wd.adr{1n+c}], En.Ensure(p, 1n+c, m, r, g, Ss.Fix.fs(x)),
    Rk.exps.con(Ss.Here{m, r, g, new, old}, Rt.Plus(Rt.L(8n), Rt.N(1n)), Nil{}, ls, Nt.Wd.adr{1n+c}, Nil{}, O.plus(c, 1n, fits), Rk.exps.nil(Ss.Here{m, r, g, new, old}, ls)), Fd.same(gs, x, ag, p, Rt.Rt.ensure(), [Nt.Wd.adr{1n+c}], Hp.State.of(m, r, g), {==}))

def room.no(+gs: Cl.Funs(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ge: Gc.Le(Gc.Regs.end(r), c)) ->
  {Fd.Runs(gs, x, p0, Dg.Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == Fd.Runs(gs, x, p0, Dg.Grow.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr.run.if(p0, False{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Dg.Grow.ins(), ls, Hp.State.of(m, r, g), gs,
    Rk.test.two(Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls, Nt.Wd.adr{c}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{False{}}, {==}, Dg.exp.end(m, r, g, ls), O.lt.no(c, Gc.Regs.end(r), ge)))

def room.yes(+gs: Cl.Funs(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +lt: Gc.Le(1n+c, Gc.Regs.end(r))) ->
  {Fd.Runs(gs, x, p0, Dg.Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == Fd.Runs(gs, x, p0, Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr.run.if(p0, True{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Dg.Grow.ins(), ls, Hp.State.of(m, r, g), gs,
    Rk.test.two(Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls, Nt.Wd.adr{c}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{True{}}, {==}, Dg.exp.end(m, r, g, ls), O.lt.yes(c, Gc.Regs.end(r), lt)))

def put.let(+gs: Cl.Funs(), +x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +h: Ss.Here, +fits: {Nt.Nat.fits(1n+P.To(n, a)) == True{} : Bool}) -> {Fd.Runs(gs, x, p0, Dg.Put.code(), P.Args(w, a, n, st1, w4, w5, w6, b, Nil{}), h) == Fd.Runs(gs, x, p0, Dg.Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(n, a)}]), h) : Nt.Res}:
  +c = P.To(n, a)
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, Nil{})
  Sr.run.let(p0, Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Dg.Room.ins(), ls, Ss.Here.state(h), gs, Nt.Wd.adr{c},
    Rk.exp.op(h, Nt.Op.at{}, Rt.L(1n), Rt.L(2n), ls, Nt.Wd.adr{a}, Nt.Wd.num{n}, Some{Nt.Wd.adr{c}}, Rk.exp.loc(h, 1n, ls, Nt.Wd.adr{a}, {==}), Rk.exp.loc(h, 2n, ls, Nt.Wd.num{n}, {==}), Dg.at.op(a, n, Sg.fits.less(c, 1n+c, Sg.le.one(c), fits))))

# the run r0 of n steps puts the byte b after the bytes bs and goes on with the next round
def Puts(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), +n: Nat, +w6: Nt.Wd, +st1: Nt.Wd, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(2n, Gc.Steps(Ss.Fix.max(x))), n, r0), Gc.Alt(Ds.Ends.full(x, r0), Pn.Done(gs, x, h, a, bs, b, n, w6, st1, r0)))

def done.later(+gs: Cl.Funs(), -x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), -n: Nat, -w6: Nt.Wd, -st1: Nt.Wd, -r0: Nt.Res, +later: Dl.Later(h, i), d: Pn.Done(gs, x, i, a, bs, b, n, w6, st1, r0)) -> Pn.Done(gs, x, h, a, bs, b, n, w6, st1, r0):
  match d:
    case Tuple{+k, Tuple{e, Tuple{live, Tuple{+two, bytes}}}}:
      (k, (e, (live, (Dl.later.trans(h, i, k, later, two), bytes))))

# the memory k reaches the byte c, and r1 says so
def yes.puts(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +n: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +r1: Nt.Res, e: {r1 == Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)} : Nt.Res}, later: Dl.Later(h, k),
  d: Pn.Done(gs, x, k, a, bs, b, n, w6, st1, Fd.Runs(gs, x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k))) -> Puts(gs, x, h, a, bs, b, n, w6, st1, Then(gs, x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), r1)):
  +ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  +r2 = Fd.Runs(gs, x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k)
  %Equal.sym(Nt.Res, r1, Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}, e) : Puts(gs, x, h, a, bs, b, n, w6, st1, Then(gs, x, n, ls, _))
  %Equal.sym(Nt.Res, Then(gs, x, n, ls, Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}), r2, then.yes(gs, x, n, w, a, By.len(bs), st1, w4, w5, w6, b, c, k)) : Puts(gs, x, h, a, bs, b, n, w6, st1, _)
  Inr{Inr{done.later(gs, x, h, k, a, bs, b, n, w6, st1, r2, later, d)}}

def grown.any(+gs: Cl.Funs(), ok: Bool, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +n: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +end: Nat, alt: Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+c, end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool})), later: Dl.Later(h, k),
  yes: @le: Gc.Le(1n+c, end) -> Pn.Done(gs, x, k, a, bs, b, n, w6, st1, Fd.Runs(gs, x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k))) -> Puts(gs, x, h, a, bs, b, n, w6, st1, Then(gs, x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})):
  match ok alt:
    case True{} Inl{Tuple{_, le}}:
      yes.puts(gs, x, h, k, n, a, bs, w, st1, w4, w5, w6, b, c, Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}, {==}, later, yes(le))
    case True{} Inr{Tuple{e, _}}:
      K.ft(Puts(gs, x, h, a, bs, b, n, w6, st1, Then(gs, x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, True{}, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})), e)
    case False{} Inl{Tuple{e, _}}:
      K.ff(Puts(gs, x, h, a, bs, b, n, w6, st1, Then(gs, x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, False{}, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})), e)
    case False{} Inr{Tuple{_, none}}:
      Inr{Inl{((Ss.Here.state(k), then.no(gs, x, n, w, a, By.len(bs), st1, w4, w5, w6, b, c, k)), none)}}

# ok: the memory reaches the byte
def grown.goes(+gs: Cl.Funs(), +ok: Bool, +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng, +live2: Hp.Live(y, q, max, Hp.Regs.ended(r, end), i, new, old),
  alt: Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+P.To(By.len(bs), a), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool})), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Then(gs, Ss.Fix{y, q, max, st, ps}, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})):
  +r2 = Hp.Regs.ended(r, end)
  +k = {Ss.Here{m, r2, i, new, old} : Ss.Here}
  +same = {{==} : {Ss.Here.state(k) == Hp.State.of(m, r2, i) : Nt.State}}
  %same : Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Then(gs, Ss.Fix{y, q, max, st, ps}, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), _}))
  grown.any(gs, ok, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, k, n, a, bs, w, st1, w4, w5, w6, b, P.To(By.len(bs), a), end, alt, Dg.ended.later(m, r, g, new, old, end, i),
    le => Pn.put.done(gs, n, y, fine, q, max, st, ps, m, r2, i, new, old, live2, flats, a, Equal.trans(Nat, Hp.Regs.free(y, r2), Hp.Regs.free(y, r), a, Dl.ended.free(y, r, end), free), bs, ws,
      (%Equal.sym(Nat, Gc.Regs.end(r2), end, Dl.ended.end(r, end)) : Gc.Le(1n+P.To(By.len(bs), a), _); le), w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.num{0n}], Db.put.byte(bs, b, m, a, ws)))

# r1: the run of Rt.ensure
def grow.end(+gs: Cl.Funs(), +ok: Bool, +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng,
  facts: Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), i, new, old), Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+P.To(By.len(bs), a), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool}))), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n),
  +r1: Nt.Res, any: Dg.Grown(max, p, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})) -> Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(gs, Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), r1)):
  match facts any:
    case Tuple{+live2, alt} Inl{e}:
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)}, e) : Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(gs, Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      grown.goes(gs, ok, 1n+p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, end, i, live2, alt, w, st1, w4, w5, w6, b)
    case Tuple{_, _} Inr{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(gs, Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      Inl{({==}, lt)}

def grow.split(+gs: Cl.Funs(), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ag: Fd.Same(Ss.Fix{y, q, max, st, ps}, gs), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), s: Dg.Grows(y, q, max, m, r, g, new, old, 1n+P.To(By.len(bs), a), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))) -> Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(gs, Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), En.Ensure(p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))):
  match s:
    case Tuple{+i, Tuple{+ok, Tuple{+end, Tuple{facts, runs}}}}:
      grow.end(gs, ok, p, y, fine, q, max, st, ps, m, r, g, new, old, flats, a, free, bs, ws, end, i, facts, w, st1, w4, w5, w6, b, En.Ensure(p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
        Dg.ensure.any(p, y, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rs.linked(y, q, max, st, ps), max, 1n+P.To(By.len(bs), a), m, r, g, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)}, runs))

def grow.goes(+gs: Cl.Funs(), n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ag: Fd.Same(Ss.Fix{y, q, max, st, ps}, gs), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +need: Dg.Need(q, 1n+By.len(bs)), +fits: {Nt.Nat.fits(1n+P.To(By.len(bs), a)) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, n, Dg.Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})):
  match n:
    case 0n:
      Inl{(grow.none(gs, Ss.Fix{y, q, max, st, ps}, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), {==})}
    case 1n+(+p):
      %Equal.sym(Nt.Res, Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, 1n+p, Dg.Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Then(gs, Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), En.Ensure(p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), grow.call(gs, Ss.Fix{y, q, max, st, ps}, ag, p, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, fits)) : Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, _)
      grow.split(gs, p, y, fine, q, max, st, ps, ag, m, r, g, new, old, flats, a, free, bs, ws, w, st1, w4, w5, w6, b,
        Dg.ensure.grows(y, fine, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rs.linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, 1n+P.To(By.len(bs), a), Dg.need.room(y, fine, q, max, r, g, new, old, live, a, free, By.len(bs), need)))

def room.goes(+gs: Cl.Funs(), +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ag: Fd.Same(Ss.Fix{y, q, max, st, ps}, gs), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +need: Dg.Need(q, 1n+By.len(bs)), +fits: {Nt.Nat.fits(1n+P.To(By.len(bs), a)) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), o: Gc.Alt(Gc.Le(Gc.Regs.end(r), P.To(By.len(bs), a)), Gc.Le(1n+P.To(By.len(bs), a), Gc.Regs.end(r)))) -> Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, n, Dg.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})):
  match o:
    case Inl{+ge}:
      %Equal.sym(Nt.Res, Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, n, Dg.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, n, Dg.Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), room.no(gs, Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, ge)) : Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
      grow.goes(gs, n, y, fine, q, max, st, ps, ag, m, r, g, new, old, live, flats, a, free, bs, ws, need, fits, w, st1, w4, w5, w6, b)
    case Inr{+lt}:
      %Equal.sym(Nt.Res, Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, n, Dg.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), room.yes(gs, Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, lt)) : Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
      Inr{Inr{Pn.put.done(gs, n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, lt, w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}], Db.put.byte(bs, b, m, a, ws))}}

# LEMMA: the byte b goes after the bytes bs, which are from the address a on
def put.goes(+gs: Cl.Funs(), +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ag: Fd.Same(Ss.Fix{y, q, max, st, ps}, gs), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +need: Dg.Need(q, 1n+By.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old})):
  +two = P.to.near(bs, a, Gc.Regs.end(r), (%free : Gc.Le(_, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))); P.free.two(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))), bound)
  +fits = P.to.fits(y, q, max, r, g, new, old, live, P.To(By.len(bs), a), two)
  %Equal.sym(Nt.Res, Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old}), Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, n, Dg.Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), put.let(gs, Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, Ss.Here{m, r, g, new, old}, fits)) : Puts(gs, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
  room.goes(gs, n, y, fine, q, max, st, ps, ag, m, r, g, new, old, live, flats, a, free, bs, ws, need, fits, w, st1, w4, w5, w6, b, M.le.or(Gc.Regs.end(r), P.To(By.len(bs), a)))
