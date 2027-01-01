# memory.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./plain_rt_kit.bend as Rk0
import ./plain_sim_run.bend as Sr0
import ./own_rt_kit.bend as RkQ0
import ../../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../shared/roles/proofs/any/memory.bend as Me9
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_memory.bend as Sm
import ./own_sim_test.bend as StQ0
import ../../../../../Compiler/Select/proofs/done_loop.bend as Do
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Program/impl.bend as Pg
import ../../../../../Compiler/Select/impl.bend as Sl
import ./plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M

def Runs(+own9: Ow.Own, +gs: Cl.Funs(), +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Nt.Res:
  Gv9.Ins.run(own9, n, c, ls, SsQ.Here.state(own9, h), gs)

def nil(+own9: Ow.Own, +gs: Cl.Funs(), +p: Nat, h: Ss.Here, k: Ss.Here, he: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Dz.Slot.exp(), Me9.Ls()) == Some{Sm.Slot()} : Maybe<&2, Nt.Wd>}, hs: {Gv9.State.store(own9, SsQ.Here.state(own9, h), 0n, Sm.Slot()) == Some{SsQ.Here.state(own9, k)} : Maybe<&2, Nt.State>}) ->
  Me9.Same(Runs(own9, gs, p, Dz.Nil.code(), Me9.Ls(), h), Nt.Res.ret{Nt.Status.memory(), SsQ.Here.state(own9, k)}):
  match h k:
    case Ss.Here{+m, +r, +g, _, _} Ss.Here{+m2, +r2, +g2, +new2, +old2}:
      Equal.trans(Nt.Res, Gv9.Ins.run(own9, p, Dz.Nil.code(), Me9.Ls(), Ow.state(own9, m, r, g), gs), Gv9.Ins.run(own9, p, Nt.Ins.ret{Rt.L(3n)}, Me9.Ls(), Ow.state(own9, m2, r2, g2), gs), Nt.Res.ret{Nt.Status.memory(), Ow.state(own9, m2, r2, g2)},
        Rk0.run.store(own9, p, Rt.A(0n), 0n, Dz.Slot.exp(), Nt.Ins.ret{Rt.L(3n)}, Me9.Ls(), Ow.state(own9, m, r, g), gs, 0n, Sm.Slot(), Ow.state(own9, m2, r2, g2), {==}, he, hs),
        Sr0.run.ret(own9, p, Rt.L(3n), Me9.Ls(), Ow.state(own9, m2, r2, g2), gs, Nt.Status.memory(), RkQ0.exp.loc(own9, Ss.Here{m2, r2, g2, new2, old2}, 3n, Me9.Ls(), Nt.Status.memory(), {==})))

def tail(+own9: Ow.Own, +gs: Cl.Funs(), +p: Nat, +h: Ss.Here, +d: Nt.Ins, t: Hv.Tail(d)) -> Me9.Same(Runs(own9, gs, p, d, Me9.Ls(), h), Runs(own9, gs, p, Dz.Nil.code(), Me9.Ls(), h)):
  match t:
    case Inl{e}:
      %Equal.sym(Nt.Ins, d, Do.Last.code(), e) : Me9.Same(Runs(own9, gs, p, _, Me9.Ls(), h), Runs(own9, gs, p, Dz.Nil.code(), Me9.Ls(), h))
      StQ0.run.one(own9, p, True{}, Nt.Test.exact{Pg.Program.name.nil(), 0n}, Rt.L(4n), Dz.Nil.code(), Sl.Ins.stuck(), Me9.Ls(), h, gs, Nt.Wd.ctor{Pg.Program.name.nil()}, RkQ0.exp.loc(own9, h, 4n, Me9.Ls(), Nt.Wd.ctor{Pg.Program.name.nil()}, {==}), {==})
    case Inr{Tuple{+q, e}}:
      +c = {Rt.Eq(Rt.L(3n), Rt.W(Nt.Status.more()), q, Dz.Nil.code()) : Nt.Ins}
      %Equal.sym(Nt.Ins, d, Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), c, Sl.Ins.stuck()), e) : Me9.Same(Runs(own9, gs, p, _, Me9.Ls(), h), Runs(own9, gs, p, Dz.Nil.code(), Me9.Ls(), h))
      Equal.trans(Nt.Res, Runs(own9, gs, p, Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), c, Sl.Ins.stuck()), Me9.Ls(), h), Runs(own9, gs, p, c, Me9.Ls(), h), Runs(own9, gs, p, Dz.Nil.code(), Me9.Ls(), h),
        StQ0.run.one(own9, p, True{}, Nt.Test.exact{Pg.Program.name.nil(), 0n}, Rt.L(4n), c, Sl.Ins.stuck(), Me9.Ls(), h, gs, Nt.Wd.ctor{Pg.Program.name.nil()}, RkQ0.exp.loc(own9, h, 4n, Me9.Ls(), Nt.Wd.ctor{Pg.Program.name.nil()}, {==}), {==}),
        Sr0.run.if(own9, p, False{}, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), q, Dz.Nil.code(), Me9.Ls(), SsQ.Here.state(own9, h), gs,
          RkQ0.test.two(own9, h, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), Me9.Ls(), Nt.Status.memory(), Nt.Status.more(), Some{False{}}, RkQ0.exp.loc(own9, h, 3n, Me9.Ls(), Nt.Status.memory(), {==}), RkQ0.exp.imm(own9, h, Nt.Status.more(), Me9.Ls()), {==})))

def jump(+own9: Ow.Own, +gs: Cl.Funs(), +p: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, o: Hv.Output(gs)) -> Me9.Same(Gv9.Ins.run(own9, 1n+p, Sl.Ins.memory(), ls, SsQ.Here.state(own9, h), gs), Runs(own9, gs, p, Dz.Nil.code(), Me9.Ls(), h)):
  match o:
    case Tuple{+c, Tuple{+d, Tuple{e, t}}}:
      +nil = {Nt.Wd.ctor{Pg.Program.name.nil()} : Nt.Wd}
      +r1 = Gc0.Fn.run(own9, p, Nt.Fn.rt{Rt.Rt.output()}, Sm.Args(), SsQ.Here.state(own9, h), gs)
      +r0 = Gv9.Ins.run(own9, 1n+p, Sl.Ins.memory(), ls, SsQ.Here.state(own9, h), gs)
      +r2 = Runs(own9, gs, p, Rt.Ctor(Rt.L(0n), Hv.Read(c, d)), Sm.Args(), h)
      +r3 = Runs(own9, gs, p, Hv.Read(c, d), Me9.Ls(), h)
      +r4 = Runs(own9, gs, p, d, Me9.Ls(), h)
      +r5 = Runs(own9, gs, p, Dz.Nil.code(), Me9.Ls(), h)
      Equal.trans(Nt.Res, r0, r1, r5,
        Sr0.run.jump(own9, p, Nt.Fn.rt{Sl.Rt.output()}, Sm.Exps(), ls, SsQ.Here.state(own9, h), gs, Sm.Args(),
          RkQ0.exps.con(own9, h, Nt.Exp.imm{nil}, [Nt.Exp.imm{Nt.Wd.adr{0n}}, Nt.Exp.imm{Nt.Wd.num{0n}}, Nt.Exp.imm{Nt.Status.memory()}], ls, nil, [Nt.Wd.adr{0n}, Nt.Wd.num{0n}, Nt.Status.memory()],
            RkQ0.exp.imm(own9, h, nil, ls),
            RkQ0.exps.con(own9, h, Nt.Exp.imm{Nt.Wd.adr{0n}}, [Nt.Exp.imm{Nt.Wd.num{0n}}, Nt.Exp.imm{Nt.Status.memory()}], ls, Nt.Wd.adr{0n}, [Nt.Wd.num{0n}, Nt.Status.memory()], RkQ0.exp.imm(own9, h, Nt.Wd.adr{0n}, ls),
              RkQ0.exps.two(own9, h, Nt.Exp.imm{Nt.Wd.num{0n}}, Nt.Exp.imm{Nt.Status.memory()}, ls, Nt.Wd.num{0n}, Nt.Status.memory(), RkQ0.exp.imm(own9, h, Nt.Wd.num{0n}, ls), RkQ0.exp.imm(own9, h, Nt.Status.memory(), ls))))),
        Equal.trans(Nt.Res, r1, r2, r5, Rk0.free.run(own9, p, Nt.Fn.rt{Rt.Rt.output()}, 4n, Rt.Ctor(Rt.L(0n), Hv.Read(c, d)), Sm.Args(), SsQ.Here.state(own9, h), gs, e, {==}, {==}),
          Equal.trans(Nt.Res, r2, r3, r5,
            Sr0.run.fix.has(own9, p, Nt.Test.is_ctor{}, Rt.L(0n), Sl.Exp.any(), Rt.L(0n), Rt.Rt.strict(), [Rt.L(0n)], Hv.Read(c, d), Sm.Args(), SsQ.Here.state(own9, h), gs, nil,
              RkQ0.test.one(own9, h, Nt.Test.is_ctor{}, Rt.L(0n), Sm.Args(), nil, True{}, RkQ0.exp.loc(own9, h, 0n, Sm.Args(), nil, {==}), {==}), RkQ0.exp.loc(own9, h, 0n, Sm.Args(), nil, {==})),
            Equal.trans(Nt.Res, r3, r4, r5,
              StQ0.run.one(own9, p, False{}, Nt.Test.exact{Pg.Program.name.con(), 2n}, Rt.L(4n), c, d, Me9.Ls(), h, gs, nil, RkQ0.exp.loc(own9, h, 4n, Me9.Ls(), nil, {==}), {==}),
              tail(own9, gs, p, h, d, t)))))

def end(+own9: Ow.Own, +gs: Cl.Funs(), +o: Hv.Output(gs), x: Ss.Fix, h: Ss.Here, fine: SsQ.Fix.fine(own9, x), live: SsQ.Here.live(own9, x, h), +p: Nat, +ls: List<&2, Nt.Wd>) ->
  Hp.Ex(Nt.State, s => {Gv9.Ins.run(own9, 1n+p, Sl.Ins.memory(), ls, SsQ.Here.state(own9, h), gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}):
  match x h fine live:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+yf, _} Tuple{+lv, _}:
      +end0 = Ow.Top(g)
      +ee = L.fst(Gc.Le(4n, end0), Gc.Le(Hp.Regs.most(y, r), end0), Ow.top.of(own9, y, yf, q, max, r, g, new, old, lv))
      +k = {Ss.Here{Nt.Wds.set(m, 0n, Sm.Slot()), r, g, new, old} : Ss.Here}
      +h0 = {Ss.Here{m, r, g, new, old} : Ss.Here}
      (SsQ.Here.state(own9, k), Equal.trans(Nt.Res, Gv9.Ins.run(own9, 1n+p, Sl.Ins.memory(), ls, SsQ.Here.state(own9, h0), gs), Runs(own9, gs, p, Dz.Nil.code(), Me9.Ls(), h0), Nt.Res.ret{Nt.Status.memory(), SsQ.Here.state(own9, k)}, jump(own9, gs, p, ls, h0, o),
        nil(own9, gs, p, h0, k, {==}, Gv9.store(own9, y, q, max, m, r, g, new, old, lv, 0n, Sm.Slot(), M.lt.of(0n, end0, K.le.trans(1n, 4n, end0, {==}, ee)), {==}, Gv9.zero(own9, y, q, max, r, g, new, old, lv)))))
