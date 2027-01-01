# The end with no memory, for each list of functions
# ==================================================
#
# As sim_memory.bend of Compiler/Select/proofs. In the main of a pair, Rt.output looks first whether the status is that of
# a request.

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Program/impl.bend as Pg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_test.bend as St
import ../../../../../Compiler/Select/proofs/sim_memory.bend as Sm
import ../../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../../Compiler/Select/proofs/done_loop.bend as Do
import ../closed.bend as Cl
import ./fine.bend as Hv

def Runs(+gs: Cl.Funs(), +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Nt.Res:
  Nt.Ins.run(n, c, ls, Ss.Here.state(h), gs)

def Same(+a: Nt.Res, +b: Nt.Res) -> Data:
  {a == b : Nt.Res}

# the locals after the word of the constructor
def Ls() -> List<&2, Nt.Wd>:
  Nt.Wds.snoc(Sm.Args(), Nt.Wd.ctor{Pg.Program.name.nil()})

def nil(+gs: Cl.Funs(), +p: Nat, h: Ss.Here, k: Ss.Here, he: {Nt.State.exp(Ss.Here.state(h), Dz.Slot.exp(), Ls()) == Some{Sm.Slot()} : Maybe<&2, Nt.Wd>}, hs: {Nt.State.store(Ss.Here.state(h), 0n, Sm.Slot()) == Some{Ss.Here.state(k)} : Maybe<&2, Nt.State>}) ->
  Same(Runs(gs, p, Dz.Nil.code(), Ls(), h), Nt.Res.ret{Nt.Status.memory(), Ss.Here.state(k)}):
  match h k:
    case Ss.Here{+m, +r, +g, _, _} Ss.Here{+m2, +r2, +g2, +new2, +old2}:
      Equal.trans(Nt.Res, Nt.Ins.run(p, Dz.Nil.code(), Ls(), Hp.State.of(m, r, g), gs), Nt.Ins.run(p, Nt.Ins.ret{Rt.L(3n)}, Ls(), Hp.State.of(m2, r2, g2), gs), Nt.Res.ret{Nt.Status.memory(), Hp.State.of(m2, r2, g2)},
        Rk.run.store(p, Rt.A(0n), 0n, Dz.Slot.exp(), Nt.Ins.ret{Rt.L(3n)}, Ls(), Hp.State.of(m, r, g), gs, 0n, Sm.Slot(), Hp.State.of(m2, r2, g2), {==}, he, hs),
        Sr.run.ret(p, Rt.L(3n), Ls(), Hp.State.of(m2, r2, g2), gs, Nt.Status.memory(), Rk.exp.loc(Ss.Here{m2, r2, g2, new2, old2}, 3n, Ls(), Nt.Status.memory(), {==})))

# the empty list, with the test of the status or without it
def tail(+gs: Cl.Funs(), +p: Nat, +h: Ss.Here, +d: Nt.Ins, t: Hv.Tail(d)) -> Same(Runs(gs, p, d, Ls(), h), Runs(gs, p, Dz.Nil.code(), Ls(), h)):
  match t:
    case Inl{e}:
      %Equal.sym(Nt.Ins, d, Do.Last.code(), e) : Same(Runs(gs, p, _, Ls(), h), Runs(gs, p, Dz.Nil.code(), Ls(), h))
      St.run.one(p, True{}, Nt.Test.exact{Pg.Program.name.nil(), 0n}, Rt.L(4n), Dz.Nil.code(), Sl.Ins.stuck(), Ls(), h, gs, Nt.Wd.ctor{Pg.Program.name.nil()}, Rk.exp.loc(h, 4n, Ls(), Nt.Wd.ctor{Pg.Program.name.nil()}, {==}), {==})
    case Inr{Tuple{+q, e}}:
      +c = {Rt.Eq(Rt.L(3n), Rt.W(Nt.Status.more()), q, Dz.Nil.code()) : Nt.Ins}
      %Equal.sym(Nt.Ins, d, Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), c, Sl.Ins.stuck()), e) : Same(Runs(gs, p, _, Ls(), h), Runs(gs, p, Dz.Nil.code(), Ls(), h))
      Equal.trans(Nt.Res, Runs(gs, p, Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), c, Sl.Ins.stuck()), Ls(), h), Runs(gs, p, c, Ls(), h), Runs(gs, p, Dz.Nil.code(), Ls(), h),
        St.run.one(p, True{}, Nt.Test.exact{Pg.Program.name.nil(), 0n}, Rt.L(4n), c, Sl.Ins.stuck(), Ls(), h, gs, Nt.Wd.ctor{Pg.Program.name.nil()}, Rk.exp.loc(h, 4n, Ls(), Nt.Wd.ctor{Pg.Program.name.nil()}, {==}), {==}),
        Sr.run.if(p, False{}, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), q, Dz.Nil.code(), Ls(), Ss.Here.state(h), gs,
          Rk.test.two(h, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), Ls(), Nt.Status.memory(), Nt.Status.more(), Some{False{}}, Rk.exp.loc(h, 3n, Ls(), Nt.Status.memory(), {==}), Rk.exp.imm(h, Nt.Status.more(), Ls()), {==})))

# from the jump to the empty list
def jump(+gs: Cl.Funs(), +p: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, o: Hv.Output(gs)) -> Same(Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h), gs), Runs(gs, p, Dz.Nil.code(), Ls(), h)):
  match o:
    case Tuple{+c, Tuple{+d, Tuple{e, t}}}:
      +nil = {Nt.Wd.ctor{Pg.Program.name.nil()} : Nt.Wd}
      +r1 = Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.output()}, Sm.Args(), Ss.Here.state(h), gs)
      +r0 = Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h), gs)
      +r2 = Runs(gs, p, Rt.Ctor(Rt.L(0n), Hv.Read(c, d)), Sm.Args(), h)
      +r3 = Runs(gs, p, Hv.Read(c, d), Ls(), h)
      +r4 = Runs(gs, p, d, Ls(), h)
      +r5 = Runs(gs, p, Dz.Nil.code(), Ls(), h)
      Equal.trans(Nt.Res, r0, r1, r5,
        Sr.run.jump(p, Nt.Fn.rt{Sl.Rt.output()}, Sm.Exps(), ls, Ss.Here.state(h), gs, Sm.Args(),
          Rk.exps.con(h, Nt.Exp.imm{nil}, [Nt.Exp.imm{Nt.Wd.adr{0n}}, Nt.Exp.imm{Nt.Wd.num{0n}}, Nt.Exp.imm{Nt.Status.memory()}], ls, nil, [Nt.Wd.adr{0n}, Nt.Wd.num{0n}, Nt.Status.memory()],
            Rk.exp.imm(h, nil, ls),
            Rk.exps.con(h, Nt.Exp.imm{Nt.Wd.adr{0n}}, [Nt.Exp.imm{Nt.Wd.num{0n}}, Nt.Exp.imm{Nt.Status.memory()}], ls, Nt.Wd.adr{0n}, [Nt.Wd.num{0n}, Nt.Status.memory()], Rk.exp.imm(h, Nt.Wd.adr{0n}, ls),
              Rk.exps.two(h, Nt.Exp.imm{Nt.Wd.num{0n}}, Nt.Exp.imm{Nt.Status.memory()}, ls, Nt.Wd.num{0n}, Nt.Status.memory(), Rk.exp.imm(h, Nt.Wd.num{0n}, ls), Rk.exp.imm(h, Nt.Status.memory(), ls))))),
        Equal.trans(Nt.Res, r1, r2, r5, Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.output()}, 4n, Rt.Ctor(Rt.L(0n), Hv.Read(c, d)), Sm.Args(), Ss.Here.state(h), gs, e, {==}),
          Equal.trans(Nt.Res, r2, r3, r5,
            Sr.run.fix.has(p, Nt.Test.is_ctor{}, Rt.L(0n), Sl.Exp.any(), Rt.L(0n), Rt.Rt.strict(), [Rt.L(0n)], Hv.Read(c, d), Sm.Args(), Ss.Here.state(h), gs, nil,
              Rk.test.one(h, Nt.Test.is_ctor{}, Rt.L(0n), Sm.Args(), nil, True{}, Rk.exp.loc(h, 0n, Sm.Args(), nil, {==}), {==}), Rk.exp.loc(h, 0n, Sm.Args(), nil, {==})),
            Equal.trans(Nt.Res, r3, r4, r5,
              St.run.one(p, False{}, Nt.Test.exact{Pg.Program.name.con(), 2n}, Rt.L(4n), c, d, Ls(), h, gs, nil, Rk.exp.loc(h, 4n, Ls(), nil, {==}), {==}),
              tail(gs, p, h, d, t)))))

def end(+gs: Cl.Funs(), +o: Hv.Output(gs), x: Ss.Fix, h: Ss.Here, fine: Ss.Fix.fine(x), live: Ss.Here.live(x, h), +p: Nat, +ls: List<&2, Nt.Wd>) ->
  Hp.Ex(Nt.State, s => {Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}):
  match x h fine live:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+yf, _} Tuple{+lv, _}:
      +fit = Wr.live.fit(y, q, max, r, g, new, old, lv)
      +end0 = Gc.Regs.end(r)
      +ee = L.fst(Gc.Le(4n, end0), Gc.Le(Hp.Regs.most(y, r), end0), Ce.end.of(y, yf, r, new, old, fit))
      +k = {Ss.Here{Nt.Wds.set(m, 0n, Sm.Slot()), r, g, new, old} : Ss.Here}
      +h0 = {Ss.Here{m, r, g, new, old} : Ss.Here}
      (Ss.Here.state(k), Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h0), gs), Runs(gs, p, Dz.Nil.code(), Ls(), h0), Nt.Res.ret{Nt.Status.memory(), Ss.Here.state(k)}, jump(gs, p, ls, h0, o),
        nil(gs, p, h0, k, {==}, Hp.store(y, q, max, m, r, g, new, old, lv, 0n, Sm.Slot(), M.lt.of(0n, end0, K.le.trans(1n, 4n, end0, {==}, ee)), {==}))))
