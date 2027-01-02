# selection: the end with no memory
# =================================
#
# Sl.Ins.memory() ends as Rt.output does with the empty list and the status of no memory: it puts
# the slot of no bytes at the word 0, and gives the status.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_mem.bend as M
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ./sim_spec.bend as Ss
import ./rt_fields.bend as Rf
import ./rt_kit.bend as Rk
import ./sim_run.bend as Sr
import ./sim_test.bend as St
import ./done_slot.bend as Dz
import ./done_loop.bend as Do
import ./sim_env.bend as Ssim_en
import ./terms.bend as Te

# the words that Rt.output takes
def Args() -> List<&2, Nt.Wd>:
  [Te.ctor.nil(), Nt.Wd.adr{0n}, Nt.Wd.num{0n}, Nt.Status.memory()]

def Slot() -> Nt.Wd:
  Nt.Wd.slot{0n, 0n}

def jump.memory(x: Ss.Fix, h: Ss.Here, fine: Ss.Fix.fine(x), live: Ss.Here.live(x, h), +p: Nat, +ls: List<&2, Nt.Wd>) ->
  Hp.Ex(Nt.State, s => {Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h), Ss.Fix.fs(x)) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}):
  match x h fine live:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+yf, _} Tuple{+lv, _}:
      +t3: Nt.Exp = Nt.Exp.imm{Nt.Wd.num{0n}}
      +t2 = Nt.Status.memory()
      +fit = Wr.live.fit(y, q, max, r, g, new, old, lv)
      +end = Gc.Regs.end(r)
      +ee = K.p2.fst(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, yf, r, new, old, fit))
      +k = {Ss.Here{Nt.Wds.set(m, 0n, Slot()), r, g, new, old} : Ss.Here}
      +x0 = {x : Ss.Fix}
      +h0 = {h : Ss.Here}
      +t4 = Rk.exp.loc(h0, 0n, Args(), Te.ctor.nil(), {==})
      -t1 = Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h0), Ss.Fix.fs(x0))
      +l5 = Nt.Wds.snoc(Args(), Te.ctor.nil())
      +t5 = Rk.exp.loc(h0, 4n, l5, Te.ctor.nil(), {==})
      (Ss.Here.state(k), (%Dz.nil.run(x0, p, l5, h0, k, Slot(), t2, {==},
          Hp.store(y, q, max, m, r, g, new, old, lv, 0n, Slot(), M.lt.of(0n, end, K.le.trans(1n, 4n, end, {==}, ee)), {==}), {==}) : {t1 == _ : Nt.Res}; %St.run.one(p, True{}, Nt.Test.exact{Pg.Program.name.nil(), 0n}, Rt.L(4n), Dz.Nil.code(), Sl.Ins.stuck(), l5, h0, Ss.Fix.fs(x0), Te.ctor.nil(), t5, {==}) : {t1 == _ : Nt.Res}; %St.run.one(p, False{}, Nt.Test.exact{Pg.Program.name.con(), 2n}, Rt.L(4n), Do.Con.code(), Do.Last.code(), l5, h0, Ss.Fix.fs(x0), Te.ctor.nil(), t5, {==}) : {t1 == _ : Nt.Res}; %Sr.run.fix.has(p, Nt.Test.is_ctor{}, Rt.L(0n), Sl.Exp.any(), Rt.L(0n), Rt.Rt.strict(), [Rt.L(0n)], Do.Read.code(), Args(), Ss.Here.state(h0), Ss.Fix.fs(x0), Te.ctor.nil(),
              Rk.test.one(h0, Nt.Test.is_ctor{}, Rt.L(0n), Args(), Te.ctor.nil(), True{}, t4, {==}), t4) : {t1 == _ : Nt.Res}; %Do.out.run(x0, p, h0, Te.ctor.nil(), 0n, 0n, t2) : {t1 == _ : Nt.Res}; Sr.run.jump(p, Nt.Fn.rt{Sl.Rt.output()}, [Nt.Exp.imm{Te.ctor.nil()}, Nt.Exp.imm{Nt.Wd.adr{0n}}, t3, Nt.Exp.imm{t2}], ls, Ss.Here.state(h0), Ss.Fix.fs(x0), Args(),
              Rk.exps.con(h0, Nt.Exp.imm{Te.ctor.nil()}, [Nt.Exp.imm{Nt.Wd.adr{0n}}, t3, Nt.Exp.imm{t2}], ls, Te.ctor.nil(), [Nt.Wd.adr{0n}, Nt.Wd.num{0n}, t2],
                Ssim_en.exp.imm(h0, Te.ctor.nil(), ls),
                Rk.exps.con(h0, Nt.Exp.imm{Nt.Wd.adr{0n}}, [t3, Nt.Exp.imm{t2}], ls, Nt.Wd.adr{0n}, [Nt.Wd.num{0n}, t2], Ssim_en.exp.imm(h0, Nt.Wd.adr{0n}, ls),
                  Rk.exps.two(h0, t3, Nt.Exp.imm{t2}, ls, Nt.Wd.num{0n}, t2, Ssim_en.exp.imm(h0, Nt.Wd.num{0n}, ls), Ssim_en.exp.imm(h0, t2, ls)))))))

# the end with no memory, from a run that gives what r2 gives
def memory.of(+x: Ss.Fix, +t: Fl.Step, +r: Nt.Res, +r2: Nt.Res, e: {r == r2 : Nt.Res}, ex: Hp.Ex(Nt.State, s => {r2 == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}),
  why: Gc.Alt(K.Yes(Hp.Lim.is_none(Ss.Fix.q(x))), Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Ss.Is.large(u)))))) -> Ss.Ends.memory(x, t, r):
  match ex:
    case Tuple{+s2, em}:
      ((s2, (%em : {r == _ : Nt.Res}; e)), why)
