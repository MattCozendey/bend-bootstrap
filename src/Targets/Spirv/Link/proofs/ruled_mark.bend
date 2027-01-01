# The ruled run of a function, its marked calls too
# ================================================
#
# ./ruled_ins.bend and ./ruled_ins_hop.bend prove each instruction, and take a marked call as a premise. ../../Build/proofs/lanes_mark_out.bend proves the marked call from these. LEMMA ruled.ins: the run of the instructions c, its calls and jumps in it. LEMMA hop.ins: the same up to the first jump of this frame. hp bounds the steps of a marked call.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../Build/proofs/lanes_mark_bound.bend as Bd
import ../../Build/proofs/lanes_mark_out.bend as Mq
import ../../Code/impl.bend as Cd
import ./ins.bend as I
import ./ins_hop.bend as H
import ./rel.bend as Re
import ./ruled_ins.bend as Iq
import ./ruled_ins_hop.bend as Hq
import ./valid.bend as Va

def ruled.ins(+nr: Ck.Rule, +hp: Nat, nf: Nat, c: Nt.Ins, +r: Cd.Out, +ev: I.Env, +ly: Li.Le(Bd.Most(I.Env.fs(ev)), hp), +cl: I.Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: Iq.EnvOk(nr, ev, cl, I.Mch.m(mc), d), +co: I.CodeOk(ev, c, r, vs, I.Mch.m(mc), pc, kc, d),
  +hsi: I.SI(ev, cl, bank, vs, st, I.Mch.m(mc)), at: I.AtF(ev, cl, bank, mc, pc)) ->
  Iq.ExecOut(nr, Iq.InsBound(hp, nf, c, I.Env.fs(ev)), nf, ev, cl, c, vs, st, mc):
  match nf c co:
    case +nf0 Nt.Ins.let{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      Iq.exec.let.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hve, hvs_top, htop0, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.if{+o, +x, +y, +h_ins, +m_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), m_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvm = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), m_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), v1)
      +hvh = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), v1)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v2)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v2)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v3)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v3)
      Iq.exec.if.of(nr, hp, Iq.ExpRun(nr, x, vs, st), Iq.ExpRun(nr, y, vs, st), nf0, o, x, y, h_ins, m_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, h_ins, Cd.Ins.code(m_ins, t, r), ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvh, (hvs_top, po)), hsi1, at1),
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, m_ins, r, ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvm, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.cell{+ct, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.all_valid(es, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      Iq.exec.cell.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), nf0, ct, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.store{+a, +i, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      Iq.exec.store.of(nr, hp, Iq.ExpRun(nr, a, vs, st), nf0, a, i, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hva, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.set{+i, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Reg.is_set(i) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Reg.is_set(i) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hi8 = K.and.l(Va.Reg.is_set(i), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Reg.is_set(i), Va.Exp.is_valid(e, t), v1)
      Iq.exec.set.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, i, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, hi8, eo, hvs_top, htop0, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.put{+a, +x, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(e, t), v1)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(x, t), v2)
      +hvx = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(x, t), v2)
      Iq.exec.put.of(nr, hp, nf0, a, x, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        I.wd.place.split(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), eo, hvs_top, htop0, hva, hvx, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.grow{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hvq = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq)
      +hvd = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      Iq.exec.grow.of(nr, hp, False{}, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, K.and.r(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq), hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.flat_get{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      Iq.exec.flat_get.of(nr, hp, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.flat_set{+a, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      Iq.exec.flat_set.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, a, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hva, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.flat_grow{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hvq = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq)
      +hvd = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      Iq.exec.grow.of(nr, hp, True{}, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, K.and.r(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq), hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          ruled.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.ret{+e} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      Iq.exec.ret.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, e, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hvi0, hiw0, hsi, hb0, at)
    case +nf0 Nt.Ins.trap{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, hb0}}}}:
      Iq.exec.trap(nr, hp, nf0, r, ev, cl, bank, vs, st, mc, pc, kc, d, eo, hsi, hb0, at)
    case 0n Nt.Ins.call{+u, +es, +d_ins} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      Iq.out.more.at(nr, Iq.InsBound(hp, 0n, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.call{u, es, d_ins}, vs, st, mc, 0n, I.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.call{+u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +hcv = K.and.r(Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d), hcv)
      Iq.exec.call.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), p, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hd_lt, hiw0, hsi, hb0, at,
        +ws_args => +body_f => +at_f => +pc_c => +k1 => +m1 => +kc_f => +f0 => +ar0 => +hf => eo1 => co1 => hsi_1 => at_1 =>
          Iq.exec.sub(nr, hp, p, ev, Nt.Fn.rt{u}, I.Cal.push(cl, pc_c, bank, vs), False{}, body_f, ws_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1), Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), eo1, hsi_1,
            +eo2 => +hsi2 => ruled.ins(nr, hp, p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, I.Env.at(ev, Nt.Fn.rt{u}), ly, I.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st,
              Iq.Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), eo2, co1, hsi2, at_1)),
        Mq.mark(nr, hp, p, ev, I.Cal.saved(cl), bank, vs, st, mc, u, ly),
        +w_out => +st2 => +k1 => +k2 => +m2 => +pc_c => +kc_a => +gs2 => +s3 => pc0 => hsi2 => at2 =>
          ruled.ins(nr, hp, 1n+p, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2),
            U32.add(pc_c, 4), kc_a, d, Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m2, d, s3, eo),
            I.code_ok.snoc(ev, d_ins, r, vs, w_out, m2, U32.add(pc_c, 4), kc_a, d, hvd, pc0), hsi2, at2))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t), Va.Exp.all_valid(es, t), v2)
      +v4 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +hva = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +v5 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      Iq.exec.fix.of(nr, hp, Iq.ExpRun(nr, x, vs, st), Iq.ExpRun(nr, y, vs, st), 0n, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hva, hiw0, hsi, hb0, at,
        +wa => +st2 => +k_all => +m_d => +pc_d => +kc_d => +gs1 => +s3 => pc0 => hsi_d => at_d =>
          ruled.ins(nr, hp, 0n, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, wa), st2, Iq.Mch.step(nr, mc, ev, k_all, m_d, gs1), pc_d, kc_d, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m_d, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, wa, m_d, pc_d, kc_d, d, hvd, pc0), hsi_d, at_d),
        +p0 => eq => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ =>
          K.zero.succ(Iq.ExecOut(nr, Iq.InsBound(hp, 1n+p0, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+p0, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc), p0, eq))
    case 1n++p Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +hcv = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d), hcv)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t), Va.Exp.all_valid(es, t), v2)
      +hves = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t), Va.Exp.all_valid(es, t), v2)
      +v4 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +hva = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +v5 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      +m0 = I.FixM0(u, es, t, Cd.Ins.code(d_ins, 1n+t, r))
      Iq.exec.fix.of(nr, hp, Iq.ExpRun(nr, x, vs, st), Iq.ExpRun(nr, y, vs, st), 1n+p, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hva, hiw0, hsi, hb0, at,
        +wa => +st2 => +k_all => +m_d => +pc_d => +kc_d => +gs1 => +s3 => pc0 => hsi_d => at_d =>
          ruled.ins(nr, hp, 1n+p, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, wa), st2, Iq.Mch.step(nr, mc, ev, k_all, m_d, gs1), pc_d, kc_d, d,
            Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m_d, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, wa, m_d, pc_d, kc_d, d, hvd, pc0), hsi_d, at_d),
        +p0 => eq => +k_t => +m_t => +pc_t => +kc_t => +hk_t => +s3_t => +ef_st => eo_t => +po_m0 => hsi_t => at_t =>
          +ep = K.succ.inj(p, p0, eq)
          +ht_m0 = I.po.top(ev, m0, m_t, pc_t, kc_t, po_m0)
          +hiw_m0 = I.po.iwo(ev, m0, m_t, pc_t, kc_t, po_m0)
          hb_t = I.po.blk(ev, m0, m_t, pc_t, kc_t, po_m0)
          %ep : Iq.ExecOut(nr, Iq.InsBound(hp, 1n+_, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+_, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc)
          Iq.exec.fix.false.exps(nr, hp, Iq.ExpsRun(nr, es, vs, st), p, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d,
            {==}, hk_t, s3_t, ef_st, eo_t, hvs_top, hves, hd_lt, ht_m0, hiw_m0, hsi_t, hb_t, at_t,
            +ws_args => +body_f => +at_f => +pc_c => +k1 => +m1 => +kc_f => +f0 => +ar0 => +hf => eo1 => co1 => hsi_1 => at_1 =>
              Iq.exec.sub(nr, hp, p, ev, Nt.Fn.rt{u}, I.Cal.push(cl, pc_c, bank, vs), False{}, body_f, ws_args, st, Iq.Mch.step0(nr, Iq.Mch.step0(nr, mc, ev, k_t, m_t), ev, k1, m1), Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), eo1, hsi_1,
                +eo2 => +hsi2 => ruled.ins(nr, hp, p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, I.Env.at(ev, Nt.Fn.rt{u}), ly, I.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st,
                  Iq.Mch.step0(nr, Iq.Mch.step0(nr, mc, ev, k_t, m_t), ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), eo2, co1, hsi2, at_1)),
            +w_out => +st2 => +k1 => +k2 => +k3 => +m3 => +pc3 => +kc3 => +gs2 => +s3 => pc0 => hsi3 => at3 =>
              ruled.ins(nr, hp, 1n+p, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w_out), st2,
                Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k_t, m3), ev, k1, m3, I.Mch.gs(mc)), ev, k2, m3, gs2), ev, k3, m3, gs2),
                pc3, kc3, d, Iq.eo.same3(nr, ev, cl, I.Mch.m(mc), m3, d, s3, eo),
                I.code_ok.snoc(ev, d_ins, r, vs, w_out, m3, pc3, kc3, d, hvd, pc0), hsi3, at3)))
    case 0n Nt.Ins.jump{+f, +es} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      Iq.out.more.at(nr, Iq.InsBound(hp, 0n, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.jump{f, es}, vs, st, mc, 0n, I.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.jump{+f, +es} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, I.Env.ds(ev)), d), hvi0)
      +hd_le = K.and.r(Va.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, I.Env.ds(ev)), d), hvi0)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), v1)
      Iq.exec.jump.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), p, f, es, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hd_le, hiw0, hsi, hb0, at,
        +ws_args => +g => +body_f => +at_f => +k1 => +m1 => +kc_f => w => +f0 => +ar0 => +hf => _ => eo1 => co1 => hsi_1 => at_1 =>
          Iq.exec.sub(nr, hp, p, ev, g, cl, Bool.not(bank), body_f, ws_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1), Nt.Fn.depth(g, I.Env.ds(ev)), eo1, hsi_1,
            +eo2 => +hsi2 => ruled.ins(nr, hp, p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, I.Env.at(ev, g), ly, cl, Bool.not(bank), ws_args, st,
              Iq.Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(g, I.Env.ds(ev)), eo2, co1, hsi2, at_1)))
    case 0n Nt.Ins.goto{+e, +es} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      Iq.out.more.at(nr, Iq.InsBound(hp, 0n, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.goto{e, es}, vs, st, mc, 0n, I.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.goto{+e, +es} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), hvi0)
      +hd14 = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), hvi0)
      +v2 = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), v1)
      +hany = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), v1)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.all_valid(es, t), v2)
      +hves = K.and.r(Va.Exp.is_valid(e, t), Va.Exp.all_valid(es, t), v2)
      Iq.exec.goto.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), Iq.ExpRun(nr, e, vs, st), p, e, es, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hve, hves, hany, hd14, hiw0, hsi, hb0, at,
        +ws_args => +g => +body_g => +at_g => +k1 => +m1 => +kc_g => w => +f0 => +ar0 => +hf => _ => eo1 => co1 => hsi_1 => at_1 =>
          Iq.exec.sub(nr, hp, p, ev, g, cl, Bool.not(bank), body_g, ws_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1), Nt.Fn.depth(g, I.Env.ds(ev)), eo1, hsi_1,
            +eo2 => +hsi2 => ruled.ins(nr, hp, p, body_g, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, I.Env.at(ev, g), ly, cl, Bool.not(bank), ws_args, st,
              Iq.Mch.step0(nr, mc, ev, k1, m1), U32.add(at_g, 1), kc_g, Nt.Fn.depth(g, I.Env.ds(ev)), eo2, co1, hsi2, at_1)))

# A hop
# -----

def hop.ins(+nr: Ck.Rule, +hp: Nat, nf: Nat, c: Nt.Ins, +r: Cd.Out, +ev: I.Env, +ly: Li.Le(Bd.Most(I.Env.fs(ev)), hp), +cl: H.Cal, +bank: Bool,
  +vs: List<&2, Nt.Wd>, +st: I.St, +mc: I.Mch, +pc: U32, +kc: U32, +d: Nat,
  +eo: Hq.EnvOk(nr, ev, cl, I.Mch.m(mc), d), +co: I.CodeOk(ev, c, r, vs, I.Mch.m(mc), pc, kc, d),
  +hsi: H.SI(ev, cl, bank, vs, st, I.Mch.m(mc)), at: H.AtF(ev, cl, bank, mc, pc)) ->
  Hq.ExecOut(nr, Iq.InsBound(hp, nf, c, I.Env.fs(ev)), nf, ev, cl, c, vs, st, mc):
  match nf c co:
    case +nf0 Nt.Ins.let{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      Hq.exec.let.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hve, hvs_top, htop0, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.if{+o, +x, +y, +h_ins, +m_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), m_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvm = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), m_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), v1)
      +hvh = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), h_ins, t, fs, I.Env.ds(ev), d), v1)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v2)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v2)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v3)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v3)
      Hq.exec.if.of(nr, hp, Iq.ExpRun(nr, x, vs, st), Iq.ExpRun(nr, y, vs, st), nf0, o, x, y, h_ins, m_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, h_ins, Cd.Ins.code(m_ins, t, r), ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvh, (hvs_top, po)), hsi1, at1),
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, m_ins, r, ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvm, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.cell{+ct, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.all_valid(es, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      Hq.exec.cell.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), nf0, ct, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.store{+a, +i, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      Hq.exec.store.of(nr, hp, Iq.ExpRun(nr, a, vs, st), nf0, a, i, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hva, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.set{+i, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Reg.is_set(i) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Reg.is_set(i) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hi8 = K.and.l(Va.Reg.is_set(i), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Reg.is_set(i), Va.Exp.is_valid(e, t), v1)
      Hq.exec.set.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, i, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, hi8, eo, hvs_top, htop0, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.put{+a, +x, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(e, t), v1)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(x, t), v2)
      +hvx = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(x, t), v2)
      Hq.exec.put.of(nr, hp, nf0, a, x, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        I.wd.place.split(Iq.ExpRun(nr, a, vs, st), Iq.ExpRun(nr, x, vs, st)), eo, hvs_top, htop0, hva, hvx, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.grow{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hvq = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq)
      +hvd = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      Hq.exec.grow.of(nr, hp, False{}, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, K.and.r(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq), hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.flat_get{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      Hq.exec.flat_get.of(nr, hp, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.flat_set{+a, +e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.is_valid(a, t) && Va.Exp.is_valid(e, t), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, t, fs, I.Env.ds(ev), d), hvi0)
      +hva = K.and.l(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      +hve = K.and.r(Va.Exp.is_valid(a, t), Va.Exp.is_valid(e, t), v1)
      Hq.exec.flat_set.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, a, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hva, hve, hiw0, hsi, hb0, at,
        +st2 => +k1 => +m1 => +pc1 => +kc1 => +s3 => po => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, vs, st2, Iq.Mch.step0(nr, mc, ev, k1, m1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), (hvd, (hvs_top, po)), hsi1, at1))
    case +nf0 Nt.Ins.flat_grow{+e, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +hvq = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq)
      +hvd = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      Hq.exec.grow.of(nr, hp, True{}, nf0, e, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        eo, hvs_top, htop0, hve, K.and.r(Va.Exp.is_valid(e, t), Va.Exp.is_asked(Re.Nums.has_host(I.Env.n(ev)), e), hvq), hiw0, hsi, hb0, at,
        +w => +st2 => +k1 => +m1 => +pc1 => +kc1 => +gs1 => +s3 => pc0 => hsi1 => at1 =>
          hop.ins(nr, hp, nf0, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w), st2, Iq.Mch.step(nr, mc, ev, k1, m1, gs1), pc1, kc1, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m1, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, w, m1, pc1, kc1, d, hvd, pc0), hsi1, at1))
    case +nf0 Nt.Ins.ret{+e} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      Hq.exec.ret.of(nr, hp, Iq.ExpRun(nr, e, vs, st), nf0, e, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hvi0, hiw0, hsi, hb0, at)
    case +nf0 Nt.Ins.trap{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, hb0}}}}:
      Hq.exec.trap(nr, hp, nf0, r, ev, cl, bank, vs, st, mc, pc, kc, d, eo, hsi, hb0, at)
    case 0n Nt.Ins.call{+u, +es, +d_ins} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      Hq.out.more.at(nr, Iq.InsBound(hp, 0n, Nt.Ins.call{u, es, d_ins}, I.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.call{u, es, d_ins}, vs, st, mc, 0n, I.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.call{+u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +hcv = K.and.r(Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d), hcv)
      Hq.exec.call.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), p, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hd_lt, hiw0, hsi, hb0, at,
        +ws_args => +body_f => +at_f => +pc_c => +k1 => +m1 => +kc_f => +f0 => +ar0 => +hf => eo1 => co1 => hsi_1 => at_1 =>
          Iq.exec.sub(nr, hp, p, ev, Nt.Fn.rt{u}, H.Cal.push(cl, pc_c, bank, vs), False{}, body_f, ws_args, st, Iq.Mch.step0(nr, mc, ev, k1, m1), Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), eo1, hsi_1,
            +eo2 => +hsi2 => ruled.ins(nr, hp, p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, I.Env.at(ev, Nt.Fn.rt{u}), ly, H.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st,
              Iq.Mch.step0(nr, mc, ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), eo2, co1, hsi2, at_1)),
        Mq.mark(nr, hp, p, ev, H.Cal.saved(cl), bank, vs, st, mc, u, ly),
        +w_out => +st2 => +k1 => +k2 => +m2 => +pc_c => +kc_a => +gs2 => +s3 => pc0 => hsi2 => at2 =>
          hop.ins(nr, hp, 1n+p, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w_out), st2, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k1, m2), ev, k2, m2, gs2),
            U32.add(pc_c, 4), kc_a, d, Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m2, d, s3, eo),
            I.code_ok.snoc(ev, d_ins, r, vs, w_out, m2, U32.add(pc_c, 4), kc_a, d, hvd, pc0), hsi2, at2))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t), Va.Exp.all_valid(es, t), v2)
      +v4 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +hva = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +v5 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      Hq.exec.fix.of(nr, hp, Iq.ExpRun(nr, x, vs, st), Iq.ExpRun(nr, y, vs, st), 0n, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hva, hiw0, hsi, hb0, at,
        +wa => +st2 => +k_all => +m_d => +pc_d => +kc_d => +gs1 => +s3 => pc0 => hsi_d => at_d =>
          hop.ins(nr, hp, 0n, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, wa), st2, Iq.Mch.step(nr, mc, ev, k_all, m_d, gs1), pc_d, kc_d, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m_d, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, wa, m_d, pc_d, kc_d, d, hvd, pc0), hsi_d, at_d),
        +p0 => eq => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ =>
          K.zero.succ(Hq.ExecOut(nr, Iq.InsBound(hp, 1n+p0, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+p0, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc), p0, eq))
    case 1n++p Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d_ins} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +hvd = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), d_ins, 1n+t, fs, I.Env.ds(ev), d), hvi0)
      +v2 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +hcv = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t) && Va.Exp.all_valid(es, t), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, I.Env.ds(ev), d), v1)
      +hd_lt = K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), d), hcv)
      +v3 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t), Va.Exp.all_valid(es, t), v2)
      +hves = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t) && Va.Exp.is_valid(a, t), Va.Exp.all_valid(es, t), v2)
      +v4 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +hva = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t) && Va.Exp.is_valid(y, t), Va.Exp.is_valid(a, t), v3)
      +v5 = K.and.l(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Va.Exp.is_valid(x, t), Va.Exp.is_valid(y, t), v4)
      +hvo = K.and.l(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      +hvx = K.and.r(Nt.Test.is_valid(o), Va.Exp.is_valid(x, t), v5)
      +m0 = I.FixM0(u, es, t, Cd.Ins.code(d_ins, 1n+t, r))
      Hq.exec.fix.of(nr, hp, Iq.ExpRun(nr, x, vs, st), Iq.ExpRun(nr, y, vs, st), 1n+p, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hvo, hvx, hvy, hva, hiw0, hsi, hb0, at,
        +wa => +st2 => +k_all => +m_d => +pc_d => +kc_d => +gs1 => +s3 => pc0 => hsi_d => at_d =>
          hop.ins(nr, hp, 1n+p, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, wa), st2, Iq.Mch.step(nr, mc, ev, k_all, m_d, gs1), pc_d, kc_d, d,
            Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m_d, d, s3, eo), I.code_ok.snoc(ev, d_ins, r, vs, wa, m_d, pc_d, kc_d, d, hvd, pc0), hsi_d, at_d),
        +p0 => eq => +k_t => +m_t => +pc_t => +kc_t => +hk_t => +s3_t => +ef_st => eo_t => +po_m0 => hsi_t => at_t =>
          +ep = K.succ.inj(p, p0, eq)
          +ht_m0 = I.po.top(ev, m0, m_t, pc_t, kc_t, po_m0)
          +hiw_m0 = I.po.iwo(ev, m0, m_t, pc_t, kc_t, po_m0)
          hb_t = I.po.blk(ev, m0, m_t, pc_t, kc_t, po_m0)
          %ep : Hq.ExecOut(nr, Iq.InsBound(hp, 1n+_, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, fs), 1n+_, ev, cl, Nt.Ins.fix{o, x, y, a, u, es, d_ins}, vs, st, mc)
          Hq.exec.fix.false.exps(nr, hp, Iq.ExpsRun(nr, es, vs, st), p, o, x, y, a, u, es, d_ins, r, ev, cl, bank, vs, st, mc, k_t, m_t, pc_t, kc_t, d,
            {==}, hk_t, s3_t, ef_st, eo_t, hvs_top, hves, hd_lt, ht_m0, hiw_m0, hsi_t, hb_t, at_t,
            +ws_args => +body_f => +at_f => +pc_c => +k1 => +m1 => +kc_f => +f0 => +ar0 => +hf => eo1 => co1 => hsi_1 => at_1 =>
              Iq.exec.sub(nr, hp, p, ev, Nt.Fn.rt{u}, H.Cal.push(cl, pc_c, bank, vs), False{}, body_f, ws_args, st, Iq.Mch.step0(nr, Iq.Mch.step0(nr, mc, ev, k_t, m_t), ev, k1, m1), Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), eo1, hsi_1,
                +eo2 => +hsi2 => ruled.ins(nr, hp, p, body_f, Cd.Out{0, Nv.Wds.length(ws_args), Nil{}}, I.Env.at(ev, Nt.Fn.rt{u}), ly, H.Cal.push(cl, pc_c, bank, vs), False{}, ws_args, st,
                  Iq.Mch.step0(nr, Iq.Mch.step0(nr, mc, ev, k_t, m_t), ev, k1, m1), U32.add(at_f, 1), kc_f, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev)), eo2, co1, hsi2, at_1)),
            +w_out => +st2 => +k1 => +k2 => +k3 => +m3 => +pc3 => +kc3 => +gs2 => +s3 => pc0 => hsi3 => at3 =>
              hop.ins(nr, hp, 1n+p, d_ins, r, ev, ly, cl, bank, Nt.Wds.snoc(vs, w_out), st2,
                Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step(nr, Iq.Mch.step0(nr, mc, ev, k_t, m3), ev, k1, m3, I.Mch.gs(mc)), ev, k2, m3, gs2), ev, k3, m3, gs2),
                pc3, kc3, d, Hq.eo.same3(nr, ev, cl, I.Mch.m(mc), m3, d, s3, eo),
                I.code_ok.snoc(ev, d_ins, r, vs, w_out, m3, pc3, kc3, d, hvd, pc0), hsi3, at3)))
    case 0n Nt.Ins.jump{+f, +es} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      Hq.out.more.at(nr, Iq.InsBound(hp, 0n, Nt.Ins.jump{f, es}, I.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.jump{f, es}, vs, st, mc, 0n, I.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.jump{+f, +es} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, I.Env.ds(ev)), d), hvi0)
      +hd_le = K.and.r(Va.Exp.all_valid(es, t) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, I.Env.ds(ev)), d), hvi0)
      +hves = K.and.l(Va.Exp.all_valid(es, t), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), v1)
      Hq.exec.jump.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), p, f, es, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, eo, hvs_top, htop0, hves, hd_le, hiw0, hsi, hb0, at)
    case 0n Nt.Ins.goto{+e, +es} Tuple{_, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      Hq.out.more.at(nr, Iq.InsBound(hp, 0n, Nt.Ins.goto{e, es}, I.Env.fs(ev)), 0n, ev, cl, bank, Nt.Ins.goto{e, es}, vs, st, mc, 0n, I.Mch.m(mc), pc, {==}, {==}, at)
    case 1n++p Nt.Ins.goto{+e, +es} Tuple{+hvi0, Tuple{+hvs_top, Tuple{+htop0, Tuple{+hiw0, hb0}}}}:
      +fs = I.Env.fs(ev)
      +t = Nv.Wds.length(vs)
      +v1 = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), hvi0)
      +hd14 = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), hvi0)
      +v2 = K.and.l(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), v1)
      +hany = K.and.r(Va.Exp.is_valid(e, t) && Va.Exp.all_valid(es, t), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), v1)
      +hve = K.and.l(Va.Exp.is_valid(e, t), Va.Exp.all_valid(es, t), v2)
      +hves = K.and.r(Va.Exp.is_valid(e, t), Va.Exp.all_valid(es, t), v2)
      Hq.exec.goto.of(nr, hp, Iq.ExpsRun(nr, es, vs, st), Iq.ExpRun(nr, e, vs, st), p, e, es, r, ev, cl, bank, vs, st, mc, pc, kc, d,
        {==}, {==}, eo, hvs_top, htop0, hve, hves, hany, hd14, hiw0, hsi, hb0, at)
