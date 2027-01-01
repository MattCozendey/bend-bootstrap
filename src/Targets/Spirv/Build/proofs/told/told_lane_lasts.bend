# lane_lasts.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ../lane_lasts.bend as MeTz
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane/sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ./told_noted_sim_spec.bend as NoTz
import ./told_own_heap.bend as OwTz
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Select/proofs/sim_memory.bend as Sm
import ../../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ./told_own_sim_pt.bend as SpQTz
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../../Compiler/Select/proofs/own/sim_entry.bend as EQ
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/proofs/view.bend as Vf

def Is.said(+own9: Ow.Own, +h0: Ss.Here, +x: Ss.Fix, +k: Nat, +c: Ss.Call, +p: Nat, +nr: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(MeTz.Words(), ws => Hp.Ex(Ss.Here, h => Gc.And(MeTz.Said(own9, h0, k, nr, Ss9Q.Go.leg(p, o, ws, SsQ.Here.state(own9, h)), c, ws, Tp.Here.mem(h)),
    Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(o, c))), Gc.And(SsQTz.Here.tight(own9, x, h), Gc.And(SsQ.Here.all(own9, h, Ss.Call.trees(c), ws), Gc.And(Ss.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

def is.top(+own9: Ow.Own, +t: Tp.Top, +k: Nat, +e9: {Tp.Top.len(t) == k : Nat}, +gs: MeTz.Funs(), +h0: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, +nr: Nt.Res, a: NoTz.Is.callk(own9, t, gs, h0, x, c, p, nr)) -> Is.said(own9, h0, x, k, c, p, nr):
  (+o, (+ws, (+h, (m, r)))) = a
  (o, (ws, (h, (MeTz.said.top(own9, h0, t, k, e9, nr, Ss9Q.Go.leg(p, o, ws, SsQ.Here.state(own9, h)), c, ws, h, m), r))))

def is.one(+own9: Ow.Own, +gs: MeTz.Funs(), +h0: Ss.Here, +x: Ss.Fix, +l: MeTz.Fms(), +c: Ss.Call, +p: Nat, +nr: Nt.Res, a: NoTz.Is.call(own9, gs, h0, x, l, c, p, nr)) -> Is.said(own9, h0, x, MeTz.Len(l), c, p, nr):
  (+o, (+ws, (+h, (m, r)))) = a
  (o, (ws, (h, (MeTz.said.one(own9, h0, l, nr, Ss9Q.Go.leg(p, o, ws, SsQ.Here.state(own9, h)), c, ws, Tp.Here.mem(h), m), r))))

def out.store(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, fine: SsQ.Fix.fine(own9, x), live: SsQTz.Here.live(own9, x, h)) -> Hp.Ex(Nt.State, k => {Nt.State.store(SsQ.Here.state(own9, h), 0n, Sm.Slot()) == Some{k} : Maybe<&2, Nt.State>}):
  match x h fine live:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+yf, _} Tuple{+lv, _}:
      +end0 = Ow.Top(g)
      +ee = L.fst(Gc.Le(4n, end0), Gc.Le(Hp.Regs.most(y, r), end0), OwTz.top.of(own9, y, yf, q, max, r, g, new, old, lv))
      +k = {Ss.Here{Nt.Wds.set(m, 0n, Sm.Slot()), r, g, new, old} : Ss.Here}
      (SsQ.Here.state(own9, k), OwTz.store(own9, y, q, max, m, r, g, new, old, lv, 0n, Sm.Slot(), M.lt.of(0n, end0, K.le.trans(1n, 4n, end0, {==}, ee)), {==}))

def Out.at(+own9: Ow.Own, +fs: MeTz.Funs(), +x: Ss.Fix, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, q => Hp.Ex(Ss.Here, h => Hp.Ex(Nt.Ins, d => Hp.Ex(Nt.State, k => Gc.And({r == Leg.jump(q, Nt.Fn.rt{Sl.Rt.output()}, Sm.Args(), SsQ.Here.state(own9, h)) : Nt.Res}, Gc.And(SsQTz.Here.live(own9, x, h),
    Gc.And({Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.output()}), 4n) == Some{d} : Maybe<&2, Nt.Ins>}, {Ho.run(q, d, Sm.Args(), SsQ.Here.state(own9, h), fs) == Ho.done(Nt.Status.memory(), k) : Nt.Res})))))))

def out.of(+own9: Ow.Own, +fs: MeTz.Funs(), +x: Ss.Fix, +r: Nt.Res, +q: Nat, +h: Ss.Here, +e: {r == Leg.jump(q, Nt.Fn.rt{Sl.Rt.output()}, Sm.Args(), SsQ.Here.state(own9, h)) : Nt.Res}, +live: SsQTz.Here.live(own9, x, h), o: Hv.Output(fs), st: Hp.Ex(Nt.State, k => {Nt.State.store(SsQ.Here.state(own9, h), 0n, Sm.Slot()) == Some{k} : Maybe<&2, Nt.State>})) -> Out.at(own9, fs, x, r):
  match o st:
    case Tuple{+c, Tuple{+d, Tuple{+f, t}}} Tuple{+k, +g}:
      (q, (h, (MeTz.Out(c, d), (k, (e, (live, ((%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.output()}), Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.output()}, 4n, MeTz.Out(c, d)}}, f) : {Nt.Fun.code(_, 4n) == Some{MeTz.Out(c, d)} : Maybe<&2, Nt.Ins>}; {==}), MeTz.out.run(q, SsQ.Here.state(own9, h), k, fs, c, d, t, g))))))))

def outs(+own9: Ow.Own, +fs: MeTz.Funs(), +ag: Hv.Fine(fs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c0: Nt.Ins, +ls: MeTz.Words(), +s: Nt.State, o: NoTz.Outs(own9, x, Lg.run(n, c0, ls, s, fs))) -> Out.at(own9, fs, x, Leg.run(n, c0, ls, s, fs)):
  match o:
    case Tuple{+q, Tuple{+h, Tuple{+e, +live}}}:
      out.of(own9, fs, x, Leg.run(n, c0, ls, s, fs), q, h, Equal.trans(Nt.Res, Leg.run(n, c0, ls, s, fs), Lg.Strip(Lg.run(n, c0, ls, s, fs)), Leg.jump(q, Nt.Fn.rt{Sl.Rt.output()}, Sm.Args(), SsQ.Here.state(own9, h)), Lg.strip(n, c0, ls, s, fs), e), live, Hv.output(fs, ag), out.store(own9, x, h, fine, live))

def top.of(+own9: Ow.Own, +x: Ss.Fix, +p: Sp.Pt, +a: Nat, at: SpQTz.At(own9, x, p, a)) -> SeQ.Exp.holds(own9, Sp.Pt.k(p), Re.Frames.tree(Sp.Pt.fs(p)), Sp.Pt.ls(p), Sp.Pt.h(p)):
  (_, (_, (_, (_, (e, _))))) = at
  e

def top.start(+own9: Ow.Own, +il: Tp.Is.lane(own9), w: Fl.Way, vs: Fl.Val, +x: Ss.Fix, +room: Nat, +h: Ss.Here, +fs: MeTz.Fms(), +f: Nt.Fn, +ws: MeTz.Words(), suits: Ss.T(Ss.Way.suits(w, vs)), +all: SsQ.Here.all(own9, h, Re.Block.trees(w, f, vs, fs), ws),
  at: SpQTz.At(own9, x, Sp.Pt{E.Way.env(w, Fl.Val.length(vs)), E.Way.frame(w, Fl.Val.length(vs)), E.Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room)) -> MeTz.Has.top(own9, w, vs, ws, h, fs):
  match w vs:
    case Fl.Way.run{} +u:
      MeTz.top.loc(own9, il, ws, h, fs, Fl.Val.length(u), top.of(own9, x, Sp.Pt{E.Way.env(Fl.Way.run{}, Fl.Val.length(u)), E.Way.frame(Fl.Way.run{}, Fl.Val.length(u)), E.Way.words(Fl.Way.run{}, Fl.Val.length(u)), ws, h, u, fs}, room, at))
    case Fl.Way.exp{} +u:
      MeTz.top.loc(own9, il, ws, h, fs, 1n, top.of(own9, x, Sp.Pt{E.Way.env(Fl.Way.exp{}, Fl.Val.length(u)), E.Way.frame(Fl.Way.exp{}, Fl.Val.length(u)), E.Way.words(Fl.Way.exp{}, Fl.Val.length(u)), ws, h, u, fs}, room, at))
    case Fl.Way.fun{+d} +u:
      MeTz.top.loc(own9, il, ws, h, fs, 2n, top.of(own9, x, Sp.Pt{E.Way.env(Fl.Way.fun{d}, Fl.Val.length(u)), E.Way.frame(Fl.Way.fun{d}, Fl.Val.length(u)), E.Way.words(Fl.Way.fun{d}, Fl.Val.length(u)), ws, h, u, fs}, room, at))
    case Fl.Way.frame{} +u:
      Vf.val.at(12n, u, z => Ss.Way.suits(Fl.Way.frame{}, z), z => SsQ.Here.all(own9, h, Re.Block.trees(Fl.Way.frame{}, f, z, fs), ws) -> MeTz.Has.top(own9, Fl.Way.frame{}, z, ws, h, fs), suits, {==},
        v => hs => _ => a0 => MeTz.top.frame(own9, il, ws, h, fs, f, v, hs, EQ.two(own9, h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws, EQ.head(own9, h, Re.Tree.of(v), Gc.Tree.con{Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), Gc.Tree.nil{}}, ws, a0))))(all)
