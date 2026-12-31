# gc_reach.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_ensure.bend as En0
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_reach.bend as Me0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Se
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M

def Reach(+own9: Gv9.Low, +y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.Alt(
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({En0.Ensure(own9, k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
      Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end), Sp.Le(e, end))))))),
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({En0.Ensure(own9, k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
      Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h)))))))

def reach.no(+own9: Gv9.Low, +y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +h: Hp.Eng, +end: Nat, run: {En0.Ensure(own9, k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
  pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h), lt: Sp.Le(1n+end, e), why: En.Stopped(y, g, h), room: Me0.Roomy(y, lq, g, e)) -> Reach(own9, y, lq, k, e, m, r, g, fs):
  match lq room:
    case Sp.Lim.none{} _:
      Inr{(h, (end, (run, (gr, ({==}, why)))))}
    case Sp.Lim.most{+l, +a0} Inl{there}:
      Se.no.both(Reach(own9, y, Sp.Lim.most{l, a0}, k, e, m, r, g, fs), end, e, lt, K.le.trans(e, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end, there, Me0.grown.end(g, h, end, pg, gr)))
    case Sp.Lim.most{+l, +a0} Inr{Tuple{nil, rm}}:
      Me0.stop.no(Reach(own9, y, Sp.Lim.most{l, a0}, k, e, m, r, g, fs), y, g, h, e, end, pg, lt, nil, rm, why)

def reach.of(+own9: Gv9.Low, +y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, s: En0.Ensured(own9, y, k, e, m, r, g, fs), room: Me0.Roomy(y, lq, g, e)) -> Reach(own9, y, lq, k, e, m, r, g, fs):
  (+h, (+end, (+ok, (run, (pg, (gr, (up, alt))))))) = s
  match alt:
    case Inl{(o, le)}:
      Inl{(h, (end, ((%o : {En0.Ensure(own9, k, e, m, r, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res}; run
          : {En0.Ensure(own9, k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res}), (pg, (gr, (up, le))))))}
    case Inr{(o, (lt, why))}:
      reach.no(own9, y, lq, k, e, m, r, g, fs, h, end, (%o : {En0.Ensure(own9, k, e, m, r, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res}; run
        : {En0.Ensure(own9, k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res}), pg, gr, lt, why, room)

def ensured.eng(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, g: Hp.Eng,
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +fuel: Sp.Le(2n+Hp.Eng.max(g), k)) -> En0.Ensured(own9, y, k, e, m, r, g, fs):
  match g ok:
    case Hp.Eng{+pages, +max, +oks} Tuple{le, most}:
      En0.ensure.run(own9, k, y, fs, found, some, e, m, r, pages, max, M.le.or(e, Sp.Regs.end(r)), oks, pg, le, most, K.le.trans(2n+max, k, Nat.add(k, pages), fuel, K.le.add(k, pages)))

def reach.eng(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +fuel: Sp.Le(2n+Hp.Eng.max(g), k), room: Me0.Roomy(y, lq, g, e)) -> Reach(own9, y, lq, k, e, m, r, g, fs):
  reach.of(own9, y, lq, k, e, m, r, g, fs, ensured.eng(own9, k, y, fs, found, some, e, m, r, g, pg, ok, fuel), room)
