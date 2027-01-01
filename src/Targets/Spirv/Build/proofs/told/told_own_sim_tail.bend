# sim_tail.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/own/sim_tail.bend as MeTz
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as SnQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv

def frames.head(+own9: Ow.Own, fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.tight(own9, x, h), +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), w)) ->
  {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{k, 0n}, ls) == Some{Me9.Frames.head(fs)} : Maybe<&2, Nt.Wd>}:
  match fs:
    case Nil{}:
      MeTz.head.of(own9, h, Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{k, 0n}, ls), Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}, ShQTz.load(own9, x, fine, h, ShQTz.tight.live(own9, x, h, live), Nt.Cell.frame{}, {==}, False{}, Re.Pair.trees(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.leaf{Nt.Wd.none{}}), w, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, {==}, {==}, k, ls, g))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      MeTz.head.of(own9, h, Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{k, 0n}, ls), Nt.Wd.hdr{2n+Fl.Val.length(vs), f}, ShQTz.load(own9, x, fine, h, ShQTz.tight.live(own9, x, h, live), Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(rest), Re.Val.tree(vs, True{})}}, w, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, {==}, {==}, k, ls, g))

def fun.code(+own9: Ow.Own, l: Nat, +f: Nt.Fn, +xs: Gc.Tree, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.tight(own9, x, h), +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), i)} : Maybe<&2, Nt.Wd>},
  holds: SsQ.Here.holds(own9, h, Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), i))) -> {Nt.State.exp(SsQ.Here.state(own9, h), Sl.Exp.code(ea), ls) == Some{Me9.Held.head(l, Nt.Wd.fun{f}, f)} : Maybe<&2, Nt.Wd>}:
  match l:
    case 0n:
      MeTz.if.pick(own9, False{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.fun{f}, SnQ.test.one(own9, h, Nt.Test.ptr{}, ea, ls, Nt.Wd.fun{f}, False{}, g, {==}), g)
    case 1n+(+p):
      MeTz.if.pick(own9, True{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.hdr{2n+p, f}, SnQ.test.one(own9, h, Nt.Test.ptr{}, ea, ls, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, True{}, g, {==}),
        MeTz.head.of(own9, h, Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{ea, 0n}, ls), Nt.Wd.hdr{2n+p, f}, ShQTz.load(own9, x, fine, h, ShQTz.tight.live(own9, x, h, live), Nt.Cell.fun{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, {==}, {==}, ea, ls, g)))

def exp.code(+own9: Ow.Own, l: Nat, +f: Nt.Fn, +xs: Gc.Tree, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.tight(own9, x, h), +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Tree.word(Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), i)} : Maybe<&2, Nt.Wd>},
  holds: SsQ.Here.holds(own9, h, Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), Sv.Tree.word(Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), i))) -> {Nt.State.exp(SsQ.Here.state(own9, h), Sl.Exp.code(ea), ls) == Some{Me9.Held.head(l, Nt.Wd.exp{f}, f)} : Maybe<&2, Nt.Wd>}:
  match l:
    case 0n:
      MeTz.if.pick(own9, False{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.exp{f}, SnQ.test.one(own9, h, Nt.Test.ptr{}, ea, ls, Nt.Wd.exp{f}, False{}, g, {==}), g)
    case 1n+(+p):
      MeTz.if.pick(own9, True{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.hdr{2n+p, f}, SnQ.test.one(own9, h, Nt.Test.ptr{}, ea, ls, Nt.Wd.ptr{Nt.Cell.exp{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, True{}, g, {==}),
        MeTz.head.of(own9, h, Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{ea, 0n}, ls), Nt.Wd.hdr{2n+p, f}, ShQTz.load(own9, x, fine, h, ShQTz.tight.live(own9, x, h, live), Nt.Cell.exp{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}, Nt.Wd.ptr{Nt.Cell.exp{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, {==}, {==}, ea, ls, g)))
