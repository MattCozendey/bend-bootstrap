# sim_env.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_env.bend as Me9
import ./sim_heap.bend as ShQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../sim_heap.bend as Sh
import ../../../Native/impl.bend as Nt
import ./sim_array.bend as SyQ
import ../../impl.bend as Sl

def load.eval(e: Nt.Exp, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Me9.Load.holds(e, i, z, ls, h)) ->
  Me9.Evals(Nt.Exp.load{e, i}, z, ls, h):
  match e holds:
    case Nt.Exp.loc{+l} Tuple{+w, Tuple{+t, Tuple{+d, Tuple{+zs, Tuple{g, Tuple{no, Tuple{c, at}}}}}}}:
      ShQ.load(x, fine, h, live, t, no, d, zs, w, c, i, z, at, value, Nt.Exp.loc{l}, ls, Me9.exp.loc(h, l, ls, w, g))
    case Nt.Exp.imm{+u} _: Empty.absurd(Me9.Evals(Nt.Exp.load{Nt.Exp.imm{u}, i}, z, ls, h), holds)
    case Nt.Exp.reg{+u} _: Empty.absurd(Me9.Evals(Nt.Exp.load{Nt.Exp.reg{u}, i}, z, ls, h), holds)
    case Nt.Exp.load{+u, +v} _: Empty.absurd(Me9.Evals(Nt.Exp.load{Nt.Exp.load{u, v}, i}, z, ls, h), holds)
    case Nt.Exp.field{+j, +u, +v} _: Empty.absurd(Me9.Evals(Nt.Exp.load{Nt.Exp.field{j, u, v}, i}, z, ls, h), holds)
    case Nt.Exp.byte{+u, +v} _: Empty.absurd(Me9.Evals(Nt.Exp.load{Nt.Exp.byte{u, v}, i}, z, ls, h), holds)
    case Nt.Exp.op{+o, +u, +v} _: Empty.absurd(Me9.Evals(Nt.Exp.load{Nt.Exp.op{o, u, v}, i}, z, ls, h), holds)
    case Nt.Exp.if{+o, +u, +v, +a, +b} _: Empty.absurd(Me9.Evals(Nt.Exp.load{Nt.Exp.if{o, u, v, a, b}, i}, z, ls, h), holds)

def half.eval(+e: Nt.Exp, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Me9.Half.holds(e, z, ls, h)) -> Me9.Evals(e, z, ls, h):
  (+l, (+first, (+w, (+d, (+zs, (e1, (g, (c, at)))))))) = holds
  %Equal.sym(Nt.Exp, e, Sl.Exp.half(l, first), e1) : Me9.Evals(_, z, ls, h)
  SyQ.half(x, fine, h, live, first, l, ls, w, d, zs, z, value, g, c, at)

def exp.eval(e: Nt.Exp, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Me9.Exp.holds(e, z, ls, h)) -> Me9.Evals(e, z, ls, h):
  match e holds:
    case Nt.Exp.loc{+i} Tuple{+w, Tuple{g, c}}: (w, (Me9.exp.loc(h, i, ls, w, g), c))
    case Nt.Exp.imm{+w} c: (w, (Me9.exp.imm(h, w, ls), c))
    case Nt.Exp.load{e2, +i} c: load.eval(e2, i, x, fine, h, live, z, value, ls, c)
    case Nt.Exp.reg{+u} _: Empty.absurd(Me9.Evals(Nt.Exp.reg{u}, z, ls, h), holds)
    case Nt.Exp.field{+j, +u, +v} _: Empty.absurd(Me9.Evals(Nt.Exp.field{j, u, v}, z, ls, h), holds)
    case Nt.Exp.byte{+u, +v} _: Empty.absurd(Me9.Evals(Nt.Exp.byte{u, v}, z, ls, h), holds)
    case Nt.Exp.op{+o, +u, +v} _: Empty.absurd(Me9.Evals(Nt.Exp.op{o, u, v}, z, ls, h), holds)
    case Nt.Exp.if{+o, +u, +v, +a, +b} c: half.eval(Nt.Exp.if{o, u, v, a, b}, x, fine, h, live, z, value, ls, c)
