# sim_env.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as Me0
import ./own_sim_heap.bend as ShQ0
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ./own_sim_array.bend as SyQ0
import ../../../../../Compiler/Select/impl.bend as Sl

def exp.loc(+own9: Ow.Own, h: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}: g

def exp.imm(+own9: Ow.Own, h: Ss.Here, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}: {==}

def Evals(+own9: Ow.Own, e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And({Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, w)))

def load.eval(+own9: Ow.Own, e: Nt.Exp, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Me0.Load.holds(own9, e, i, z, ls, h)) ->
  Evals(own9, Nt.Exp.load{e, i}, z, ls, h):
  match e holds:
    case Nt.Exp.loc{+l} Tuple{+w, Tuple{+t, Tuple{+d, Tuple{+zs, Tuple{g, Tuple{no, Tuple{c, at}}}}}}}:
      ShQ0.load(own9, x, fine, h, live, t, no, d, zs, w, c, i, z, at, value, Nt.Exp.loc{l}, ls, exp.loc(own9, h, l, ls, w, g))
    case Nt.Exp.imm{+u} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.imm{u}, i}, z, ls, h), holds)
    case Nt.Exp.reg{+u} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.reg{u}, i}, z, ls, h), holds)
    case Nt.Exp.load{+u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.load{u, v}, i}, z, ls, h), holds)
    case Nt.Exp.field{+j, +u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.field{j, u, v}, i}, z, ls, h), holds)
    case Nt.Exp.byte{+u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.byte{u, v}, i}, z, ls, h), holds)
    case Nt.Exp.op{+o, +u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.op{o, u, v}, i}, z, ls, h), holds)
    case Nt.Exp.if{+o, +u, +v, +a, +b} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.if{o, u, v, a, b}, i}, z, ls, h), holds)

def half.eval(+own9: Ow.Own, +e: Nt.Exp, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Me0.Half.holds(own9, e, z, ls, h)) -> Evals(own9, e, z, ls, h):
  (+l, (+first, (+w, (+d, (+zs, (e1, (g, (c, at)))))))) = holds
  %Equal.sym(Nt.Exp, e, Sl.Exp.half(l, first), e1) : Evals(own9, _, z, ls, h)
  SyQ0.half(own9, x, fine, h, live, first, l, ls, w, d, zs, z, value, g, c, at)

def exp.eval(+own9: Ow.Own, e: Nt.Exp, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Me0.Exp.holds(own9, e, z, ls, h)) -> Evals(own9, e, z, ls, h):
  match e holds:
    case Nt.Exp.loc{+i} Tuple{+w, Tuple{g, c}}: (w, (exp.loc(own9, h, i, ls, w, g), c))
    case Nt.Exp.imm{+w} c: (w, (exp.imm(own9, h, w, ls), c))
    case Nt.Exp.load{e2, +i} c: load.eval(own9, e2, i, x, fine, h, live, z, value, ls, c)
    case Nt.Exp.reg{+u} _: Empty.absurd(Evals(own9, Nt.Exp.reg{u}, z, ls, h), holds)
    case Nt.Exp.field{+j, +u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.field{j, u, v}, z, ls, h), holds)
    case Nt.Exp.byte{+u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.byte{u, v}, z, ls, h), holds)
    case Nt.Exp.op{+o, +u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.op{o, u, v}, z, ls, h), holds)
    case Nt.Exp.if{+o, +u, +v, +a, +b} c: half.eval(own9, Nt.Exp.if{o, u, v, a, b}, x, fine, h, live, z, value, ls, c)
