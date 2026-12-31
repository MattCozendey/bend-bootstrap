# sim_end.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./own_sim_env.bend as SeQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as Me0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt

def Atom.word(+own9: Ow.Own, +p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val) -> Data:
  Gc.And(SeQ0.Evals(own9, Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{})))

def atom.word.of(+own9: Ow.Own, p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -a: Nat, at: SpQ.At(own9, x, p, a), +b: Fl.Atom, +v: Fl.Val,
  h: Gc.And(SeQ.Exp.holds(own9, Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{})))) -> Atom.word(own9, p, b, v):
  match p at h:
    case Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{live, _} Tuple{holds, good}:
      (SeQ0.exp.eval(own9, Sl.Atom.exp(env, b), x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds), good)

def atom.word(+own9: Ow.Own, +b: Fl.Atom, +p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -a: Nat, +at: SpQ.At(own9, x, p, a), fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, e: {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>}) -> Atom.word(own9, p, b, v):
  atom.word.of(own9, p, x, fine, a, at, b, v, Me0.atom.holds(own9, b, p, x, a, at, fits, v, e))

def frame.word(+own9: Ow.Own, p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -a: Nat, at: SpQ.At(own9, x, p, a)) -> SeQ0.Evals(own9, Sp.Pt.k(p), Re.Frames.tree(Sp.Pt.fs(p)), Sp.Pt.ls(p), Sp.Pt.h(p)):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{live, Tuple{_, Tuple{_, Tuple{_, Tuple{top, _}}}}}:
      SeQ0.exp.eval(own9, k, x, fine, h, live, Re.Frames.tree(fs), Sp.frames.value(fs), ls, top)

def test.one(+own9: Ow.Own, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +b: Bool, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> {Gv9.State.test(own9, SsQ.Here.state(own9, h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), e, ls), Some{w}, g) : {Nt.Exp.test.run(o, _, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}
      t
