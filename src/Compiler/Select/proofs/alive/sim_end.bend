# sim_end.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_pt.bend as SpQ
import ../../impl.bend as Sl
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_pt.bend as Sp
import ../sim_env.bend as Se
import ../rel.bend as Re
import ../../../../Shared/proofs/kit.bend as K
import ./sim_spec.bend as SsQ
import ../sim_end.bend as Me9
import ./sim_env.bend as SeQ

def atom.holds(b: Fl.Atom, p: Sp.Pt, -x: Ss.Fix, -a: Nat, at: SpQ.At(x, p, a), fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, +e: {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>}) ->
  Gc.And(Se.Exp.holds(Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{}))):
  match b p at:
    case Fl.Atom.loc{+i} Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{_, Tuple{_, Tuple{_, Tuple{rel, Tuple{_, Tuple{ge, _}}}}}}:
      ((%K.add.zero(i) : Se.Exp.holds(Sl.Env.at(env, _), Re.Tree.of(v), ls, h); Se.rel.at(y, i, env, 0n, ls, h, v, rel, e)), Sp.good.at(y, i, v, ge, e))
    case Fl.Atom.imm{+u} Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} _:
      +f = fits
      %K.some.inj(Fl.Val, u, v, e) : Gc.And(Ss.Here.holds(h, Re.Tree.of(_), Sl.Wd.of(u)), Ss.T(Re.Val.is_good(_, Re.Place.value{})))
      (Sp.flat.holds(u, h, f), Sp.flat.good(u, f))

def atom.word.of(p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), -a: Nat, at: SpQ.At(x, p, a), +b: Fl.Atom, +v: Fl.Val,
  h: Gc.And(Se.Exp.holds(Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{})))) -> Me9.Atom.word(p, b, v):
  match p at h:
    case Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{live, _} Tuple{holds, good}:
      (SeQ.exp.eval(Sl.Atom.exp(env, b), x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds), good)

def atom.word(+b: Fl.Atom, +p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), -a: Nat, +at: SpQ.At(x, p, a), fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, e: {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>}) -> Me9.Atom.word(p, b, v):
  atom.word.of(p, x, fine, a, at, b, v, atom.holds(b, p, x, a, at, fits, v, e))

def frame.word(p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), -a: Nat, at: SpQ.At(x, p, a)) -> Se.Evals(Sp.Pt.k(p), Re.Frames.tree(Sp.Pt.fs(p)), Sp.Pt.ls(p), Sp.Pt.h(p)):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{live, Tuple{_, Tuple{_, Tuple{_, Tuple{top, _}}}}}:
      SeQ.exp.eval(k, x, fine, h, live, Re.Frames.tree(fs), Sp.frames.value(fs), ls, top)
