# sim_end.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_pt.bend as SpQ
import ./sim_env.bend as SeQ
import ./sim_spec.bend as SsQ
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../rel.bend as Re
import ../../impl.bend as Sl
import ../sim_pt.bend as Sp
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Native/impl.bend as Nt

def atom.holds(+own9: Ow.Own, b: Fl.Atom, p: Sp.Pt, -x: Ss.Fix, -a: Nat, at: SpQ.At(own9, x, p, a), fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, +e: {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>}) ->
  Gc.And(SeQ.Exp.holds(own9, Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{}))):
  match b p at:
    case Fl.Atom.loc{+i} Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{_, Tuple{_, Tuple{_, Tuple{rel, Tuple{_, Tuple{ge, _}}}}}}:
      ((%K.add.zero(i) : SeQ.Exp.holds(own9, Sl.Env.at(env, _), Re.Tree.of(v), ls, h); SeQ.rel.at(own9, y, i, env, 0n, ls, h, v, rel, e)), Sp.good.at(y, i, v, ge, e))
    case Fl.Atom.imm{+u} Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} _:
      +f = fits
      %K.some.inj(Fl.Val, u, v, e) : Gc.And(SsQ.Here.holds(own9, h, Re.Tree.of(_), Sl.Wd.of(u)), Ss.T(Re.Val.is_good(_, Re.Place.value{})))
      (SpQ.flat.holds(own9, u, h, f), Sp.flat.good(u, f))

def Atom.word(+own9: Ow.Own, +p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val) -> Data:
  Gc.And(SeQ.Evals(own9, Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{})))

def atom.word.of(+own9: Ow.Own, p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -a: Nat, at: SpQ.At(own9, x, p, a), +b: Fl.Atom, +v: Fl.Val,
  h: Gc.And(SeQ.Exp.holds(own9, Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{})))) -> Atom.word(own9, p, b, v):
  match p at h:
    case Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{live, _} Tuple{holds, good}:
      (SeQ.exp.eval(own9, Sl.Atom.exp(env, b), x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds), good)

def atom.word(+own9: Ow.Own, +b: Fl.Atom, +p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -a: Nat, +at: SpQ.At(own9, x, p, a), fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, e: {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>}) -> Atom.word(own9, p, b, v):
  atom.word.of(own9, p, x, fine, a, at, b, v, atom.holds(own9, b, p, x, a, at, fits, v, e))

def frame.word(+own9: Ow.Own, p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -a: Nat, at: SpQ.At(own9, x, p, a)) -> SeQ.Evals(own9, Sp.Pt.k(p), Re.Frames.tree(Sp.Pt.fs(p)), Sp.Pt.ls(p), Sp.Pt.h(p)):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{live, Tuple{_, Tuple{_, Tuple{_, Tuple{top, _}}}}}:
      SeQ.exp.eval(own9, k, x, fine, h, live, Re.Frames.tree(fs), Sp.frames.value(fs), ls, top)

def test.one(+own9: Ow.Own, h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +b: Bool, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(SsQ.Here.state(own9, h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), e, ls), Some{w}, g) : {Nt.Exp.test.run(o, _, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}
      t
