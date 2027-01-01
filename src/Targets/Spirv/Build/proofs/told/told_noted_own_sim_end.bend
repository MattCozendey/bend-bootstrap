# own_sim_end.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ./told_own_sim_env.bend as SeQTz
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as Me0

def atom.holds(+own9: Ow.Own, +top9: Tp.Top, b: Fl.Atom, p: Sp.Pt, -x: Ss.Fix, -a: Nat, at: SpQ0Tz.At(own9, top9, x, p, a), fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, +e: {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>}) ->
  Gc.And(SeQ.Exp.holds(own9, Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{}))):
  match b p at:
    case Fl.Atom.loc{+i} Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{_, Tuple{_, Tuple{_, Tuple{rel, Tuple{_, Tuple{ge, _}}}}}}:
      ((%K.add.zero(i) : SeQ.Exp.holds(own9, Sl.Env.at(env, _), Re.Tree.of(v), ls, h); SeQ.rel.at(own9, y, i, env, 0n, ls, h, v, rel, e)), Sp.good.at(y, i, v, ge, e))
    case Fl.Atom.imm{+u} Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} _:
      +f = fits
      %K.some.inj(Fl.Val, u, v, e) : Gc.And(SsQ.Here.holds(own9, h, Re.Tree.of(_), Sl.Wd.of(u)), Ss.T(Re.Val.is_good(_, Re.Place.value{})))
      (SpQ.flat.holds(own9, u, h, f), Sp.flat.good(u, f))

def atom.word.of(+own9: Ow.Own, +top9: Tp.Top, p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -a: Nat, at: SpQ0Tz.At(own9, top9, x, p, a), +b: Fl.Atom, +v: Fl.Val,
  h: Gc.And(SeQ.Exp.holds(own9, Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{})))) -> Me0.Atom.word(own9, p, b, v):
  match p at h:
    case Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{live, _} Tuple{holds, good}:
      (SeQTz.exp.eval(own9, Sl.Atom.exp(env, b), x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds), good)

def atom.word(+own9: Ow.Own, +top9: Tp.Top, +b: Fl.Atom, +p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -a: Nat, +at: SpQ0Tz.At(own9, top9, x, p, a), fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, e: {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>}) -> Me0.Atom.word(own9, p, b, v):
  atom.word.of(own9, top9, p, x, fine, a, at, b, v, atom.holds(own9, top9, b, p, x, a, at, fits, v, e))

def frame.word(+own9: Ow.Own, +top9: Tp.Top, p: Sp.Pt, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -a: Nat, at: SpQ0Tz.At(own9, top9, x, p, a)) -> Tp.Held(own9, top9, Sp.Pt.k(p), Sp.Pt.fs(p), Sp.Pt.ls(p), Sp.Pt.h(p)):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{live, Tuple{_, Tuple{_, Tuple{_, Tuple{top, Tuple{_, Tuple{_, tp}}}}}}}:
      Tp.held(own9, top9, k, fs, ls, h, tp, SeQTz.exp.eval(own9, k, x, fine, h, live, Re.Frames.tree(fs), Sp.frames.value(fs), ls, top))
