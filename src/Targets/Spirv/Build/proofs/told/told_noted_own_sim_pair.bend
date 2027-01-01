# own_sim_pair.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_own_sim_end.bend as SnQ0Tz
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv

def load.pair(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, p, a), +w: Nt.Wd, +i: Ss.Here, +q: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +holds: SsQ.Here.holds(own9, i, Re.Tree.of(Fl.Val.tup{q, u, v}), w)) ->
  Gc.And(SeQ.Exp.holds(own9, Nt.Exp.load{Sp.Pt.loc(p), 0n}, Re.Tree.of(u), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i), SeQ.Exp.holds(own9, Nt.Exp.load{Sp.Pt.loc(p), 1n}, Re.Tree.of(v), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i)):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      +g = {(%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)) : {Nt.Wds.get(Nt.Wds.snoc(ls, w), n) == Some{w} : Maybe<&2, Nt.Wd>}}
      +zs = Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v))
      ((w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))), (w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))))

def get.new(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(SsQ.Here.state(own9, i), Sp.Pt.loc(p), Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      SeQ.exp.loc(own9, i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

def again(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +w: Nt.Wd,
  +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt))) -> Hp.Ex(Sv.Ad, a => StQ.Given(own9, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, v, a)):
  StQ.given.word(own9, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, v, SnQ0Tz.atom.word(own9, top9, b, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), x, fine, room, SpQ0Tz.at.local(own9, top9, x, 0n, room, pt, at, w, Sp.Pt.h(pt), live, ShQ.after.refl(own9, Sp.Pt.h(pt))), fits, v, ev))
