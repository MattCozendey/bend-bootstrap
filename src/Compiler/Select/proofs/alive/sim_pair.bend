# sim_pair.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_pt.bend as SpQ
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_env.bend as Se
import ../../../../Book/impl.bend as Bk
import ./sim_spec.bend as SsQ
import ./sim_end.bend as SnQ
import ../sim_test.bend as St
import ../sim_heap.bend as Sh
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_val.bend as Sv
import ./sim_heap.bend as ShQ
import ./sim_env.bend as SeQ
import ./sim_atoms.bend as SaQ

def load.pair(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(x, p, a), +w: Nt.Wd, +i: Ss.Here, +q: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{q, u, v}), w)) ->
  Gc.And(Se.Exp.holds(Nt.Exp.load{Sp.Pt.loc(p), 0n}, Re.Tree.of(u), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i), Se.Exp.holds(Nt.Exp.load{Sp.Pt.loc(p), 1n}, Re.Tree.of(v), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i)):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      +g = {(%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)) : {Nt.Wds.get(Nt.Wds.snoc(ls, w), n) == Some{w} : Maybe<&2, Nt.Wd>}}
      +zs = Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v))
      ((w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))), (w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))))

def get.new(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(Ss.Here.state(i), Sp.Pt.loc(p), Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      Se.exp.loc(i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

def again(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +room: Nat, +pt: Sp.Pt, +at: SpQ.At(x, pt, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +w: Nt.Wd,
  +live: SsQ.Here.live(x, Sp.Pt.h(pt))) -> Hp.Ex(Sv.Ad, a => St.Given(Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, v, a)):
  St.given.word(Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, v, SnQ.atom.word(b, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), x, fine, room, SpQ.at.local(x, 0n, room, pt, at, w, Sp.Pt.h(pt), live, Sh.after.refl(Sp.Pt.h(pt))), fits, v, ev))
