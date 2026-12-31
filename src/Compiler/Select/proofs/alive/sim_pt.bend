# sim_pt.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../sim_pt.bend as Me9
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../sim_env.bend as Se
import ../rel.bend as Re
import ../sim_heap.bend as Sh
import ../../../Flow/impl.bend as Fl
import ../../../../Shared/proofs/kit.bend as K
import ./sim_heap.bend as ShQ
import ./sim_env.bend as SeQ

def At(+x: Ss.Fix, +p: Me9.Pt, +a: Nat) -> Data:
  Gc.And(SsQ.Here.live(x, Me9.Pt.h(p)), Gc.And(Ss.Here.room(Me9.Pt.h(p), a), Gc.And({List.length(&2, Nt.Wd, Me9.Pt.ls(p)) == Me9.Pt.n(p) : Nat}, Gc.And(Se.Env.rel(Me9.Pt.e(p), Me9.Pt.env(p), 0n, Me9.Pt.ls(p), Me9.Pt.h(p)),
    Gc.And(Se.Exp.holds(Me9.Pt.k(p), Re.Frames.tree(Me9.Pt.fs(p)), Me9.Pt.ls(p), Me9.Pt.h(p)), Gc.And(Ss.T(Re.Val.is_good(Me9.Pt.e(p), Re.Place.held{})), Ss.T(Re.Frames.are_good(Me9.Pt.fs(p)))))))))

def at.local(+x: Ss.Fix, +a: Nat, +b: Nat, p: Me9.Pt, at: At(x, p, Nat.add(a, b)), +w: Nt.Wd, +i: Ss.Here, live: SsQ.Here.live(x, i), +after: Ss.Here.after(a, Me9.Pt.h(p), i)) -> At(x, Me9.Pt.local(p, w, i), b):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{room, Tuple{len, Tuple{rel, Tuple{top, Tuple{ge, gf}}}}}}:
      (live, (Sh.room.after(a, h, i, after, b, room), ((%len : {List.length(&2, Nt.Wd, Nt.Wds.snoc(ls, w)) == 1n+_ : Nat}; Se.length.snoc(ls, w)),
        (Se.rel.next(e, env, 0n, ls, h, i, a, after, w, rel), (Se.exp.next(k, Re.Frames.tree(fs), ls, h, i, a, after, w, top), (ge, gf))))))

def at.value(+x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(x, p, a), +z: Nt.Exp, +v: Fl.Val, holds: Se.Exp.holds(z, Re.Tree.of(v), Me9.Pt.ls(p), Me9.Pt.h(p)), good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> At(x, Me9.Pt.value(p, z, v), a):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{live, Tuple{room, Tuple{len, Tuple{rel, Tuple{top, Tuple{ge, gf}}}}}}:
      (live, (room, (len, (Se.rel.more(e, env, z, v, 0n, ls, h, rel, holds), (top, (Me9.good.snoc(e, v, ge, good), gf))))))

def at.frame(+x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(x, p, a), +z: Nt.Exp, +f: Nt.Fn, +vs: Fl.Val, holds: Se.Exp.holds(z, Re.Frames.tree(Con{Fl.Frame{f, vs}, Me9.Pt.fs(p)}), Me9.Pt.ls(p), Me9.Pt.h(p)),
  good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> At(x, Me9.Pt.frame(p, z, Fl.Frame{f, vs}), a):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{live, Tuple{room, Tuple{len, Tuple{rel, Tuple{_, Tuple{ge, gf}}}}}}:
      (live, (room, (len, (rel, (holds, (ge, K.and.i(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good, gf)))))))

def at.last(+x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(x, p, a), +w: Nt.Wd, +i: Ss.Here, +z: Gc.Tree, holds: Ss.Here.holds(i, z, w)) -> Se.Exp.holds(Nt.Exp.loc{Me9.Pt.n(p)}, z, Me9.Pt.ls(Me9.Pt.local(p, w, i)), i):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      (w, ((%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)), holds))
