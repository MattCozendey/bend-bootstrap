# sim_pt.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../lane_tops.bend as Tp

def At(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +p: Me9.Pt, +a: Nat) -> Data:
  Gc.And(SsQ.Here.live(own9, x, Me9.Pt.h(p)), Gc.And(Ss.Here.room(Me9.Pt.h(p), a), Gc.And({List.length(&2, Nt.Wd, Me9.Pt.ls(p)) == Me9.Pt.n(p) : Nat}, Gc.And(SeQ.Env.rel(own9, Me9.Pt.e(p), Me9.Pt.env(p), 0n, Me9.Pt.ls(p), Me9.Pt.h(p)),
    Gc.And(SeQ.Exp.holds(own9, Me9.Pt.k(p), Re.Frames.tree(Me9.Pt.fs(p)), Me9.Pt.ls(p), Me9.Pt.h(p)), Gc.And(Ss.T(Re.Val.is_good(Me9.Pt.e(p), Re.Place.held{})), Gc.And(Ss.T(SgQ.Frames.good(own9, Me9.Pt.fs(p))), Tp.Topped(own9, top9, Me9.Pt.k(p), Me9.Pt.ls(p), Me9.Pt.h(p), Me9.Pt.fs(p)))))))))

def at.local(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, +b: Nat, p: Me9.Pt, at: At(own9, top9, x, p, Nat.add(a, b)), +w: Nt.Wd, +i: Ss.Here, live: SsQ.Here.live(own9, x, i), +after: SsQ.Here.after(own9, a, Me9.Pt.h(p), i)) -> At(own9, top9, x, Me9.Pt.local(p, w, i), b):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{room, Tuple{len, Tuple{rel, Tuple{top, Tuple{ge, Tuple{gf, tp}}}}}}}:
      (live, (ShQ.room.after(own9, a, h, i, after, b, room), ((%len : {List.length(&2, Nt.Wd, Nt.Wds.snoc(ls, w)) == 1n+_ : Nat}; Se.length.snoc(ls, w)),
        (SeQ.rel.next(own9, e, env, 0n, ls, h, i, a, after, w, rel), (SeQ.exp.next(own9, k, Re.Frames.tree(fs), ls, h, i, a, after, w, top), (ge, (gf, Tp.topped.local(own9, top9, k, ls, h, fs, a, i, after, w, tp))))))))

def at.value(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(own9, top9, x, p, a), +z: Nt.Exp, +v: Fl.Val, holds: SeQ.Exp.holds(own9, z, Re.Tree.of(v), Me9.Pt.ls(p), Me9.Pt.h(p)), good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> At(own9, top9, x, Me9.Pt.value(p, z, v), a):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{live, Tuple{room, Tuple{len, Tuple{rel, Tuple{top, Tuple{ge, gf}}}}}}:
      (live, (room, (len, (SeQ.rel.more(own9, e, env, z, v, 0n, ls, h, rel, holds), (top, (Me9.good.snoc(e, v, ge, good), gf))))))

def at.frame(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(own9, top9, x, p, a), +l: Nat, +w: Nt.Wd, got: {Nt.Wds.get(Me9.Pt.ls(p), l) == Some{w} : Maybe<&2, Nt.Wd>}, +f: Nt.Fn, +vs: Fl.Val, holds: SeQ.Exp.holds(own9, Nt.Exp.loc{l}, Re.Frames.tree(Con{Fl.Frame{f, vs}, Me9.Pt.fs(p)}), Me9.Pt.ls(p), Me9.Pt.h(p)),
  good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> At(own9, Tp.Top{w, 1n+Tp.Top.len(top9)}, x, Me9.Pt.frame(p, Nt.Exp.loc{l}, Fl.Frame{f, vs}), a):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{live, Tuple{room, Tuple{len, Tuple{rel, Tuple{_, Tuple{ge, Tuple{gf, tp}}}}}}}:
      (live, (room, (len, (rel, (holds, (ge, (SgQ.push(own9, vs, fs, good, gf), Tp.topped.new(own9, top9, k, ls, h, Fl.Frame{f, vs}, fs, l, w, got, tp))))))))

def at.last(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(own9, top9, x, p, a), +w: Nt.Wd, +i: Ss.Here, +z: Gc.Tree, holds: SsQ.Here.holds(own9, i, z, w)) -> SeQ.Exp.holds(own9, Nt.Exp.loc{Me9.Pt.n(p)}, z, Me9.Pt.ls(Me9.Pt.local(p, w, i)), i):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      (w, ((%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)), holds))

def topped.of(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(own9, top9, x, p, a)) -> Tp.Topped(own9, top9, Me9.Pt.k(p), Me9.Pt.ls(p), Me9.Pt.h(p), Me9.Pt.fs(p)):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, tp}}}}}}}:
      tp
