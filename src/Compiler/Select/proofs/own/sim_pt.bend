# sim_pt.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../impl.bend as Sl
import ../rel.bend as Re
import ../../../Flow/impl.bend as Fl
import ../../../../Shared/proofs/kit.bend as K
import ../../../Flow/proofs/view.bend as Vf
import ../sim_pt.bend as Me9
import ./sim_env.bend as SeQ
import ./sim_heap.bend as ShQ
import ../sim_env.bend as Se

def leaf.here(+own9: Ow.Own, h: Ss.Here, +w: Nt.Wd, plain: Ss.T(Gc.Wd.is_plain(w))) -> SsQ.Here.holds(own9, h, Gc.Tree.leaf{w}, w):
  match h:
    case Ss.Here{+m9, _, _, +new9, +old9}:
      Ow.leaf.holds(own9, w, m9, new9, old9, plain)

def flat.holds(+own9: Ow.Own, v: Fl.Val, +h: Ss.Here, flat: Ss.T(Fl.Val.is_flat(v))) -> SsQ.Here.holds(own9, h, Re.Tree.of(v), Sl.Wd.of(v)):
  match v:
    case Fl.Val.nil{}: leaf.here(own9, h, Sl.Wd.of(Fl.Val.nil{}), {==})
    case Fl.Val.lab{+k1}: leaf.here(own9, h, Sl.Wd.of(Fl.Val.lab{k1}), {==})
    case Fl.Val.rfl{}: leaf.here(own9, h, Sl.Wd.of(Fl.Val.rfl{}), {==})
    case Fl.Val.opq{}: leaf.here(own9, h, Sl.Wd.of(Fl.Val.opq{}), {==})
    case Fl.Val.tup{+q1, +a1, +b1}: K.ff(SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q1, a1, b1}), Sl.Wd.of(Fl.Val.tup{q1, a1, b1})), flat)
    case Fl.Val.ctor{+k1, +vs}:
      Vf.val.at(11n, vs, u => Fl.Val.is_flat(Fl.Val.ctor{k1, u}), u => SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{k1, u}), Sl.Wd.of(Fl.Val.ctor{k1, u})), flat, {==}, _ => leaf.here(own9, h, Nt.Wd.ctor{k1}, {==}))
    case Fl.Val.nat{+n1}: leaf.here(own9, h, Sl.Wd.of(Fl.Val.nat{n1}), {==})
    case Fl.Val.u32{U32{+w1}}: leaf.here(own9, h, Nt.Wd.u32{w1}, {==})
    case Fl.Val.word{+n1, +w1}: leaf.here(own9, h, Sl.Wd.of(Fl.Val.word{n1, w1}), {==})
    case Fl.Val.odd{+k1}: leaf.here(own9, h, Sl.Wd.of(Fl.Val.odd{k1}), {==})
    case Fl.Val.fun{+f1, +vs}:
      Vf.val.at(11n, vs, u => Fl.Val.is_flat(Fl.Val.fun{f1, u}), u => SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f1, u}), Sl.Wd.of(Fl.Val.fun{f1, u})), flat, {==}, _ => leaf.here(own9, h, Nt.Wd.fun{f1}, {==}))
    case Fl.Val.exp{+f1, +vs}:
      Vf.val.at(11n, vs, u => Fl.Val.is_flat(Fl.Val.exp{f1, u}), u => SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.exp{f1, u}), Sl.Wd.of(Fl.Val.exp{f1, u})), flat, {==}, _ => leaf.here(own9, h, Nt.Wd.exp{f1}, {==}))
    case Fl.Val.con{+x1, +y1}: K.ff(SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{x1, y1}), Sl.Wd.of(Fl.Val.con{x1, y1})), flat)

def Pt.state(+own9: Ow.Own, p: Me9.Pt) -> Nt.State:
  SsQ.Here.state(own9, Me9.Pt.h(p))

def Pt.eval(+own9: Ow.Own, +p: Me9.Pt, b: Fl.Atom) -> Maybe<&2, Nt.Wd>:
  Nt.State.exp(Pt.state(own9, p), Me9.Pt.exp(p, b), Me9.Pt.ls(p))

def At(+own9: Ow.Own, +x: Ss.Fix, +p: Me9.Pt, +a: Nat) -> Data:
  Gc.And(SsQ.Here.live(own9, x, Me9.Pt.h(p)), Gc.And(Ss.Here.room(Me9.Pt.h(p), a), Gc.And({List.length(&2, Nt.Wd, Me9.Pt.ls(p)) == Me9.Pt.n(p) : Nat}, Gc.And(SeQ.Env.rel(own9, Me9.Pt.e(p), Me9.Pt.env(p), 0n, Me9.Pt.ls(p), Me9.Pt.h(p)),
    Gc.And(SeQ.Exp.holds(own9, Me9.Pt.k(p), Re.Frames.tree(Me9.Pt.fs(p)), Me9.Pt.ls(p), Me9.Pt.h(p)), Gc.And(Ss.T(Re.Val.is_good(Me9.Pt.e(p), Re.Place.held{})), Ss.T(Re.Frames.are_good(Me9.Pt.fs(p)))))))))

def at.local(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +b: Nat, p: Me9.Pt, at: At(own9, x, p, Nat.add(a, b)), +w: Nt.Wd, +i: Ss.Here, live: SsQ.Here.live(own9, x, i), +after: SsQ.Here.after(own9, a, Me9.Pt.h(p), i)) -> At(own9, x, Me9.Pt.local(p, w, i), b):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{room, Tuple{len, Tuple{rel, Tuple{top, Tuple{ge, gf}}}}}}:
      (live, (ShQ.room.after(own9, a, h, i, after, b, room), ((%len : {List.length(&2, Nt.Wd, Nt.Wds.snoc(ls, w)) == 1n+_ : Nat}; Se.length.snoc(ls, w)),
        (SeQ.rel.next(own9, e, env, 0n, ls, h, i, a, after, w, rel), (SeQ.exp.next(own9, k, Re.Frames.tree(fs), ls, h, i, a, after, w, top), (ge, gf))))))

def at.value(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(own9, x, p, a), +z: Nt.Exp, +v: Fl.Val, holds: SeQ.Exp.holds(own9, z, Re.Tree.of(v), Me9.Pt.ls(p), Me9.Pt.h(p)), good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> At(own9, x, Me9.Pt.value(p, z, v), a):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{live, Tuple{room, Tuple{len, Tuple{rel, Tuple{top, Tuple{ge, gf}}}}}}:
      (live, (room, (len, (SeQ.rel.more(own9, e, env, z, v, 0n, ls, h, rel, holds), (top, (Me9.good.snoc(e, v, ge, good), gf))))))

def at.frame(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(own9, x, p, a), +z: Nt.Exp, +f: Nt.Fn, +vs: Fl.Val, holds: SeQ.Exp.holds(own9, z, Re.Frames.tree(Con{Fl.Frame{f, vs}, Me9.Pt.fs(p)}), Me9.Pt.ls(p), Me9.Pt.h(p)),
  good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> At(own9, x, Me9.Pt.frame(p, z, Fl.Frame{f, vs}), a):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{live, Tuple{room, Tuple{len, Tuple{rel, Tuple{_, Tuple{ge, gf}}}}}}:
      (live, (room, (len, (rel, (holds, (ge, K.and.i(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good, gf)))))))

def at.last(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, p: Me9.Pt, at: At(own9, x, p, a), +w: Nt.Wd, +i: Ss.Here, +z: Gc.Tree, holds: SsQ.Here.holds(own9, i, z, w)) -> SeQ.Exp.holds(own9, Nt.Exp.loc{Me9.Pt.n(p)}, z, Me9.Pt.ls(Me9.Pt.local(p, w, i)), i):
  match p at:
    case Me9.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      (w, ((%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)), holds))
