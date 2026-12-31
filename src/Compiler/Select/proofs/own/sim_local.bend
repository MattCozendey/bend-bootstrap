# sim_local.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_env.bend as SeQ
import ../sim_local.bend as Me9
import ../../impl.bend as Sl
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../sim_env.bend as Se
import ../rel.bend as Re
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../../Shared/proofs/kit.bend as K
import ./sim_pt.bend as SpQ
import ../sim_pt.bend as Sp
import ./sim_spec.bend as SsQ
import ./sim_heap.bend as ShQ
import ./sim_val.bend as SvQ
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ
import ./sim_test.bend as StQ
import ./sim_two.bend as SwQ

def set.after(+own9: Ow.Own, e: Fl.Val, +env: Sl.Env, +i: Nat, +z: Nt.Exp, +j: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +li: Gc.Lt(i, Se.Env.size(env)), +lt: Gc.Lt(i, j), rel: SeQ.Env.rel(own9, e, env, j, ls, h)) -> SeQ.Env.rel(own9, e, Sl.Env.set(env, i, z), j, ls, h):
  match e rel:
    case Fl.Val.con{+u, +rest} Tuple{c, +r}:
      ((%Equal.sym(Nt.Exp, Sl.Env.at(Sl.Env.set(env, i, z), j), Sl.Env.at(env, j), Me9.at.other(env, i, j, z, li, SeQ.rel.lt(own9, rest, env, j, ls, h, r), Me9.ne.lt(i, j, lt))) : SeQ.Exp.holds(own9, _, Re.Tree.of(u), ls, h); c),
        set.after(own9, rest, env, i, z, 1n+j, ls, h, li, Me9.lt.step(i, j, lt), r))
    case Fl.Val.nil{} r:
      %Equal.sym(Nat, Se.Env.size(Sl.Env.set(env, i, z)), Se.Env.size(env), Me9.size.set(env, i, z)) : {j == _ : Nat}
      r
    case Fl.Val.lab{+k1} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.lab{k1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.rfl{} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.rfl{}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.opq{} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.opq{}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.tup{+q1, +a1, +b1} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.tup{q1, a1, b1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.ctor{+k1, +vs1} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.ctor{k1, vs1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.nat{+n1} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.nat{n1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.u32{+u1} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.u32{u1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.word{+n1, +w1} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.word{n1, w1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.odd{+k1} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.odd{k1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.fun{+f1, +vs1} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.fun{f1, vs1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.exp{+f1, +vs1} _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.exp{f1, vs1}, Sl.Env.set(env, i, z), j, ls, h), rel)

def set.here(+own9: Ow.Own, +env: Sl.Env, +i: Nat, +z: Nt.Exp, +j: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +u: Fl.Val, +v: Fl.Val, +ei: {i == j : Nat}, same: {Sl.Env.at(Sl.Env.set(env, i, z), i) == z : Nt.Exp}, holds: SeQ.Exp.holds(own9, z, Re.Tree.of(v), ls, h), q: {u == v : Fl.Val}) ->
  SeQ.Exp.holds(own9, Sl.Env.at(Sl.Env.set(env, i, z), j), Re.Tree.of(u), ls, h):
  %ei : SeQ.Exp.holds(own9, Sl.Env.at(Sl.Env.set(env, i, z), _), Re.Tree.of(u), ls, h)
  %Equal.sym(Nt.Exp, Sl.Env.at(Sl.Env.set(env, i, z), i), z, same) : SeQ.Exp.holds(own9, _, Re.Tree.of(u), ls, h)
  %Equal.sym(Fl.Val, u, v, q) : SeQ.Exp.holds(own9, z, Re.Tree.of(_), ls, h)
  holds

def set.rel(+own9: Ow.Own, e: Fl.Val, q: Nat, +env: Sl.Env, +i: Nat, +z: Nt.Exp, +j: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, +li: Gc.Lt(i, Se.Env.size(env)), +ei: {i == Nat.add(q, j) : Nat}, at: {Fl.Val.at(e, q) == Some{v} : Maybe<&2, Fl.Val>},
  +same: {Sl.Env.at(Sl.Env.set(env, i, z), i) == z : Nt.Exp}, +holds: SeQ.Exp.holds(own9, z, Re.Tree.of(v), ls, h), rel: SeQ.Env.rel(own9, e, env, j, ls, h)) -> SeQ.Env.rel(own9, e, Sl.Env.set(env, i, z), j, ls, h):
  match e q rel:
    case Fl.Val.con{+u, +rest} 0n Tuple{_, r}:
      (set.here(own9, env, i, z, j, ls, h, u, v, ei, same, holds, K.some.inj(Fl.Val, u, v, at)),
        set.after(own9, rest, env, i, z, 1n+j, ls, h, li, (%Equal.sym(Nat, i, j, ei) : Gc.Lt(_, 1n+j); K.le.lt(j, 1n+j, K.le.refl(j))), r))
    case Fl.Val.con{+u, +rest} 1n+(+p) Tuple{c, +r}:
      ((%Equal.sym(Nt.Exp, Sl.Env.at(Sl.Env.set(env, i, z), j), Sl.Env.at(env, j), Me9.at.other(env, i, j, z, li, SeQ.rel.lt(own9, rest, env, j, ls, h, r),
          Me9.ne.gt(i, j, (%Equal.sym(Nat, i, 1n+Nat.add(p, j), ei) : Gc.Lt(j, _); Se.lt.sum(p, j))))) : SeQ.Exp.holds(own9, _, Re.Tree.of(u), ls, h); c),
        set.rel(own9, rest, p, env, i, z, 1n+j, ls, h, v, li, (%Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), K.add.succ(p, j)) : {i == _ : Nat}; ei), at, same, holds, r))
    case Fl.Val.nil{} +q0 _:
      K.none.some(Fl.Val, SeQ.Env.rel(own9, Fl.Val.nil{}, Sl.Env.set(env, i, z), j, ls, h), v, at)
    case Fl.Val.lab{+k1} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.lab{k1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.rfl{} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.rfl{}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.opq{} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.opq{}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.tup{+q1, +a1, +b1} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.tup{q1, a1, b1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.ctor{+k1, +vs1} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.ctor{k1, vs1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.nat{+n1} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.nat{n1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.u32{+u1} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.u32{u1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.word{+n1, +w1} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.word{n1, w1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.odd{+k1} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.odd{k1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.fun{+f1, +vs1} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.fun{f1, vs1}, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.exp{+f1, +vs1} _ _:
      Empty.absurd(SeQ.Env.rel(own9, Fl.Val.exp{f1, vs1}, Sl.Env.set(env, i, z), j, ls, h), rel)

def level.lt(+own9: Ow.Own, e: Fl.Val, q: Nat, +env: Sl.Env, +j: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, at: {Fl.Val.at(e, q) == Some{v} : Maybe<&2, Fl.Val>}, rel: SeQ.Env.rel(own9, e, env, j, ls, h)) -> Gc.Lt(Nat.add(q, j), Se.Env.size(env)):
  match e q rel:
    case Fl.Val.con{_, +rest} 0n Tuple{_, r}:
      SeQ.rel.lt(own9, rest, env, j, ls, h, r)
    case Fl.Val.con{_, +rest} 1n+(+p) Tuple{_, r}:
      %K.add.succ(p, j) : Gc.Lt(_, Se.Env.size(env))
      level.lt(own9, rest, p, env, 1n+j, ls, h, v, at, r)
    case Fl.Val.nil{} +q0 _:
      K.none.some(Fl.Val, Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), v, at)
    case Fl.Val.lab{+k1} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.rfl{} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.opq{} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.tup{+q1, +a1, +b1} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.ctor{+k1, +vs1} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.nat{+n1} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.u32{+u1} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.word{+n1, +w1} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.odd{+k1} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.fun{+f1, +vs1} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.exp{+f1, +vs1} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)

def at.set(+own9: Ow.Own, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, +i: Nat, +w: Nt.Wd, +v: Fl.Val, +ev: {Fl.Val.at(Sp.Pt.e(pt), i) == Some{v} : Maybe<&2, Fl.Val>}, load: Ss.T(Me9.Is.load(Sl.Env.at(Sp.Pt.env(pt), i))), +holds: SeQ.Exp.holds(own9, Sp.Pt.loc(pt), Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt)),
  at: SpQ.At(own9, x, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), room)) -> SpQ.At(own9, x, Sp.Pt{Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt)}, room):
  match at:
    case Tuple{live, Tuple{r, Tuple{len, Tuple{+rel, Tuple{top, good}}}}}:
      (live, (r, (len, (set.rel(own9, Sp.Pt.e(pt), i, Sp.Pt.env(pt), i, Sp.Pt.loc(pt), 0n, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), v, (%K.add.zero(i) : Gc.Lt(_, Se.Env.size(Sp.Pt.env(pt))); level.lt(own9, Sp.Pt.e(pt), i, Sp.Pt.env(pt), 0n, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), v, ev, rel)),
        Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)), ev, Me9.at.same(Sp.Pt.env(pt), i, Sp.Pt.loc(pt), load), holds, rel), (top, good)))))
