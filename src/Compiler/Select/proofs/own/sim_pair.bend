# sim_pair.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../sim_atoms.bend as Sa
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_heap.bend as ShQ
import ./sim_pt.bend as SpQ
import ./sim_env.bend as SeQ
import ../../../../Book/impl.bend as Bk
import ../../../Flow/impl.bend as Fl
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_env.bend as Se
import ../sim_pt.bend as Sp
import ./sim_test.bend as StQ
import ./sim_end.bend as SnQ
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_val.bend as Sv
import ../../../Code/impl.bend as Cd
import ../../impl.bend as Sl
import ./sim_val.bend as SvQ
import ./sim_atoms.bend as SaQ
import ./sim_call.bend as ScQ

def after.more(+own9: Ow.Own, +a: Nat, +c: Nat, h: Ss.Here, i: Ss.Here, after: SsQ.Here.after(own9, a, h, i)) -> SsQ.Here.after(own9, Nat.add(a, c), h, i):
  match h i after:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+m2, +r2, +g2, +new2, +old2} Tuple{keeps, Tuple{e, Tuple{+b, Tuple{s, l}}}}:
      (keeps, (e, (b, (s, K.le.trans(b, Nat.add(a, Gc.Regs.hp(r)), Nat.add(Nat.add(a, c), Gc.Regs.hp(r)), l, Sa.sum.le(a, c, Gc.Regs.hp(r)))))))

def after.same(+own9: Ow.Own, +a: Nat, +h: Ss.Here) -> SsQ.Here.after(own9, a, h, h):
  after.more(own9, 0n, a, h, h, ShQ.after.refl(own9, h))

def load.pair(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(own9, x, p, a), +w: Nt.Wd, +i: Ss.Here, +q: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +holds: SsQ.Here.holds(own9, i, Re.Tree.of(Fl.Val.tup{q, u, v}), w)) ->
  Gc.And(SeQ.Exp.holds(own9, Nt.Exp.load{Sp.Pt.loc(p), 0n}, Re.Tree.of(u), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i), SeQ.Exp.holds(own9, Nt.Exp.load{Sp.Pt.loc(p), 1n}, Re.Tree.of(v), Sp.Pt.ls(Sp.Pt.local(p, w, i)), i)):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      +g = {(%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)) : {Nt.Wds.get(Nt.Wds.snoc(ls, w), n) == Some{w} : Maybe<&2, Nt.Wd>}}
      +zs = Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v))
      ((w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))), (w, (Nt.Cell.pair{q}, (Fl.Val.is_data(Fl.Val.tup{q, u, v}), (zs, (g, ({==}, (holds, {==}))))))))

def get.new(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ.At(own9, x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(SsQ.Here.state(own9, i), Sp.Pt.loc(p), Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      SeQ.exp.loc(own9, i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

def again(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +w: Nt.Wd,
  +live: SsQ.Here.live(own9, x, Sp.Pt.h(pt))) -> Hp.Ex(Sv.Ad, a => StQ.Given(own9, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, v, a)):
  StQ.given.word(own9, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, v, SnQ.atom.word(own9, b, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), x, fine, room, SpQ.at.local(own9, x, 0n, room, pt, at, w, Sp.Pt.h(pt), live, ShQ.after.refl(own9, Sp.Pt.h(pt))), fits, v, ev))

def flag.of(+own9: Ow.Own, q1: Bk.Quan, i: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, i), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}) == Some{Cd.Quan.is_dead(q1)} : Maybe<&2, Bool>}) -> {Nt.State.exp(SsQ.Here.state(own9, i), Sl.Exp.flag(e), ls) == Some{Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}} : Maybe<&2, Nt.Wd>}:
  match q1 i:
    case Bk.Quan.Q0{} Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), e, ls), Some{w}, g) :
        {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Some{Nt.Wd.none{}}), Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(True{})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}), Some{True{}}, t) :
        {Nt.Exp.if.run(_, Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(True{})}} : Maybe<&2, Nt.Wd>}
      {==}
    case Bk.Quan.Q1{} Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), e, ls), Some{w}, g) :
        {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Some{Nt.Wd.none{}}), Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}), Some{False{}}, t) :
        {Nt.Exp.if.run(_, Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      {==}
    case Bk.Quan.Q2{} Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), e, ls), Some{w}, g) :
        {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.pair{Bk.Quan.Q0{}}, _, Some{Nt.Wd.none{}}), Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, w, Nt.Wd.none{}), Some{False{}}, t) :
        {Nt.Exp.if.run(_, Some{Nt.Wd.lab{Cd.Name.quan(True{})}}, Some{Nt.Wd.lab{Cd.Name.quan(False{})}}) == Some{Nt.Wd.lab{Cd.Name.quan(False{})}} : Maybe<&2, Nt.Wd>}
      {==}
