# walk_test.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../walk_test.bend as Me9
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../walk_row.bend as Rw
import ../sim_val.bend as Sv
import ../../../../Shared/proofs/kit.bend as K
import ../sim_node.bend as Nd
import ../../../Flow/impl.bend as Fl
import ../sim_make.bend as Mk
import ../rel.bend as Re
import ../../impl.bend as Sl
import ./walk_row.bend as RwQ
import ./sim_val.bend as SvQ
import ./sim_node.bend as NdQ

def leaf.scalar(+own9: Ow.Own, h: Ss.Here, +u: Nt.Wd, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Gc.Tree.leaf{u}, w), +d: {Nt.Wd.is_data(w) == True{} : Bool}, +n: {Gc.Wd.is_arr(w) == False{} : Bool}) -> {A.Wd.is_scalar(w) == True{} : Bool}:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Me9.leaf.scalar.of(m, new, old, u, w, Ow.leaf(own9, u, m, new, old, w, holds), d, n)

def tree.shape(+own9: Ow.Own, z: Gc.Tree, h: Ss.Here, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, z, w), +p: Sv.Ad, +e: {w == Sv.Tree.word(z, p) : Nt.Wd}, +whole: Ss.T(Nd.Is.whole(z)), +d: {Nt.Wd.is_data(w) == True{} : Bool}, +n: {Gc.Wd.is_arr(w) == False{} : Bool}) -> Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Rw.Is.ptr(w)):
  match z:
    case Gc.Tree.leaf{+u}:
      Inl{leaf.scalar(own9, h, u, w, holds, d, n)}
    case Gc.Tree.cell{+t, +b, +zs}:
      Inr{(%Equal.sym(Nt.Wd, w, Sv.Cell.word(t, b, p), e) : Rw.Is.ptr(_); Me9.cell.ptr(t, b, p, (%e : {Gc.Wd.is_arr(_) == False{} : Bool}; n)))}
    case Gc.Tree.nil{}:
      K.ff(Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Rw.Is.ptr(w)), whole)
    case Gc.Tree.con{+a, +b}:
      K.ff(Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Rw.Is.ptr(w)), whole)

def keep(+own9: Ow.Own, +v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, +a: Sv.Ad, +ew: {w == Sv.Val.word(v, a) : Nt.Wd}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +r: Maybe<&2, Nt.Wd>) -> Me9.Says(Me9.Keep(w, r), r, Me9.Kept(v, w)):
  +ed = {(%Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), ew) : {Me9.T1(Nt.Test.data{}, _) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}; Sv.test.data(v, a, term, good)) : {Me9.T1(Nt.Test.data{}, w) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}}
  Me9.when(Fl.Val.is_data(v), Me9.T1(Nt.Test.data{}, w), Nt.Exp.if.run(Me9.T1(Nt.Test.arr{}, w), Me9.Nil1(), r), r, Me9.Kept(v, w), ed, +d =>
    Me9.pick(Gc.Wd.is_arr(w), Me9.T1(Nt.Test.arr{}, w), Me9.Nil1(), r, r, Me9.Kept(v, w), Me9.test.arr(w, Me9.data.word(w, Fl.Val.is_data(v), ed, d)), _ => Inl{{==}}, n =>
      Inr{((d, (Me9.data.word(w, Fl.Val.is_data(v), ed, d), tree.shape(own9, Re.Tree.of(v), h, w, holds, a, ew, Mk.tree.whole(v), Me9.data.word(w, Fl.Val.is_data(v), ed, d), n))), {==})}))

def kept.exp(+own9: Ow.Own, h: Ss.Here, +a: Nt.Exp, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ga: {Nt.State.exp(SsQ.Here.state(own9, h), a, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(SsQ.Here.state(own9, h), Sl.Exp.kept(a, x), ls) == Me9.Keep(w, Nt.State.exp(SsQ.Here.state(own9, h), x, ls)) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      +st = SsQ.Here.state(own9, Ss.Here{m, r, g, new, old})
      +mx = {Nt.State.exp(st, x, ls) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(st, a, ls), Some{w}, ga) : {Me9.When(Nt.Exp.test.run(Nt.Test.data{}, _, Me9.None1()), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.arr{}, _, Me9.None1()), Me9.Nil1(), mx)) == Me9.Keep(w, mx) : Maybe<&2, Nt.Wd>}
      {==}
