# sim_tree.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_test.bend as StQ
import ../sim_pt.bend as Sp
import ../../../Flow/impl.bend as Fl
import ../tree_spec.bend as Ts
import ../../../Native/impl.bend as Nt
import ../walk_test.bend as Wx
import ../sim_val.bend as Sv
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_spec.bend as SsQ
import ./sim_heap.bend as ShQ
import ./sim_val.bend as SvQ
import ./sim_env.bend as SeQ
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ
import ./sim_pair.bend as Sp2Q
import ./sim_ctor.bend as Sk2Q
import ./walk_test.bend as WxQ
import ./tree_spec.bend as TsQ
import ./tree_view.bend as TvQ
import ./tree_near.bend as TrQ

def num.exp(+own9: Ow.Own, +pt: Sp.Pt, +b: Fl.Atom, +y: Fl.Val, +a: U32, +ey: {y == Fl.Val.u32{a} : Fl.Val}, +j: Sv.Ad, g: StQ.Given(own9, pt, b, y, j)) -> {Sp.Pt.eval(pt, b) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>}:
  match g:
    case Tuple{_, Tuple{g1, _}}:
      %Wx.u32.word(a, j) : {Sp.Pt.eval(pt, b) == Some{_} : Maybe<&2, Nt.Wd>}
      (%ey : {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(_, j)} : Maybe<&2, Nt.Wd>}; g1)

def given.exp(+own9: Ow.Own, -pt: Sp.Pt, -b: Fl.Atom, -v: Fl.Val, -a: Sv.Ad, -g: Data, given: StQ.Given(own9, pt, b, v, a), go: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>} -> g) -> g:
  match given:
    case Tuple{_, Tuple{x, _}}:
      go(x)
