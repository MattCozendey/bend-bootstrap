# sim_tree.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_tree.bend as Me9
import ./sim_call.bend as ScQ
import ./sim_env.bend as SeQ
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../walk_val.bend as W
import ../tree_view.bend as Tv
import ../tree_num.bend as Tn
import ./sim_test.bend as StQ
import ./sim_pt.bend as SpQ
import ../sim_val.bend as Sv
import ../../../Flow/impl.bend as Fl
import ../sim_pt.bend as Sp
import ../tree_spec.bend as Ts
import ../walk_test.bend as Wx
import ./sim_heap.bend as ShQ
import ./sim_val.bend as SvQ
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ
import ./sim_two.bend as SwQ
import ./sim_pair.bend as Sp2Q
import ./sim_ctor.bend as Sk2Q
import ./walk_test.bend as WxQ
import ./tree_spec.bend as TsQ
import ./tree_view.bend as TvQ
import ./tree_near.bend as TrQ

def args(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(SsQ.Here.state(own9, h), Me9.Args(e), ls) == Some{[w, Me9.One()]} : Maybe<&2, List<&2, Nt.Wd>>}:
  ScQ.exps.con(own9, h, e, [Nt.Exp.imm{Me9.One()}], ls, w, [Me9.One()], g, ScQ.exps.one(own9, h, Nt.Exp.imm{Me9.One()}, ls, Me9.One(), SeQ.exp.imm(own9, h, Me9.One(), ls)))

def count.exp(+own9: Ow.Own, h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +p: Nat, +s: Nat, +k: Nat, +u: Bool, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Nt.Wd.arr{p, s, k, u}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(SsQ.Here.state(own9, h), Me9.Count(e), ls) == Some{Tn.Wn(W.Size(k))} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), e, ls), Some{Nt.Wd.arr{p, s, k, u}}, g) : {Nt.Exp.op.run(Nt.Op.count{}, _, Some{Nt.Wd.none{}}) == Some{Tn.Wn(W.Size(k))} : Maybe<&2, Nt.Wd>}
      Tv.count(p, s, k, u, Nt.Wd.none{})

def num.exp(+own9: Ow.Own, +pt: Sp.Pt, +b: Fl.Atom, +y: Fl.Val, +a: U32, +ey: {y == Fl.Val.u32{a} : Fl.Val}, +j: Sv.Ad, g: StQ.Given(own9, pt, b, y, j)) -> {SpQ.Pt.eval(own9, pt, b) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>}:
  match g:
    case Tuple{_, Tuple{g1, _}}:
      %Wx.u32.word(a, j) : {SpQ.Pt.eval(own9, pt, b) == Some{_} : Maybe<&2, Nt.Wd>}
      (%ey : {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(_, j)} : Maybe<&2, Nt.Wd>}; g1)

def given.exp(+own9: Ow.Own, -pt: Sp.Pt, -b: Fl.Atom, -v: Fl.Val, -a: Sv.Ad, -g: Data, given: StQ.Given(own9, pt, b, v, a), go: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>} -> g) -> g:
  match given:
    case Tuple{_, Tuple{x, _}}:
      go(x)
