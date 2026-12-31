# sim_tree.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_sim_call.bend as ScQ0
import ./own_sim_env.bend as SeQ0
import ../../../../../Compiler/Select/proofs/sim_tree.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ../../../../../Compiler/Select/proofs/tree_view.bend as Tv
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ./own_sim_test.bend as StQ0
import ./own_sim_pt.bend as SpQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/tree_spec.bend as Ts
import ../../../../../Compiler/Select/proofs/walk_test.bend as Wx

def args(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exps(own9, SsQ.Here.state(own9, h), Me9.Args(e), ls) == Some{[w, Me9.One()]} : Maybe<&2, List<&2, Nt.Wd>>}:
  ScQ0.exps.con(own9, h, e, [Nt.Exp.imm{Me9.One()}], ls, w, [Me9.One()], g, ScQ0.exps.one(own9, h, Nt.Exp.imm{Me9.One()}, ls, Me9.One(), SeQ0.exp.imm(own9, h, Me9.One(), ls)))

def count.exp(+own9: Ow.Own, h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +p: Nat, +s: Nat, +k: Nat, +u: Bool, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Nt.Wd.arr{p, s, k, u}} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Me9.Count(e), ls) == Some{Tn.Wn(W.Size(k))} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r, g0), e, ls), Some{Nt.Wd.arr{p, s, k, u}}, g) : {Nt.Exp.op.run(Nt.Op.count{}, _, Some{Nt.Wd.none{}}) == Some{Tn.Wn(W.Size(k))} : Maybe<&2, Nt.Wd>}
      Tv.count(p, s, k, u, Nt.Wd.none{})

def num.exp(+own9: Ow.Own, +pt: Sp.Pt, +b: Fl.Atom, +y: Fl.Val, +a: U32, +ey: {y == Fl.Val.u32{a} : Fl.Val}, +j: Sv.Ad, g: StQ0.Given(own9, pt, b, y, j)) -> {SpQ0.Pt.eval(own9, pt, b) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>}:
  match g:
    case Tuple{_, Tuple{g1, _}}:
      %Wx.u32.word(a, j) : {SpQ0.Pt.eval(own9, pt, b) == Some{_} : Maybe<&2, Nt.Wd>}
      (%ey : {SpQ0.Pt.eval(own9, pt, b) == Some{Sv.Val.word(_, j)} : Maybe<&2, Nt.Wd>}; g1)

def given.exp(+own9: Ow.Own, -pt: Sp.Pt, -b: Fl.Atom, -v: Fl.Val, -a: Sv.Ad, -g: Data, given: StQ0.Given(own9, pt, b, v, a), go: {SpQ0.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>} -> g) -> g:
  match given:
    case Tuple{_, Tuple{x, _}}:
      go(x)
