# selection: the end of a function of arrays
# ==========================================
#
# It makes a pair and gives it to the frame below, as Flow does at a return of this pair.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv
import ./sim_end.bend as Sn
import ./sim_tail.bend as Tl
import ./sim_heap.bend as Sh
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So
import ./sim_ctor.bend as Ct
import ./sim_array.bend as Ar
import ./walk_flow.bend as Wf

# A return
# --------

# the state s gives v to the frames fs
def Returns(+x: Ss.Fix, +s: Fl.State, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Data:
  K.P2({Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}, {Ss.Tail.call(s) == Some{Ss.Give.call(v, fs)} : Maybe<&2, Ss.Call>})

def ret.fine(fs: List<&2, Fl.Frame>, +e: Fl.Val, +a: Fl.Atom, +v: Fl.Val, +at: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}, term: Ss.T(Fl.Val.is_term(v))) -> Ss.T(Fl.Ret.is_fine(e, a, fs)):
  match fs:
    case Nil{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{v}, at) : Ss.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})))
      term
    case Con{_, _}:
      {==}

def returns(+x: Ss.Fix, +e: Fl.Val, +a: Fl.Atom, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +at: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}, term: Ss.T(Fl.Val.is_term(v))) -> Returns(x, Fl.State{Fl.Code.ret{a}, e, fs}, v, fs):
  +bs = Ss.Fix.bs(x)
  ((%Equal.sym(Bool, Fl.Ret.is_fine(e, a, fs), True{}, ret.fine(fs, e, a, v, at, term)) : {Fl.State.step.if(_, bs, Fl.State{Fl.Code.ret{a}, e, fs}) == Fl.Step.ret(bs, v, fs) : Fl.Step};
    %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{v}, at) : {Fl.Step.with(_, w => Fl.Step.ret(bs, w, fs)) == Fl.Step.ret(bs, v, fs) : Fl.Step}; {==}),
    (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{v}, at) : {Maybe.map(&2, Fl.Val, Ss.Call, w => Ss.Give.call(w, fs), _) == Some{Ss.Give.call(v, fs)} : Maybe<&2, Ss.Call>}; {==}))

# The value goes to the frame
# ---------------------------

def give.by(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), r: Returns(x, s, v, fs), +a: Sv.Ad, +e: {w == Sv.Val.word(v, a) : Nt.Wd}) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{s}, Nt.Ins.run(p, Sl.Ins.give(ea, k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (step, tail) = r
  Tl.give.end(fs, x, fine, p, s, v, ea, k, ls, h, live, a, (%e : {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%e : Ss.Here.holds(h, Re.Tree.of(v), _); holds), good, gf, Tl.give.term(v, fs, term), wk, gk, hk, step, tail)

def give(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), r: Returns(x, s, v, fs), i: Hp.Ex(Sv.Ad, a => {w == Sv.Val.word(v, a) : Nt.Wd})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{s}, Nt.Ins.run(p, Sl.Ins.give(ea, k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match i:
    case Tuple{+a, e}:
      give.by(x, fine, p, s, v, ea, k, ls, h, live, w, g, holds, term, good, fs, gf, wk, gk, hk, r, a, e)

# The pair of two values
# ----------------------
