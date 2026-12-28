# selection: the end of a function of arrays
# ==========================================
#
# It makes a pair and gives it to the frame below, as Flow does at a return of this pair.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_val.bend as Sv
import ./sim_end.bend as Sn
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So
import ./sim_ctor.bend as Ct
import ./sim_array.bend as Ar
import ./sim_tail.bend as Tl
import ./walk_val.bend as W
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

def pair.good(+a: Fl.Val, +b: Fl.Val, ta: Ss.T(Fl.Val.is_term(a)), ga: Ss.T(Re.Val.is_good(a, Re.Place.value{})), tb: Ss.T(Fl.Val.is_term(b)), gb: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(W.Both(a, b), Re.Place.value{})):
  Ct.ctor.good(Sl.Name.tuple(), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, {==}, Ct.two.good(a, b, ta, ga, tb, gb))

def pair.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +s: Fl.State, +a: Fl.Val, +b: Fl.Val, +n: Nat, +l: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +room: Ss.Here.room(h, 2n), +wa: Nt.Wd, +wb: Nt.Wd, +wk: Nt.Wd,
  +ta: Ss.T(Fl.Val.is_term(a)), +ga: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), r: Returns(x, s, W.Both(a, b), fs),
  +data: {Nt.Wd.all_data([wa, wb]) == Fl.Val.is_data.go(Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, True{}) : Bool}, +w: Nt.Wd, +i: Ss.Here, +new: {Nt.Wds.get(Nt.Wds.snoc(ls, w), n) == Some{w} : Maybe<&2, Nt.Wd>}, +low: {Nt.Wds.get(Nt.Wds.snoc(ls, w), l) == Some{wk} : Maybe<&2, Nt.Wd>},
  live: Ss.Here.live(x, i), +after: Ss.Here.after(2n, h, i), +holds: Ss.Here.holds(i, Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.tuple(), 2n}, Nt.Wd.all_data([wa, wb]), Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b))}, w)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{s}, Nt.Ins.run(p, Sl.Ins.give(Nt.Exp.loc{n}, Nt.Exp.loc{l}), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  +hv = {(%data : Ss.Here.holds(i, Gc.Tree.cell{Nt.Cell.ctor{Sl.Name.tuple(), 2n}, _, Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b))}, w); holds) : Ss.Here.holds(i, Re.Tree.of(W.Both(a, b)), w)}
  give(x, fine, p, s, W.Both(a, b), Nt.Exp.loc{n}, Nt.Exp.loc{l}, Nt.Wds.snoc(ls, w), i, (live, Sh.room.after(2n, h, i, after, 0n, room)), w, Ar.loc.exp(i, n, Nt.Wds.snoc(ls, w), w, new), hv, {==}, pair.good(a, b, ta, ga, tb, gb), fs, gf, wk, Ar.loc.exp(i, l, Nt.Wds.snoc(ls, w), wk, low), Sh.keep(2n, h, i, after, Re.Frames.tree(fs), wk, hk), r,
    Sv.tree.word(Re.Tree.of(W.Both(a, b)), i, w, {==}, hv))

def pair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +s: Fl.State, +a: Fl.Val, +b: Fl.Val, +ea: Nt.Exp, +eb: Nt.Exp, +n: Nat, +l: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +wa: Nt.Wd, +wb: Nt.Wd, +wk: Nt.Wd,
  +ea2: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{wa} : Maybe<&2, Nt.Wd>}, +eb2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{wb} : Maybe<&2, Nt.Wd>}, new: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), n) == Some{w} : Maybe<&2, Nt.Wd>}, low: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), l) == Some{wk} : Maybe<&2, Nt.Wd>},
  +ha: Ss.Here.holds(h, Re.Tree.of(a), wa), +hb: Ss.Here.holds(h, Re.Tree.of(b), wb), +ta: Ss.T(Fl.Val.is_term(a)), +ga: Ss.T(Re.Val.is_good(a, Re.Place.value{})), +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk),
  +r: Returns(x, s, W.Both(a, b), fs)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{s}, Nt.Ins.run(p, Sl.Ins.both(ea, eb, n, Nt.Exp.loc{l}), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  +all = So.all.two(h, Re.Tree.of(a), Re.Tree.of(b), wa, wb, ha, hb)
  Sa.cell.use(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{s}, Nt.Cell.ctor{Sl.Name.tuple(), 2n}, [ea, eb], Sl.Ins.give(Nt.Exp.loc{n}, Nt.Exp.loc{l}), ls, h, Ss.Fix.fs(x), [wa, wb], Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Sc.exps.con(h, ea, [eb], ls, wa, [wb], ea2, Sc.exps.one(h, eb, ls, wb, eb2)),
    Sh.cell(x, fine, h, live, Nt.Cell.ctor{Sl.Name.tuple(), 2n}, [wa, wb], Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), all, Ct.ctor.shape(Sl.Name.tuple(), 2n, [wa, wb], {==}, {==}, {==}), room),
    +w => +i => live2 => after => holds => pair.at(x, fine, p, s, a, b, n, l, ls, h, room, wa, wb, wk, ta, ga, tb, gb, fs, gf, hk, r, Sa.all.data(h, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, [wa, wb], Ct.two.good(a, b, ta, ga, tb, gb), all), w, i, new(w), low(w), live2, after, holds))
