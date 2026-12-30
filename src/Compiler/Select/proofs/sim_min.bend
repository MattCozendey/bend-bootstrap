# selection: the label that two labels meet at
# ============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_tail.bend as Tl
import ./rt_help.bend as Rh
import ./sim_meet.bend as Mt

# The code
# --------

# the last word of ls, in any state
def last.exp(s: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(s, Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      g

def last.test(s: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, g: {Nt.Wds.get(ls, i) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.test(s, Nt.Test.none{}, Nt.Exp.loc{i}, Sl.Exp.any(), ls) == Some{True{}} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, i), Some{Nt.Wd.none{}}, g) : {Nt.Exp.test.run(Nt.Test.none{}, _, Some{Nt.Wd.none{}}) == Some{True{}} : Maybe<&2, Bool>}
      {==}

def imm.exp(s: Nt.State, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(s, Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def loc.eq(+l: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, ew: {w == y : Nt.Wd}, g: {Nt.State.exp(Ss.Here.state(l), Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(l), Nt.Exp.loc{i}, ls) == Some{y} : Maybe<&2, Nt.Wd>}:
  %ew : {Nt.State.exp(Ss.Here.state(l), Nt.Exp.loc{i}, ls) == Some{_} : Maybe<&2, Nt.Wd>}
  g

def new.get(+x: Ss.Fix, -a: Nat, p0: Sp.Pt, at: Sp.At(x, p0, a), +w: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.snoc(Sp.Pt.ls(p0), w), Sp.Pt.n(p0)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p0 at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      %len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}
      Se.get.last(ls, w)

def Min.rest(+pt: Sp.Pt) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.none{}, Sp.Pt.loc(pt), Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Sp.Pt.loc(pt), Sp.Pt.k(pt))}

def Min.ins(+pt: Sp.Pt, +a: Fl.Atom, +b: Fl.Atom) -> Nt.Ins:
  Nt.Ins.call{Sl.Rt.min(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Min.rest(pt)}

# the labels do not meet
def min.none(+x: Ss.Fix, +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.stuck{} : Fl.Step}, r: Ss.Fails(Ss.Helper.run(x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn.Pt.run(x, pt, 1n+p, Min.ins(pt, a, b))):
  match r:
    case Tuple{+s2, g}:
      Sn.ends.stuck(x, Sn.Code.steps(x), 1n, 1n+p, Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, Sn.Pt.run(x, pt, 1n+p, Min.ins(pt, a, b)), s2, step,
        Equal.trans(Nt.Res, Sn.Pt.run(x, pt, 1n+p, Min.ins(pt, a, b)), Nt.Ins.run(1n+p, Min.rest(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), s2, Ss.Fix.fs(x)), Nt.Res.ret{Nt.Status.none(), s2},
          Sr.run.call(p, Sl.Rt.min(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Min.rest(pt), Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Nt.Res.ret{Nt.Wd.none{}, s2}, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), Sv.Val.word(u, i), [Sv.Val.word(v, j)], g1, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(v, j), g2)), g),
          Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Min.rest(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), s2, Ss.Fix.fs(x)), Nt.Ins.run(1n+p, Sl.Ins.stuck(), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), s2, Ss.Fix.fs(x)), Nt.Res.ret{Nt.Status.none(), s2},
            Sr.run.if(1n+p, True{}, Nt.Test.none{}, Sp.Pt.loc(pt), Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Sp.Pt.loc(pt), Sp.Pt.k(pt)), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), s2, Ss.Fix.fs(x), last.test(s2, Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), new.get(x, room, pt, at, Nt.Wd.none{}))),
            Sr.run.ret(1n+p, Nt.Exp.imm{Nt.Status.none()}, Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), s2, Ss.Fix.fs(x), Nt.Status.none(), imm.exp(s2, Nt.Status.none(), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}))))))

def min.tail(+a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Fl.Val, +v: Fl.Val, +w: Fl.Val, eu: {Fl.Atom.val(e, a) == Some{u} : Maybe<&2, Fl.Val>}, ev: {Fl.Atom.val(e, b) == Some{v} : Maybe<&2, Fl.Val>}, q: {Fl.Step.min(u, v, Nil{}, Nil{}) == Fl.Step.done{w} : Fl.Step}) -> {Ss.Tail.call(Fl.State{Fl.Code.min{a, b}, e, fs}) == Some{Ss.Give.call(w, fs)} : Maybe<&2, Ss.Call>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{u}, eu) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, x => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs))) == Some{Ss.Give.call(w, fs)} : Maybe<&2, Ss.Call>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, b), Some{v}, ev) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, z => Ss.Min.call(Fl.Step.min(u, z, Nil{}, Nil{}), fs)) == Some{Ss.Give.call(w, fs)} : Maybe<&2, Ss.Call>}
  %Equal.sym(Fl.Step, Fl.Step.min(u, v, Nil{}, Nil{}), Fl.Step.done{w}, q) : {Ss.Min.call(_, fs) == Some{Ss.Give.call(w, fs)} : Maybe<&2, Ss.Call>}
  {==}

def min.give(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +s: Fl.State, +c: List<&2, Word(8n)>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Nt.Wd.lab{c}} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Gc.Tree.leaf{Nt.Wd.lab{c}}, Nt.Wd.lab{c}),
  +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), kw: Se.Evals(k, Re.Frames.tree(fs), ls, h), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.ret(Ss.Fix.bs(x), Fl.Val.lab{c}, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Give.call(Fl.Val.lab{c}, fs)} : Maybe<&2, Ss.Call>}) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.give(ea, k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match kw:
    case Tuple{+wk, Tuple{gk, hk}}:
      Tl.give.end(fs, x, fine, n, s, Fl.Val.lab{c}, ea, k, ls, h, live, Sv.Ad.cell(0n), g, holds, {==}, gf, Tl.give.term(Fl.Val.lab{c}, fs, {==}), wk, gk, hk, step, tail)

# they meet at the label c
def min.some.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +c: List<&2, Word(8n)>, step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.ret(Ss.Fix.bs(x), Fl.Val.lab{c}, Sp.Pt.fs(pt)) : Fl.Step}, tail: {Ss.Tail.call(Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Some{Ss.Give.call(Fl.Val.lab{c}, Sp.Pt.fs(pt))} : Maybe<&2, Ss.Call>},
  +w: Nt.Wd, +l: Ss.Here, g: {Ss.Helper.run(x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt)) == Nt.Res.ret{w, Ss.Here.state(l)} : Nt.Res}, +live: Ss.Here.live(x, l), after: Ss.Here.after(0n, Sp.Pt.h(pt), l), +holds: Ss.Here.holds(l, Gc.Tree.leaf{Nt.Wd.lab{c}}, w), +ew: {w == Nt.Wd.lab{c} : Nt.Wd}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn.Pt.run(x, pt, 1n+p, Min.ins(pt, a, b))):
  +y = {Nt.Wd.lab{c} : Nt.Wd}
  +l2 = Nt.Wds.snoc(Sp.Pt.ls(pt), w)
  +p1 = Sp.Pt.local(pt, w, l)
  +a1 = Sp.at.local(x, 0n, room, pt, at, w, l, live, after)
  +gw = loc.eq(l, Sp.Pt.n(pt), l2, w, y, ew, Sa.at.new(x, room, pt, at, w, l))
  St.ends.same(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn.Pt.run(x, pt, 1n+p, Min.ins(pt, a, b)), Nt.Ins.run(1n+p, Sl.Ins.give(Sp.Pt.loc(pt), Sp.Pt.k(pt)), l2, Ss.Here.state(l), Ss.Fix.fs(x)),
    Equal.trans(Nt.Res, Sn.Pt.run(x, pt, 1n+p, Min.ins(pt, a, b)), Nt.Ins.run(1n+p, Min.rest(pt), l2, Ss.Here.state(l), Ss.Fix.fs(x)), Nt.Ins.run(1n+p, Sl.Ins.give(Sp.Pt.loc(pt), Sp.Pt.k(pt)), l2, Ss.Here.state(l), Ss.Fix.fs(x)),
      Sr.run.call(p, Sl.Rt.min(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Min.rest(pt), Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Nt.Res.ret{w, Ss.Here.state(l)}, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), Sv.Val.word(u, i), [Sv.Val.word(v, j)], g1, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(v, j), g2)), g),
      St.run.one(1n+p, False{}, Nt.Test.none{}, Sp.Pt.loc(pt), Sl.Ins.stuck(), Sl.Ins.give(Sp.Pt.loc(pt), Sp.Pt.k(pt)), l2, l, Ss.Fix.fs(x), y, gw, {==})),
    min.give(x, fine, 1n+p, Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, c, Sp.Pt.loc(pt), Sp.Pt.k(pt), l2, l, Sa.at.tight(x, room, Sp.Pt{Sp.Pt.env(pt), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), l2, l, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, a1), gw, (%ew : Ss.Here.holds(l, Gc.Tree.leaf{y}, _); holds), Sp.Pt.fs(pt), Sa.at.top(x, room, Sp.Pt{Sp.Pt.env(pt), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), l2, l, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, a1), Sn.frame.word(p1, x, fine, room, a1), step, tail))

def min.some.has(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +c: List<&2, Word(8n)>, step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.ret(Ss.Fix.bs(x), Fl.Val.lab{c}, Sp.Pt.fs(pt)) : Fl.Step}, tail: {Ss.Tail.call(Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Some{Ss.Give.call(Fl.Val.lab{c}, Sp.Pt.fs(pt))} : Maybe<&2, Ss.Call>},
  +w: Nt.Wd, +l: Ss.Here, g: {Ss.Helper.run(x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt)) == Nt.Res.ret{w, Ss.Here.state(l)} : Nt.Res}, live: Ss.Here.live(x, l), after: Ss.Here.after(0n, Sp.Pt.h(pt), l), +holds: Ss.Here.holds(l, Gc.Tree.leaf{Nt.Wd.lab{c}}, w)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn.Pt.run(x, pt, 1n+p, Min.ins(pt, a, b))):
  min.some.at(x, fine, p, a, b, room, pt, at, u, v, i, j, eu, ev, g1, g2, c, step, tail, w, l, g, live, after, holds, Sv.leaf.word(l, Nt.Wd.lab{c}, w, holds))

def min.some(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +c: List<&2, Word(8n)>, step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.ret(Ss.Fix.bs(x), Fl.Val.lab{c}, Sp.Pt.fs(pt)) : Fl.Step}, tail: {Ss.Tail.call(Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Some{Ss.Give.call(Fl.Val.lab{c}, Sp.Pt.fs(pt))} : Maybe<&2, Ss.Call>},
  r: Ss.Gives(x, 0n, Sp.Pt.h(pt), Gc.Tree.leaf{Nt.Wd.lab{c}}, Ss.Helper.run(x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn.Pt.run(x, pt, 1n+p, Min.ins(pt, a, b))):
  match r:
    case Tuple{+w, Tuple{+l, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      min.some.has(x, fine, p, a, b, room, pt, at, u, v, i, j, eu, ev, g1, g2, c, step, tail, w, l, g, live, after, holds)

def min.any(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.min(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)) : Fl.Step}, r: Ss.Gives.maybe(x, 0n, Sp.Pt.h(pt), Ss.Min.val(Fl.Step.min(u, v, Nil{}, Nil{})), Ss.Helper.run(x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt))), mt: Mt.Meet(Fl.Step.min(u, v, Nil{}, Nil{}), Fl.Step.min(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)), Ss.Fix.bs(x), Sp.Pt.fs(pt))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn.Pt.run(x, pt, 1n+p, Min.ins(pt, a, b))):
  match mt:
    case Inl{Tuple{+c, Tuple{+q0, q1}}}:
      min.some(x, fine, p, a, b, room, pt, at, u, v, i, j, eu, ev, g1, g2, c, Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Fl.Step.min(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)), Fl.Step.ret(Ss.Fix.bs(x), Fl.Val.lab{c}, Sp.Pt.fs(pt)), step, q1), min.tail(a, b, Sp.Pt.e(pt), Sp.Pt.fs(pt), u, v, Fl.Val.lab{c}, eu, ev, q0),
        (%q0 : Ss.Gives.maybe(x, 0n, Sp.Pt.h(pt), Ss.Min.val(_), Ss.Helper.run(x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt))); r))
    case Inr{Tuple{q0, q1}}:
      min.none(x, p, a, b, room, pt, at, u, v, i, j, eu, ev, g1, g2, Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Fl.Step.min(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)), Fl.Step.stuck{}, step, q1), (%q0 : Ss.Gives.maybe(x, 0n, Sp.Pt.h(pt), Ss.Min.val(_), Ss.Helper.run(x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt))); r))

def min.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)),
  p1: St.Given(pt, a, u, i), p2: St.Given(pt, b, v, j), step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.min(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)) : Fl.Step}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn.Pt.run(x, pt, n, Min.ins(pt, a, b))):
  match n p1 p2:
    case 0n _ _:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn.Pt.run(x, pt, 0n, Min.ins(pt, a, b)), {==}, {==})
    case 1n+(+p) Tuple{_, Tuple{+g1, h1}} Tuple{_, Tuple{+g2, h2}}:
      min.any(x, fine, p, a, b, room, pt, at, u, v, i, j, eu, ev, g1, g2, step, Ss.min(x, fine, Sp.Pt.h(pt), Sa.at.live(x, room, pt, at), u, v, t1, t2, Sv.Val.word(u, i), Sv.Val.word(v, j), h1, h2, p), Mt.meet(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)))

def sim.min(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +p0: Sp.Pt, +at: Sp.At(x, p0, room), +fits: Ss.T(Fl.Atom.fits(a) && Fl.Atom.fits(b))) -> Sn.Sim(x, n, Fl.Code.min{a, b}, p0):
  +s = {Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(p0), Sp.Pt.fs(p0)} : Fl.State}
  Tl.tail.two(x, fine, Sn.Code.steps(x), 1n, n, p0, room, at, a, b, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), s, v => w => Fl.Val.is_term(v) && Fl.Val.is_term(w), v => w => Fl.Step.min(v, w, Ss.Fix.bs(x), Sp.Pt.fs(p0)), Sn.Pt.run(x, p0, n, Nt.Ins.call{Sl.Rt.min(), [Sl.Atom.exp(Sp.Pt.env(p0), a), Sl.Atom.exp(Sp.Pt.env(p0), b)], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{Sp.Pt.n(p0)}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{Sp.Pt.n(p0)}, Sp.Pt.k(p0))}}),
    Sw.two.step(Fl.Atom.val(Sp.Pt.e(p0), a), Fl.Atom.val(Sp.Pt.e(p0), b), Ss.Fix.bs(x), s, v => w => Fl.Val.is_term(v) && Fl.Val.is_term(w), v => w => Fl.Step.min(v, w, Ss.Fix.bs(x), Sp.Pt.fs(p0)), {==}, {==}),
    +u => +v => +i => +j => eu => ev => +terms => p1 => p2 => step => min.go(n, x, fine, a, b, room, p0, at, u, v, i, j, eu, ev, K.and.l(Fl.Val.is_term(u), Fl.Val.is_term(v), terms), K.and.r(Fl.Val.is_term(u), Fl.Val.is_term(v), terms), p1, p2, step))
