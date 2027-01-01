# sim_min.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ./told_noted_own_sim_min.bend as Own9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../noted/proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_min.bend as Own9
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../noted/sim_end.bend as Sn9Q0
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane/sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../lane_tops.bend as Tp
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_sim_tail.bend as Tl9Q0Tz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ./told_noted_own_sim_atoms.bend as SaQ0Tz
import ./told_noted_sim_test.bend as St9Q0Tz
import ./told_lane_since.bend as NwQTz
import ./told_noted_own_sim_end.bend as SnQ0Tz
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../noted/leg_test.bend as LtQ0
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/own/sim_min.bend as Own9Q
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../../../../../Compiler/Select/proofs/sim_meet.bend as Mt
import ./told_lane_sim_spec.bend as Ss9QTz
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_two.bend as Sw

def min.none(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.stuck{} : Fl.Step}, r: Ss.Fails(Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt)))) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Own9.Min.ins(pt, a, b))):
  match r:
    case Tuple{+s2, g}:
      Sn9Q0Tz.ends.stuck(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Own9.Min.ins(pt, a, b)), s2, step,
        Equal.trans(Nt.Res, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Own9.Min.ins(pt, a, b)), Lg.run(1n+p, Own9.Min.rest(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), s2, gs), Leg.done(Nt.Status.none(), s2),
          Lr0.run.call(p, Sl.Rt.min(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Own9.Min.rest(pt), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, [Sv.Val.word(u, i), Sv.Val.word(v, j)], Nt.Res.ret{Nt.Wd.none{}, s2}, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), Sv.Val.word(u, i), [Sv.Val.word(v, j)], g1, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(v, j), g2)), g, {==}),
          Equal.trans(Nt.Res, Lg.run(1n+p, Own9.Min.rest(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), s2, gs), Lg.run(1n+p, Sl.Ins.stuck(), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), s2, gs), Leg.done(Nt.Status.none(), s2),
            Lr0.run.if(1n+p, True{}, Nt.Test.none{}, Sp.Pt.loc(pt), Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Sp.Pt.loc(pt), Sp.Pt.k(pt)), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), s2, gs, Own9.last.test(s2, Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), Own9Q0Tz.new.get(own9, top9, x, room, pt, at, Nt.Wd.none{}))),
            Lr0.run.ret(1n+p, Nt.Exp.imm{Nt.Status.none()}, Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), s2, gs, Nt.Status.none(), Own9.imm.exp(s2, Nt.Status.none(), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}))))))

def min.give(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +s: Fl.State, +c: List<&2, Word(8n)>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQTz.Here.tight(own9, x, h), +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Nt.Wd.lab{c}} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Gc.Tree.leaf{Nt.Wd.lab{c}}, Nt.Wd.lab{c}),
  +fs: List<&2, Fl.Frame>, +gf: Ss.T(SgQ.Frames.good(own9, fs)), kw: Tp.Held(own9, top9, k, fs, ls, h), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.ret(Ss.Fix.bs(x), Fl.Val.lab{c}, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Give.call(Fl.Val.lab{c}, fs)} : Maybe<&2, Ss.Call>}) ->
  Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.give(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  match kw:
    case Tuple{+wk, Tuple{gk, Tuple{hk, ek}}}:
      %ek : Ss9Q0Tz.Ends(own9, _, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.give(ea, k), ls, SsQ.Here.state(own9, h), gs))
      Tl9Q0Tz.give.end(own9, gs, fs, x, fine, n, s, Fl.Val.lab{c}, ea, k, ls, h, live, Sv.Ad.cell(0n), g, holds, {==}, gf, Tl.give.term(Fl.Val.lab{c}, fs, {==}), wk, gk, hk, step, tail)

def min.some.at(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +c: List<&2, Word(8n)>, step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.ret(Ss.Fix.bs(x), Fl.Val.lab{c}, Sp.Pt.fs(pt)) : Fl.Step}, tail: {Ss.Tail.call(Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Some{Ss.Give.call(Fl.Val.lab{c}, Sp.Pt.fs(pt))} : Maybe<&2, Ss.Call>},
  +w: Nt.Wd, +l: Ss.Here, +g: {Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt)) == Nt.Res.ret{w, SsQ.Here.state(own9, l)} : Nt.Res}, +live: SsQTz.Here.live(own9, x, l), +after: SsQ.Here.after(own9, 0n, Sp.Pt.h(pt), l), +holds: SsQ.Here.holds(own9, l, Gc.Tree.leaf{Nt.Wd.lab{c}}, w), +ew: {w == Nt.Wd.lab{c} : Nt.Wd}) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Own9.Min.ins(pt, a, b))):
  +y = {Nt.Wd.lab{c} : Nt.Wd}
  +l2 = Nt.Wds.snoc(Sp.Pt.ls(pt), w)
  +p1 = Sp.Pt.local(pt, w, l)
  +a1 = SpQ0Tz.at.local(own9, top9, x, 0n, room, pt, at, w, l, live, after)
  +gw = Own9Q.loc.eq(own9, l, Sp.Pt.n(pt), l2, w, y, ew, SaQ0Tz.at.new(own9, top9, x, room, pt, at, w, l))
  St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Own9.Min.ins(pt, a, b)), Lg.run(1n+p, Sl.Ins.give(Sp.Pt.loc(pt), Sp.Pt.k(pt)), l2, SsQ.Here.state(own9, l), gs),
    Equal.trans(Nt.Res, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Own9.Min.ins(pt, a, b)), Lg.run(1n+p, Own9.Min.rest(pt), l2, SsQ.Here.state(own9, l), gs), Lg.run(1n+p, Sl.Ins.give(Sp.Pt.loc(pt), Sp.Pt.k(pt)), l2, SsQ.Here.state(own9, l), gs),
      Lr0.run.call(p, Sl.Rt.min(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Own9.Min.rest(pt), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, [Sv.Val.word(u, i), Sv.Val.word(v, j)], Nt.Res.ret{w, SsQ.Here.state(own9, l)}, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), Sv.Val.word(u, i), [Sv.Val.word(v, j)], g1, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(v, j), g2)), g, {==}),
      LtQ0.run.one(own9, 1n+p, False{}, Nt.Test.none{}, Sp.Pt.loc(pt), Sl.Ins.stuck(), Sl.Ins.give(Sp.Pt.loc(pt), Sp.Pt.k(pt)), l2, l, gs, y, gw, {==})),
    Sn9Q0Tz.ends.since(own9, top9, gs, Sp.Pt.h(pt), l, x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Lg.run(1n+p, Sl.Ins.give(Sp.Pt.loc(pt), Sp.Pt.k(pt)), l2, SsQ.Here.state(own9, l), gs), NwQ.one(own9, x, 0n, Sp.Pt.h(pt), l, after, NwQTz.helper(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, room, pt, at), p, Sl.Rt.min(), {==}, [Sv.Val.word(u, i), Sv.Val.word(v, j)], w, l, g)),
      min.give(own9, top9, gs, x, fine, 1n+p, Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, c, Sp.Pt.loc(pt), Sp.Pt.k(pt), l2, l, SaQ0Tz.at.tight(own9, top9, x, room, Sp.Pt{Sp.Pt.env(pt), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), l2, l, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, a1), gw, (%ew : SsQ.Here.holds(own9, l, Gc.Tree.leaf{y}, _); holds), Sp.Pt.fs(pt), SaQ0Tz.at.top(own9, top9, x, room, Sp.Pt{Sp.Pt.env(pt), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), l2, l, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, a1), SnQ0Tz.frame.word(own9, top9, p1, x, fine, room, a1), step, tail)))

def min.some.has(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +c: List<&2, Word(8n)>, step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.ret(Ss.Fix.bs(x), Fl.Val.lab{c}, Sp.Pt.fs(pt)) : Fl.Step}, tail: {Ss.Tail.call(Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Some{Ss.Give.call(Fl.Val.lab{c}, Sp.Pt.fs(pt))} : Maybe<&2, Ss.Call>},
  +w: Nt.Wd, +l: Ss.Here, g: {Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt)) == Nt.Res.ret{w, SsQ.Here.state(own9, l)} : Nt.Res}, live: SsQTz.Here.live(own9, x, l), after: SsQ.Here.after(own9, 0n, Sp.Pt.h(pt), l), +holds: SsQ.Here.holds(own9, l, Gc.Tree.leaf{Nt.Wd.lab{c}}, w)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Own9.Min.ins(pt, a, b))):
  min.some.at(own9, top9, gs, ag, x, fine, p, a, b, room, pt, at, u, v, i, j, g1, g2, c, step, tail, w, l, g, live, after, holds, SvQ.leaf.word(own9, l, Nt.Wd.lab{c}, w, holds))

def min.some(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +c: List<&2, Word(8n)>, step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.ret(Ss.Fix.bs(x), Fl.Val.lab{c}, Sp.Pt.fs(pt)) : Fl.Step}, tail: {Ss.Tail.call(Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Some{Ss.Give.call(Fl.Val.lab{c}, Sp.Pt.fs(pt))} : Maybe<&2, Ss.Call>},
  r: SsQTz.Gives(own9, x, 0n, Sp.Pt.h(pt), Gc.Tree.leaf{Nt.Wd.lab{c}}, Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt)))) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Own9.Min.ins(pt, a, b))):
  match r:
    case Tuple{+w, Tuple{+l, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      min.some.has(own9, top9, gs, ag, x, fine, p, a, b, room, pt, at, u, v, i, j, g1, g2, c, step, tail, w, l, g, live, after, holds)

def min.any(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.min(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)) : Fl.Step}, r: SsQTz.Gives.maybe(own9, x, 0n, Sp.Pt.h(pt), Ss.Min.val(Fl.Step.min(u, v, Nil{}, Nil{})), Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt))), mt: Mt.Meet(Fl.Step.min(u, v, Nil{}, Nil{}), Fl.Step.min(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)), Ss.Fix.bs(x), Sp.Pt.fs(pt))) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Own9.Min.ins(pt, a, b))):
  match mt:
    case Inl{Tuple{+c, Tuple{+q0, q1}}}:
      min.some(own9, top9, gs, ag, x, fine, p, a, b, room, pt, at, u, v, i, j, g1, g2, c, Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Fl.Step.min(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)), Fl.Step.ret(Ss.Fix.bs(x), Fl.Val.lab{c}, Sp.Pt.fs(pt)), step, q1), Own9.min.tail(a, b, Sp.Pt.e(pt), Sp.Pt.fs(pt), u, v, Fl.Val.lab{c}, eu, ev, q0),
        (%q0 : SsQTz.Gives.maybe(own9, x, 0n, Sp.Pt.h(pt), Ss.Min.val(_), Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt))); r))
    case Inr{Tuple{q0, q1}}:
      min.none(own9, top9, gs, x, p, a, b, room, pt, at, u, v, i, j, g1, g2, Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Fl.Step.min(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)), Fl.Step.stuck{}, step, q1), (%q0 : SsQTz.Gives.maybe(own9, x, 0n, Sp.Pt.h(pt), Ss.Min.val(_), Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.min(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt))); r))

def min.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)),
  p1: StQ.Given(own9, pt, a, u, i), p2: StQ.Given(own9, pt, b, v, j), step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.min(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)) : Fl.Step}) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Min.ins(pt, a, b))):
  match n p1 p2:
    case 0n _ _:
      Sn9Q0Tz.ends.more(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, 0n, Own9.Min.ins(pt, a, b)), {==}, {==})
    case 1n+(+p) Tuple{_, Tuple{+g1, h1}} Tuple{_, Tuple{+g2, h2}}:
      min.any(own9, top9, gs, ag, x, fine, p, a, b, room, pt, at, u, v, i, j, eu, ev, g1, g2, step, Ss9QTz.min(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, room, pt, at), u, v, t1, t2, Sv.Val.word(u, i), Sv.Val.word(v, j), h1, h2, p), Mt.meet(u, v, Ss.Fix.bs(x), Sp.Pt.fs(pt)))

def sim.min(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +p0: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p0, room), +fits: Ss.T(Fl.Atom.fits(a) && Fl.Atom.fits(b))) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.min{a, b}, p0):
  +s = {Fl.State{Fl.Code.min{a, b}, Sp.Pt.e(p0), Sp.Pt.fs(p0)} : Fl.State}
  Tl9Q0Tz.tail.two(own9, top9, gs, Sp.Pt.h(p0), x, fine, Sn.Code.steps(x), 1n, n, p0, room, at, a, b, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), s, v => w => Fl.Val.is_term(v) && Fl.Val.is_term(w), v => w => Fl.Step.min(v, w, Ss.Fix.bs(x), Sp.Pt.fs(p0)), Sn9Q0.Pt.run(own9, gs, x, p0, n, Nt.Ins.call{Sl.Rt.min(), [Sl.Atom.exp(Sp.Pt.env(p0), a), Sl.Atom.exp(Sp.Pt.env(p0), b)], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{Sp.Pt.n(p0)}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{Sp.Pt.n(p0)}, Sp.Pt.k(p0))}}),
    Sw.two.step(Fl.Atom.val(Sp.Pt.e(p0), a), Fl.Atom.val(Sp.Pt.e(p0), b), Ss.Fix.bs(x), s, v => w => Fl.Val.is_term(v) && Fl.Val.is_term(w), v => w => Fl.Step.min(v, w, Ss.Fix.bs(x), Sp.Pt.fs(p0)), {==}, {==}),
    +u => +v => +i => +j => eu => ev => +terms => p1 => p2 => step => min.go(own9, top9, gs, ag, n, x, fine, a, b, room, p0, at, u, v, i, j, eu, ev, K.and.l(Fl.Val.is_term(u), Fl.Val.is_term(v), terms), K.and.r(Fl.Val.is_term(u), Fl.Val.is_term(v), terms), p1, p2, step))
