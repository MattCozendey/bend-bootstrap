# sim_tree.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_test.bend as St9Q0Tz
import ./told_noted_own_sim_pair.bend as Sp2Q0Tz
import ./told_noted_sim_atoms.bend as Sa9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../noted/leg_test.bend as LtQ0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_tree.bend as Own9
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ./told_noted_own_sim_atoms.bend as SaQ0Tz
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/tree_spec.bend as Ts
import ../../../../../Compiler/Select/proofs/tree_view.bend as Tv
import ../noted/proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Select/proofs/own/sim_tree.bend as Own9Q
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as SnQ
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ../../../../../Compiler/Select/proofs/own/tree_view.bend as TvQ
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Select/proofs/leg_run.bend as Lr
import ../../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../lane/sim_spec.bend as Ss9Q
import ./told_lane_tree_spec.bend as Ts9QTz
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ./told_own_tree_view.bend as TvQTz
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../noted/sim_end.bend as Sn9Q0
import ./told_own_tree_spec.bend as TsQTz
import ./told_noted_sim_call.bend as Sc9Q0Tz
import ./told_lane_since.bend as NwQTz
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/own/sim_ctor.bend as Sk2Q
import ../../../../../Compiler/Select/proofs/tree_near.bend as Tr
import ./told_noted_own_sim_end.bend as SnQ0Tz
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../../Compiler/Select/proofs/join_env.bend as Je
import ../../../../../Shared/proofs/kit.bend as K
import ./told_noted_sim_two.bend as Sw9Q0Tz
import ../../../../../Compiler/Select/proofs/sim_two.bend as Sw

def then.some(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +o: Nt.Test, +c: Fl.Code, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: SsQTz.Here.live(own9, x, i), after: SsQ.Here.after(own9, a, Sp.Pt.h(pt), i), +w: Nt.Wd,
  holds: SsQ.Here.holds(own9, i, Re.Tree.of(v), w), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.snoc(Sp.Pt.e(pt), v), Sp.Pt.fs(pt)}}, Lg.run(n, Own9.Rest(o, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs)):
  St9Q0Tz.ends.same(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.snoc(Sp.Pt.e(pt), v), Sp.Pt.fs(pt)}}, Lg.run(n, Own9.Rest(o, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs), Lg.run(n, Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs),
    LtQ0.run.one(own9, n, False{}, o, Sp.Pt.loc(pt), Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt))), Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, gs, w, Sp2Q0Tz.get.new(own9, top9, x, Nat.add(a, room), pt, at, w, i), t),
    Sa9Q0Tz.bind.point(own9, top9, gs, x, n, c, a, room, pt, at, v, i, live, after, w, holds, good, ih))

def then.none(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +o: Nt.Test, +c: Fl.Code, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, room)), +i: Ss.Here, live: SsQTz.Here.live(own9, x, i), after: SsQ.Here.after(own9, a, Sp.Pt.h(pt), i), +w: Nt.Wd,
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.step(pt, d), Lg.run(n, Own9.Rest(o, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs)):
  St9Q0Tz.ends.same(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.step(pt, d), Lg.run(n, Own9.Rest(o, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs), Lg.run(n, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt))), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs),
    LtQ0.run.one(own9, n, True{}, o, Sp.Pt.loc(pt), Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt))), Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, gs, w, Sp2Q0Tz.get.new(own9, top9, x, Nat.add(a, room), pt, at, w, i), t),
    ih(Sp.Pt.local(pt, w, i), SpQ0Tz.at.local(own9, top9, x, a, room, pt, at, w, i, live, after)))

def len.then(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +s: Maybe<&2, Fl.Val>, q: Tv.Sized(s), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.found(s, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Lg.run(n, Own9.Rest(Nt.Test.nil{}, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Ts.Size.wd(s)), SpQ.Pt.state(own9, pt), gs)):
  match q:
    case Inl{g}:
      %Equal.sym(Maybe<&2, Fl.Val>, s, None{}, g) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.found(_, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Lg.run(n, Own9.Rest(Nt.Test.nil{}, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Ts.Size.wd(_)), SpQ.Pt.state(own9, pt), gs))
      then.none(own9, top9, gs, x, n, Nt.Test.nil{}, c, d, 0n, room, pt, at, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, room, pt, at), ShQ.after.refl(own9, Sp.Pt.h(pt)), Nt.Wd.nil{}, {==}, i2)
    case Inr{Tuple{+u, g}}:
      %Equal.sym(Maybe<&2, Fl.Val>, s, Some{Fl.Val.u32{u}}, g) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.found(_, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Lg.run(n, Own9.Rest(Nt.Test.nil{}, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Ts.Size.wd(_)), SpQ.Pt.state(own9, pt), gs))
      then.some(own9, top9, gs, x, n, Nt.Test.nil{}, c, d, 0n, room, pt, at, Fl.Val.u32{u}, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, room, pt, at), ShQ.after.refl(own9, Sp.Pt.h(pt)), Ts.Wu(u), SpQ.flat.holds(own9, Fl.Val.u32{u}, Sp.Pt.h(pt), {==}), Sp.flat.good(Fl.Val.u32{u}, {==}), Own9.wu.not_nil(u), i1)

def Ends.at(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +t: Fl.Step, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, t, Lg.run(n, i, ls, SsQ.Here.state(own9, h), gs))

def size.has(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +v: Fl.Val, +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, f: TvQ.Flat(own9, x, h, v, w), o: Ends.at(own9, top9, gs, x, n, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h)) -> Ends.at(own9, top9, gs, x, n, t, Sl.Size.ins(e, i), ls, h):
  match f:
    case Tuple{+ds, Tuple{_, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+tr, op}}}}}}}}}}:
      +g2 = {(%ew : {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g) : {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Nt.Wd.arr{p, s, k, u}} : Maybe<&2, Nt.Wd>}}
      St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, t, Lg.run(n, Sl.Size.ins(e, i), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, i, Nt.Wds.snoc(ls, Tn.Wn(W.Size(k))), SsQ.Here.state(own9, h), gs),
        Lr0.run.fix.has(n, Nt.Test.arr{}, e, Sl.Exp.any(), Own9.Count(e), Sl.Rt.tree.size(), Own9.Args(e), i, ls, SsQ.Here.state(own9, h), gs, Tn.Wn(W.Size(k)), SnQ.test.one(own9, h, Nt.Test.arr{}, e, ls, Nt.Wd.arr{p, s, k, u}, True{}, g2, {==}), Own9Q.count.exp(own9, h, e, ls, p, s, k, u, g2)),
        (%Tv.size.flat(v, ds, p, s, k, sh, es, tr, op) : Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, t, Lg.run(n, i, Nt.Wds.snoc(ls, Ts.Size.wd(_)), SsQ.Here.state(own9, h), gs)); o))

def size.said(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +p: Nat, +x: Ss.Fix, +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +v: Fl.Val, +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +no: Tv.Deep(w), o: Ends.at(own9, top9, gs, x, 1n+p, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h),
  r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.tree.size(), [w, Own9.One()], h)), {Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.tree.size(), [w, Own9.One()], h) == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), SsQ.Here.state(own9, h)} : Nt.Res})) -> Ends.at(own9, top9, gs, x, 1n+p, t, Sl.Size.ins(e, i), ls, h):
  match r:
    case Inl{Tuple{b, l}}:
      Sn9Q0Tz.ends.more(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Lg.run(1n+p, Sl.Size.ins(e, i), ls, SsQ.Here.state(own9, h), gs),
        Lr0.run.fix.call(p, Nt.Test.arr{}, e, Sl.Exp.any(), Own9.Count(e), Sl.Rt.tree.size(), Own9.Args(e), i, ls, SsQ.Here.state(own9, h), gs, [w, Own9.One()], Nt.Res.more{}, SnQ.test.one(own9, h, Nt.Test.arr{}, e, ls, w, False{}, g, no), Own9Q.args(own9, h, e, ls, w, g), b, {==}), Sc.short.lt(x, p, l))
    case Inr{b}:
      +y = Ts.Size.wd(Fl.Val.size(v))
      St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Lg.run(1n+p, Sl.Size.ins(e, i), ls, SsQ.Here.state(own9, h), gs), Lg.run(1n+p, i, Nt.Wds.snoc(ls, y), SsQ.Here.state(own9, h), gs),
        Equal.trans(Nt.Res, Lg.run(1n+p, Sl.Size.ins(e, i), ls, SsQ.Here.state(own9, h), gs), Leg.need(Nt.Res.ret{y, SsQ.Here.state(own9, h)}, w => s2 => Lg.run(1n+p, i, Nt.Wds.snoc(ls, w), s2, gs)), Lg.run(1n+p, i, Nt.Wds.snoc(ls, y), SsQ.Here.state(own9, h), gs),
          Lr0.run.fix.call(p, Nt.Test.arr{}, e, Sl.Exp.any(), Own9.Count(e), Sl.Rt.tree.size(), Own9.Args(e), i, ls, SsQ.Here.state(own9, h), gs, [w, Own9.One()], Nt.Res.ret{y, SsQ.Here.state(own9, h)}, SnQ.test.one(own9, h, Nt.Test.arr{}, e, ls, w, False{}, g, no), Own9Q.args(own9, h, e, ls, w, g), b, {==}),
          Lr.need.some(y, SsQ.Here.state(own9, h), w => s2 => Lg.run(1n+p, i, Nt.Wds.snoc(ls, w), s2, gs), Own9.size.some(Fl.Val.size(v), Tv.sized(v)))), o)

def size.call(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +w: Nt.Wd, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +no: Tv.Deep(w),
  o: Ends.at(own9, top9, gs, x, n, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h)) -> Ends.at(own9, top9, gs, x, n, t, Sl.Size.ins(e, i), ls, h):
  match n:
    case 0n:
      Sn9Q0Tz.ends.more(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 0n, t, Lg.run(0n, Sl.Size.ins(e, i), ls, SsQ.Here.state(own9, h), gs),
        Sr.res.fix(Nt.State.test(SsQ.Here.state(own9, h), Nt.Test.arr{}, e, Sl.Exp.any(), ls), False{}, Nt.State.exp(SsQ.Here.state(own9, h), Own9.Count(e), ls), w => Lg.run(0n, i, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, h), gs), u => Nt.Res.more{}, SnQ.test.one(own9, h, Nt.Test.arr{}, e, ls, w, False{}, g, no)), {==})
    case 1n+(+p):
      size.said(own9, top9, gs, p, x, t, e, i, ls, h, w, v, g, no, o, Ts9QTz.size(own9, gs, ag, x, fine, h, live, v, term, good, w, holds, p))

def size.any(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +w: Nt.Wd, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: TvQ.View(own9, x, h, v, w),
  o: Ends.at(own9, top9, gs, x, n, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h)) -> Ends.at(own9, top9, gs, x, n, t, Sl.Size.ins(e, i), ls, h):
  match q:
    case Inl{no}:
      size.call(own9, top9, gs, ag, n, x, fine, t, e, i, ls, h, live, w, v, term, good, holds, g, no, o)
    case Inr{f}:
      size.has(own9, top9, gs, x, n, t, e, i, ls, h, w, v, g, f, o)

def len.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Ends.at(own9, top9, gs, x, n, Fl.Step.found(Fl.Val.size(v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sl.Size.ins(Sp.Pt.exp(pt, b), Own9.Rest(Nt.Test.nil{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +live = SaQ0Tz.at.live(own9, top9, x, room, pt, at)
      size.any(own9, top9, gs, ag, x, fine, n, Fl.Step.found(Fl.Val.size(v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sp.Pt.exp(pt, b), Own9.Rest(Nt.Test.nil{}, c, d, pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), live, Sv.Val.word(v, a), v, term, good, holds, g, TvQTz.view(own9, x, Sp.Pt.h(pt), live, v, term, good, Sv.Val.word(v, a), holds),
        len.then(own9, top9, gs, Fl.Val.size(v), Tv.sized(v), x, n, c, d, room, pt, at, i1, i2))

def sim.len(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.len{b, c, d}, p):
  +s = {Fl.State{Fl.Code.len{b, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St9Q0Tz.ends.or(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, Sl.Env.snoc(Sp.Pt.env(p), Sp.Pt.loc(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p)), Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), 1n+Sp.Pt.n(p)), ch => cm => Sl.Size.ins(Sp.Pt.exp(p, b), Nt.Ins.if{Nt.Test.nil{}, Sp.Pt.loc(p), Sl.Exp.any(), cm, ch}), Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    St9Q0Tz.with.one(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, {==}, v => Fl.Step.found(Fl.Val.size(v), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Sl.Size.ins(Sp.Pt.exp(p, b), Own9.Rest(Nt.Test.nil{}, c, d, p))),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.found(Fl.Val.size(v), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => term => given => len.given(own9, top9, gs, ag, x, fine, n, b, c, d, room, p, at, v, a, term, given, i1, i2)))

def call.finds(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), v: Maybe<&2, Fl.Val>, +x: Ss.Fix, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +a: Nat, +room: Nat, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, room)),
  +ag: Hv.Fine(gs), +fine: SsQ.Fix.fine(own9, x), +here: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +has: Cl.T(Cl.has(Hv.Runs(), u)), ex: {Nt.State.exps(SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, r: TsQTz.Finds(own9, x, a, Sp.Pt.h(pt), v, Ss9Q.Helper.run(own9, gs, x, p, u, ws, Sp.Pt.h(pt))),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room), +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) -> Ends.at(own9, top9, gs, x, 1n+p, Fl.Step.found(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Ins.call{u, es, Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match v r:
    case Some{+v0} Tuple{Tuple{+term, good}, Tuple{+w, Tuple{+i, Tuple{+g, Tuple{live, Tuple{+after, holds0}}}}}}:
      +holds = {holds0 : SsQ.Here.holds(own9, i, Re.Tree.of(v0), w)}
      Sc9Q0Tz.call.ret(own9, top9, gs, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, Fl.Val.snoc(Sp.Pt.e(pt), v0), Sp.Pt.fs(pt)}}, u, es, Own9.Rest(Nt.Test.none{}, c, d, pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, ws, w, i, ex, g, NwQ.one(own9, x, a, Sp.Pt.h(pt), i, after, NwQTz.helper(own9, gs, ag, x, fine, Sp.Pt.h(pt), here, p, u, has, ws, w, i, g)),
        then.some(own9, top9, gs, x, 1n+p, Nt.Test.none{}, c, d, a, room, pt, at, v0, i, live, after, w, holds, good, Tr.not.none(w, Sk2Q.some.word(own9, v0, w, i, term, holds)), i1), uq)
    case None{} Tuple{+i, Tuple{+g, Tuple{live, +after}}}:
      Sc9Q0Tz.call.ret(own9, top9, gs, x, Sn.Code.steps(x), 1n, p, Sn.Pt.step(pt, d), u, es, Own9.Rest(Nt.Test.none{}, c, d, pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, ws, Nt.Wd.none{}, i, ex, g, NwQ.one(own9, x, a, Sp.Pt.h(pt), i, after, NwQTz.helper(own9, gs, ag, x, fine, Sp.Pt.h(pt), here, p, u, has, ws, Nt.Wd.none{}, i, g)),
        then.none(own9, top9, gs, x, 1n+p, Nt.Test.none{}, c, d, a, room, pt, at, i, live, after, Nt.Wd.none{}, {==}, i2), uq)

def call.more(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +t: Fl.Step, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Ss.Helper.steps(x), p, Ss9Q.Helper.run(own9, gs, x, p, u, ws, h)), +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) -> Ends.at(own9, top9, gs, x, 1n+p, t, Nt.Ins.call{u, es, d}, ls, h):
  (r, l) = g
  Sn9Q0Tz.ends.more(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), gs), Lr0.run.call(p, u, es, d, ls, SsQ.Here.state(own9, h), gs, ws, Nt.Res.more{}, a, r, uq), Sc.short.lt(x, p, l))

def call.any(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), n: Nat, +v: Maybe<&2, Fl.Val>, +x: Ss.Fix, +u: Nat, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +a: Nat, +room: Nat, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, room)),
  +ag: Hv.Fine(gs), +fine: SsQ.Fix.fine(own9, x), +here: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +has: Cl.T(Cl.has(Hv.Runs(), u)), +ex: {Nt.State.exps(SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, r: @+p: Nat -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss9Q.Helper.run(own9, gs, x, p, u, ws, Sp.Pt.h(pt))), TsQTz.Finds(own9, x, a, Sp.Pt.h(pt), v, Ss9Q.Helper.run(own9, gs, x, p, u, ws, Sp.Pt.h(pt)))),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room), +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) -> Ends.at(own9, top9, gs, x, n, Fl.Step.found(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Ins.call{u, es, Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match n:
    case 0n:
      Sn9Q0Tz.ends.more(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 0n, Fl.Step.found(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, 0n, Nt.Ins.call{u, es, Own9.Rest(Nt.Test.none{}, c, d, pt)}), {==}, {==})
    case 1n+(+p):
      Own9.alt.go(Ss.Ends.more(Ss.Helper.steps(x), p, Ss9Q.Helper.run(own9, gs, x, p, u, ws, Sp.Pt.h(pt))), TsQTz.Finds(own9, x, a, Sp.Pt.h(pt), v, Ss9Q.Helper.run(own9, gs, x, p, u, ws, Sp.Pt.h(pt))), Ends.at(own9, top9, gs, x, 1n+p, Fl.Step.found(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Ins.call{u, es, Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)), r(p),
        more => call.more(own9, top9, gs, x, Fl.Step.found(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), p, u, es, Own9.Rest(Nt.Test.none{}, c, d, pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), ws, ex, more, uq),
        f => call.finds(own9, top9, gs, v, x, p, u, es, ws, a, room, c, d, pt, at, ag, fine, here, has, ex, f, i1, i2, uq))

def two.both(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +pt: Sp.Pt, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +y: Fl.Val, +z: Fl.Val, +j1: Sv.Ad, +j2: Sv.Ad, g1: StQ.Given(own9, pt, an, y, j1), g2: StQ.Given(own9, pt, ai, z, j2), q: Own9.Nums(y, z, f), go: @+a: U32 -> @+b: U32 -> {SpQ.Pt.eval(own9, pt, an) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>} -> {SpQ.Pt.eval(own9, pt, ai) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(own9, top9, gs, x, n, Fl.Step.found(f(U32.to_nat(a), U32.to_nat(b)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))) ->
  Ends.at(own9, top9, gs, x, n, Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match q:
    case Inl{no}:
      %Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, Fl.Val.two_u32(y, z, f), None{}, no) : Ends.at(own9, top9, gs, x, n, Fl.Step.array(_, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      Inl{Inl{{==}}}
    case Inr{Tuple{+a, Tuple{+b, Tuple{+ey, +ez}}}}:
      %Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, Fl.Val.two_u32(y, z, f), Some{f(U32.to_nat(a), U32.to_nat(b))}, Own9.two.step.eq(y, z, a, b, ey, ez, f)) : Ends.at(own9, top9, gs, x, n, Fl.Step.array(_, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      go(a)(b)(Own9Q.num.exp(own9, pt, an, y, a, ey, j1, g1))(Own9Q.num.exp(own9, pt, ai, z, b, ez, j2, g2))

def two.nums(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), my: Maybe<&2, Fl.Val>, mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ey: {Sp.Pt.val(pt, an) == my : Maybe<&2, Fl.Val>}, +ez: {Sp.Pt.val(pt, ai) == mz : Maybe<&2, Fl.Val>}, go: @+a: U32 -> @+b: U32 -> {SpQ.Pt.eval(own9, pt, an) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>} -> {SpQ.Pt.eval(own9, pt, ai) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(own9, top9, gs, x, n, Fl.Step.found(f(U32.to_nat(a), U32.to_nat(b)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))) ->
  Ends.at(own9, top9, gs, x, n, Fl.Step.with2(my, mz, y => z => Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match my mz:
    case Some{+y} Some{+z}:
      StQ.given.use(own9, pt, an, y, Ends.at(own9, top9, gs, x, n, Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)), StQ.given.word(own9, pt, an, y, SnQ0Tz.atom.word(own9, top9, an, pt, x, fine, room, at, fn, y, ey)), +j1 => g1 =>
        StQ.given.use(own9, pt, ai, z, Ends.at(own9, top9, gs, x, n, Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)), StQ.given.word(own9, pt, ai, z, SnQ0Tz.atom.word(own9, top9, ai, pt, x, fine, room, at, fi, z, ez)), +j2 => g2 =>
          two.both(own9, top9, gs, x, n, an, ai, c, d, i, pt, f, y, z, j1, j2, g1, g2, Own9.nums(y, z, f), go)))
    case Some{_} None{}:
      Inl{Inl{{==}}}
    case None{} _:
      Inl{Inl{{==}}}

def one.both(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +pt: Sp.Pt, +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +z: Fl.Val, +j: Sv.Ad, ev: {Sp.Pt.val(pt, ai) == Some{z} : Maybe<&2, Fl.Val>}, g: StQ.Given(own9, pt, ai, z, j), q: Own9.Alone(s, v, z, f),
  go: @+b: U32 -> {Sp.Pt.val(pt, ai) == Some{Fl.Val.u32{b}} : Maybe<&2, Fl.Val>} -> {SpQ.Pt.eval(own9, pt, ai) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(own9, top9, gs, x, n, Fl.Step.found(Fl.Val.wrap(Fl.Val.size(v), v, b, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))) -> Ends.at(own9, top9, gs, x, n, Fl.Step.array(Fl.Val.index(True{}, v, Fl.Val.nil{}, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match q:
    case Inl{no}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{s}, es) : Ends.at(own9, top9, gs, x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      %Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, Fl.Val.near(Some{s}, v, z, f), None{}, no) : Ends.at(own9, top9, gs, x, n, Fl.Step.array(_, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      Inl{Inl{{==}}}
    case Inr{Tuple{+b, ez0}}:
      +ez = {ez0 : {z == Fl.Val.u32{b} : Fl.Val}}
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{s}, es) : Ends.at(own9, top9, gs, x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      +gz = {Own9Q.num.exp(own9, pt, ai, z, b, ez, j, g) : {SpQ.Pt.eval(own9, pt, ai) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>}}
      %Equal.sym(Fl.Val, z, Fl.Val.u32{b}, ez) : Ends.at(own9, top9, gs, x, n, Fl.Step.array(Fl.Val.near(Some{s}, v, _, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      %es : Ends.at(own9, top9, gs, x, n, Fl.Step.found(Fl.Val.wrap(_, v, b, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      go(b)((%ez : {Sp.Pt.val(pt, ai) == Some{_} : Maybe<&2, Fl.Val>}; ev))(gz)

def one.nums(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ez: {Sp.Pt.val(pt, ai) == mz : Maybe<&2, Fl.Val>},
  go: @+b: U32 -> {Sp.Pt.val(pt, ai) == Some{Fl.Val.u32{b}} : Maybe<&2, Fl.Val>} -> {SpQ.Pt.eval(own9, pt, ai) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(own9, top9, gs, x, n, Fl.Step.found(Fl.Val.wrap(Fl.Val.size(v), v, b, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))) ->
  Ends.at(own9, top9, gs, x, n, Fl.Step.with2(Some{Fl.Val.nil{}}, mz, y => z => Fl.Step.array(Fl.Val.index(True{}, v, y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match mz:
    case Some{+z}:
      StQ.given.use(own9, pt, ai, z, Ends.at(own9, top9, gs, x, n, Fl.Step.array(Fl.Val.index(True{}, v, Fl.Val.nil{}, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)), StQ.given.word(own9, pt, ai, z, SnQ0Tz.atom.word(own9, top9, ai, pt, x, fine, room, at, fi, z, ez)), +j => g =>
        one.both(own9, top9, gs, x, n, ai, c, d, i, pt, v, s, es, f, z, j, ez, g, Own9.one.num(z, s, v, f), go))
    case None{}:
      Inl{Inl{{==}}}

def one.none(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +v: Fl.Val, +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ez: {Sp.Pt.val(pt, ai) == mz : Maybe<&2, Fl.Val>},
  go: @+w: Nt.Wd -> {SpQ.Pt.eval(own9, pt, ai) == Some{w} : Maybe<&2, Nt.Wd>} -> Ends.at(own9, top9, gs, x, n, Fl.Step.found(None{}, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))) ->
  Ends.at(own9, top9, gs, x, n, Fl.Step.with2(Some{Fl.Val.nil{}}, mz, y => z => Fl.Step.array(Fl.Val.index(True{}, v, y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match mz:
    case Some{+z}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no) : Ends.at(own9, top9, gs, x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      StQ.given.use(own9, pt, ai, z, Ends.at(own9, top9, gs, x, n, Fl.Step.found(None{}, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)), StQ.given.word(own9, pt, ai, z, SnQ0Tz.atom.word(own9, top9, ai, pt, x, fine, room, at, fi, z, ez)), +j => g =>
        Own9Q.given.exp(own9, pt, ai, z, j, Ends.at(own9, top9, gs, x, n, Fl.Step.found(None{}, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)), g, go(Sv.Val.word(z, j))))
    case None{}:
      Inl{Inl{{==}}}

def look.sized(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Fl.Step.with2(Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), y => z => Fl.Step.array(Fl.Val.two_u32(y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), Nt.Ins.call{Sl.Rt.tree.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +w = Sv.Val.word(v, a)
      two.nums(own9, top9, gs, Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), x, fine, n, an, ai, fn, fi, c, d, Nt.Ins.call{Sl.Rt.tree.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Sl.Row.most(), room), pt, at, n0 => i0 => Fl.Val.look(v, n0, i0), {==}, {==},
        +y => +z => gy => gz => call.any(own9, top9, gs, n, Fl.Val.look(v, U32.to_nat(y), U32.to_nat(z)), x, Sl.Rt.tree.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], [w, Ts.Wu(y), Ts.Wu(z)], Sl.Row.most(), room, c, d, pt, at,
          ag, fine, SaQ0Tz.at.live(own9, top9, x, Nat.add(Sl.Row.most(), room), pt, at), {==}, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), w, [Ts.Wu(y), Ts.Wu(z)], g, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, an), [Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), Ts.Wu(y), [Ts.Wu(z)], gy, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), Sp.Pt.ls(pt), Ts.Wu(z), gz))),
          +p => Ts9QTz.look(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Sl.Row.most(), room), pt, at), SaQ0Tz.at.room(own9, top9, x, Sl.Row.most(), room, pt, at, {==}), v, term, good, y, z, w, holds, p), i1, i2, {==}))

def look.none(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Own9.Look.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +w = Sv.Val.word(v, a)
      one.none(own9, top9, gs, Sp.Pt.val(pt, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Sl.Row.most(), room), pt, at, v, no, n0 => i0 => Fl.Val.look(v, n0, i0), {==},
        +z => gz => call.any(own9, top9, gs, n, None{}, x, Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], [w, z], Sl.Row.most(), room, c, d, pt, at,
          ag, fine, SaQ0Tz.at.live(own9, top9, x, Nat.add(Sl.Row.most(), room), pt, at), {==}, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), w, [z], g, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), Sp.Pt.ls(pt), z, gz)),
          +p => Ts9QTz.near_none(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Sl.Row.most(), room), pt, at), v, term, good, no, w, holds, z, p), i1, i2, {==}))

def look.some(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Own9.Look.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +w = Sv.Val.word(v, a)
      one.nums(own9, top9, gs, Sp.Pt.val(pt, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Sl.Row.most(), room), pt, at, v, s, es, n0 => i0 => Fl.Val.look(v, n0, i0), {==},
        +z => ez => gz => call.any(own9, top9, gs, n, Fl.Val.wrap(Fl.Val.size(v), v, z, n0 => i0 => Fl.Val.look(v, n0, i0)), x, Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], [w, Ts.Wu(z)], Sl.Row.most(), room, c, d, pt, at,
          ag, fine, SaQ0Tz.at.live(own9, top9, x, Nat.add(Sl.Row.most(), room), pt, at), {==}, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), w, [Ts.Wu(z)], g, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), Sp.Pt.ls(pt), Ts.Wu(z), gz)),
          +p => Ts9QTz.near(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Sl.Row.most(), room), pt, at), SaQ0Tz.at.room(own9, top9, x, Sl.Row.most(), room, pt, at, {==}), v, term, good, z, w, holds, p), i1, i2, {==}))

def look.size(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, ez: {Fl.Val.size(v) == mz : Maybe<&2, Fl.Val>}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Own9.Look.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match mz:
    case None{}:
      look.none(own9, top9, gs, ag, x, fine, n, b, ai, fi, c, d, room, pt, at, v, ez, a, term, given, i1, i2)
    case Some{+s}:
      look.some(own9, top9, gs, ag, x, fine, n, b, ai, fi, c, d, room, pt, at, v, s, ez, a, term, given, i1, i2)

def look.near(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Own9.Look.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  look.size(own9, top9, gs, ag, Fl.Val.size(v), x, fine, n, b, ai, fi, c, d, room, pt, at, v, {==}, a, term, given, i1, i2)

def look.case(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), near: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room), +en: {Fl.Atom.is_nil(an) == near : Bool}) ->
  Ends.at(own9, top9, gs, x, n, Own9.Look.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Sl.Look.call(an, Sp.Pt.env(pt), b, ai, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match near:
    case True{}:
      %Equal.sym(Fl.Atom, an, Sl.Atom.nil(), Je.nil.is(an, en)) : Ends.at(own9, top9, gs, x, n, Own9.Look.step(_, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Sl.Look.call(_, Sp.Pt.env(pt), b, ai, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt))
      look.near(own9, top9, gs, ag, x, fine, n, b, ai, fi, c, d, room, pt, at, v, a, term, given, i1, i2)
    case False{}:
      %Equal.sym(Nt.Ins, Sl.Look.call(an, Sp.Pt.env(pt), b, ai, Own9.Rest(Nt.Test.none{}, c, d, pt)), Nt.Ins.call{Sl.Rt.tree.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Own9.look.far(an, Sp.Pt.env(pt), b, ai, Own9.Rest(Nt.Test.none{}, c, d, pt), en)) : Ends.at(own9, top9, gs, x, n, Own9.Look.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), _, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      %Equal.sym(Bool, Fl.Atom.is_nil(an), False{}, en) : Ends.at(own9, top9, gs, x, n, Fl.Step.with2(Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), y => z => Fl.Step.array(Fl.Val.index(_, v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), Nt.Ins.call{Sl.Rt.tree.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      look.sized(own9, top9, gs, ag, x, fine, n, b, an, ai, fn, fi, c, d, room, pt, at, v, a, term, given, i1, i2)

def look.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Own9.Look.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Sl.Look.call(an, Sp.Pt.env(pt), b, ai, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  look.case(own9, top9, gs, ag, Fl.Atom.is_nil(an), x, fine, n, b, an, ai, fn, fi, c, d, room, pt, at, v, a, term, given, i1, i2, {==})

def sim.at(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(Sl.Row.most(), room)), +fits: Ss.T(Fl.Atom.fits(b)), +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.at{b, an, ai, c, d}, p):
  +s = {Fl.State{Fl.Code.at{b, an, ai, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +g1 = Sl.Code.gen(c, Sl.Env.snoc(Sp.Pt.env(p), Sp.Pt.loc(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p))
  +g2 = Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), 1n+Sp.Pt.n(p))
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Gen.or(g1, g2, ch => cm => Sl.Look.call(an, Sp.Pt.env(p), b, ai, Nt.Ins.if{Nt.Test.none{}, Sp.Pt.loc(p), Sl.Exp.any(), cm, ch})), Sl.Row.most(), i => i, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
  St9Q0Tz.ends.or(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g1, g2, ch => cm => Sl.Look.call(an, Sp.Pt.env(p), b, ai, Nt.Ins.if{Nt.Test.none{}, Sp.Pt.loc(p), Sl.Exp.any(), cm, ch}), Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    St9Q0Tz.with.one(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Sl.Row.most(), room), at, b, fits, s, {==}, v => Own9.Look.step(an, ai, c, d, Sp.Pt.e(p), Sp.Pt.fs(p), v), Sn9Q0.Pt.run(own9, gs, x, p, n, Sl.Look.call(an, Sp.Pt.env(p), b, ai, Own9.Rest(Nt.Test.none{}, c, d, p))),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Own9.Look.step(an, ai, c, d, Sp.Pt.e(p), Sp.Pt.fs(p), v), {==}, {==}),
      +v => +a => ev => term => given => look.given(own9, top9, gs, ag, x, fine, n, b, an, ai, fn, fi, c, d, room, p, at, v, a, term, given, i1, i2))))

def write.sized(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(False{}, v, Sp.Pt.val(pt, ai)))), given: StQ.Given(own9, pt, b, v, a), given2: StQ.Given(own9, pt, bx, v2, a2),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Fl.Step.with2(Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), y => z => Fl.Step.array(Fl.Val.two_u32(y, z, n0 => i0 => Fl.Val.write(v, n0, i0, v2)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), Nt.Ins.call{Sl.Rt.tree.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given given2:
    case Tuple{+good, Tuple{+g, holds0}} Tuple{+good2, Tuple{+gx, holds1}}:
      +holds = {holds0 : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +holds2 = {holds1 : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v2), Sv.Val.word(v2, a2))}
      +w = Sv.Val.word(v, a)
      +w2 = Sv.Val.word(v2, a2)
      two.nums(own9, top9, gs, Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), x, fine, n, an, ai, fn, fi, c, d, Nt.Ins.call{Sl.Rt.tree.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Fl.Put.room(), room), pt, at, n0 => i0 => Fl.Val.write(v, n0, i0, v2), {==}, {==},
        +y => +z => gy => gz => call.any(own9, top9, gs, n, Fl.Val.write(v, U32.to_nat(y), U32.to_nat(z), v2), x, Sl.Rt.tree.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], [w, Ts.Wu(y), w2, Ts.Wu(z)], Fl.Put.room(), room, c, d, pt, at,
          ag, fine, SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Put.room(), room), pt, at), {==}, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), w, [Ts.Wu(y), w2, Ts.Wu(z)], g, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, an), [Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), Ts.Wu(y), [w2, Ts.Wu(z)], gy, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, bx), [Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), w2, [Ts.Wu(z)], gx, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), Sp.Pt.ls(pt), Ts.Wu(z), gz)))),
          +p => Ts9QTz.write(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Put.room(), room), pt, at), SaQ0Tz.at.room(own9, top9, x, Fl.Put.room(), room, pt, at, {==}), v, K.and.l(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(False{}, v, Sp.Pt.val(pt, ai)), term), good, y, z, v2, Own9.or.no(Fl.Val.is_term(v2), K.and.r(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(False{}, v, Sp.Pt.val(pt, ai)), term)), good2, w, holds, w2, holds2, p), i1, i2, {==}))

def write.none(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)))), given: StQ.Given(own9, pt, b, v, a), given2: StQ.Given(own9, pt, bx, v2, a2),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Own9.Write.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given given2:
    case Tuple{+good, Tuple{+g, holds0}} Tuple{+good2, Tuple{+gx, holds1}}:
      +holds = {holds0 : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +holds2 = {holds1 : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v2), Sv.Val.word(v2, a2))}
      +w = Sv.Val.word(v, a)
      +w2 = Sv.Val.word(v2, a2)
      one.none(own9, top9, gs, Sp.Pt.val(pt, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Fl.Put.room(), room), pt, at, v, no, n0 => i0 => Fl.Val.write(v, n0, i0, v2), {==},
        +z => gz => call.any(own9, top9, gs, n, None{}, x, Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], [w, z, w2], Fl.Put.room(), room, c, d, pt, at,
          ag, fine, SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Put.room(), room), pt, at), {==}, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Sp.Pt.ls(pt), w, [z, w2], g, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), [Sp.Pt.exp(pt, bx)], Sp.Pt.ls(pt), z, [w2], gz, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, bx), Sp.Pt.ls(pt), w2, gx))),
          +p => Ts9QTz.near_put_none(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Put.room(), room), pt, at), v, K.and.l(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)), term), good, no, w, holds, z, w2, p), i1, i2, {==}))

def write.some(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)))), given: StQ.Given(own9, pt, b, v, a), given2: StQ.Given(own9, pt, bx, v2, a2),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Own9.Write.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given given2:
    case Tuple{+good, Tuple{+g, holds0}} Tuple{+good2, Tuple{+gx, holds1}}:
      +holds = {holds0 : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +holds2 = {holds1 : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v2), Sv.Val.word(v2, a2))}
      +w = Sv.Val.word(v, a)
      +w2 = Sv.Val.word(v2, a2)
      one.nums(own9, top9, gs, Sp.Pt.val(pt, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Fl.Put.room(), room), pt, at, v, s, es, n0 => i0 => Fl.Val.write(v, n0, i0, v2), {==},
        +z => ez => gz => call.any(own9, top9, gs, n, Fl.Val.wrap(Fl.Val.size(v), v, z, n0 => i0 => Fl.Val.write(v, n0, i0, v2)), x, Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], [w, Ts.Wu(z), w2], Fl.Put.room(), room, c, d, pt, at,
          ag, fine, SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Put.room(), room), pt, at), {==}, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Sp.Pt.ls(pt), w, [Ts.Wu(z), w2], g, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), [Sp.Pt.exp(pt, bx)], Sp.Pt.ls(pt), Ts.Wu(z), [w2], gz, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, bx), Sp.Pt.ls(pt), w2, gx))),
          +p => Ts9QTz.near_put(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Put.room(), room), pt, at), SaQ0Tz.at.room(own9, top9, x, Fl.Put.room(), room, pt, at, {==}), v, K.and.l(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)), term), good, z, v2, Own9.skips.wrap(v2, v, s, es, Sp.Pt.val(pt, ai), z, ez, K.and.r(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)), term)), good2, w, holds, w2, holds2, p), i1, i2, {==}))

def write.size(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, ez: {Fl.Val.size(v) == mz : Maybe<&2, Fl.Val>}, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)))), given: StQ.Given(own9, pt, b, v, a), given2: StQ.Given(own9, pt, bx, v2, a2),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Own9.Write.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match mz:
    case None{}:
      write.none(own9, top9, gs, ag, x, fine, n, b, ai, bx, fi, c, d, room, pt, at, v, ez, v2, a, a2, term, given, given2, i1, i2)
    case Some{+s}:
      write.some(own9, top9, gs, ag, x, fine, n, b, ai, bx, fi, c, d, room, pt, at, v, s, ez, v2, a, a2, term, given, given2, i1, i2)

def write.near(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)))), given: StQ.Given(own9, pt, b, v, a), given2: StQ.Given(own9, pt, bx, v2, a2),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Own9.Write.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  write.size(own9, top9, gs, ag, Fl.Val.size(v), x, fine, n, b, ai, bx, fi, c, d, room, pt, at, v, {==}, v2, a, a2, term, given, given2, i1, i2)

def write.case(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), near: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(near, v, Sp.Pt.val(pt, ai)))), given: StQ.Given(own9, pt, b, v, a), given2: StQ.Given(own9, pt, bx, v2, a2),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room), +en: {Fl.Atom.is_nil(an) == near : Bool}) ->
  Ends.at(own9, top9, gs, x, n, Own9.Write.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Sl.Write.call(an, Sp.Pt.env(pt), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match near:
    case True{}:
      %Equal.sym(Fl.Atom, an, Sl.Atom.nil(), Je.nil.is(an, en)) : Ends.at(own9, top9, gs, x, n, Own9.Write.step(_, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Sl.Write.call(_, Sp.Pt.env(pt), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt))
      write.near(own9, top9, gs, ag, x, fine, n, b, ai, bx, fi, c, d, room, pt, at, v, v2, a, a2, term, given, given2, i1, i2)
    case False{}:
      %Equal.sym(Nt.Ins, Sl.Write.call(an, Sp.Pt.env(pt), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, pt)), Nt.Ins.call{Sl.Rt.tree.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Own9.write.far(an, Sp.Pt.env(pt), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, pt), en)) : Ends.at(own9, top9, gs, x, n, Own9.Write.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), _, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      %Equal.sym(Bool, Fl.Atom.is_nil(an), False{}, en) : Ends.at(own9, top9, gs, x, n, Fl.Step.with2(Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), y => z => Fl.Step.array(Fl.Val.index(_, v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, v2)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), Nt.Ins.call{Sl.Rt.tree.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      write.sized(own9, top9, gs, ag, x, fine, n, b, an, ai, bx, fn, fi, c, d, room, pt, at, v, v2, a, a2, term, given, given2, i1, i2)

def write.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(Fl.Atom.is_nil(an), v, Sp.Pt.val(pt, ai)))), given: StQ.Given(own9, pt, b, v, a), given2: StQ.Given(own9, pt, bx, v2, a2),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ends.at(own9, top9, gs, x, n, Own9.Write.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Sl.Write.call(an, Sp.Pt.env(pt), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  write.case(own9, top9, gs, ag, Fl.Atom.is_nil(an), x, fine, n, b, an, ai, bx, fn, fi, c, d, room, pt, at, v, v2, a, a2, term, given, given2, i1, i2, {==})

def sim.put(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(Fl.Put.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +fx: Ss.T(Fl.Atom.fits(bx)),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.put{b, an, ai, bx, c, d}, p):
  +s = {Fl.State{Fl.Code.put{b, an, ai, bx, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +g1 = Sl.Code.gen(c, Sl.Env.snoc(Sp.Pt.env(p), Sp.Pt.loc(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p))
  +g2 = Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), 1n+Sp.Pt.n(p))
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Gen.or(g1, g2, ch => cm => Sl.Write.call(an, Sp.Pt.env(p), b, ai, bx, Nt.Ins.if{Nt.Test.none{}, Sp.Pt.loc(p), Sl.Exp.any(), cm, ch})), Fl.Put.room(), i => i, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
  St9Q0Tz.ends.or(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g1, g2, ch => cm => Sl.Write.call(an, Sp.Pt.env(p), b, ai, bx, Nt.Ins.if{Nt.Test.none{}, Sp.Pt.loc(p), Sl.Exp.any(), cm, ch}), Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    Sw9Q0Tz.with.two(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Put.room(), room), at, b, bx, fits, fx, s, {==}, +v => w => Fl.Val.is_term(v) && (Fl.Val.is_term(w) || Fl.Val.skips(Fl.Atom.is_nil(an), v, Sp.Pt.val(p, ai))), v => w => Own9.Write.step(an, ai, c, d, Sp.Pt.e(p), Sp.Pt.fs(p), v, w), Sn9Q0.Pt.run(own9, gs, x, p, n, Sl.Write.call(an, Sp.Pt.env(p), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, p))),
      Sw.two.step(Sp.Pt.val(p, b), Sp.Pt.val(p, bx), Ss.Fix.bs(x), s, +v => w => Fl.Val.is_term(v) && (Fl.Val.is_term(w) || Fl.Val.skips(Fl.Atom.is_nil(an), v, Sp.Pt.val(p, ai))), v => w => Own9.Write.step(an, ai, c, d, Sp.Pt.e(p), Sp.Pt.fs(p), v, w), {==}, {==}),
      +v => +w => +a => +j => t => g => h2 => write.given(own9, top9, gs, ag, x, fine, n, b, an, ai, bx, fn, fi, c, d, room, p, at, v, w, a, j, t, g, h2, i1, i2))))
