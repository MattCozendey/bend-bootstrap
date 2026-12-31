# sim_tree.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/join_env.bend as Je
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_atoms.bend as Sa
import ../../../../../Compiler/Select/proofs/sim_test.bend as St
import ../../../../../Compiler/Select/proofs/sim_two.bend as Sw
import ../../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../../Compiler/Select/proofs/sim_pair.bend as Sp2
import ../../../../../Compiler/Select/proofs/sim_ctor.bend as Sk2
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Select/proofs/tree_spec.bend as Ts
import ../../../../../Compiler/Select/proofs/tree_num.bend as Tn
import ../../../../../Compiler/Select/proofs/tree_view.bend as Tv
import ../../../../../Compiler/Select/proofs/tree_near.bend as Tr
import ./sim_atoms.bend as Sa9
import ./sim_call.bend as Sc9
import ./site_end.bend as Sn9
import ./sim_spec.bend as Ss9
import ./sim_test.bend as St9
import ./sim_two.bend as Sw9
import ./tree_spec.bend as Ts9
import ../../../../../Compiler/Select/proofs/sim_tree.bend as Own9
import ./since.bend as Nw
import ../closed.bend as Cl
import ./fine.bend as Hv
import ./site.bend as Kx

def then.some(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, +o: Nt.Test, +c: Fl.Code, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, Sp.Pt.h(pt), i), +w: Nt.Wd, holds: Ss.Here.holds(i, Re.Tree.of(v), w), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, ih: Sn9.Continue(gs, x, n, c, room)) ->
  Kx.Ends(gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.snoc(Sp.Pt.e(pt), v), Sp.Pt.fs(pt)}}, Kx.run(n, Own9.Rest(o, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), gs)):
  St9.ends.same(gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.snoc(Sp.Pt.e(pt), v), Sp.Pt.fs(pt)}}, Kx.run(n, Own9.Rest(o, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), gs), Kx.run(n, Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), gs), Kx.run.one(n, False{}, o, Sp.Pt.loc(pt), Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt))), Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, gs, w, Sp2.get.new(x, Nat.add(a, room), pt, Kx.at0(gs, x, pt, Nat.add(a, room), at), w, i), t), Sa9.bind.point(gs, x, n, c, a, room, pt, at, v, i, live, after, w, holds, good, ih))

def then.none(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, +o: Nt.Test, +c: Fl.Code, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(a, room)), +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, Sp.Pt.h(pt), i), +w: Nt.Wd, t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, ih: Sn9.Continue(gs, x, n, d, room)) ->
  Kx.Ends(gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.step(pt, d), Kx.run(n, Own9.Rest(o, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), gs)):
  St9.ends.same(gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.step(pt, d), Kx.run(n, Own9.Rest(o, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), gs), Kx.run(n, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt))), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), gs), Kx.run.one(n, True{}, o, Sp.Pt.loc(pt), Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt))), Sn.Pt.bind(pt, c), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, gs, w, Sp2.get.new(x, Nat.add(a, room), pt, Kx.at0(gs, x, pt, Nat.add(a, room), at), w, i), t), ih(Sp.Pt.local(pt, w, i), Kx.hs(gs), Kx.at.local(gs, x, a, room, pt, at, w, i, live, after)))

def len.then(+gs: Kx.Gs, +s: Maybe<&2, Fl.Val>, q: Tv.Sized(s), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, room), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Kx.Ends(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.found(s, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Kx.run(n, Own9.Rest(Nt.Test.nil{}, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Ts.Size.wd(s)), Sp.Pt.state(pt), gs)):
  match q:
    case Inl{g}:
      %Equal.sym(Maybe<&2, Fl.Val>, s, None{}, g) : Kx.Ends(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.found(_, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Kx.run(n, Own9.Rest(Nt.Test.nil{}, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Ts.Size.wd(_)), Sp.Pt.state(pt), gs))
      then.none(gs, x, n, Nt.Test.nil{}, c, d, 0n, room, pt, at, Sp.Pt.h(pt), Sa.at.live(x, room, pt, Kx.at0(gs, x, pt, room, at)), Sh.after.refl(Sp.Pt.h(pt)), Nt.Wd.nil{}, {==}, i2)
    case Inr{Tuple{+u, g}}:
      %Equal.sym(Maybe<&2, Fl.Val>, s, Some{Fl.Val.u32{u}}, g) : Kx.Ends(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.found(_, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Kx.run(n, Own9.Rest(Nt.Test.nil{}, c, d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Ts.Size.wd(_)), Sp.Pt.state(pt), gs))
      then.some(gs, x, n, Nt.Test.nil{}, c, d, 0n, room, pt, at, Fl.Val.u32{u}, Sp.Pt.h(pt), Sa.at.live(x, room, pt, Kx.at0(gs, x, pt, room, at)), Sh.after.refl(Sp.Pt.h(pt)), Ts.Wu(u), Sp.flat.holds(Fl.Val.u32{u}, Sp.Pt.h(pt), {==}), Sp.flat.good(Fl.Val.u32{u}, {==}), Own9.wu.not_nil(u), i1)

def Ends.at(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, +t: Fl.Step, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Kx.Ends(gs, h, x, Sn.Code.steps(x), 1n, n, t, Kx.run(n, i, ls, Ss.Here.state(h), gs))

def size.has(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +v: Fl.Val, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, f: Tv.Flat(x, h, v, w), o: Ends.at(gs, x, n, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h)) -> Ends.at(gs, x, n, t, Sl.Size.ins(e, i), ls, h):
  match f:
    case Tuple{+ds, Tuple{_, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+tr, op}}}}}}}}}}:
      +g2 = {(%ew : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g) : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.arr{p, s, k, u}} : Maybe<&2, Nt.Wd>}}
      St9.ends.same(gs, h, x, Sn.Code.steps(x), 1n, n, t, Kx.run(n, Sl.Size.ins(e, i), ls, Ss.Here.state(h), gs), Kx.run(n, i, Nt.Wds.snoc(ls, Tn.Wn(W.Size(k))), Ss.Here.state(h), gs), Kx.run.fix.has(n, Nt.Test.arr{}, e, Sl.Exp.any(), Own9.Count(e), Sl.Rt.tree.size(), Own9.Args(e), i, ls, Ss.Here.state(h), gs, Tn.Wn(W.Size(k)), Sn.test.one(h, Nt.Test.arr{}, e, ls, Nt.Wd.arr{p, s, k, u}, True{}, g2, {==}), Own9.count.exp(h, e, ls, p, s, k, u, g2)), (%Tv.size.flat(v, ds, p, s, k, sh, es, tr, op) : Kx.Ends(gs, h, x, Sn.Code.steps(x), 1n, n, t, Kx.run(n, i, Nt.Wds.snoc(ls, Ts.Size.wd(_)), Ss.Here.state(h), gs)); o))

def size.said(+gs: Kx.Gs, +p: Nat, +x: Ss.Fix, +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd, +v: Fl.Val, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +no: Tv.Deep(w), o: Ends.at(gs, x, 1n+p, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h), r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss9.Helper.run(Kx.fs(gs), x, p, Sl.Rt.tree.size(), [w, Own9.One()], h)), {Ss9.Helper.run(Kx.fs(gs), x, p, Sl.Rt.tree.size(), [w, Own9.One()], h) == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res})) -> Ends.at(gs, x, 1n+p, t, Sl.Size.ins(e, i), ls, h):
  match r:
    case Inl{Tuple{b, l}}:
      Sn9.ends.more(gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Kx.run(1n+p, Sl.Size.ins(e, i), ls, Ss.Here.state(h), gs), Kx.run.fix.call(p, Nt.Test.arr{}, e, Sl.Exp.any(), Own9.Count(e), Sl.Rt.tree.size(), Own9.Args(e), i, ls, Ss.Here.state(h), gs, [w, Own9.One()], Nt.Res.more{}, Sn.test.one(h, Nt.Test.arr{}, e, ls, w, False{}, g, no), Own9.args(h, e, ls, w, g), b), Sc.short.lt(x, p, l))
    case Inr{b}:
      +y = Ts.Size.wd(Fl.Val.size(v))
      St9.ends.same(gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Kx.run(1n+p, Sl.Size.ins(e, i), ls, Ss.Here.state(h), gs), Kx.run(1n+p, i, Nt.Wds.snoc(ls, y), Ss.Here.state(h), gs), Equal.trans(Nt.Res, Kx.run(1n+p, Sl.Size.ins(e, i), ls, Ss.Here.state(h), gs), Nt.Res.need(Nt.Res.ret{y, Ss.Here.state(h)}, w => s2 => Kx.run(1n+p, i, Nt.Wds.snoc(ls, w), s2, gs)), Kx.run(1n+p, i, Nt.Wds.snoc(ls, y), Ss.Here.state(h), gs), Kx.run.fix.call(p, Nt.Test.arr{}, e, Sl.Exp.any(), Own9.Count(e), Sl.Rt.tree.size(), Own9.Args(e), i, ls, Ss.Here.state(h), gs, [w, Own9.One()], Nt.Res.ret{y, Ss.Here.state(h)}, Sn.test.one(h, Nt.Test.arr{}, e, ls, w, False{}, g, no), Own9.args(h, e, ls, w, g), b), Sr.need.some(y, Ss.Here.state(h), w => s2 => Kx.run(1n+p, i, Nt.Wds.snoc(ls, w), s2, gs), Own9.size.some(Fl.Val.size(v), Tv.sized(v)))), o)

def size.call(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +w: Nt.Wd, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +no: Tv.Deep(w), o: Ends.at(gs, x, n, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h)) -> Ends.at(gs, x, n, t, Sl.Size.ins(e, i), ls, h):
  match n:
    case 0n:
      Sn9.ends.more(gs, h, x, Sn.Code.steps(x), 1n, 0n, t, Kx.run(0n, Sl.Size.ins(e, i), ls, Ss.Here.state(h), gs), Sr.res.fix(Nt.State.test(Ss.Here.state(h), Nt.Test.arr{}, e, Sl.Exp.any(), ls), False{}, Nt.State.exp(Ss.Here.state(h), Own9.Count(e), ls), w => Nt.Ins.run(0n, Kx.Code(gs, i, 1n+Kx.Len(ls)), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Kx.fs(gs)), u => Nt.Res.more{}, Sn.test.one(h, Nt.Test.arr{}, e, ls, w, False{}, g, no)), {==})
    case 1n+(+p):
      size.said(gs, p, x, t, e, i, ls, h, w, v, g, no, o, Ts9.size(Kx.fs(gs), ag, x, fine, h, live, v, term, good, w, holds, p))

def size.any(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Fl.Step, +e: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.live(x, h), +w: Nt.Wd, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: Tv.View(x, h, v, w), o: Ends.at(gs, x, n, t, i, Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h)) -> Ends.at(gs, x, n, t, Sl.Size.ins(e, i), ls, h):
  match q:
    case Inl{no}:
      size.call(gs, ag, n, x, fine, t, e, i, ls, h, live, w, v, term, good, holds, g, no, o)
    case Inr{f}:
      size.has(gs, x, n, t, e, i, ls, h, w, v, g, f, o)

def len.given(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, room), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) -> Ends.at(gs, x, n, Fl.Step.found(Fl.Val.size(v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sl.Size.ins(Sp.Pt.exp(pt, b), Own9.Rest(Nt.Test.nil{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +live = Sa.at.live(x, room, pt, Kx.at0(gs, x, pt, room, at))
      size.any(gs, ag, x, fine, n, Fl.Step.found(Fl.Val.size(v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sp.Pt.exp(pt, b), Own9.Rest(Nt.Test.nil{}, c, d, pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), live, Sv.Val.word(v, a), v, term, good, holds, g, Tv.view(x, Sp.Pt.h(pt), live, v, term, good, Sv.Val.word(v, a), holds), len.then(gs, Fl.Val.size(v), Tv.sized(v), x, n, c, d, room, pt, at, i1, i2))

def sim.len(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Kx.At(gs, x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) -> Sn9.Sim(gs, x, n, Fl.Code.len{b, c, d}, p):
  +s = {Fl.State{Fl.Code.len{b, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St9.ends.or(gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, Sl.Env.snoc(Sp.Pt.env(p), Sp.Pt.loc(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p)), Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), 1n+Sp.Pt.n(p)), ch => cm => Sl.Size.ins(Sp.Pt.exp(p, b), Nt.Ins.if{Nt.Test.nil{}, Sp.Pt.loc(p), Sl.Exp.any(), cm, ch}), Sp.Pt.ls(p), Sp.Pt.state(p), gs, St9.with.one(gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, {==}, v => Fl.Step.found(Fl.Val.size(v), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9.Pt.run(gs, x, p, n, Sl.Size.ins(Sp.Pt.exp(p, b), Own9.Rest(Nt.Test.nil{}, c, d, p))), Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.found(Fl.Val.size(v), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}), +v => +a => ev => term => given => len.given(gs, ag, x, fine, n, b, c, d, room, p, at, v, a, term, given, i1, i2)))

def call.finds(+gs: Kx.Gs, v: Maybe<&2, Fl.Val>, +x: Ss.Fix, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +a: Nat, +room: Nat, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(a, room)), +ag: Hv.Fine(Kx.fs(gs)), +fine: Ss.Fix.fine(x), +here: Ss.Here.live(x, Sp.Pt.h(pt)), +has: Cl.T(Cl.has(Hv.Runs(), u)), ex: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, r: Ts.Finds(x, a, Sp.Pt.h(pt), v, Ss9.Helper.run(Kx.fs(gs), x, p, u, ws, Sp.Pt.h(pt))), i1: Sn9.Continue(gs, x, 1n+p, c, room), i2: Sn9.Continue(gs, x, 1n+p, d, room)) -> Ends.at(gs, x, 1n+p, Fl.Step.found(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Ins.call{u, es, Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match v r:
    case Some{+v0} Tuple{Tuple{+term, good}, Tuple{+w, Tuple{+i, Tuple{+g, Tuple{live, Tuple{+after, holds0}}}}}}:
      +holds = {holds0 : Ss.Here.holds(i, Re.Tree.of(v0), w)}
      Sc9.call.ret(gs, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, Fl.Val.snoc(Sp.Pt.e(pt), v0), Sp.Pt.fs(pt)}}, u, es, Own9.Rest(Nt.Test.none{}, c, d, pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, ws, w, i, ex, g, Nw.one(x, a, Sp.Pt.h(pt), i, after, Nw.helper(Kx.fs(gs), ag, x, fine, Sp.Pt.h(pt), here, p, u, has, ws, w, i, g)), then.some(gs, x, 1n+p, Nt.Test.none{}, c, d, a, room, pt, at, v0, i, live, after, w, holds, good, Tr.not.none(w, Sk2.some.word(v0, w, i, term, holds)), i1))
    case None{} Tuple{+i, Tuple{+g, Tuple{live, +after}}}:
      Sc9.call.ret(gs, x, Sn.Code.steps(x), 1n, p, Sn.Pt.step(pt, d), u, es, Own9.Rest(Nt.Test.none{}, c, d, pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, ws, Nt.Wd.none{}, i, ex, g, Nw.one(x, a, Sp.Pt.h(pt), i, after, Nw.helper(Kx.fs(gs), ag, x, fine, Sp.Pt.h(pt), here, p, u, has, ws, Nt.Wd.none{}, i, g)), then.none(gs, x, 1n+p, Nt.Test.none{}, c, d, a, room, pt, at, i, live, after, Nt.Wd.none{}, {==}, i2))

def call.more(+gs: Kx.Gs, +x: Ss.Fix, +t: Fl.Step, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, g: Ss.Ends.more(Ss.Helper.steps(x), p, Ss9.Helper.run(Kx.fs(gs), x, p, u, ws, h))) -> Ends.at(gs, x, 1n+p, t, Nt.Ins.call{u, es, d}, ls, h):
  (r, l) = g
  Sn9.ends.more(gs, h, x, Sn.Code.steps(x), 1n, 1n+p, t, Kx.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), gs), Kx.run.call(p, u, es, d, ls, Ss.Here.state(h), gs, ws, Nt.Res.more{}, a, r), Sc.short.lt(x, p, l))

def call.any(+gs: Kx.Gs, n: Nat, +v: Maybe<&2, Fl.Val>, +x: Ss.Fix, +u: Nat, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +a: Nat, +room: Nat, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(a, room)), +ag: Hv.Fine(Kx.fs(gs)), +fine: Ss.Fix.fine(x), +here: Ss.Here.live(x, Sp.Pt.h(pt)), +has: Cl.T(Cl.has(Hv.Runs(), u)), +ex: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, r: @+p: Nat -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss9.Helper.run(Kx.fs(gs), x, p, u, ws, Sp.Pt.h(pt))), Ts.Finds(x, a, Sp.Pt.h(pt), v, Ss9.Helper.run(Kx.fs(gs), x, p, u, ws, Sp.Pt.h(pt)))), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) -> Ends.at(gs, x, n, Fl.Step.found(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Ins.call{u, es, Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match n:
    case 0n:
      Sn9.ends.more(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 0n, Fl.Step.found(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, 0n, Nt.Ins.call{u, es, Own9.Rest(Nt.Test.none{}, c, d, pt)}), {==}, {==})
    case 1n+(+p):
      Own9.alt.go(Ss.Ends.more(Ss.Helper.steps(x), p, Ss9.Helper.run(Kx.fs(gs), x, p, u, ws, Sp.Pt.h(pt))), Ts.Finds(x, a, Sp.Pt.h(pt), v, Ss9.Helper.run(Kx.fs(gs), x, p, u, ws, Sp.Pt.h(pt))), Ends.at(gs, x, 1n+p, Fl.Step.found(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Ins.call{u, es, Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)), r(p), more => call.more(gs, x, Fl.Step.found(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), p, u, es, Own9.Rest(Nt.Test.none{}, c, d, pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), ws, ex, more), f => call.finds(gs, v, x, p, u, es, ws, a, room, c, d, pt, at, ag, fine, here, has, ex, f, i1, i2))

def two.both(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, +an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +pt: Sp.Pt, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +y: Fl.Val, +z: Fl.Val, +j1: Sv.Ad, +j2: Sv.Ad, g1: St.Given(pt, an, y, j1), g2: St.Given(pt, ai, z, j2), q: Own9.Nums(y, z, f), go: @+a: U32 -> @+b: U32 -> {Sp.Pt.eval(pt, an) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>} -> {Sp.Pt.eval(pt, ai) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(gs, x, n, Fl.Step.found(f(U32.to_nat(a), U32.to_nat(b)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))) ->
  Ends.at(gs, x, n, Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match q:
    case Inl{no}:
      %Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, Fl.Val.two_u32(y, z, f), None{}, no) : Ends.at(gs, x, n, Fl.Step.array(_, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      Inl{(0n, {==})}
    case Inr{Tuple{+a, Tuple{+b, Tuple{+ey, +ez}}}}:
      %Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, Fl.Val.two_u32(y, z, f), Some{f(U32.to_nat(a), U32.to_nat(b))}, Own9.two.step.eq(y, z, a, b, ey, ez, f)) : Ends.at(gs, x, n, Fl.Step.array(_, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      go(a)(b)(Own9.num.exp(pt, an, y, a, ey, j1, g1))(Own9.num.exp(pt, ai, z, b, ez, j2, g2))

def two.nums(+gs: Kx.Gs, my: Maybe<&2, Fl.Val>, mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, room), -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ey: {Sp.Pt.val(pt, an) == my : Maybe<&2, Fl.Val>}, +ez: {Sp.Pt.val(pt, ai) == mz : Maybe<&2, Fl.Val>}, go: @+a: U32 -> @+b: U32 -> {Sp.Pt.eval(pt, an) == Some{Ts.Wu(a)} : Maybe<&2, Nt.Wd>} -> {Sp.Pt.eval(pt, ai) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(gs, x, n, Fl.Step.found(f(U32.to_nat(a), U32.to_nat(b)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))) ->
  Ends.at(gs, x, n, Fl.Step.with2(my, mz, y => z => Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match my mz:
    case Some{+y} Some{+z}:
      St.given.use(pt, an, y, Ends.at(gs, x, n, Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)), St.given.word(pt, an, y, Sn.atom.word(an, pt, x, fine, room, Kx.at0(gs, x, pt, room, at), fn, y, ey)), +j1 => g1 =>
        St.given.use(pt, ai, z, Ends.at(gs, x, n, Fl.Step.array(Fl.Val.two_u32(y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)), St.given.word(pt, ai, z, Sn.atom.word(ai, pt, x, fine, room, Kx.at0(gs, x, pt, room, at), fi, z, ez)), +j2 => g2 =>
          two.both(gs, x, n, an, ai, c, d, i, pt, f, y, z, j1, j2, g1, g2, Own9.nums(y, z, f), go)))
    case Some{_} None{}:
      Inl{(0n, {==})}
    case None{} _:
      Inl{(0n, {==})}

def one.both(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +pt: Sp.Pt, +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +z: Fl.Val, +j: Sv.Ad, ev: {Sp.Pt.val(pt, ai) == Some{z} : Maybe<&2, Fl.Val>}, g: St.Given(pt, ai, z, j), q: Own9.Alone(s, v, z, f), go: @+b: U32 -> {Sp.Pt.val(pt, ai) == Some{Fl.Val.u32{b}} : Maybe<&2, Fl.Val>} -> {Sp.Pt.eval(pt, ai) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(gs, x, n, Fl.Step.found(Fl.Val.wrap(Fl.Val.size(v), v, b, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))) -> Ends.at(gs, x, n, Fl.Step.array(Fl.Val.index(True{}, v, Fl.Val.nil{}, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match q:
    case Inl{no}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{s}, es) : Ends.at(gs, x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      %Equal.sym(Maybe<&2, Maybe<&2, Fl.Val>>, Fl.Val.near(Some{s}, v, z, f), None{}, no) : Ends.at(gs, x, n, Fl.Step.array(_, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      Inl{(0n, {==})}
    case Inr{Tuple{+b, ez0}}:
      +ez = {ez0 : {z == Fl.Val.u32{b} : Fl.Val}}
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{s}, es) : Ends.at(gs, x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      +gz = {Own9.num.exp(pt, ai, z, b, ez, j, g) : {Sp.Pt.eval(pt, ai) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>}}
      %Equal.sym(Fl.Val, z, Fl.Val.u32{b}, ez) : Ends.at(gs, x, n, Fl.Step.array(Fl.Val.near(Some{s}, v, _, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      %es : Ends.at(gs, x, n, Fl.Step.found(Fl.Val.wrap(_, v, b, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      go(b)((%ez : {Sp.Pt.val(pt, ai) == Some{_} : Maybe<&2, Fl.Val>}; ev))(gz)

def one.nums(+gs: Kx.Gs, mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, room), +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ez: {Sp.Pt.val(pt, ai) == mz : Maybe<&2, Fl.Val>}, go: @+b: U32 -> {Sp.Pt.val(pt, ai) == Some{Fl.Val.u32{b}} : Maybe<&2, Fl.Val>} -> {Sp.Pt.eval(pt, ai) == Some{Ts.Wu(b)} : Maybe<&2, Nt.Wd>} -> Ends.at(gs, x, n, Fl.Step.found(Fl.Val.wrap(Fl.Val.size(v), v, b, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))) ->
  Ends.at(gs, x, n, Fl.Step.with2(Some{Fl.Val.nil{}}, mz, y => z => Fl.Step.array(Fl.Val.index(True{}, v, y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match mz:
    case Some{+z}:
      St.given.use(pt, ai, z, Ends.at(gs, x, n, Fl.Step.array(Fl.Val.index(True{}, v, Fl.Val.nil{}, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)), St.given.word(pt, ai, z, Sn.atom.word(ai, pt, x, fine, room, Kx.at0(gs, x, pt, room, at), fi, z, ez)), +j => g =>
        one.both(gs, x, n, ai, c, d, i, pt, v, s, es, f, z, j, ez, g, Own9.one.num(z, s, v, f), go))
    case None{}:
      Inl{(0n, {==})}

def one.none(+gs: Kx.Gs, mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +i: Nt.Ins, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, room), +v: Fl.Val, +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, +ez: {Sp.Pt.val(pt, ai) == mz : Maybe<&2, Fl.Val>}, go: @+w: Nt.Wd -> {Sp.Pt.eval(pt, ai) == Some{w} : Maybe<&2, Nt.Wd>} -> Ends.at(gs, x, n, Fl.Step.found(None{}, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))) ->
  Ends.at(gs, x, n, Fl.Step.with2(Some{Fl.Val.nil{}}, mz, y => z => Fl.Step.array(Fl.Val.index(True{}, v, y, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match mz:
    case Some{+z}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no) : Ends.at(gs, x, n, Fl.Step.array(Fl.Val.near(_, v, z, f), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      St.given.use(pt, ai, z, Ends.at(gs, x, n, Fl.Step.found(None{}, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)), St.given.word(pt, ai, z, Sn.atom.word(ai, pt, x, fine, room, Kx.at0(gs, x, pt, room, at), fi, z, ez)), +j => g =>
        Own9.given.exp(pt, ai, z, j, Ends.at(gs, x, n, Fl.Step.found(None{}, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), i, Sp.Pt.ls(pt), Sp.Pt.h(pt)), g, go(Sv.Val.word(z, j))))
    case None{}:
      Inl{(0n, {==})}

def look.sized(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Fl.Step.with2(Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), y => z => Fl.Step.array(Fl.Val.two_u32(y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), Nt.Ins.call{Sl.Rt.tree.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +w = Sv.Val.word(v, a)
      two.nums(gs, Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), x, fine, n, an, ai, fn, fi, c, d, Nt.Ins.call{Sl.Rt.tree.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Sl.Row.most(), room), pt, at, n0 => i0 => Fl.Val.look(v, n0, i0), {==}, {==}, +y => +z => gy => gz => call.any(gs, n, Fl.Val.look(v, U32.to_nat(y), U32.to_nat(z)), x, Sl.Rt.tree.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], [w, Ts.Wu(y), Ts.Wu(z)], Sl.Row.most(), room, c, d, pt, at, ag, fine, Sa.at.live(x, Nat.add(Sl.Row.most(), room), pt, Kx.at0(gs, x, pt, Nat.add(Sl.Row.most(), room), at)), {==}, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), w, [Ts.Wu(y), Ts.Wu(z)], g, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, an), [Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), Ts.Wu(y), [Ts.Wu(z)], gy, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), Sp.Pt.ls(pt), Ts.Wu(z), gz))), +p => Ts9.look(Kx.fs(gs), ag, x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Sl.Row.most(), room), pt, Kx.at0(gs, x, pt, Nat.add(Sl.Row.most(), room), at)), Sa.at.room(x, Sl.Row.most(), room, pt, Kx.at0(gs, x, pt, Nat.add(Sl.Row.most(), room), at), {==}), v, term, good, y, z, w, holds, p), i1, i2))

def look.none(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Own9.Look.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +w = Sv.Val.word(v, a)
      one.none(gs, Sp.Pt.val(pt, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Sl.Row.most(), room), pt, at, v, no, n0 => i0 => Fl.Val.look(v, n0, i0), {==}, +z => gz => call.any(gs, n, None{}, x, Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], [w, z], Sl.Row.most(), room, c, d, pt, at, ag, fine, Sa.at.live(x, Nat.add(Sl.Row.most(), room), pt, Kx.at0(gs, x, pt, Nat.add(Sl.Row.most(), room), at)), {==}, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), w, [z], g, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), Sp.Pt.ls(pt), z, gz)), +p => Ts9.near_none(Kx.fs(gs), ag, x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Sl.Row.most(), room), pt, Kx.at0(gs, x, pt, Nat.add(Sl.Row.most(), room), at)), v, term, good, no, w, holds, z, p), i1, i2))

def look.some(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Own9.Look.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given:
    case Tuple{+good, Tuple{+g, holds0}}:
      +holds = {holds0 : Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +w = Sv.Val.word(v, a)
      one.nums(gs, Sp.Pt.val(pt, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Sl.Row.most(), room), pt, at, v, s, es, n0 => i0 => Fl.Val.look(v, n0, i0), {==}, +z => ez => gz => call.any(gs, n, Fl.Val.wrap(Fl.Val.size(v), v, z, n0 => i0 => Fl.Val.look(v, n0, i0)), x, Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], [w, Ts.Wu(z)], Sl.Row.most(), room, c, d, pt, at, ag, fine, Sa.at.live(x, Nat.add(Sl.Row.most(), room), pt, Kx.at0(gs, x, pt, Nat.add(Sl.Row.most(), room), at)), {==}, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), w, [Ts.Wu(z)], g, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), Sp.Pt.ls(pt), Ts.Wu(z), gz)), +p => Ts9.near(Kx.fs(gs), ag, x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Sl.Row.most(), room), pt, Kx.at0(gs, x, pt, Nat.add(Sl.Row.most(), room), at)), Sa.at.room(x, Sl.Row.most(), room, pt, Kx.at0(gs, x, pt, Nat.add(Sl.Row.most(), room), at), {==}), v, term, good, z, w, holds, p), i1, i2))

def look.size(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, ez: {Fl.Val.size(v) == mz : Maybe<&2, Fl.Val>}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Own9.Look.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match mz:
    case None{}:
      look.none(gs, ag, x, fine, n, b, ai, fi, c, d, room, pt, at, v, ez, a, term, given, i1, i2)
    case Some{+s}:
      look.some(gs, ag, x, fine, n, b, ai, fi, c, d, room, pt, at, v, s, ez, a, term, given, i1, i2)

def look.near(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Own9.Look.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Nt.Ins.call{Sl.Rt.near.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  look.size(gs, ag, Fl.Val.size(v), x, fine, n, b, ai, fi, c, d, room, pt, at, v, {==}, a, term, given, i1, i2)

def look.case(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), near: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room), +en: {Fl.Atom.is_nil(an) == near : Bool}) ->
  Ends.at(gs, x, n, Own9.Look.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Sl.Look.call(an, Sp.Pt.env(pt), b, ai, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match near:
    case True{}:
      %Equal.sym(Fl.Atom, an, Sl.Atom.nil(), Je.nil.is(an, en)) : Ends.at(gs, x, n, Own9.Look.step(_, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Sl.Look.call(_, Sp.Pt.env(pt), b, ai, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt))
      look.near(gs, ag, x, fine, n, b, ai, fi, c, d, room, pt, at, v, a, term, given, i1, i2)
    case False{}:
      %Equal.sym(Nt.Ins, Sl.Look.call(an, Sp.Pt.env(pt), b, ai, Own9.Rest(Nt.Test.none{}, c, d, pt)), Nt.Ins.call{Sl.Rt.tree.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Own9.look.far(an, Sp.Pt.env(pt), b, ai, Own9.Rest(Nt.Test.none{}, c, d, pt), en)) : Ends.at(gs, x, n, Own9.Look.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), _, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      %Equal.sym(Bool, Fl.Atom.is_nil(an), False{}, en) : Ends.at(gs, x, n, Fl.Step.with2(Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), y => z => Fl.Step.array(Fl.Val.index(_, v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), Nt.Ins.call{Sl.Rt.tree.at(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      look.sized(gs, ag, x, fine, n, b, an, ai, fn, fi, c, d, room, pt, at, v, a, term, given, i1, i2)

def look.given(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Own9.Look.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v), Sl.Look.call(an, Sp.Pt.env(pt), b, ai, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  look.case(gs, ag, Fl.Atom.is_nil(an), x, fine, n, b, an, ai, fn, fi, c, d, room, pt, at, v, a, term, given, i1, i2, {==})

def sim.at(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Kx.At(gs, x, p, Nat.add(Sl.Row.most(), room)), +fits: Ss.T(Fl.Atom.fits(b)), +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) -> Sn9.Sim(gs, x, n, Fl.Code.at{b, an, ai, c, d}, p):
  +s = {Fl.State{Fl.Code.at{b, an, ai, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +g1 = Sl.Code.gen(c, Sl.Env.snoc(Sp.Pt.env(p), Sp.Pt.loc(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p))
  +g2 = Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), 1n+Sp.Pt.n(p))
  St9.ends.with(gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Gen.or(g1, g2, ch => cm => Sl.Look.call(an, Sp.Pt.env(p), b, ai, Nt.Ins.if{Nt.Test.none{}, Sp.Pt.loc(p), Sl.Exp.any(), cm, ch})), Sl.Row.most(), i => i, Sp.Pt.ls(p), Sp.Pt.state(p), gs, St9.ends.or(gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g1, g2, ch => cm => Sl.Look.call(an, Sp.Pt.env(p), b, ai, Nt.Ins.if{Nt.Test.none{}, Sp.Pt.loc(p), Sl.Exp.any(), cm, ch}), Sp.Pt.ls(p), Sp.Pt.state(p), gs, St9.with.one(gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Sl.Row.most(), room), at, b, fits, s, {==}, v => Own9.Look.step(an, ai, c, d, Sp.Pt.e(p), Sp.Pt.fs(p), v), Sn9.Pt.run(gs, x, p, n, Sl.Look.call(an, Sp.Pt.env(p), b, ai, Own9.Rest(Nt.Test.none{}, c, d, p))), Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Own9.Look.step(an, ai, c, d, Sp.Pt.e(p), Sp.Pt.fs(p), v), {==}, {==}), +v => +a => ev => term => given => look.given(gs, ag, x, fine, n, b, an, ai, fn, fi, c, d, room, p, at, v, a, term, given, i1, i2))))

def write.sized(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(False{}, v, Sp.Pt.val(pt, ai)))), given: St.Given(pt, b, v, a), given2: St.Given(pt, bx, v2, a2), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Fl.Step.with2(Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), y => z => Fl.Step.array(Fl.Val.two_u32(y, z, n0 => i0 => Fl.Val.write(v, n0, i0, v2)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), Nt.Ins.call{Sl.Rt.tree.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given given2:
    case Tuple{+good, Tuple{+g, holds0}} Tuple{+good2, Tuple{+gx, holds1}}:
      +holds = {holds0 : Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +holds2 = {holds1 : Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v2), Sv.Val.word(v2, a2))}
      +w = Sv.Val.word(v, a)
      +w2 = Sv.Val.word(v2, a2)
      two.nums(gs, Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), x, fine, n, an, ai, fn, fi, c, d, Nt.Ins.call{Sl.Rt.tree.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Fl.Put.room(), room), pt, at, n0 => i0 => Fl.Val.write(v, n0, i0, v2), {==}, {==}, +y => +z => gy => gz => call.any(gs, n, Fl.Val.write(v, U32.to_nat(y), U32.to_nat(z), v2), x, Sl.Rt.tree.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], [w, Ts.Wu(y), w2, Ts.Wu(z)], Fl.Put.room(), room, c, d, pt, at, ag, fine, Sa.at.live(x, Nat.add(Fl.Put.room(), room), pt, Kx.at0(gs, x, pt, Nat.add(Fl.Put.room(), room), at)), {==}, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), w, [Ts.Wu(y), w2, Ts.Wu(z)], g, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, an), [Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), Ts.Wu(y), [w2, Ts.Wu(z)], gy, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, bx), [Sp.Pt.exp(pt, ai)], Sp.Pt.ls(pt), w2, [Ts.Wu(z)], gx, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), Sp.Pt.ls(pt), Ts.Wu(z), gz)))), +p => Ts9.write(Kx.fs(gs), ag, x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Fl.Put.room(), room), pt, Kx.at0(gs, x, pt, Nat.add(Fl.Put.room(), room), at)), Sa.at.room(x, Fl.Put.room(), room, pt, Kx.at0(gs, x, pt, Nat.add(Fl.Put.room(), room), at), {==}), v, K.and.l(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(False{}, v, Sp.Pt.val(pt, ai)), term), good, y, z, v2, Own9.or.no(Fl.Val.is_term(v2), K.and.r(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(False{}, v, Sp.Pt.val(pt, ai)), term)), good2, w, holds, w2, holds2, p), i1, i2))

def write.none(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)))), given: St.Given(pt, b, v, a), given2: St.Given(pt, bx, v2, a2), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Own9.Write.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given given2:
    case Tuple{+good, Tuple{+g, holds0}} Tuple{+good2, Tuple{+gx, holds1}}:
      +holds = {holds0 : Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +holds2 = {holds1 : Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v2), Sv.Val.word(v2, a2))}
      +w = Sv.Val.word(v, a)
      +w2 = Sv.Val.word(v2, a2)
      one.none(gs, Sp.Pt.val(pt, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Fl.Put.room(), room), pt, at, v, no, n0 => i0 => Fl.Val.write(v, n0, i0, v2), {==}, +z => gz => call.any(gs, n, None{}, x, Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], [w, z, w2], Fl.Put.room(), room, c, d, pt, at, ag, fine, Sa.at.live(x, Nat.add(Fl.Put.room(), room), pt, Kx.at0(gs, x, pt, Nat.add(Fl.Put.room(), room), at)), {==}, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Sp.Pt.ls(pt), w, [z, w2], g, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), [Sp.Pt.exp(pt, bx)], Sp.Pt.ls(pt), z, [w2], gz, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, bx), Sp.Pt.ls(pt), w2, gx))), +p => Ts9.near_put_none(Kx.fs(gs), ag, x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Fl.Put.room(), room), pt, Kx.at0(gs, x, pt, Nat.add(Fl.Put.room(), room), at)), v, K.and.l(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)), term), good, no, w, holds, z, w2, p), i1, i2))

def write.some(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +s: Fl.Val, +es: {Fl.Val.size(v) == Some{s} : Maybe<&2, Fl.Val>}, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)))), given: St.Given(pt, b, v, a), given2: St.Given(pt, bx, v2, a2), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Own9.Write.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match given given2:
    case Tuple{+good, Tuple{+g, holds0}} Tuple{+good2, Tuple{+gx, holds1}}:
      +holds = {holds0 : Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a))}
      +holds2 = {holds1 : Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v2), Sv.Val.word(v2, a2))}
      +w = Sv.Val.word(v, a)
      +w2 = Sv.Val.word(v2, a2)
      one.nums(gs, Sp.Pt.val(pt, ai), x, fine, n, ai, fi, c, d, Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Nat.add(Fl.Put.room(), room), pt, at, v, s, es, n0 => i0 => Fl.Val.write(v, n0, i0, v2), {==}, +z => ez => gz => call.any(gs, n, Fl.Val.wrap(Fl.Val.size(v), v, z, n0 => i0 => Fl.Val.write(v, n0, i0, v2)), x, Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], [w, Ts.Wu(z), w2], Fl.Put.room(), room, c, d, pt, at, ag, fine, Sa.at.live(x, Nat.add(Fl.Put.room(), room), pt, Kx.at0(gs, x, pt, Nat.add(Fl.Put.room(), room), at)), {==}, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Sp.Pt.ls(pt), w, [Ts.Wu(z), w2], g, Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, ai), [Sp.Pt.exp(pt, bx)], Sp.Pt.ls(pt), Ts.Wu(z), [w2], gz, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, bx), Sp.Pt.ls(pt), w2, gx))), +p => Ts9.near_put(Kx.fs(gs), ag, x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Fl.Put.room(), room), pt, Kx.at0(gs, x, pt, Nat.add(Fl.Put.room(), room), at)), Sa.at.room(x, Fl.Put.room(), room, pt, Kx.at0(gs, x, pt, Nat.add(Fl.Put.room(), room), at), {==}), v, K.and.l(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)), term), good, z, v2, Own9.skips.wrap(v2, v, s, es, Sp.Pt.val(pt, ai), z, ez, K.and.r(Fl.Val.is_term(v), Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)), term)), good2, w, holds, w2, holds2, p), i1, i2))

def write.size(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), mz: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, ez: {Fl.Val.size(v) == mz : Maybe<&2, Fl.Val>}, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)))), given: St.Given(pt, b, v, a), given2: St.Given(pt, bx, v2, a2), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Own9.Write.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match mz:
    case None{}:
      write.none(gs, ag, x, fine, n, b, ai, bx, fi, c, d, room, pt, at, v, ez, v2, a, a2, term, given, given2, i1, i2)
    case Some{+s}:
      write.some(gs, ag, x, fine, n, b, ai, bx, fi, c, d, room, pt, at, v, s, ez, v2, a, a2, term, given, given2, i1, i2)

def write.near(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(True{}, v, Sp.Pt.val(pt, ai)))), given: St.Given(pt, b, v, a), given2: St.Given(pt, bx, v2, a2), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Own9.Write.step(Sl.Atom.nil(), ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Nt.Ins.call{Sl.Rt.near.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, ai), Sp.Pt.exp(pt, bx)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  write.size(gs, ag, Fl.Val.size(v), x, fine, n, b, ai, bx, fi, c, d, room, pt, at, v, {==}, v2, a, a2, term, given, given2, i1, i2)

def write.case(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), near: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(near, v, Sp.Pt.val(pt, ai)))), given: St.Given(pt, b, v, a), given2: St.Given(pt, bx, v2, a2), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room), +en: {Fl.Atom.is_nil(an) == near : Bool}) ->
  Ends.at(gs, x, n, Own9.Write.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Sl.Write.call(an, Sp.Pt.env(pt), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  match near:
    case True{}:
      %Equal.sym(Fl.Atom, an, Sl.Atom.nil(), Je.nil.is(an, en)) : Ends.at(gs, x, n, Own9.Write.step(_, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Sl.Write.call(_, Sp.Pt.env(pt), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt))
      write.near(gs, ag, x, fine, n, b, ai, bx, fi, c, d, room, pt, at, v, v2, a, a2, term, given, given2, i1, i2)
    case False{}:
      %Equal.sym(Nt.Ins, Sl.Write.call(an, Sp.Pt.env(pt), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, pt)), Nt.Ins.call{Sl.Rt.tree.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Own9.write.far(an, Sp.Pt.env(pt), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, pt), en)) : Ends.at(gs, x, n, Own9.Write.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), _, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      %Equal.sym(Bool, Fl.Atom.is_nil(an), False{}, en) : Ends.at(gs, x, n, Fl.Step.with2(Sp.Pt.val(pt, an), Sp.Pt.val(pt, ai), y => z => Fl.Step.array(Fl.Val.index(_, v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, v2)), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))), Nt.Ins.call{Sl.Rt.tree.put(), [Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, an), Sp.Pt.exp(pt, bx), Sp.Pt.exp(pt, ai)], Own9.Rest(Nt.Test.none{}, c, d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt))
      write.sized(gs, ag, x, fine, n, b, an, ai, bx, fn, fi, c, d, room, pt, at, v, v2, a, a2, term, given, given2, i1, i2)

def write.given(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, Nat.add(Fl.Put.room(), room)), +v: Fl.Val, +v2: Fl.Val, +a: Sv.Ad, +a2: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v) && (Fl.Val.is_term(v2) || Fl.Val.skips(Fl.Atom.is_nil(an), v, Sp.Pt.val(pt, ai)))), given: St.Given(pt, b, v, a), given2: St.Given(pt, bx, v2, a2), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Ends.at(gs, x, n, Own9.Write.step(an, ai, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, v2), Sl.Write.call(an, Sp.Pt.env(pt), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  write.case(gs, ag, Fl.Atom.is_nil(an), x, fine, n, b, an, ai, bx, fn, fi, c, d, room, pt, at, v, v2, a, a2, term, given, given2, i1, i2, {==})

def sim.put(+gs: Kx.Gs, +ag: Hv.Fine(Kx.fs(gs)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +an: Fl.Atom, +ai: Fl.Atom, +bx: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Kx.At(gs, x, p, Nat.add(Fl.Put.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), +fn: Ss.T(Fl.Atom.fits(an)), +fi: Ss.T(Fl.Atom.fits(ai)), +fx: Ss.T(Fl.Atom.fits(bx)), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) -> Sn9.Sim(gs, x, n, Fl.Code.put{b, an, ai, bx, c, d}, p):
  +s = {Fl.State{Fl.Code.put{b, an, ai, bx, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +g1 = Sl.Code.gen(c, Sl.Env.snoc(Sp.Pt.env(p), Sp.Pt.loc(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p))
  +g2 = Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), 1n+Sp.Pt.n(p))
  St9.ends.with(gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Gen.or(g1, g2, ch => cm => Sl.Write.call(an, Sp.Pt.env(p), b, ai, bx, Nt.Ins.if{Nt.Test.none{}, Sp.Pt.loc(p), Sl.Exp.any(), cm, ch})), Fl.Put.room(), i => i, Sp.Pt.ls(p), Sp.Pt.state(p), gs, St9.ends.or(gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g1, g2, ch => cm => Sl.Write.call(an, Sp.Pt.env(p), b, ai, bx, Nt.Ins.if{Nt.Test.none{}, Sp.Pt.loc(p), Sl.Exp.any(), cm, ch}), Sp.Pt.ls(p), Sp.Pt.state(p), gs, Sw9.with.two(gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Put.room(), room), at, b, bx, fits, fx, s, {==}, +v => w => Fl.Val.is_term(v) && (Fl.Val.is_term(w) || Fl.Val.skips(Fl.Atom.is_nil(an), v, Sp.Pt.val(p, ai))), v => w => Own9.Write.step(an, ai, c, d, Sp.Pt.e(p), Sp.Pt.fs(p), v, w), Sn9.Pt.run(gs, x, p, n, Sl.Write.call(an, Sp.Pt.env(p), b, ai, bx, Own9.Rest(Nt.Test.none{}, c, d, p))), Sw.two.step(Sp.Pt.val(p, b), Sp.Pt.val(p, bx), Ss.Fix.bs(x), s, +v => w => Fl.Val.is_term(v) && (Fl.Val.is_term(w) || Fl.Val.skips(Fl.Atom.is_nil(an), v, Sp.Pt.val(p, ai))), v => w => Own9.Write.step(an, ai, c, d, Sp.Pt.e(p), Sp.Pt.fs(p), v, w), {==}, {==}), +v => +w => +a => +j => t => g => h2 => write.given(gs, ag, x, fine, n, b, an, ai, bx, fn, fi, c, d, room, p, at, v, w, a, j, t, g, h2, i1, i2))))
