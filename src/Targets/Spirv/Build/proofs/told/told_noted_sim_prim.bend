# sim_prim.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_atoms.bend as Sa9Q0Tz
import ./told_noted_own_sim_atoms.bend as SaQ0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_prim.bend as Own9
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane_tops.bend as Tp
import ./told_noted_sim_test.bend as St9Q0Tz
import ../noted/proofs_leg_run.bend as Lr0
import ../noted/leg_test.bend as LtQ0
import ../noted/sim_end.bend as Sn9Q0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./told_lane_sim_memory.bend as Sm9QTz
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_op.bend as SoQ
import ../../../../../Compiler/Select/proofs/sim_num.bend as Su
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ./told_noted_own_sim_end.bend as SnQ0Tz
import ../../../../../Compiler/Select/proofs/sim_op.bend as So
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Select/proofs/own/sim_prim.bend as Own9Q
import ../../../../../Compiler/Select/proofs/own/sim_two.bend as SwQ
import ./told_noted_sim_op.bend as So9Q0Tz

def prim.point(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +z: Nt.Number, +good: Ss.T(Own9.Number.good(z)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Number.val(z)), Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sl.Wd.of(Fl.Number.val(z))), SpQ.Pt.state(own9, pt), gs)):
  Sa9Q0Tz.bind.point(own9, top9, gs, x, n, d, 0n, room, pt, at, Fl.Number.val(z), Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, room, pt, at), ShQ.after.refl(own9, Sp.Pt.h(pt)), Sl.Wd.of(Fl.Number.val(z)), SpQ.flat.holds(own9, Fl.Number.val(z), Sp.Pt.h(pt), Own9.number.flat(z, good)), Sp.flat.good(Fl.Number.val(z), Own9.number.flat(z, good)), ih)

def prim.fits(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), grows: Bool, +x: Ss.Fix, +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +z: Nt.Number, +good: Ss.T(Own9.Number.good(z)), +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)) == Some{Sl.Wd.of(Fl.Number.val(z))} : Maybe<&2, Nt.Wd>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Number.val(z), Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(grows, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}):
  match grows:
    case False{}:
      St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Number.val(z)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(False{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}), Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sl.Wd.of(Fl.Number.val(z))), SpQ.Pt.state(own9, pt), gs), Lr0.run.let(n, Own9.Prim.exp(pt, p, a, b), Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, Sl.Wd.of(Fl.Number.val(z)), g),
        prim.point(own9, top9, gs, x, n, d, room, pt, at, z, good, ih))
    case True{}:
      +w = Sl.Wd.of(Fl.Number.val(z))
      +c2 = {Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d)) : Nt.Ins}
      St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Number.val(z)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}), Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SpQ.Pt.state(own9, pt), gs),
        Equal.trans(Nt.Res, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}), Lg.run(n, c2, Nt.Wds.snoc(Sp.Pt.ls(pt), w), SpQ.Pt.state(own9, pt), gs), Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SpQ.Pt.state(own9, pt), gs), Lr0.run.let(n, Own9.Prim.exp(pt, p, a, b), c2, Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, w, g),
          LtQ0.run.one(own9, n, False{}, Nt.Test.none{}, Sp.Pt.loc(pt), Sl.Ins.memory(), Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), gs, w, SaQ0Tz.at.new(own9, top9, x, room, pt, at, w, Sp.Pt.h(pt)), Own9.flat.some(z))),
        prim.point(own9, top9, gs, x, n, d, room, pt, at, z, good, ih))

def More.or(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Sn.Code.steps(x), n, r), Ss9Q0Tz.Ends.memory(own9, gs, x, t, r))

def more.lift(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +t: Fl.Step, +u: Fl.Step, +r: Nt.Res, h: More.or(own9, gs, x, n, t, r)) -> Gc.Alt(Ss9Q0Tz.Ends(own9, top9, gs, h0, x, Sn.Code.steps(x), 1n, n, u, r), Ss9Q0Tz.Ends.memory(own9, gs, x, t, r)):
  match h:
    case Inl{mo}:
      Inl{Inr{Inr{Inl{mo}}}}
    case Inr{me}:
      Inr{me}

def prim.large(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +i: Nat, +no: {Nt.Nat.fits(i) == False{} : Bool}, +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}, ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{Fl.Val.nat{i}} : Maybe<&2, Fl.Val>}) -> More.or(own9, gs, x, n, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))})):
  match n:
    case 0n:
      +c2 = {Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d)) : Nt.Ins}
      Inl{(Equal.trans(Nt.Res, Sn9Q0.Pt.run(own9, gs, x, pt, 0n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}), Lg.run(0n, c2, Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), SpQ.Pt.state(own9, pt), gs), Nt.Res.more{}, Lr0.run.let(0n, Own9.Prim.exp(pt, p, a, b), c2, Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, Nt.Wd.none{}, g),
        Equal.trans(Nt.Res, Lg.run(0n, c2, Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), SpQ.Pt.state(own9, pt), gs), Lg.run(0n, Sl.Ins.memory(), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), SpQ.Pt.state(own9, pt), gs), Nt.Res.more{},
          LtQ0.run.one(own9, 0n, True{}, Nt.Test.none{}, Sp.Pt.loc(pt), Sl.Ins.memory(), Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), Sp.Pt.h(pt), gs, Nt.Wd.none{}, SaQ0Tz.at.new(own9, top9, x, room, pt, at, Nt.Wd.none{}, Sp.Pt.h(pt)), {==}), {==})), {==})}
    case 1n+q:
      (+lv, _) = at
      +c2 = {Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d)) : Nt.Ins}
      Inr{Ss9Q0Tz.memory.of(own9, gs, x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, 1n+q, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}), q, Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), Sp.Pt.h(pt), lv,
        Equal.trans(Nt.Res, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+q, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}), Lg.run(1n+q, c2, Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), SpQ.Pt.state(own9, pt), gs), Lg.run(1n+q, Sl.Ins.memory(), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), SpQ.Pt.state(own9, pt), gs), Lr0.run.let(1n+q, Own9.Prim.exp(pt, p, a, b), c2, Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, Nt.Wd.none{}, g), LtQ0.run.one(own9, 1n+q, True{}, Nt.Test.none{}, Sp.Pt.loc(pt), Sl.Ins.memory(), Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), Sp.Pt.h(pt), gs, Nt.Wd.none{}, SaQ0Tz.at.new(own9, top9, x, room, pt, at, Nt.Wd.none{}, Sp.Pt.h(pt)), {==})),
        Sm9QTz.jump.memory(own9, gs, ag, x, Sp.Pt.h(pt), fine, lv, q, Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{})),
        Inr{(0n, (Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, ({==}, (i, (no, Own9.large.words(i, no, Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)), ev))))))})}

def prim.nat.of(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +i: Nat, +no: {Nt.Nat.fits(i) == False{} : Bool}, g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)) == Nt.Wd.fit(Nt.Number.wd(Nt.Number.nat{i})) : Maybe<&2, Nt.Wd>}, ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{Fl.Val.nat{i}} : Maybe<&2, Fl.Val>}) -> More.or(own9, gs, x, n, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))})):
  prim.large(own9, top9, gs, ag, x, fine, n, p, a, b, d, room, pt, at, i, no, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(SpQ.Pt.state(own9, pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)), Nt.Wd.fit(Nt.Wd.nat.if(Nt.Nat.fits(i), i)), Some{Nt.Wd.none{}}, g,
    (%Equal.sym(Bool, Nt.Nat.fits(i), False{}, no) : {Nt.Wd.fit(Nt.Wd.nat.if(_, i)) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}; {==})), ev)

def prim.nat.eq(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +z: Nt.Number, +no: {Own9.Number.good(z) == False{} : Bool}, +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}, +i: Nat, +q: {z == Nt.Number.nat{i} : Nt.Number}) -> More.or(own9, gs, x, n, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))})):
  prim.nat.of(own9, top9, gs, ag, x, fine, n, p, a, b, d, room, pt, at, i, (%q : {Own9.Number.good(_) == False{} : Bool}; no), (%q : {Nt.State.exp(SpQ.Pt.state(own9, pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)) == Nt.Wd.fit(Nt.Number.wd(_)) : Maybe<&2, Nt.Wd>}; g), (%q : {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{Fl.Number.val(_)} : Maybe<&2, Fl.Val>}; ev))

def prim.nat.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +z: Nt.Number, +no: {Own9.Number.good(z) == False{} : Bool}, +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}, r: Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number})) -> More.or(own9, gs, x, n, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))})):
  match r:
    case Tuple{+i, q}:
      prim.nat.eq(own9, top9, gs, ag, x, fine, n, p, a, b, d, room, pt, at, z, no, g, ev, i, q)

def prim.not(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), g0: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +z: Nt.Number, +y: Nt.Number, +y2: Nt.Number, +eg: {Sl.Prim.grows(p) == g0 : Bool}, no: {Own9.Number.good(z) == False{} : Bool}, gy: Ss.T(Own9.Number.good(y)), er: {Nt.Prim.run(p, y, y2) == Some{z} : Maybe<&2, Nt.Number>}, g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}, ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}) -> More.or(own9, gs, x, n, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Prim.ins(pt, p, a, b, d))):
  match g0:
    case False{}:
      K.ff(More.or(own9, gs, x, n, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Prim.ins(pt, p, a, b, d))), (%no : {_ == True{} : Bool}; Own9.prim.good(p, y, y2, z, eg, gy, er)))
    case True{}:
      %Equal.sym(Bool, Sl.Prim.grows(p), True{}, eg) : More.or(own9, gs, x, n, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(_, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}))
      prim.nat.use(own9, top9, gs, ag, x, fine, n, p, a, b, d, room, pt, at, z, no, g, ev, Own9.prim.nat(p, y, y2, z, eg, er))

def prim.if(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), b0: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +z: Nt.Number, +y: Nt.Number, +y2: Nt.Number, +eb: {Own9.Number.good(z) == b0 : Bool}, gy: Ss.T(Own9.Number.good(y)), er: {Nt.Prim.run(p, y, y2) == Some{z} : Maybe<&2, Nt.Number>}, g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}, ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Gc.Alt(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Number.val(z), Own9.Prim.ins(pt, p, a, b, d)), Ss9Q0Tz.Ends.memory(own9, gs, x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Prim.ins(pt, p, a, b, d)))):
  match b0:
    case True{}:
      Inl{prim.fits(own9, top9, gs, Sl.Prim.grows(p), x, n, p, a, b, d, room, pt, at, z, eb, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(SpQ.Pt.state(own9, pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)), Nt.Wd.fit(Nt.Number.wd(z)), Some{Sl.Wd.of(Fl.Number.val(z))}, g,
        (%Equal.sym(Nt.Wd, Nt.Number.wd(z), Sl.Wd.of(Fl.Number.val(z)), Own9.number.wd(z, eb)) : {Nt.Wd.fit(_) == Some{Sl.Wd.of(Fl.Number.val(z))} : Maybe<&2, Nt.Wd>}; Own9.number.fit(z, eb))), ih)}
    case False{}:
      more.lift(own9, top9, gs, Sp.Pt.h(pt), x, n, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn.Pt.next(pt, d, Fl.Number.val(z)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Prim.ins(pt, p, a, b, d)), prim.not(own9, top9, gs, ag, Sl.Prim.grows(p), x, fine, n, p, a, b, d, room, pt, at, z, y, y2, {==}, eb, gy, er, g, ev))

def prim.last(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +t: Fl.Val, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{t} : Maybe<&2, Fl.Val>}, second: Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)), +i: Sv.Ad, +j: Sv.Ad, o1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>},
  +y: Nt.Number, +z: Nt.Number, +en: {Fl.Val.number(u) == Some{y} : Maybe<&2, Nt.Number>}, +er: {Nt.Prim.run(p, y, Fl.Number.or(Fl.Val.number(v))) == Some{z} : Maybe<&2, Nt.Number>}, +q: {Fl.Number.val(z) == t : Fl.Val}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Gc.Alt(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, t, Own9.Prim.ins(pt, p, a, b, d)), Ss9Q0Tz.Ends.memory(own9, gs, x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Prim.ins(pt, p, a, b, d)))):
  %q : Gc.Alt(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, _, Own9.Prim.ins(pt, p, a, b, d)), Ss9Q0Tz.Ends.memory(own9, gs, x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Prim.ins(pt, p, a, b, d))))
  prim.if(own9, top9, gs, ag, Own9.Number.good(z), x, fine, n, p, a, b, d, room, pt, at, z, y, Fl.Number.or(Fl.Val.number(v)), {==}, Own9.number.good(u, y, o1, en), er,
    SoQ.op.two(own9, Sp.Pt.h(pt), Nt.Op.prim{p}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(u, i), Sv.Val.word(v, j), Nt.Wd.fit(Nt.Number.wd(z)), g1, g2, Own9.prim.run(p, u, v, i, j, y, z, en, second, er)),
    (%Equal.sym(Fl.Val, Fl.Number.val(z), t, q) : {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{_} : Maybe<&2, Fl.Val>}; ev), ih)

def prim.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +t: Fl.Val, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{t} : Maybe<&2, Fl.Val>}, second: Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)), i1: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, a, u, j)), i2: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, b, v, j)),
  r: Own9.Inv(p, Fl.Val.number(u), Fl.Number.or(Fl.Val.number(v)), t), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Gc.Alt(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, t, Own9.Prim.ins(pt, p, a, b, d)), Ss9Q0Tz.Ends.memory(own9, gs, x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Prim.ins(pt, p, a, b, d)))):
  match i1 i2 r:
    case Tuple{+i, Tuple{o1, Tuple{g1, _}}} Tuple{+j, Tuple{_, Tuple{g2, _}}} Tuple{+y, Tuple{+z, Tuple{en, Tuple{er, q}}}}:
      prim.last(own9, top9, gs, ag, x, fine, n, p, a, b, d, room, pt, at, u, v, t, ev, second, i, j, o1, g1, g2, y, z, en, er, q, ih)

def prim.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.prim{p, a, b})), +t: Fl.Val, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{t} : Maybe<&2, Fl.Val>}, terms: Ss.T(Fl.Op.is_fine(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt))), i: So.Both(Sp.Pt.val(pt, a), Sp.Pt.val(pt, b), x => y => Fl.Prim.run(p, x, y), t), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Gc.Alt(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, t, Own9.Prim.ins(pt, p, a, b, d)), Ss9Q0Tz.Ends.memory(own9, gs, x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Prim.ins(pt, p, a, b, d)))):
  match i:
    case Tuple{+u, Tuple{+v, Tuple{+e1, Tuple{+e2, e3}}}}:
      prim.go(own9, top9, gs, ag, x, fine, n, p, a, b, d, room, pt, at, u, v, t, ev, Own9.second.is(p, b, Sp.Pt.e(pt), v, e2, terms),
        StQ.given.word(own9, pt, a, u, SnQ0Tz.atom.word(own9, top9, a, pt, x, fine, room, at, K.and.r(Nt.Op.is_valid(Nt.Op.prim{p}), Fl.Atom.fits(a), K.and.l(Nt.Op.is_valid(Nt.Op.prim{p}) && Fl.Atom.fits(a), Fl.Atom.fits(b), fits)), u, e1)),
        StQ.given.word(own9, pt, b, v, SnQ0Tz.atom.word(own9, top9, b, pt, x, fine, room, at, K.and.r(Nt.Op.is_valid(Nt.Op.prim{p}) && Fl.Atom.fits(a), Fl.Atom.fits(b), fits), v, e2)), Own9.inv(Fl.Val.number(u), p, Fl.Number.or(Fl.Val.number(v)), t, e3), ih)

def large.if(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, +l: Ph.Inner(s), -t: Fl.Step, -r: Nt.Res, es: {Fl.State.step(Ss.Fix.bs(x), s) == t : Fl.Step}, i: Gc.Alt(Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, r), Ss9Q0Tz.Ends.memory(own9, gs, x, Fl.Step.next{s}, r))) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match i:
    case Inl{h}:
      Sn9Q0Tz.ends.go(own9, top9, gs, h0, x, y, k, n, s, l, t, r, r, es, {==}, h)
    case Inr{h}:
      Inr{Inr{Inr{Inl{h}}}}

def with.large(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, +l: Ph.Inner(s), -m: Maybe<&2, Fl.Val>, -b: Bool, -f: Fl.Val -> Fl.Step, -r: Nt.Res, o: So.Has(Ss.Fix.bs(x), s, m, b, f),
  go: @+v: Fl.Val -> {m == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(b) -> Gc.Alt(Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, f(v), r), Ss9Q0Tz.Ends.memory(own9, gs, x, Fl.Step.next{s}, r))) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn9Q0Tz.ends.wrong(own9, top9, gs, h0, x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{fine, es}}}}:
      large.if(own9, top9, gs, h0, x, y, k, n, s, l, f(v), r, es, go(v, ev, fine))

def sim.prim(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p0: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p0, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.prim{p, a, b})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.op{Fl.Op.prim{p, a, b}, d}, p0):
  +s = {Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, Sp.Pt.e(p0), Sp.Pt.fs(p0)} : Fl.State}
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(p0), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(p0), Nt.Exp.loc{Sp.Pt.n(p0)}), Sp.Pt.k(p0), 1n+Sp.Pt.n(p0)), 0n, i => Sl.Op.ins(Fl.Op.prim{p, a, b}, Sp.Pt.env(p0), Sp.Pt.n(p0), i), Sp.Pt.ls(p0), SsQ.Here.state(own9, Sp.Pt.h(p0)), gs,
    with.large(own9, top9, gs, Sp.Pt.h(p0), x, Sn.Code.steps(x), 1n, n, s, {==}, Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(p0)), Fl.Op.is_fine(Fl.Op.prim{p, a, b}, Sp.Pt.e(p0)), v => Sn.Pt.next(p0, d, v), Sn9Q0.Pt.run(own9, gs, x, p0, n, Sl.Op.ins(Fl.Op.prim{p, a, b}, Sp.Pt.env(p0), Sp.Pt.n(p0), Sn.Pt.bind(p0, d))),
      So.has.step(Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(p0)), Fl.Op.is_fine(Fl.Op.prim{p, a, b}, Sp.Pt.e(p0)), Ss.Fix.bs(x), s, v => Sn.Pt.next(p0, d, v), {==}, {==}),
      +t => +ev => +terms => prim.op(own9, top9, gs, ag, x, fine, n, p, a, b, d, room, p0, at, fits, t, ev, terms, So.both(Fl.Atom.val(Sp.Pt.e(p0), a), Fl.Atom.val(Sp.Pt.e(p0), b), x => y => Fl.Prim.run(p, x, y), t, ev), ih)))

def pick.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +y1: Fl.Atom, +y2: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +v: Fl.Val, +u: Fl.Val, +w: Fl.Val, +c: Bool, ec: {Fl.Rel.run(r, u, w) == Some{c} : Maybe<&2, Bool>}, second: Ss.T(Su.Second.ok(Nt.Rel.is_two(r), w)), i1: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, a, u, j)), i2: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, b, w, j)),
  i3: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, Fl.Pick.atom(c, y1, y2), v, j)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, v, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, y1), Sp.Pt.exp(pt, y2)}, Sn.Pt.bind(pt, d)}):
  match i1 i2 i3:
    case Tuple{+i, Tuple{_, Tuple{g1, _}}} Tuple{+j, Tuple{_, Tuple{g2, _}}} Tuple{+l, Tuple{good, Tuple{g3, holds}}}:
      St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, y1), Sp.Pt.exp(pt, y2)}, Sn.Pt.bind(pt, d)}), Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, l)), SpQ.Pt.state(own9, pt), gs),
        Lr0.run.let(n, Nt.Exp.if{Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, y1), Sp.Pt.exp(pt, y2)}, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, Sv.Val.word(v, l), Own9Q.if.exp(own9, c, Sp.Pt.h(pt), Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.env(pt), y1, y2, Sp.Pt.ls(pt), Sv.Val.word(v, l),
          SwQ.test.two(own9, Sp.Pt.h(pt), Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(u, i), Sv.Val.word(w, j), c, g1, g2, Su.test.rel(u, r, w, i, j, c, second, ec)), g3)),
        Sa9Q0Tz.bind.point(own9, top9, gs, x, n, d, 0n, room, pt, at, v, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, room, pt, at), ShQ.after.refl(own9, Sp.Pt.h(pt)), Sv.Val.word(v, l), holds, good, ih))

def pick.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +y1: Fl.Atom, +y2: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.pick{r, a, b, y1, y2})), +v: Fl.Val, terms: Ss.T(Fl.Op.is_fine(Fl.Op.pick{r, a, b, y1, y2}, Sp.Pt.e(pt))), i: Own9.Picked(Sp.Pt.e(pt), r, Sp.Pt.val(pt, a), Sp.Pt.val(pt, b), y1, y2, v), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, v, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, y1), Sp.Pt.exp(pt, y2)}, Sn.Pt.bind(pt, d)}):
  match i:
    case Tuple{+u, Tuple{+w, Tuple{+c, Tuple{+e1, Tuple{+e2, Tuple{e3, e4}}}}}}:
      pick.go(own9, top9, gs, x, n, r, a, b, y1, y2, d, room, pt, at, v, u, w, c, e3, Own9.rel.second(Sp.Pt.e(pt), r, b, w, e2, terms),
        StQ.given.word(own9, pt, a, u, SnQ0Tz.atom.word(own9, top9, a, pt, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits))), u, e1)),
        StQ.given.word(own9, pt, b, w, SnQ0Tz.atom.word(own9, top9, b, pt, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits))), w, e2)),
        StQ.given.word(own9, pt, Fl.Pick.atom(c, y1, y2), v, SnQ0Tz.atom.word(own9, top9, Fl.Pick.atom(c, y1, y2), pt, x, fine, room, at, Own9.pick.fits(c, y1, y2, K.and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits)),
          K.and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits)), v, e4)), ih)

def sim.pick(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +y1: Fl.Atom, +y2: Fl.Atom, +d: Fl.Code, +room: Nat, +p0: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p0, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.pick{r, a, b, y1, y2})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.op{Fl.Op.pick{r, a, b, y1, y2}, d}, p0):
  So9Q0Tz.step.op(own9, top9, gs, x, n, p0, Fl.Op.pick{r, a, b, y1, y2}, d,
    +v => +ev => +terms => pick.op(own9, top9, gs, x, fine, n, r, a, b, y1, y2, d, room, p0, at, fits, v, terms, Own9.picked(Fl.Atom.val(Sp.Pt.e(p0), a), Fl.Atom.val(Sp.Pt.e(p0), b), Sp.Pt.e(p0), r, y1, y2, v, ev), ih))
