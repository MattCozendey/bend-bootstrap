# sim_arm.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_test.bend as St9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../noted/proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../noted/sim_end.bend as Sn9Q0
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane_tops.bend as Tp
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ./told_own_sim_arm.bend as Own9QTz
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_open.bend as Op
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Own9
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ./told_noted_sim_open.bend as Op9Q0Tz
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ./told_noted_own_sim_arm.bend as Own9Q0Tz
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Select/proofs/sim_make.bend as Mk
import ../../../../../Compiler/Select/proofs/valid_fun.bend as Vf
import ../noted/leg_test.bend as LtQ0
import ../noted/leg_arm.bend as LaQ0
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Compiler/Select/proofs/sim_seen.bend as Sk
import ../../../../../Compiler/Select/proofs/own/sim_seen.bend as SkQ
import ../../../../../Program/impl.bend as Pg
import ./told_noted_own_sim_atoms.bend as SaQ0Tz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ./told_noted_own_sim_end.bend as SnQ0Tz

def let.sim(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +z: Nt.Exp, +v: Fl.Val, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +y: Nt.Ins, +t: Fl.Step, r: SeQ.Evals(own9, z, Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt)),
  ih: @+w: Nt.Wd -> SpQ0Tz.At(own9, top9, x, Sp.Pt.value(Sp.Pt.local(pt, w, Sp.Pt.h(pt)), Sp.Pt.loc(pt), v), room) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, t, Lg.run(n, y, Nt.Wds.snoc(Sp.Pt.ls(pt), w), SpQ.Pt.state(own9, pt), gs))) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, t, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{z, y})):
  match r:
    case Tuple{+w, Tuple{g, holds}}:
      St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, t, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{z, y}), Lg.run(n, y, Nt.Wds.snoc(Sp.Pt.ls(pt), w), SpQ.Pt.state(own9, pt), gs), Lr0.run.let(n, z, y, Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, w, g),
        ih(w, SpQ0Tz.at.value(own9, top9, x, room, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), SpQ0Tz.at.local(own9, top9, x, 0n, room, pt, at, w, Sp.Pt.h(pt), live, ShQ.after.refl(own9, Sp.Pt.h(pt))), Sp.Pt.loc(pt), v, SpQ0Tz.at.last(own9, top9, x, room, pt, at, w, Sp.Pt.h(pt), Re.Tree.of(v), holds), good)))

def lets.sim(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), r: Nat, us: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +ea: Nt.Exp, +v: Fl.Val, +i: Nat, +j: List<&2, Word(8n)>,
  +term: Ss.T(Fl.Val.is_term(v)), +no: {Own9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: SeQ.Exp.holds(own9, ea, Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt)), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +drop: {Own9.Val.drop(Own9.Val.fields(v), i) == us : Fl.Val},
  len: {Fl.Val.length(us) == r : Nat}, +gu: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, us), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.fields(r, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r, Sp.Pt.n(pt), Nil{}), Sp.Pt.env(pt)), Sp.Pt.k(pt), Nat.add(r, Sp.Pt.n(pt))))))):
  match r:
    case 0n:
      Fv.val.list_elim(us, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => {Fl.Val.length(z) == 0n : Nat} -> (Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, Sp.Pt.n(pt), Nil{}), Sp.Pt.env(pt)), Sp.Pt.k(pt), Nat.add(0n, Sp.Pt.n(pt))))))),
        gu, {==},
        _ => _ => ih0 => (%Equal.sym(Fl.Val, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.e(pt), Op.append.nil(Sp.Pt.e(pt), ge)) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Pt.code(pt, c))); ih0(pt, at)),
        a1 => b1 => _ => l0 => _ => K.zero.succ(Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{a1, b1}), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, Sp.Pt.n(pt), Nil{}), Sp.Pt.env(pt)), Sp.Pt.k(pt), Nat.add(0n, Sp.Pt.n(pt))))))), Fl.Val.length(b1), Equal.sym(Nat, 1n+Fl.Val.length(b1), 0n, l0)))(len, ih)
    case 1n+(+r1):
      Fv.val.list_elim(us, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => @+dr0: {Own9.Val.drop(Own9.Val.fields(v), i) == z : Fl.Val} -> {Fl.Val.length(z) == 1n+r1 : Nat} -> (Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, Sp.Pt.n(pt), Nil{}), Sp.Pt.env(pt)), Sp.Pt.k(pt), Nat.add(1n+r1, Sp.Pt.n(pt))))))),
        gu, {==},
        _ => _ => l0 => _ => K.zero.succ(Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, Sp.Pt.n(pt), Nil{}), Sp.Pt.env(pt)), Sp.Pt.k(pt), Nat.add(1n+r1, Sp.Pt.n(pt))))))), r1, l0),
        a1 => b1 => g0 => dr0 => l0 => ih0 => (%Op.append.snoc(Sp.Pt.e(pt), a1, b1) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, Sp.Pt.n(pt), Nil{}), Sp.Pt.env(pt)), Sp.Pt.k(pt), Nat.add(1n+r1, Sp.Pt.n(pt)))))));
          %K.add.succ(r1, Sp.Pt.n(pt)) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Fl.Val.snoc(Sp.Pt.e(pt), a1), b1), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Nt.Exp.field{j, ea, i}, Sl.Ins.fields(r1, j, ea, 1n+i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r1, 1n+Sp.Pt.n(pt), Nil{}), Sl.Env.snoc(Sp.Pt.env(pt), Sp.Pt.loc(pt))), Sp.Pt.k(pt), _)))}));
          let.sim(own9, top9, gs, x, n, room, pt, at, live, Nt.Exp.field{j, ea, i}, a1, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0)), Sl.Ins.fields(r1, j, ea, 1n+i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r1, 1n+Sp.Pt.n(pt), Nil{}), Sl.Env.snoc(Sp.Pt.env(pt), Sp.Pt.loc(pt))), Sp.Pt.k(pt), Nat.add(r1, 1n+Sp.Pt.n(pt))))), Fl.Step.next{Fl.State{c, Fl.Val.append(Fl.Val.snoc(Sp.Pt.e(pt), a1), b1), Sp.Pt.fs(pt)}},
            Own9QTz.field.of(own9, v, i, x, fine, Sp.Pt.h(pt), live, Sp.Pt.ls(pt), ea, j, a1, term, no, good, holds, label, Own9.drop.at(Own9.Val.fields(v), i, a1, b1, dr0)),
            +w => at2 => lets.sim(own9, top9, gs, r1, b1, x, fine, n, c, room, Sp.Pt.value(Sp.Pt.local(pt, w, Sp.Pt.h(pt)), Sp.Pt.loc(pt), a1), at2, live, ea, v, 1n+i, j, term, no, good,
              SeQ.exp.next(own9, ea, Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt), Sp.Pt.h(pt), 0n, ShQ.after.refl(own9, Sp.Pt.h(pt)), w, holds), label, Own9.drop.next(Own9.Val.fields(v), i, a1, b1, dr0), K.succ.inj(Fl.Val.length(b1), r1, l0),
              K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0), Sp.good.snoc(Sp.Pt.e(pt), a1, ge, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0))), ih0))))(drop, len, ih)

def arm.lets(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +r: Nat, +j: List<&2, Word(8n)>, +ea: Nt.Exp, +term: Ss.T(Fl.Val.is_term(v)), +no: {Own9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  holds: SeQ.Exp.holds(own9, ea, Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt)), label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Own9.Val.fields(v)) == r : Nat}, ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, Own9.Val.fields(v)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r, Sp.Pt.n(pt), Nil{}), Sp.Pt.env(pt)), Sp.Pt.k(pt), Nat.add(r, Sp.Pt.n(pt))), 0n, i => Sl.Ins.fields(r, j, ea, 0n, i))))):
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, Own9.Val.fields(v)), Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r, Sp.Pt.n(pt), Nil{}), Sp.Pt.env(pt)), Sp.Pt.k(pt), Nat.add(r, Sp.Pt.n(pt))), 0n, i => Sl.Ins.fields(r, j, ea, 0n, i), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs,
    lets.sim(own9, top9, gs, r, Own9.Val.fields(v), x, fine, n, c, room, pt, at, live, ea, v, 0n, j, term, no, good, holds, label, {==}, len, Own9.fields.are(Fl.Val.view(v), Sg.view.good(v, good)), ge, ih))

def leaf.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +s: Sl.Fields, +ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Sl.Row.most(), room)), +us: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), us}), w), +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), two: Hp.Ex(Fl.Val, u => {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val})) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, us), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2))))):
  match two:
    case Tuple{+u, q0}:
      +q = {q0 : {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}}
      %Equal.sym(Fl.Val, us, Fl.Val.con{u, Fl.Val.nil{}}, q) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), _), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2)))))
      Op9Q0Tz.leaf.hit(own9, top9, gs, ag, s, ea, r, j, x, fine, n, c, room, pt, at, u, w, g, (%q : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), _}), w); holds), (%q : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good), ge, ih)

def leaf.of(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +s: Sl.Fields, +ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), w), +good: Ss.T(Re.Val.is_good(Own9.Val.fields(v), Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), len: {Fl.Val.length(Own9.Val.fields(v)) == 1n : Nat}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), what: Hp.Ex(Fl.Val, us => {v == Fl.Val.ctor{Sl.Name.leaf(), us} : Fl.Val})) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, Own9.Val.fields(v)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2))))):
  match what:
    case Tuple{+us, q0}:
      +q = {q0 : {v == Fl.Val.ctor{Sl.Name.leaf(), us} : Fl.Val}}
      %Equal.sym(Fl.Val, v, Fl.Val.ctor{Sl.Name.leaf(), us}, q) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Own9.Val.fields(_)), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2)))))
      +good1 = {(%q : Ss.T(Re.Val.is_good(Own9.Val.fields(_), Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(us, Re.Place.fields{}))}
      leaf.go(own9, top9, gs, ag, s, ea, r, j, x, fine, n, c, room, pt, at, us, w, g, (%q : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(_), w); holds), good1, ge, ih, Op.one.field(us, good1, (%q : {Fl.Val.length(Own9.Val.fields(_)) == 1n : Nat}; len)))

def node.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +s: Sl.Fields, +ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +us: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), us}), w), +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), two: Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, v => {us == Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}} : Fl.Val}))) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, us), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2))))):
  match two:
    case Tuple{+u, Tuple{+v, q0}}:
      +q = {q0 : {us == Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}} : Fl.Val}}
      %Equal.sym(Fl.Val, us, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, q) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), _), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2)))))
      Op9Q0Tz.node.hit(own9, top9, gs, s, ea, r, j, x, fine, n, c, room, pt, at, u, v, w, g, (%q : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), _}), w); holds), (%q : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good), ge, ih)

def node.of(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +s: Sl.Fields, +ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +v: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), w), +good: Ss.T(Re.Val.is_good(Own9.Val.fields(v), Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), len: {Fl.Val.length(Own9.Val.fields(v)) == 2n : Nat}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), what: Hp.Ex(Fl.Val, us => {v == Fl.Val.ctor{Sl.Name.node(), us} : Fl.Val})) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, Own9.Val.fields(v)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2))))):
  match what:
    case Tuple{+us, q0}:
      +q = {q0 : {v == Fl.Val.ctor{Sl.Name.node(), us} : Fl.Val}}
      %Equal.sym(Fl.Val, v, Fl.Val.ctor{Sl.Name.node(), us}, q) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Sp.Pt.e(pt), Own9.Val.fields(_)), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2)))))
      +good1 = {(%q : Ss.T(Re.Val.is_good(Own9.Val.fields(_), Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(us, Re.Place.fields{}))}
      node.go(own9, top9, gs, s, ea, r, j, x, fine, n, c, room, pt, at, us, w, g, (%q : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(_), w); holds), good1, ge, ih, Op.two.fields(us, good1, (%q : {Fl.Val.length(Own9.Val.fields(_)) == 2n : Nat}; len)))

def plain.hit(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), s: Sl.Fields, ea: Nt.Exp, +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +r: Nat, +j: List<&2, Word(8n)>, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)),
  +no: {Sl.Tree.of(j, r) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), holds: SeQ.Exp.holds(own9, ea, Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt)), +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +len: {Fl.Val.length(Own9.Val.fields(v)) == r : Nat}, ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), es: {Sl.Fields.of(Nt.Special.of(j)) == s : Sl.Fields}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, Own9.Val.fields(v)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.none{}, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2))))):
  match s:
    case Sl.Fields.let{}:
      arm.lets(own9, top9, gs, v, x, fine, n, c, room, pt, at, live, r, j, ea, term, Own9.kind.none(v, j, r, label, len, no), good, holds, label, len, ge, ih)
    case Sl.Fields.load{}:
      Nv.exp.at.f(0n, Sl.Gen, ea,
        u => Sl.Arm.gen(Sl.Fields.load{}, Sl.Tree.none{}, r, j, u, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2)),
        u => Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r, Sp.Pt.n(pt), Nil{}), Sp.Pt.env(pt)), Sp.Pt.k(pt), Nat.add(r, Sp.Pt.n(pt))), 0n, i => Sl.Ins.fields(r, j, u, 0n, i)),
        u => gn => SeQ.Exp.holds(own9, u, Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt)) -> @+g0: {Nt.State.exp(SpQ.Pt.state(own9, pt), u, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>} -> Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})) -> {Sl.Fields.of(Nt.Special.of(j)) == Sl.Fields.load{} : Sl.Fields} -> (Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room)) ->
          Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, Own9.Val.fields(v)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(gn))),
        +u => ho0 => _ => ge0 => _ => ih0 => arm.lets(own9, top9, gs, v, x, fine, n, c, room, pt, at, live, r, j, u, term, Own9.kind.none(v, j, r, label, len, no), good, ho0, label, len, ge0, ih0),
        {==},
        +l => _ => +g0 => ge0 => es0 => ih0 => ih0(Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Own9.Val.fields(v)), Sp.Pt.fs(pt)}, Own9Q0Tz.arm.loads(own9, top9, v, x, room, pt, at, r, j, l, Sv.Ad.a(a), Sv.Ad.u(a), Own9.kind.none(v, j, r, label, len, no), good,
          (%Own9.val.cell(v, a, Own9.kind.none(v, j, r, label, len, no)) : {Nt.State.exp(SpQ.Pt.state(own9, pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{_} : Maybe<&2, Nt.Wd>}; g0), (%Own9.val.cell(v, a, Own9.kind.none(v, j, r, label, len, no)) : SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), _); hw), label, len, ge0, es0)))(holds, g, ge, es, ih)

def arm.kind(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), t: Sl.Tree, +s: Sl.Fields, +ea: Nt.Exp, +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +big: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Vf.Tree.room(t), room)), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +r: Nat, +j: List<&2, Word(8n)>, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)),
  +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), holds: SeQ.Exp.holds(own9, ea, Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt)), +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +len: {Fl.Val.length(Own9.Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), es: {Sl.Fields.of(Nt.Special.of(j)) == s : Sl.Fields}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), what: Mk.Is.of(t, j, r), et: {Sl.Tree.of(j, r) == t : Sl.Tree}) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, Own9.Val.fields(v)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, t, r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2))))):
  match t what:
    case Sl.Tree.none{} _:
      plain.hit(own9, top9, gs, s, ea, v, x, fine, n, c, room, pt, at, live, r, j, a, term, et, good, holds, g, hw, label, len, ge, es, ih)
    case Sl.Tree.leaf{} Tuple{+ej, +er}:
      leaf.of(own9, top9, gs, ag, s, ea, r, j, x, fine, n, c, room, pt, big, v, Sv.Val.word(v, a), g, hw, Own9.fields.are(Fl.Val.view(v), Sg.view.good(v, good)), ge, (%er : {Fl.Val.length(Own9.Val.fields(v)) == _ : Nat}; len), ih,
        Own9.is.leaf(v, (%ej : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), _)); label)))
    case Sl.Tree.node{} Tuple{+ej, +er}:
      node.of(own9, top9, gs, s, ea, r, j, x, fine, n, c, room, pt, at, v, Sv.Val.word(v, a), g, hw, Own9.fields.are(Fl.Val.view(v), Sg.view.good(v, good)), ge, (%er : {Fl.Val.length(Own9.Val.fields(v)) == _ : Nat}; len), ih,
        Own9.is.node(v, (%ej : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), _)); label)))

def arm.hit(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +s: Sl.Fields, +ea: Nt.Exp, +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +r: Nat, +j: List<&2, Word(8n)>, +big: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)),
  +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), holds: SeQ.Exp.holds(own9, ea, Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt)), +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +len: {Fl.Val.length(Own9.Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), es: {Sl.Fields.of(Nt.Special.of(j)) == s : Sl.Fields}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, Own9.Val.fields(v)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.of(j, r), r, j, ea, Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2))))):
  arm.kind(own9, top9, gs, ag, Sl.Tree.of(j, r), s, ea, v, x, fine, n, c, room, pt, at, big, live, r, j, a, term, good, holds, g, hw, label, len, ge, es, ih, Mk.of(j, r), {==})

def arm.run(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), only: Bool, b1: Bool, b2: Bool, +x: Ss.Fix, +n: Nat, +us: Fl.Val, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +j: List<&2, Word(8n)>, +r: Nat, +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd,
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t1: {Nt.Test.run(Nt.Test.ctor{j}, w, Nt.Wd.none{}) == Some{b1} : Maybe<&2, Bool>}, t2: Ss.T(b1) -> {Nt.Test.run(Nt.Test.count{j, r}, w, Nt.Wd.none{}) == Some{b2} : Maybe<&2, Bool>},
  t3: {Nt.Test.run(Nt.Test.exact{j, r}, w, Nt.Wd.none{}) == Some{Bool.and(b1, b2)} : Maybe<&2, Bool>}, +z1: Nt.Ins, +z2: Nt.Ins, +z3: Nt.Ins, same: Ss.T(only) -> Ss.T(b1) -> Ss.T(Bool.not(b2)) -> {Lg.run(n, z3, ls, SsQ.Here.state(own9, h), gs) == Lg.run(n, z2, ls, SsQ.Here.state(own9, h), gs) : Nt.Res},
  i1: Ss.T(b1) -> Ss.T(b2) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Lg.run(n, z1, ls, SsQ.Here.state(own9, h), gs)), i2: Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Lg.run(n, z2, ls, SsQ.Here.state(own9, h), gs)), i3: Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Lg.run(n, z3, ls, SsQ.Here.state(own9, h), gs))) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Own9.Arm.step(b1, b2, us, c, o, d, e, fs), Lg.run(n, Sl.Arm.ins(only, j, r, ea, z1, z2, z3), ls, SsQ.Here.state(own9, h), gs)):
  match only b1 b2:
    case True{} True{} True{}:
      St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Lg.run(n, Nt.Ins.if{Nt.Test.exact{j, r}, ea, Sl.Exp.any(), z1, z3}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, z1, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.exact{j, r}, ea, z1, z3, ls, h, gs, w, g, t3), i1({==}, {==}))
    case True{} True{} False{}:
      St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Lg.run(n, Nt.Ins.if{Nt.Test.exact{j, r}, ea, Sl.Exp.any(), z1, z3}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, z3, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.exact{j, r}, ea, z1, z3, ls, h, gs, w, g, t3), St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Lg.run(n, z3, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, z2, ls, SsQ.Here.state(own9, h), gs), same({==}, {==}, {==}), i2))
    case True{} False{} _:
      St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Lg.run(n, Nt.Ins.if{Nt.Test.exact{j, r}, ea, Sl.Exp.any(), z1, z3}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, z3, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.exact{j, r}, ea, z1, z3, ls, h, gs, w, g, t3), i3)
    case False{} True{} True{}:
      St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Lg.run(n, Nt.Ins.if{Nt.Test.ctor{j}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.ctor{j}, ea, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, gs, w, g, t1), St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Lg.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, z1, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.count{j, r}, ea, z1, z2, ls, h, gs, w, g, t2({==})), i1({==}, {==})))
    case False{} True{} False{}:
      St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Lg.run(n, Nt.Ins.if{Nt.Test.ctor{j}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.ctor{j}, ea, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, gs, w, g, t1), St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Lg.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, z2, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.count{j, r}, ea, z1, z2, ls, h, gs, w, g, t2({==})), i2))
    case False{} False{} _:
      St9Q0Tz.ends.same(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Lg.run(n, Nt.Ins.if{Nt.Test.ctor{j}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, z3, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.ctor{j}, ea, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, gs, w, g, t1), i3)

def arm.view(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +v: Fl.Val, +i1: List<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +big: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), +ea: Nt.Exp, +b: Fl.Atom, +eb: {Sp.Pt.exp(pt, b) == ea : Nt.Exp}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: SeQ.Exp.holds(own9, ea, Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt)), +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), +name: {Sv.View.label(Fl.Val.view(v)) == Some{i1} : Maybe<&2, List<&2, Word(8n)>>},
  flow: {Fl.Step.arm(v, j, r, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)) == Fl.Step.arm.if(Sd.Name.is_eq(i1, j), r, Own9.Val.fields(v), c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)) : Fl.Step}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, o, pt), i3: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(v, j, r, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Arm.ins(pt, b, j, r, c, o, d, ea))):
  +us = Own9.Val.fields(v)
  +b1 = Sd.Name.is_eq(i1, j)
  +b2 = Nat.is_eq(r, Fl.Val.length(us))
  %Equal.sym(Fl.Step, Fl.Step.arm(v, j, r, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Own9.Arm.step(b1, b2, us, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Equal.trans(Fl.Step, Fl.Step.arm(v, j, r, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Fl.Step.arm.if(b1, r, us, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Own9.Arm.step(b1, b2, us, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), flow, Own9.arm.if(b1, b2, r, us, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), {==}))) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, _, Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Arm.ins(pt, b, j, r, c, o, d, ea)))
  arm.run(own9, top9, gs, Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), b1, b2, x, n, us, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sp.Pt.ls(pt), Sp.Pt.h(pt), Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), SkQ.seen.exp(own9, Sl.Tree.named(j), Sp.Pt.h(pt), ea, Sp.Pt.ls(pt), Sv.Val.word(v, a), g, Sk.known(v, a, term)),
    (%name : {Nt.Test.run(Nt.Test.ctor{j}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Nt.Label.is(_, j)} : Maybe<&2, Bool>}; Sk.test.ctor(v, j, a, term)),
    b => Own9.count.test(v, i1, j, r, a, term, name, b),
    Own9.exact.test(v, i1, j, r, a, term, name),
    Own9.Arm.code(pt, j, r, c, ea), Sn.Pt.code(pt, o), Sn.Pt.code(pt, d), p => q => z => LaQ0.out.same(own9, Sl.Arm.reach(Sl.Fields.of(Nt.Special.of(j))), o, d, b, j, r, Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt), n, Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Sv.Val.word(v, a), i1, Inr{(v, (a, ({==}, (term, (name, Own9.not.false(Nat.is_eq(r, Fl.Val.length(us)), z))))))}, ea, eb, g, p, q),
    p => q => arm.hit(own9, top9, gs, ag, Sl.Fields.of(Nt.Special.of(j)), ea, v, x, fine, n, c, room, pt, at, live, r, j, big, a, term, good, holds, g, hw,
      (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sv.View.label(Fl.Val.view(v)), Some{i1}, name) : Ss.T(Nt.Label.is(_, j)); p), Equal.sym(Nat, r, Fl.Val.length(us), K.eq.nat(r, Fl.Val.length(us), q)), ge, {==}, ih),
    i2, i3)

def arm.odd(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +i1: List<&2, Word(8n)>, +x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +b: Fl.Atom, +eb: {Sp.Pt.exp(pt, b) == ea : Nt.Exp}, +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Nt.Wd.odd{i1}} : Maybe<&2, Nt.Wd>}, i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, o, pt), i3: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(Fl.Val.odd{i1}, j, r, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Arm.ins(pt, b, j, r, c, o, d, ea))):
  +us = {Fl.Val.nil{} : Fl.Val}
  +b1 = Sd.Name.is_eq(i1, j)
  +b2 = {False{} : Bool}
  %Equal.sym(Fl.Step, Fl.Step.pick(b1, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Own9.Arm.step(b1, b2, us, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Own9.pick.arm(b1, us, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, _, Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Arm.ins(pt, b, j, r, c, o, d, ea)))
  arm.run(own9, top9, gs, Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), b1, b2, x, n, us, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sp.Pt.ls(pt), Sp.Pt.h(pt), Sk.Seen(Sl.Tree.named(j), Nt.Wd.odd{i1}), SkQ.seen.exp(own9, Sl.Tree.named(j), Sp.Pt.h(pt), ea, Sp.Pt.ls(pt), Nt.Wd.odd{i1}, g, {==}), Own9.seen.odd(Sl.Tree.named(j), Nt.Test.ctor{j}, i1), b => Own9.odd.count(j, r, i1, b),
    (%Equal.sym(Bool, Bool.and(b1, False{}), False{}, K.and.f(b1)) : {Nt.Test.run(Nt.Test.exact{j, r}, Sk.Seen(Sl.Tree.named(j), Nt.Wd.odd{i1}), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Own9.seen.odd(Sl.Tree.named(j), Nt.Test.exact{j, r}, i1)),
    Own9.Arm.code(pt, j, r, c, ea), Sn.Pt.code(pt, o), Sn.Pt.code(pt, d), p => q => z => LaQ0.out.same(own9, Sl.Arm.reach(Sl.Fields.of(Nt.Special.of(j))), o, d, b, j, r, Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt), n, Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Nt.Wd.odd{i1}, i1, Inl{{==}}, ea, eb, g, p, q),
    p => q => K.ff(Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Fields.step(pt, c, us), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Arm.code(pt, j, r, c, ea))), q), i2, i3)

def arm.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +big: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})), +ea: Nt.Exp, +b: Fl.Atom, +eb: {Sp.Pt.exp(pt, b) == ea : Nt.Exp}, +a: Sv.Ad, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: SeQ.Exp.holds(own9, ea, Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt)), +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, o, pt), i3: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(v, j, r, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Own9.Arm.ins(pt, b, j, r, c, o, d, ea))):
  match v:
    case Fl.Val.ctor{+i1, +us}: arm.view(own9, top9, gs, ag, Fl.Val.ctor{i1, us}, i1, x, fine, n, j, r, c, o, d, room, pt, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.nat{0n}: arm.view(own9, top9, gs, ag, Fl.Val.nat{0n}, Nt.Name.zero(), x, fine, n, j, r, c, o, d, room, pt, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.nat{1n+(+n1)}: arm.view(own9, top9, gs, ag, Fl.Val.nat{1n+n1}, Nt.Name.succ(), x, fine, n, j, r, c, o, d, room, pt, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.u32{U32{+w1}}: arm.view(own9, top9, gs, ag, Fl.Val.u32{U32{w1}}, Nt.Name.u32(), x, fine, n, j, r, c, o, d, room, pt, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.word{0n, +w1}: arm.view(own9, top9, gs, ag, Fl.Val.word{0n, w1}, Pg.Program.name.wnil(), x, fine, n, j, r, c, o, d, room, pt, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}: arm.view(own9, top9, gs, ag, Fl.Val.word{1n+n1, WCon{c1, w1}}, Pg.Program.name.wcon(), x, fine, n, j, r, c, o, d, room, pt, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.odd{+k1}: arm.odd(own9, top9, gs, k1, x, n, j, r, c, o, d, pt, ea, b, eb, g, i2, i3)
    case Fl.Val.lab{_}: Inl{Inl{{==}}}
    case Fl.Val.rfl{}: Inl{Inl{{==}}}
    case Fl.Val.opq{}: Inl{Inl{{==}}}
    case Fl.Val.tup{_, _, _}: Inl{Inl{{==}}}
    case Fl.Val.fun{_, _}: Inl{Inl{{==}}}
    case Fl.Val.exp{_, _}: Inl{Inl{{==}}}
    case Fl.Val.nil{}: Inl{Inl{{==}}}
    case Fl.Val.con{_, _}: Inl{Inl{{==}}}

def ends.or3(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +g: Sl.Gen, +i: Sl.Gen, +l: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  h: Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, Lg.run(n, f(Sn.Gen.code(g), Sn.Gen.code(i), Sn.Gen.code(l)), ls, s, fs))) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, Lg.run(n, Sn.Gen.code(Sl.Gen.or3(g, i, l, f)), ls, s, fs)):
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or3(g, i, l, f)), f(Sn.Gen.code(g), Sn.Gen.code(i), Sn.Gen.code(l)), Sn.code.or3(g, i, l, f)) : Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, Lg.run(n, _, ls, s, fs))
  h

def arm.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +big: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +a: Sv.Ad,
  given: StQ.Given(own9, pt, b, v, a), hold: Gc.And(SeQ.Exp.holds(own9, Sp.Pt.exp(pt, b), Re.Tree.of(v), Sp.Pt.ls(pt), Sp.Pt.h(pt)), Ss.T(Re.Val.is_good(v, Re.Place.value{}))), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, o, pt), i3: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(v, j, r, c, o, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sp.Pt.exp(pt, b)), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sp.Pt.exp(pt, b), Sp.Pt.n(pt), Sp.Pt.env(pt), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2))), Sn.Pt.code(pt, o), Sn.Pt.code(pt, d)))):
  match given hold:
    case Tuple{good, Tuple{g, hw}} Tuple{holds, _}:
      arm.use(own9, top9, gs, ag, v, x, fine, n, j, r, c, o, d, room, pt, at, big, SaQ0Tz.at.live(own9, top9, x, room, pt, at), SaQ0Tz.at.good(own9, top9, x, room, pt, at), Sp.Pt.exp(pt, b), b, {==}, a, good, holds, g, hw, ih, i2, i3)

def sim.arm(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, room), +big: SpQ0Tz.At(own9, top9, x, p, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, o, p), i3: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, p)) ->
  Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.arm{b, j, r, c, o, d}, p):
  +s = {Fl.State{Fl.Code.arm{b, j, r, c, o, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +ea = Sp.Pt.exp(p, b)
  ends.or3(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, Sp.Pt.n(p), Sp.Pt.env(p), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(p), n2)), Sl.Code.gen(o, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)), Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), ch, co, cm), Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    St9Q0Tz.with.any(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, {==}, v => Fl.Step.arm(v, j, r, c, o, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, Sp.Pt.n(p), Sp.Pt.env(p), env2 => n2 => Sl.Code.gen(c, env2, Sp.Pt.k(p), n2))), Sn.Gen.code(Sl.Code.gen(o, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p))), Sn.Pt.code(p, d))),
      Sn.any.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.arm(v, j, r, c, o, d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => +ev => given => arm.given(own9, top9, gs, ag, v, x, fine, n, b, j, r, c, o, d, room, p, at, big, a, given, SnQ0Tz.atom.holds(own9, top9, b, p, x, room, at, fits, v, ev), ih, i2, i3)))
