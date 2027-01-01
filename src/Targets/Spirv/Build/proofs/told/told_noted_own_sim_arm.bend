# own_sim_arm.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_open.bend as Op
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ../../../../../Compiler/Select/proofs/own/sim_arm.bend as Me0
import ../../../../../Program/impl.bend as Pg
import ../../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv

def loads.at(+own9: Ow.Own, +top9: Tp.Top, r: Nat, us: Fl.Val, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, pt, room), +l: Nat, +i: Nat, +w: Nt.Wd, +t: Nt.Cell, +d1: Bool, +vs: Fl.Val, +g: {Nt.Wds.get(Sp.Pt.ls(pt), l) == Some{w} : Maybe<&2, Nt.Wd>},
  +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Gc.Tree.cell{t, d1, Re.Val.tree(vs, True{})}, w), +drop: {Me9.Val.drop(vs, i) == us : Fl.Val}, len: {Fl.Val.length(us) == r : Nat}, +gu: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{}))) ->
  SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), us), Sp.Pt.fs(pt)}, room):
  match r:
    case 0n:
      Fv.val.list_elim(us, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => SpQ0Tz.At(own9, top9, x, pt, room) -> {Fl.Val.length(z) == 0n : Nat} -> SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}, room),
        gu, {==},
        _ => at0 => _ => (%Equal.sym(Fl.Val, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.e(pt), Op.append.nil(Sp.Pt.e(pt), ge)) : SpQ0Tz.At(own9, top9, x, Sp.Pt{Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), _, Sp.Pt.fs(pt)}, room); at0),
        a1 => b1 => _ => _ => l0 => K.zero.succ(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{a1, b1}), Sp.Pt.fs(pt)}, room), Fl.Val.length(b1), Equal.sym(Nat, 1n+Fl.Val.length(b1), 0n, l0)))(at, len)
    case 1n+(+r1):
      Fv.val.list_elim(us, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => SpQ0Tz.At(own9, top9, x, pt, room) -> @+dr0: {Me9.Val.drop(vs, i) == z : Fl.Val} -> {Fl.Val.length(z) == 1n+r1 : Nat} -> SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}, room),
        gu, {==},
        _ => _ => _ => l0 => K.zero.succ(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.fs(pt)}, room), r1, l0),
        a1 => b1 => g0 => at0 => dr0 => l0 => (%Op.append.snoc(Sp.Pt.e(pt), a1, b1) : SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), _, Sp.Pt.fs(pt)}, room);
          loads.at(own9, top9, r1, b1, x, room, Sp.Pt{Sl.Env.snoc(Sp.Pt.env(pt), Nt.Exp.load{Nt.Exp.loc{l}, i}), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.snoc(Sp.Pt.e(pt), a1), Sp.Pt.fs(pt)},
            SpQ0Tz.at.value(own9, top9, x, room, pt, at0, Nt.Exp.load{Nt.Exp.loc{l}, i}, a1, (w, (t, (d1, (Re.Val.tree(vs, True{}), (g, (solid, (holds, Me9.tree.at(vs, i, a1, Me9.drop.at(vs, i, a1, b1, dr0))))))))), K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0))),
            l, 1n+i, w, t, d1, vs, g, solid, holds, Me9.drop.next(vs, i, a1, b1, dr0), K.succ.inj(Fl.Val.length(b1), r1, l0), K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0),
            Sp.good.snoc(Sp.Pt.e(pt), a1, ge, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0))))))(at, drop, len)

def loads.none(+own9: Ow.Own, +top9: Tp.Top, r: Nat, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, pt, room), +l: Nat, len: {0n == r : Nat}, ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{}))) ->
  SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.fs(pt)}, room):
  match r:
    case 0n:
      %Equal.sym(Fl.Val, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.e(pt), Op.append.nil(Sp.Pt.e(pt), ge)) : SpQ0Tz.At(own9, top9, x, Sp.Pt{Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), _, Sp.Pt.fs(pt)}, room)
      at
    case 1n+(+r1):
      K.zero.succ(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.fs(pt)}, room), r1, len)

def arm.loads(+own9: Ow.Own, +top9: Tp.Top, v: Fl.Val, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, pt, room), +r: Nat, +j: List<&2, Word(8n)>, +l: Nat, +a: Nat, +ua: Bool, +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>},
  +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.cell(v, a, ua)), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Me9.Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})),
  +es: {Sl.Fields.of(Nt.Special.of(j)) == Sl.Fields.load{} : Sl.Fields}) -> SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(v)), Sp.Pt.fs(pt)}, room):
  match v:
    case Fl.Val.ctor{+i1, +vs}:
      Fv.val.list_elim(vs, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => SpQ0Tz.At(own9, top9, x, pt, room) -> @+n0: {Me9.Val.kind(Fl.Val.ctor{i1, z}) == Sl.Tree.none{} : Sl.Tree} -> @+g0: {Nt.State.exp(SpQ.Pt.state(own9, pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)} : Maybe<&2, Nt.Wd>} -> @+hl0: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{i1, z}), Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)) -> {Fl.Val.length(z) == r : Nat} -> SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}, room),
        Sg.view.good(Fl.Val.ctor{i1, vs}, good), {==},
        _ => at0 => _ => _ => _ => l0 => loads.none(own9, top9, r, x, room, pt, at0, l, l0, ge),
        a1 => b1 => gd0 => at0 => n0 => g0 => hl0 => l0 => loads.at(own9, top9, r, Fl.Val.con{a1, b1}, x, room, pt, at0, l, 0n, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), Fl.Val.con{a1, b1},
          Me0.loc.get(own9, Sp.Pt.h(pt), l, Sp.Pt.ls(pt), Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), g0), Me9.solid.of(i1, 1n+Fl.Val.length(b1), n0), hl0, {==}, l0, gd0, ge))(at, no, g, holds, len)
    case Fl.Val.nat{0n}: Me9.no.load(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.nat{0n})), Sp.Pt.fs(pt)}, room), Nt.Name.zero(), j, label, es, {==})
    case Fl.Val.nat{1n+(+n1)}: Me9.no.load(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.nat{1n+n1})), Sp.Pt.fs(pt)}, room), Nt.Name.succ(), j, label, es, {==})
    case Fl.Val.u32{U32{+w1}}: Me9.no.load(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.u32{U32{w1}})), Sp.Pt.fs(pt)}, room), Nt.Name.u32(), j, label, es, {==})
    case Fl.Val.word{0n, +w1}: Me9.no.load(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.word{0n, w1})), Sp.Pt.fs(pt)}, room), Pg.Program.name.wnil(), j, label, es, {==})
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}: Me9.no.load(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.word{1n+n1, WCon{c1, w1}})), Sp.Pt.fs(pt)}, room), Pg.Program.name.wcon(), j, label, es, {==})
    case Fl.Val.lab{+k1}: K.ff(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.lab{k1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.rfl{}: K.ff(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.rfl{})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.opq{}: K.ff(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.opq{})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.tup{+q1, +a1, +b1}: K.ff(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.tup{q1, a1, b1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.odd{+k1}: K.ff(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.odd{k1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.fun{+f1, +vs1}: K.ff(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.fun{f1, vs1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.exp{+f1, +vs1}: K.ff(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.exp{f1, vs1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.nil{}: K.ff(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.nil{})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.con{+a1, +b1}: K.ff(SpQ0Tz.At(own9, top9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.con{a1, b1})), Sp.Pt.fs(pt)}, room), label)
