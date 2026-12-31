# sim_arm.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_arm.bend as Me9
import ./sim_heap.bend as ShQ
import ../../impl.bend as Sl
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Flow/proofs/view.bend as Fv
import ../../../../Shared/proofs/nums.bend as Nu
import ../sim_pt.bend as Sp
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_val.bend as Sv
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../sim_good.bend as Sg
import ./sim_pt.bend as SpQ
import ../sim_open.bend as Op
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../sim_test.bend as St
import ./sim_env.bend as SeQ
import ../sim_env.bend as Se
import ../../../../Program/impl.bend as Pg
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ
import ./sim_open.bend as OpQ

def field.has(v: Fl.Val, i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +ua: Bool, +u: Fl.Val, +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.cell(v, a, ua)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) ->
  Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(v, a, ua), i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))):
  match v i:
    case Fl.Val.ctor{+i1, +vs} +i0:
      Fv.val.at.m(12n, Fl.Val, vs, z => Fl.Val.at(z, i0), u,
        z => @+n0: {Me9.Val.kind(Fl.Val.ctor{i1, z}) == Sl.Tree.none{} : Sl.Tree} -> @+g0: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)} : Maybe<&2, Nt.Wd>} -> @+hl0: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{i1, z}), Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)) -> Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))),
        at, {==},
        a1 => b1 => at0 => n0 => g0 => hl0 => Me9.cell.has(h, ls, e, i0, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), a, ua, u, g0,
          ShQ.load(x, fine, h, live, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Me9.solid.of(i1, 1n+Fl.Val.length(b1), n0), Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), Re.Val.tree(Fl.Val.con{a1, b1}, True{}), Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), hl0, i0, Re.Tree.of(u), Me9.tree.at(Fl.Val.con{a1, b1}, i0, u, at0), Sp.tree.value(u), e, ls, g0)))(no, g, holds)
    case Fl.Val.nat{0n} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.nat{0n}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nat{1n+(+n1)} 0n: Me9.part.has(h, Nt.Wd.nat{1n+n1}, 0n, Fl.Val.nat{n1}, u, {==}, {==}, Sg.fits.less(n1, 1n+n1, Sg.le.one(n1), good), K.some.inj(Fl.Val, Fl.Val.nat{n1}, u, at))
    case Fl.Val.nat{1n+(+n1)} 1n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.nat{1n+n1}, a, ua), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.u32{U32{+w1}} 0n: Me9.part.has(h, Nt.Wd.u32{w1}, 0n, Fl.Val.word{Nu.n32(), w1}, u, {==}, {==}, {==}, K.some.inj(Fl.Val, Fl.Val.word{Nu.n32(), w1}, u, at))
    case Fl.Val.u32{U32{+w1}} 1n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.u32{U32{w1}}, a, ua), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{0n, +w1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.word{0n, w1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 0n: Me9.part.has(h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 0n, Fl.Val.bool(c1), u, {==}, {==}, Me9.bool.flat(c1), K.some.inj(Fl.Val, Fl.Val.bool(c1), u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 1n: Me9.part.has(h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 1n, Fl.Val.word{n1, w1}, u, {==}, {==}, Sg.le.pred(n1, Nu.n32(), good), K.some.inj(Fl.Val, Fl.Val.word{n1, w1}, u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 2n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.word{1n+n1, WCon{c1, w1}}, a, ua), 2n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.lab{+k1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.lab{k1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.rfl{} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.rfl{}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.opq{} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.opq{}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.tup{q1, a1, b1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.odd{+k1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.odd{k1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.fun{+f1, +vs1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.fun{f1, vs1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.exp{+f1, +vs1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.exp{f1, vs1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nil{} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.nil{}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.con{+a1, +b1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.con{a1, b1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)

def field.at(+v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +ua: Bool, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)),
  +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.cell(v, a, ua)),
  label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) -> Me9.Field(h, ls, e, j, i, u):
  +w = Sv.Val.cell(v, a, ua)
  Me9.field.give(h, ls, e, j, i, u, w,
    Me9.field.run(h, ls, e, j, i, w, g, (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nt.Wd.label(w), Sv.View.label(Fl.Val.view(v)), Sv.word.label(v, a, ua, term)) : Ss.T(Nt.Label.is(_, j)); label),
      (%Equal.sym(Nat, Nt.Wd.count(w), Sv.View.count(Fl.Val.view(v)), Sv.word.count(v, a, ua, term)) : Ss.T(Nat.is_lt(i, _));
       %Equal.sym(Nat, Sv.View.count(Fl.Val.view(v)), Fl.Val.length(Me9.Val.fields(v)), Me9.count.fields(Fl.Val.view(v))) : Ss.T(Nat.is_lt(i, _)); Me9.at.lt(Me9.Val.fields(v), i, u, at))),
    field.has(v, i, x, fine, h, live, ls, e, a, ua, u, no, good, g, holds, at))

def loads.at(r: Nat, us: Fl.Val, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, at: SpQ.At(x, pt, room), +l: Nat, +i: Nat, +w: Nt.Wd, +t: Nt.Cell, +d1: Bool, +vs: Fl.Val, +g: {Nt.Wds.get(Sp.Pt.ls(pt), l) == Some{w} : Maybe<&2, Nt.Wd>},
  +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Gc.Tree.cell{t, d1, Re.Val.tree(vs, True{})}, w), +drop: {Me9.Val.drop(vs, i) == us : Fl.Val}, len: {Fl.Val.length(us) == r : Nat}, +gu: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{}))) ->
  SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), us), Sp.Pt.fs(pt)}, room):
  match r:
    case 0n:
      Fv.val.list_elim(us, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => SpQ.At(x, pt, room) -> {Fl.Val.length(z) == 0n : Nat} -> SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}, room),
        gu, {==},
        _ => at0 => _ => (%Equal.sym(Fl.Val, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.e(pt), Op.append.nil(Sp.Pt.e(pt), ge)) : SpQ.At(x, Sp.Pt{Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), _, Sp.Pt.fs(pt)}, room); at0),
        a1 => b1 => _ => _ => l0 => K.zero.succ(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{a1, b1}), Sp.Pt.fs(pt)}, room), Fl.Val.length(b1), Equal.sym(Nat, 1n+Fl.Val.length(b1), 0n, l0)))(at, len)
    case 1n+(+r1):
      Fv.val.list_elim(us, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => SpQ.At(x, pt, room) -> @+dr0: {Me9.Val.drop(vs, i) == z : Fl.Val} -> {Fl.Val.length(z) == 1n+r1 : Nat} -> SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}, room),
        gu, {==},
        _ => _ => _ => l0 => K.zero.succ(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.fs(pt)}, room), r1, l0),
        a1 => b1 => g0 => at0 => dr0 => l0 => (%Op.append.snoc(Sp.Pt.e(pt), a1, b1) : SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), _, Sp.Pt.fs(pt)}, room);
          loads.at(r1, b1, x, room, Sp.Pt{Sl.Env.snoc(Sp.Pt.env(pt), Nt.Exp.load{Nt.Exp.loc{l}, i}), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.snoc(Sp.Pt.e(pt), a1), Sp.Pt.fs(pt)},
            SpQ.at.value(x, room, pt, at0, Nt.Exp.load{Nt.Exp.loc{l}, i}, a1, (w, (t, (d1, (Re.Val.tree(vs, True{}), (g, (solid, (holds, Me9.tree.at(vs, i, a1, Me9.drop.at(vs, i, a1, b1, dr0))))))))), K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0))),
            l, 1n+i, w, t, d1, vs, g, solid, holds, Me9.drop.next(vs, i, a1, b1, dr0), K.succ.inj(Fl.Val.length(b1), r1, l0), K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0),
            Sp.good.snoc(Sp.Pt.e(pt), a1, ge, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0))))))(at, drop, len)

def field.by(+v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}, r: Hp.Ex(Sv.Ad, a => St.Has(h, ls, e, v, a))) -> Me9.Field(h, ls, e, j, i, u):
  match r:
    case Tuple{+a, Tuple{g, holds}}:
      field.at(v, i, x, fine, h, live, ls, e, Sv.Ad.a(a), Sv.Ad.u(a), j, u, term, no, good, (%Me9.val.cell(v, a, no) : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%Me9.val.cell(v, a, no) : Ss.Here.holds(h, Re.Tree.of(v), _); holds), label, at)

def field.of(+v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  holds: Se.Exp.holds(e, Re.Tree.of(v), ls, h), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) -> Me9.Field(h, ls, e, j, i, u):
  field.by(v, i, x, fine, h, live, ls, e, j, u, term, no, good, label, at, St.has.of(h, ls, e, v, SeQ.exp.eval(e, x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds)))

def loads.none(r: Nat, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, at: SpQ.At(x, pt, room), +l: Nat, len: {0n == r : Nat}, ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{}))) ->
  SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.fs(pt)}, room):
  match r:
    case 0n:
      %Equal.sym(Fl.Val, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.e(pt), Op.append.nil(Sp.Pt.e(pt), ge)) : SpQ.At(x, Sp.Pt{Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), _, Sp.Pt.fs(pt)}, room)
      at
    case 1n+(+r1):
      K.zero.succ(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.fs(pt)}, room), r1, len)

def arm.loads(v: Fl.Val, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, at: SpQ.At(x, pt, room), +r: Nat, +j: List<&2, Word(8n)>, +l: Nat, +a: Nat, +ua: Bool, +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.cell(v, a, ua)), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Me9.Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})),
  +es: {Sl.Fields.of(Nt.Special.of(j)) == Sl.Fields.load{} : Sl.Fields}) -> SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(v)), Sp.Pt.fs(pt)}, room):
  match v:
    case Fl.Val.ctor{+i1, +vs}:
      Fv.val.list_elim(vs, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => SpQ.At(x, pt, room) -> @+n0: {Me9.Val.kind(Fl.Val.ctor{i1, z}) == Sl.Tree.none{} : Sl.Tree} -> @+g0: {Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)} : Maybe<&2, Nt.Wd>} -> @+hl0: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{i1, z}), Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)) -> {Fl.Val.length(z) == r : Nat} -> SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}, room),
        Sg.view.good(Fl.Val.ctor{i1, vs}, good), {==},
        _ => at0 => _ => _ => _ => l0 => loads.none(r, x, room, pt, at0, l, l0, ge),
        a1 => b1 => gd0 => at0 => n0 => g0 => hl0 => l0 => loads.at(r, Fl.Val.con{a1, b1}, x, room, pt, at0, l, 0n, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), Fl.Val.con{a1, b1},
          Me9.loc.get(Sp.Pt.h(pt), l, Sp.Pt.ls(pt), Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), g0), Me9.solid.of(i1, 1n+Fl.Val.length(b1), n0), hl0, {==}, l0, gd0, ge))(at, no, g, holds, len)
    case Fl.Val.nat{0n}: Me9.no.load(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.nat{0n})), Sp.Pt.fs(pt)}, room), Nt.Name.zero(), j, label, es, {==})
    case Fl.Val.nat{1n+(+n1)}: Me9.no.load(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.nat{1n+n1})), Sp.Pt.fs(pt)}, room), Nt.Name.succ(), j, label, es, {==})
    case Fl.Val.u32{U32{+w1}}: Me9.no.load(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.u32{U32{w1}})), Sp.Pt.fs(pt)}, room), Nt.Name.u32(), j, label, es, {==})
    case Fl.Val.word{0n, +w1}: Me9.no.load(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.word{0n, w1})), Sp.Pt.fs(pt)}, room), Pg.Program.name.wnil(), j, label, es, {==})
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}: Me9.no.load(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.word{1n+n1, WCon{c1, w1}})), Sp.Pt.fs(pt)}, room), Pg.Program.name.wcon(), j, label, es, {==})
    case Fl.Val.lab{+k1}: K.ff(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.lab{k1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.rfl{}: K.ff(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.rfl{})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.opq{}: K.ff(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.opq{})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.tup{+q1, +a1, +b1}: K.ff(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.tup{q1, a1, b1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.odd{+k1}: K.ff(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.odd{k1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.fun{+f1, +vs1}: K.ff(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.fun{f1, vs1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.exp{+f1, +vs1}: K.ff(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.exp{f1, vs1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.nil{}: K.ff(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.nil{})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.con{+a1, +b1}: K.ff(SpQ.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.con{a1, b1})), Sp.Pt.fs(pt)}, room), label)
