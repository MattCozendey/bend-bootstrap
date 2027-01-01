# sim_arm.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/own/sim_arm.bend as MeTz
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ./told_own_sim_env.bend as SeQTz
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ

def field.has(+own9: Ow.Own, v: Fl.Val, i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +ua: Bool, +u: Fl.Val, +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.cell(v, a, ua)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) ->
  Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(v, a, ua), i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))):
  match v i:
    case Fl.Val.ctor{+i1, +vs} +i0:
      Fv.val.at.m(12n, Fl.Val, vs, z => Fl.Val.at(z, i0), u,
        z => @+n0: {Me9.Val.kind(Fl.Val.ctor{i1, z}) == Sl.Tree.none{} : Sl.Tree} -> @+g0: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)} : Maybe<&2, Nt.Wd>} -> @+hl0: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{i1, z}), Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)) -> Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))),
        at, {==},
        a1 => b1 => at0 => n0 => g0 => hl0 => MeTz.cell.has(own9, h, ls, e, i0, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), a, ua, u, g0,
          ShQTz.load(own9, x, fine, h, live, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Me9.solid.of(i1, 1n+Fl.Val.length(b1), n0), Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), Re.Val.tree(Fl.Val.con{a1, b1}, True{}), Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), hl0, i0, Re.Tree.of(u), Me9.tree.at(Fl.Val.con{a1, b1}, i0, u, at0), Sp.tree.value(u), e, ls, g0)))(no, g, holds)
    case Fl.Val.nat{0n} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.nat{0n}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nat{1n+(+n1)} 0n: MeTz.part.has(own9, h, Nt.Wd.nat{1n+n1}, 0n, Fl.Val.nat{n1}, u, {==}, {==}, Sg.fits.less(n1, 1n+n1, Sg.le.one(n1), good), K.some.inj(Fl.Val, Fl.Val.nat{n1}, u, at))
    case Fl.Val.nat{1n+(+n1)} 1n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.nat{1n+n1}, a, ua), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.u32{U32{+w1}} 0n: MeTz.part.has(own9, h, Nt.Wd.u32{w1}, 0n, Fl.Val.word{Nu.n32(), w1}, u, {==}, {==}, {==}, K.some.inj(Fl.Val, Fl.Val.word{Nu.n32(), w1}, u, at))
    case Fl.Val.u32{U32{+w1}} 1n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.u32{U32{w1}}, a, ua), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{0n, +w1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.word{0n, w1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 0n: MeTz.part.has(own9, h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 0n, Fl.Val.bool(c1), u, {==}, {==}, Me9.bool.flat(c1), K.some.inj(Fl.Val, Fl.Val.bool(c1), u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 1n: MeTz.part.has(own9, h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 1n, Fl.Val.word{n1, w1}, u, {==}, {==}, Sg.le.pred(n1, Nu.n32(), good), K.some.inj(Fl.Val, Fl.Val.word{n1, w1}, u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 2n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.word{1n+n1, WCon{c1, w1}}, a, ua), 2n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.lab{+k1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.lab{k1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.rfl{} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.rfl{}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.opq{} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.opq{}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.tup{q1, a1, b1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.odd{+k1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.odd{k1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.fun{+f1, +vs1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.fun{f1, vs1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.exp{+f1, +vs1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.exp{f1, vs1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nil{} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.nil{}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.con{+a1, +b1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.con{a1, b1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)

def field.at(+own9: Ow.Own, +v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +ua: Bool, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)),
  +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.cell(v, a, ua)),
  label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) -> MeTz.Field(own9, h, ls, e, j, i, u):
  +w = Sv.Val.cell(v, a, ua)
  MeTz.field.give(own9, h, ls, e, j, i, u, w,
    MeTz.field.run(own9, h, ls, e, j, i, w, g, (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nt.Wd.label(w), Sv.View.label(Fl.Val.view(v)), Sv.word.label(v, a, ua, term)) : Ss.T(Nt.Label.is(_, j)); label),
      (%Equal.sym(Nat, Nt.Wd.count(w), Sv.View.count(Fl.Val.view(v)), Sv.word.count(v, a, ua, term)) : Ss.T(Nat.is_lt(i, _));
       %Equal.sym(Nat, Sv.View.count(Fl.Val.view(v)), Fl.Val.length(Me9.Val.fields(v)), Me9.count.fields(Fl.Val.view(v))) : Ss.T(Nat.is_lt(i, _)); Me9.at.lt(Me9.Val.fields(v), i, u, at))),
    field.has(own9, v, i, x, fine, h, live, ls, e, a, ua, u, no, good, g, holds, at))

def field.by(+own9: Ow.Own, +v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}, r: Hp.Ex(Sv.Ad, a => StQ.Has(own9, h, ls, e, v, a))) -> MeTz.Field(own9, h, ls, e, j, i, u):
  match r:
    case Tuple{+a, Tuple{g, holds}}:
      field.at(own9, v, i, x, fine, h, live, ls, e, Sv.Ad.a(a), Sv.Ad.u(a), j, u, term, no, good, (%Me9.val.cell(v, a, no) : {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%Me9.val.cell(v, a, no) : SsQ.Here.holds(own9, h, Re.Tree.of(v), _); holds), label, at)

def field.of(+own9: Ow.Own, +v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  holds: SeQ.Exp.holds(own9, e, Re.Tree.of(v), ls, h), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) -> MeTz.Field(own9, h, ls, e, j, i, u):
  field.by(own9, v, i, x, fine, h, live, ls, e, j, u, term, no, good, label, at, StQ.has.of(own9, h, ls, e, v, SeQTz.exp.eval(own9, e, x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds)))
