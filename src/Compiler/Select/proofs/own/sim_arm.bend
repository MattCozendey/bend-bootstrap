# sim_arm.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_env.bend as SeQ
import ../../../Flow/impl.bend as Fl
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_spec.bend as SsQ
import ../sim_arm.bend as Me9
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./sim_pt.bend as SpQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../impl.bend as Sl
import ./sim_heap.bend as ShQ
import ../../../Flow/proofs/view.bend as Fv
import ../../../../Shared/proofs/nums.bend as Nu
import ../sim_good.bend as Sg
import ../sim_pt.bend as Sp
import ../sim_val.bend as Sv
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../sim_open.bend as Op
import ./sim_test.bend as StQ
import ../../../../Program/impl.bend as Pg
import ./sim_seen.bend as SkQ
import ../../../Names/proof.bend as Np
import ../../../../Shared/shared.bend as Sd
import ../sim_seen.bend as Sk
import ../sim_end.bend as Sn
import ./sim_val.bend as SvQ
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ
import ./sim_open.bend as OpQ

def Field(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +u: Fl.Val) -> Data:
  SeQ.Evals(own9, Nt.Exp.field{j, e, i}, Re.Tree.of(u), ls, h)

def field.run(+own9: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, l: Ss.T(Nt.Label.is(Nt.Wd.label(w), j)), c: Ss.T(Nat.is_lt(i, Nt.Wd.count(w)))) ->
  {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.field{j, e, i}, ls) == Me9.Field.of(h, w, i) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, ms, r, g0), e, ls), Some{w}, g) : {Nt.Exp.field.run(ms, Hp.Eng.pages(g0), j, _, i) == Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Bool, Nt.Label.is(Nt.Wd.label(w), j) && Nat.is_lt(i, Nt.Wd.count(w)), True{}, K.and.i(Nt.Label.is(Nt.Wd.label(w), j), Nat.is_lt(i, Nt.Wd.count(w)), l, c)) :
        {Nt.Exp.field.if(_, ms, Hp.Eng.pages(g0), w, i) == Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i) : Maybe<&2, Nt.Wd>}
      {==}

def field.load(+own9: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +i: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +ub: Bool, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Nt.Wd.ptr{t, d, a, ub}} : Maybe<&2, Nt.Wd>}) ->
  {Me9.Field.of(h, Nt.Wd.ptr{t, d, a, ub}, i) == Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{e, i}, ls) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, ms, r, g0), e, ls), Some{Nt.Wd.ptr{t, d, a, ub}}, g) :
        {Me9.Field.of(Ss.Here{ms, r, g0, new, old}, Nt.Wd.ptr{t, d, a, ub}, i) == Nt.Exp.load.run(ms, Hp.Eng.pages(g0), _, i) : Maybe<&2, Nt.Wd>}
      {==}

def part.has(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +i: Nat, +o: Fl.Val, +u: Fl.Val, e: {Nt.Wd.part(w, i) == Some{Sl.Wd.of(o)} : Maybe<&2, Nt.Wd>}, s: {Me9.Is.cell(w) == False{} : Bool}, flat: Ss.T(Fl.Val.is_flat(o)), q: {o == u : Fl.Val}) -> Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))):
  %q : Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(_), y)))
  (Sl.Wd.of(o), (Me9.part.eq(h, w, i, Sl.Wd.of(o), e, s), SpQ.flat.holds(own9, o, h, flat)))

def cell.has(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +i: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +ub: Bool, +u: Fl.Val, +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Nt.Wd.ptr{t, d, a, ub}} : Maybe<&2, Nt.Wd>},
  r: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{e, i}, ls) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y)))) -> Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Nt.Wd.ptr{t, d, a, ub}, i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))):
  match r:
    case Tuple{+y, Tuple{b, holds}}:
      (y, (Equal.trans(Maybe<&2, Nt.Wd>, Me9.Field.of(h, Nt.Wd.ptr{t, d, a, ub}, i), Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{e, i}, ls), Some{y}, field.load(own9, h, ls, e, i, t, d, a, ub, g), b), holds))

def field.has(+own9: Ow.Own, v: Fl.Val, i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +ua: Bool, +u: Fl.Val, +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.cell(v, a, ua)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) ->
  Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(v, a, ua), i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))):
  match v i:
    case Fl.Val.ctor{+i1, +vs} +i0:
      Fv.val.at.m(12n, Fl.Val, vs, z => Fl.Val.at(z, i0), u,
        z => @+n0: {Me9.Val.kind(Fl.Val.ctor{i1, z}) == Sl.Tree.none{} : Sl.Tree} -> @+g0: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)} : Maybe<&2, Nt.Wd>} -> @+hl0: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{i1, z}), Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)) -> Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))),
        at, {==},
        a1 => b1 => at0 => n0 => g0 => hl0 => cell.has(own9, h, ls, e, i0, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), a, ua, u, g0,
          ShQ.load(own9, x, fine, h, live, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Me9.solid.of(i1, 1n+Fl.Val.length(b1), n0), Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), Re.Val.tree(Fl.Val.con{a1, b1}, True{}), Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), hl0, i0, Re.Tree.of(u), Me9.tree.at(Fl.Val.con{a1, b1}, i0, u, at0), Sp.tree.value(u), e, ls, g0)))(no, g, holds)
    case Fl.Val.nat{0n} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.nat{0n}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nat{1n+(+n1)} 0n: part.has(own9, h, Nt.Wd.nat{1n+n1}, 0n, Fl.Val.nat{n1}, u, {==}, {==}, Sg.fits.less(n1, 1n+n1, Sg.le.one(n1), good), K.some.inj(Fl.Val, Fl.Val.nat{n1}, u, at))
    case Fl.Val.nat{1n+(+n1)} 1n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.nat{1n+n1}, a, ua), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.u32{U32{+w1}} 0n: part.has(own9, h, Nt.Wd.u32{w1}, 0n, Fl.Val.word{Nu.n32(), w1}, u, {==}, {==}, {==}, K.some.inj(Fl.Val, Fl.Val.word{Nu.n32(), w1}, u, at))
    case Fl.Val.u32{U32{+w1}} 1n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.u32{U32{w1}}, a, ua), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{0n, +w1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, Sv.Val.cell(Fl.Val.word{0n, w1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 0n: part.has(own9, h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 0n, Fl.Val.bool(c1), u, {==}, {==}, Me9.bool.flat(c1), K.some.inj(Fl.Val, Fl.Val.bool(c1), u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 1n: part.has(own9, h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 1n, Fl.Val.word{n1, w1}, u, {==}, {==}, Sg.le.pred(n1, Nu.n32(), good), K.some.inj(Fl.Val, Fl.Val.word{n1, w1}, u, at))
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

def field.give(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +u: Fl.Val, +w: Nt.Wd, q: {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.field{j, e, i}, ls) == Me9.Field.of(h, w, i) : Maybe<&2, Nt.Wd>}, r: Hp.Ex(Nt.Wd, y => Gc.And({Me9.Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y)))) ->
  Field(own9, h, ls, e, j, i, u):
  match r:
    case Tuple{+y, Tuple{b, holds}}:
      (y, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.field{j, e, i}, ls), Me9.Field.of(h, w, i), Some{y}, q, b), holds))

def field.at(+own9: Ow.Own, +v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +ua: Bool, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)),
  +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.cell(v, a, ua)),
  label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) -> Field(own9, h, ls, e, j, i, u):
  +w = Sv.Val.cell(v, a, ua)
  field.give(own9, h, ls, e, j, i, u, w,
    field.run(own9, h, ls, e, j, i, w, g, (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nt.Wd.label(w), Sv.View.label(Fl.Val.view(v)), Sv.word.label(v, a, ua, term)) : Ss.T(Nt.Label.is(_, j)); label),
      (%Equal.sym(Nat, Nt.Wd.count(w), Sv.View.count(Fl.Val.view(v)), Sv.word.count(v, a, ua, term)) : Ss.T(Nat.is_lt(i, _));
       %Equal.sym(Nat, Sv.View.count(Fl.Val.view(v)), Fl.Val.length(Me9.Val.fields(v)), Me9.count.fields(Fl.Val.view(v))) : Ss.T(Nat.is_lt(i, _)); Me9.at.lt(Me9.Val.fields(v), i, u, at))),
    field.has(own9, v, i, x, fine, h, live, ls, e, a, ua, u, no, good, g, holds, at))

def loads.at(+own9: Ow.Own, r: Nat, us: Fl.Val, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, at: SpQ.At(own9, x, pt, room), +l: Nat, +i: Nat, +w: Nt.Wd, +t: Nt.Cell, +d1: Bool, +vs: Fl.Val, +g: {Nt.Wds.get(Sp.Pt.ls(pt), l) == Some{w} : Maybe<&2, Nt.Wd>},
  +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Gc.Tree.cell{t, d1, Re.Val.tree(vs, True{})}, w), +drop: {Me9.Val.drop(vs, i) == us : Fl.Val}, len: {Fl.Val.length(us) == r : Nat}, +gu: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{}))) ->
  SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), us), Sp.Pt.fs(pt)}, room):
  match r:
    case 0n:
      Fv.val.list_elim(us, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => SpQ.At(own9, x, pt, room) -> {Fl.Val.length(z) == 0n : Nat} -> SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}, room),
        gu, {==},
        _ => at0 => _ => (%Equal.sym(Fl.Val, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.e(pt), Op.append.nil(Sp.Pt.e(pt), ge)) : SpQ.At(own9, x, Sp.Pt{Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), _, Sp.Pt.fs(pt)}, room); at0),
        a1 => b1 => _ => _ => l0 => K.zero.succ(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.con{a1, b1}), Sp.Pt.fs(pt)}, room), Fl.Val.length(b1), Equal.sym(Nat, 1n+Fl.Val.length(b1), 0n, l0)))(at, len)
    case 1n+(+r1):
      Fv.val.list_elim(us, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => SpQ.At(own9, x, pt, room) -> @+dr0: {Me9.Val.drop(vs, i) == z : Fl.Val} -> {Fl.Val.length(z) == 1n+r1 : Nat} -> SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}, room),
        gu, {==},
        _ => _ => _ => l0 => K.zero.succ(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.fs(pt)}, room), r1, l0),
        a1 => b1 => g0 => at0 => dr0 => l0 => (%Op.append.snoc(Sp.Pt.e(pt), a1, b1) : SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), _, Sp.Pt.fs(pt)}, room);
          loads.at(own9, r1, b1, x, room, Sp.Pt{Sl.Env.snoc(Sp.Pt.env(pt), Nt.Exp.load{Nt.Exp.loc{l}, i}), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.snoc(Sp.Pt.e(pt), a1), Sp.Pt.fs(pt)},
            SpQ.at.value(own9, x, room, pt, at0, Nt.Exp.load{Nt.Exp.loc{l}, i}, a1, (w, (t, (d1, (Re.Val.tree(vs, True{}), (g, (solid, (holds, Me9.tree.at(vs, i, a1, Me9.drop.at(vs, i, a1, b1, dr0))))))))), K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0))),
            l, 1n+i, w, t, d1, vs, g, solid, holds, Me9.drop.next(vs, i, a1, b1, dr0), K.succ.inj(Fl.Val.length(b1), r1, l0), K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0),
            Sp.good.snoc(Sp.Pt.e(pt), a1, ge, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), g0))))))(at, drop, len)

def field.by(+own9: Ow.Own, +v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}, r: Hp.Ex(Sv.Ad, a => StQ.Has(own9, h, ls, e, v, a))) -> Field(own9, h, ls, e, j, i, u):
  match r:
    case Tuple{+a, Tuple{g, holds}}:
      field.at(own9, v, i, x, fine, h, live, ls, e, Sv.Ad.a(a), Sv.Ad.u(a), j, u, term, no, good, (%Me9.val.cell(v, a, no) : {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%Me9.val.cell(v, a, no) : SsQ.Here.holds(own9, h, Re.Tree.of(v), _); holds), label, at)

def field.of(+own9: Ow.Own, +v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  holds: SeQ.Exp.holds(own9, e, Re.Tree.of(v), ls, h), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) -> Field(own9, h, ls, e, j, i, u):
  field.by(own9, v, i, x, fine, h, live, ls, e, j, u, term, no, good, label, at, StQ.has.of(own9, h, ls, e, v, SeQ.exp.eval(own9, e, x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds)))

def loc.get(+own9: Ow.Own, h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}: g

def loads.none(+own9: Ow.Own, r: Nat, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, at: SpQ.At(own9, x, pt, room), +l: Nat, len: {0n == r : Nat}, ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{}))) ->
  SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.fs(pt)}, room):
  match r:
    case 0n:
      %Equal.sym(Fl.Val, Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.e(pt), Op.append.nil(Sp.Pt.e(pt), ge)) : SpQ.At(own9, x, Sp.Pt{Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), _, Sp.Pt.fs(pt)}, room)
      at
    case 1n+(+r1):
      K.zero.succ(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Fl.Val.nil{}), Sp.Pt.fs(pt)}, room), r1, len)

def arm.loads(+own9: Ow.Own, v: Fl.Val, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, at: SpQ.At(own9, x, pt, room), +r: Nat, +j: List<&2, Word(8n)>, +l: Nat, +a: Nat, +ua: Bool, +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>},
  +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.cell(v, a, ua)), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Me9.Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})),
  +es: {Sl.Fields.of(Nt.Special.of(j)) == Sl.Fields.load{} : Sl.Fields}) -> SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(v)), Sp.Pt.fs(pt)}, room):
  match v:
    case Fl.Val.ctor{+i1, +vs}:
      Fv.val.list_elim(vs, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => SpQ.At(own9, x, pt, room) -> @+n0: {Me9.Val.kind(Fl.Val.ctor{i1, z}) == Sl.Tree.none{} : Sl.Tree} -> @+g0: {Nt.State.exp(SpQ.Pt.state(own9, pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)} : Maybe<&2, Nt.Wd>} -> @+hl0: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{i1, z}), Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)) -> {Fl.Val.length(z) == r : Nat} -> SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}, room),
        Sg.view.good(Fl.Val.ctor{i1, vs}, good), {==},
        _ => at0 => _ => _ => _ => l0 => loads.none(own9, r, x, room, pt, at0, l, l0, ge),
        a1 => b1 => gd0 => at0 => n0 => g0 => hl0 => l0 => loads.at(own9, r, Fl.Val.con{a1, b1}, x, room, pt, at0, l, 0n, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), Fl.Val.con{a1, b1},
          loc.get(own9, Sp.Pt.h(pt), l, Sp.Pt.ls(pt), Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), g0), Me9.solid.of(i1, 1n+Fl.Val.length(b1), n0), hl0, {==}, l0, gd0, ge))(at, no, g, holds, len)
    case Fl.Val.nat{0n}: Me9.no.load(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.nat{0n})), Sp.Pt.fs(pt)}, room), Nt.Name.zero(), j, label, es, {==})
    case Fl.Val.nat{1n+(+n1)}: Me9.no.load(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.nat{1n+n1})), Sp.Pt.fs(pt)}, room), Nt.Name.succ(), j, label, es, {==})
    case Fl.Val.u32{U32{+w1}}: Me9.no.load(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.u32{U32{w1}})), Sp.Pt.fs(pt)}, room), Nt.Name.u32(), j, label, es, {==})
    case Fl.Val.word{0n, +w1}: Me9.no.load(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.word{0n, w1})), Sp.Pt.fs(pt)}, room), Pg.Program.name.wnil(), j, label, es, {==})
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}: Me9.no.load(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.word{1n+n1, WCon{c1, w1}})), Sp.Pt.fs(pt)}, room), Pg.Program.name.wcon(), j, label, es, {==})
    case Fl.Val.lab{+k1}: K.ff(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.lab{k1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.rfl{}: K.ff(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.rfl{})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.opq{}: K.ff(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.opq{})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.tup{+q1, +a1, +b1}: K.ff(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.tup{q1, a1, b1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.odd{+k1}: K.ff(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.odd{k1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.fun{+f1, +vs1}: K.ff(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.fun{f1, vs1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.exp{+f1, +vs1}: K.ff(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.exp{f1, vs1})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.nil{}: K.ff(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.nil{})), Sp.Pt.fs(pt)}, room), label)
    case Fl.Val.con{+a1, +b1}: K.ff(SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(Fl.Val.con{a1, b1})), Sp.Pt.fs(pt)}, room), label)

def arm.pass(+own9: Ow.Own, only: Bool, b: Bool, +i: List<&2, Word(8n)>, +r: Nat, +ea: Nt.Exp, +z1: Nt.Ins, +z2: Nt.Ins, +z3: Nt.Ins, +z: Nt.Ins, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t1: {Nt.Test.run(Nt.Test.ctor{i}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}, t2: Ss.T(b) -> {Nt.Test.run(Nt.Test.count{i, r}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t3: {Nt.Test.run(Nt.Test.exact{i, r}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  e2: Ss.T(b) -> {Nt.Ins.run(n, z2, ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, z, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, e3: {Nt.Ins.run(n, z3, ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, z, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}) ->
  {Nt.Ins.run(n, Sl.Arm.ins(only, i, r, ea, z1, z2, z3), ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, z, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  match only b:
    case True{} _:
      Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exact{i, r}, ea, Sl.Exp.any(), z1, z3}, ls, SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, z3, ls, SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, z, ls, SsQ.Here.state(own9, h), fs), StQ.run.one(own9, n, False{}, Nt.Test.exact{i, r}, ea, z1, z3, ls, h, fs, w, g, t3), e3)
    case False{} True{}:
      Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{i}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, ls, SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, z, ls, SsQ.Here.state(own9, h), fs),
        StQ.run.one(own9, n, True{}, Nt.Test.ctor{i}, ea, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, fs, w, g, t1),
        Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, ls, SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, z2, ls, SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, z, ls, SsQ.Here.state(own9, h), fs), StQ.run.one(own9, n, False{}, Nt.Test.count{i, r}, ea, z1, z2, ls, h, fs, w, g, t2({==})), e2({==})))
    case False{} False{}:
      Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{i}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, z3, ls, SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, z, ls, SsQ.Here.state(own9, h), fs),
        StQ.run.one(own9, n, False{}, Nt.Test.ctor{i}, ea, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, fs, w, g, t1), e3)

def arm.apart(+own9: Ow.Own, same: Bool, +only: Bool, +i: List<&2, Word(8n)>, +q: Nat, +r: Nat, +o: Fl.Code, +ea: Nt.Exp, +z1: Nt.Ins, +z3: Nt.Ins, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +ij: {i1 == j : List<&2, Word(8n)>}, +named: Me9.Named(w, i1, r), +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +es: {Nat.is_eq(q, r) == same : Bool}, +t: Ss.T(Sl.Arm.is_apart(same, o, i, j)), e3: {Nt.Ins.run(n, z3, ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}) ->
  {Nt.Ins.run(n, Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3), ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  match same:
    case True{}:
      %Equal.sym(Nat, q, r, K.eq.nat(q, r, es)) : {Nt.Ins.run(n, Sl.Arm.ins(only, i, _, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3), ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}
      arm.pass(own9, only, Sd.Name.is_eq(i1, i), i, r, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3, Sl.Ins.stuck(), n, ls, h, fs, Sk.Seen(Sl.Tree.named(i), w), SkQ.seen.exp(own9, Sl.Tree.named(i), h, ea, ls, w, g, Me9.named.known(w, i1, r, named)), Me9.named.ctor(w, i1, r, i, named), l => Me9.named.count(w, i1, r, i, named, l), Me9.named.exact.r(w, i1, r, i, named),
        _ => (%Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sl.Ins.stuck(), Me9.stuck.code(o, env, k, m, t)) : {Nt.Ins.run(n, _, ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}; {==}), e3)
    case False{}:
      +ne = {(%Equal.sym(List<&2, Word(8n)>, i1, j, ij) : {Sd.Name.is_eq(_, i) == False{} : Bool}; Np.name.sym(i, j, (%Np.name.and(i, True{}, j) : {_ == False{} : Bool}; Me9.not.false(Sd.Name.same(i, j), t) : {Sd.Name.is_eq(i, j) == False{} : Bool}))) : {Sd.Name.is_eq(i1, i) == False{} : Bool}}
      arm.pass(own9, only, False{}, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3, Sl.Ins.stuck(), n, ls, h, fs, Sk.Seen(Sl.Tree.named(i), w), SkQ.seen.exp(own9, Sl.Tree.named(i), h, ea, ls, w, g, Me9.named.known(w, i1, r, named)), (%ne : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Me9.named.ctor(w, i1, r, i, named)), l => K.ff({Nt.Test.run(Nt.Test.count{i, q}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, l), Me9.named.exact(w, i1, r, i, q, ne, named),
        l => K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, l), e3)

def without.run(+own9: Ow.Own, l: Nat, c: Fl.Code, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +ij: {i1 == j : List<&2, Word(8n)>}, +named: Me9.Named(w, i1, r),
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), Sl.Atom.exp(env, a), ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: Ss.T(Sl.Code.is_without(l, c, a, j, r))) ->
  {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  match l:
    case 0n:
      Fv.code.at(Nu.n23(), c, z => Sl.Code.is_without(0n, z, a, j, r), z => {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(z, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, t, {==}, _ => {==})
    case 1n+(+p):
      Fv.code.at2(10n, Nu.n23(), c, z => Sl.Code.is_without(1n+p, z, a, j, r), z => {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(z, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, t, {==},
        b => i => q => c1 => o1 => d1 => t0 =>
          (+x2 = Sl.Arm.is_apart(Nat.is_eq(q, r), o1, i, j); +x3 = Sl.Code.is_without(p, d1, a, j, r); +t2 = K.and.r(Sl.Atom.is_same(a, b), Bool.and(x2, x3), t0);
          +gb = {(%Me9.atom.same(a, b, K.and.l(Sl.Atom.is_same(a, b), Bool.and(x2, x3), t0)) : {Nt.State.exp(SsQ.Here.state(own9, h), Sl.Atom.exp(env, _), ls) == Some{w} : Maybe<&2, Nt.Wd>}; g) : {Nt.State.exp(SsQ.Here.state(own9, h), Sl.Atom.exp(env, b), ls) == Some{w} : Maybe<&2, Nt.Wd>}};
          +ea = Sl.Atom.exp(env, b); +g1 = Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(i)), Sl.Tree.of(i, q), q, i, ea, m, env, env2 => n2 => Sl.Code.gen(c1, env2, k, n2));
          +g2 = Sl.Code.gen(o1, env, k, m); +g3 = Sl.Code.gen(d1, env, k, m); +only = Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(i)), o1, d1, b, i, q);
          %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or3(g1, g2, g3, ch => co => cm => Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), ch, co, cm))), Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), Sn.Gen.code(g1), Sn.Gen.code(g2), Sn.Gen.code(g3)), Sn.code.or3(g1, g2, g3, ch => co => cm => Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), ch, co, cm))) : {Nt.Ins.run(n, _, ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res};
          arm.apart(own9, Nat.is_eq(q, r), only, i, q, r, o1, ea, Sn.Gen.code(g1), Sn.Gen.code(g3), env, k, m, n, ls, h, fs, w, i1, j, ij, named, gb, {==}, K.and.l(x2, x3, t2),
            without.run(own9, p, d1, a, j, r, env, k, m, n, ls, h, fs, w, i1, ij, named, g, K.and.r(x2, x3, t2)))),
        _ => {==})

def out.same(+own9: Ow.Own, +l: Nat, +o: Fl.Code, +d: Fl.Code, +b: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +named: Me9.Named(w, i1, r), +ea: Nt.Exp, +eb: {Sl.Atom.exp(env, b) == ea : Nt.Exp},
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: Ss.T(Sl.Code.is_stuck(o) && Sl.Code.is_without(l, d, b, j, r)), +q: Ss.T(Sd.Name.is_eq(i1, j))) -> {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sl.Ins.stuck(), Me9.stuck.code(o, env, k, m, K.and.l(Sl.Code.is_stuck(o), Sl.Code.is_without(l, d, b, j, r), t))) : {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, _, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}
  without.run(own9, l, d, b, j, r, env, k, m, n, ls, h, fs, w, i1, Np.name.eq(i1, j, q), named,
    (%Equal.sym(Nt.Exp, Sl.Atom.exp(env, b), ea, eb) : {Nt.State.exp(SsQ.Here.state(own9, h), _, ls) == Some{w} : Maybe<&2, Nt.Wd>}; g), K.and.r(Sl.Code.is_stuck(o), Sl.Code.is_without(l, d, b, j, r), t))
