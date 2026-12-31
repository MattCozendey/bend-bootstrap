# sim_arm.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./own_sim_env.bend as SeQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./plain_sim_arm.bend as Me90
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Me9
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ./own_sim_heap.bend as ShQ0
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ./own_sim_test.bend as StQ0
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/own/sim_arm.bend as Me0
import ../../../../../Program/impl.bend as Pg
import ./own_sim_seen.bend as SkQ0
import ../../../../../Compiler/Names/proof.bend as Np
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Compiler/Select/proofs/sim_seen.bend as Sk
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn

def Field(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +u: Fl.Val) -> Data:
  SeQ0.Evals(own9, Nt.Exp.field{j, e, i}, Re.Tree.of(u), ls, h)

def field.run(+own9: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +w: Nt.Wd, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, l: Ss.T(Nt.Label.is(Nt.Wd.label(w), j)), c: Ss.T(Nat.is_lt(i, Nt.Wd.count(w)))) ->
  {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.field{j, e, i}, ls) == Me90.Field.of(own9, h, w, i) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, ms, r, g0), e, ls), Some{w}, g) : {Gv9.Exp.field.run(own9, ms, Hp.Eng.pages(g0), j, _, i) == Gv9.Exp.field.if(own9, True{}, ms, Hp.Eng.pages(g0), w, i) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Bool, Nt.Label.is(Nt.Wd.label(w), j) && Nat.is_lt(i, Nt.Wd.count(w)), True{}, K.and.i(Nt.Label.is(Nt.Wd.label(w), j), Nat.is_lt(i, Nt.Wd.count(w)), l, c)) :
        {Gv9.Exp.field.if(own9, _, ms, Hp.Eng.pages(g0), w, i) == Gv9.Exp.field.if(own9, True{}, ms, Hp.Eng.pages(g0), w, i) : Maybe<&2, Nt.Wd>}
      {==}

def field.load(+own9: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +i: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +ub: Bool, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Nt.Wd.ptr{t, d, a, ub}} : Maybe<&2, Nt.Wd>}) ->
  {Me90.Field.of(own9, h, Nt.Wd.ptr{t, d, a, ub}, i) == Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{e, i}, ls) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, ms, r, g0), e, ls), Some{Nt.Wd.ptr{t, d, a, ub}}, g) :
        {Me90.Field.of(own9, Ss.Here{ms, r, g0, new, old}, Nt.Wd.ptr{t, d, a, ub}, i) == Gv9.Exp.load.run(own9, ms, Hp.Eng.pages(g0), _, i) : Maybe<&2, Nt.Wd>}
      {==}

def part.has(+own9: Ow.Own, +h: Ss.Here, +w: Nt.Wd, +i: Nat, +o: Fl.Val, +u: Fl.Val, e: {Nt.Wd.part(w, i) == Some{Sl.Wd.of(o)} : Maybe<&2, Nt.Wd>}, s: {Me9.Is.cell(w) == False{} : Bool}, flat: Ss.T(Fl.Val.is_flat(o)), q: {o == u : Fl.Val}) -> Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))):
  %q : Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(_), y)))
  (Sl.Wd.of(o), (Me90.part.eq(own9, h, w, i, Sl.Wd.of(o), e, s), SpQ.flat.holds(own9, o, h, flat)))

def cell.has(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +i: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +ub: Bool, +u: Fl.Val, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Nt.Wd.ptr{t, d, a, ub}} : Maybe<&2, Nt.Wd>},
  r: Hp.Ex(Nt.Wd, y => Gc.And({Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{e, i}, ls) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y)))) -> Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Nt.Wd.ptr{t, d, a, ub}, i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))):
  match r:
    case Tuple{+y, Tuple{b, holds}}:
      (y, (Equal.trans(Maybe<&2, Nt.Wd>, Me90.Field.of(own9, h, Nt.Wd.ptr{t, d, a, ub}, i), Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{e, i}, ls), Some{y}, field.load(own9, h, ls, e, i, t, d, a, ub, g), b), holds))

def field.has(+own9: Ow.Own, v: Fl.Val, i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +ua: Bool, +u: Fl.Val, +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.cell(v, a, ua)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) ->
  Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(v, a, ua), i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))):
  match v i:
    case Fl.Val.ctor{+i1, +vs} +i0:
      Fv.val.at.m(12n, Fl.Val, vs, z => Fl.Val.at(z, i0), u,
        z => @+n0: {Me9.Val.kind(Fl.Val.ctor{i1, z}) == Sl.Tree.none{} : Sl.Tree} -> @+g0: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)} : Maybe<&2, Nt.Wd>} -> @+hl0: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{i1, z}), Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)) -> Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))),
        at, {==},
        a1 => b1 => at0 => n0 => g0 => hl0 => cell.has(own9, h, ls, e, i0, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), a, ua, u, g0,
          ShQ0.load(own9, x, fine, h, live, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Me9.solid.of(i1, 1n+Fl.Val.length(b1), n0), Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), Re.Val.tree(Fl.Val.con{a1, b1}, True{}), Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), hl0, i0, Re.Tree.of(u), Me9.tree.at(Fl.Val.con{a1, b1}, i0, u, at0), Sp.tree.value(u), e, ls, g0)))(no, g, holds)
    case Fl.Val.nat{0n} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.nat{0n}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nat{1n+(+n1)} 0n: part.has(own9, h, Nt.Wd.nat{1n+n1}, 0n, Fl.Val.nat{n1}, u, {==}, {==}, Sg.fits.less(n1, 1n+n1, Sg.le.one(n1), good), K.some.inj(Fl.Val, Fl.Val.nat{n1}, u, at))
    case Fl.Val.nat{1n+(+n1)} 1n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.nat{1n+n1}, a, ua), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.u32{U32{+w1}} 0n: part.has(own9, h, Nt.Wd.u32{w1}, 0n, Fl.Val.word{Nu.n32(), w1}, u, {==}, {==}, {==}, K.some.inj(Fl.Val, Fl.Val.word{Nu.n32(), w1}, u, at))
    case Fl.Val.u32{U32{+w1}} 1n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.u32{U32{w1}}, a, ua), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{0n, +w1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.word{0n, w1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 0n: part.has(own9, h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 0n, Fl.Val.bool(c1), u, {==}, {==}, Me9.bool.flat(c1), K.some.inj(Fl.Val, Fl.Val.bool(c1), u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 1n: part.has(own9, h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 1n, Fl.Val.word{n1, w1}, u, {==}, {==}, Sg.le.pred(n1, Nu.n32(), good), K.some.inj(Fl.Val, Fl.Val.word{n1, w1}, u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 2n+(+i1): K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.word{1n+n1, WCon{c1, w1}}, a, ua), 2n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.lab{+k1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.lab{k1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.rfl{} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.rfl{}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.opq{} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.opq{}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.tup{q1, a1, b1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.odd{+k1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.odd{k1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.fun{+f1, +vs1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.fun{f1, vs1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.exp{+f1, +vs1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.exp{f1, vs1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nil{} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.nil{}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.con{+a1, +b1} +i0: K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, Sv.Val.cell(Fl.Val.con{a1, b1}, a, ua), i0) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y))), u, at)

def field.give(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +u: Fl.Val, +w: Nt.Wd, q: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.field{j, e, i}, ls) == Me90.Field.of(own9, h, w, i) : Maybe<&2, Nt.Wd>}, r: Hp.Ex(Nt.Wd, y => Gc.And({Me90.Field.of(own9, h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), y)))) ->
  Field(own9, h, ls, e, j, i, u):
  match r:
    case Tuple{+y, Tuple{b, holds}}:
      (y, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.field{j, e, i}, ls), Me90.Field.of(own9, h, w, i), Some{y}, q, b), holds))

def field.at(+own9: Ow.Own, +v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +ua: Bool, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)),
  +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.cell(v, a, ua)),
  label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) -> Field(own9, h, ls, e, j, i, u):
  +w = Sv.Val.cell(v, a, ua)
  field.give(own9, h, ls, e, j, i, u, w,
    field.run(own9, h, ls, e, j, i, w, g, (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nt.Wd.label(w), Sv.View.label(Fl.Val.view(v)), Sv.word.label(v, a, ua, term)) : Ss.T(Nt.Label.is(_, j)); label),
      (%Equal.sym(Nat, Nt.Wd.count(w), Sv.View.count(Fl.Val.view(v)), Sv.word.count(v, a, ua, term)) : Ss.T(Nat.is_lt(i, _));
       %Equal.sym(Nat, Sv.View.count(Fl.Val.view(v)), Fl.Val.length(Me9.Val.fields(v)), Me9.count.fields(Fl.Val.view(v))) : Ss.T(Nat.is_lt(i, _)); Me9.at.lt(Me9.Val.fields(v), i, u, at))),
    field.has(own9, v, i, x, fine, h, live, ls, e, a, ua, u, no, good, g, holds, at))

def field.by(+own9: Ow.Own, +v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}, r: Hp.Ex(Sv.Ad, a => StQ0.Has(own9, h, ls, e, v, a))) -> Field(own9, h, ls, e, j, i, u):
  match r:
    case Tuple{+a, Tuple{g, holds}}:
      field.at(own9, v, i, x, fine, h, live, ls, e, Sv.Ad.a(a), Sv.Ad.u(a), j, u, term, no, good, (%Me9.val.cell(v, a, no) : {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%Me9.val.cell(v, a, no) : SsQ.Here.holds(own9, h, Re.Tree.of(v), _); holds), label, at)

def field.of(+own9: Ow.Own, +v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  holds: SeQ.Exp.holds(own9, e, Re.Tree.of(v), ls, h), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Me9.Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) -> Field(own9, h, ls, e, j, i, u):
  field.by(own9, v, i, x, fine, h, live, ls, e, j, u, term, no, good, label, at, StQ0.has.of(own9, h, ls, e, v, SeQ0.exp.eval(own9, e, x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds)))

def loc.get(+own9: Ow.Own, h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}: g

def arm.loads(+own9: Ow.Own, v: Fl.Val, +x: Ss.Fix, +room: Nat, +pt: Sp.Pt, at: SpQ.At(own9, x, pt, room), +r: Nat, +j: List<&2, Word(8n)>, +l: Nat, +a: Nat, +ua: Bool, +no: {Me9.Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Gv9.State.exp(own9, SpQ.Pt.state(own9, pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{Sv.Val.cell(v, a, ua)} : Maybe<&2, Nt.Wd>},
  +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.cell(v, a, ua)), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Me9.Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(Sp.Pt.e(pt), Re.Place.held{})),
  +es: {Sl.Fields.of(Nt.Special.of(j)) == Sl.Fields.load{} : Sl.Fields}) -> SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), Me9.Val.fields(v)), Sp.Pt.fs(pt)}, room):
  match v:
    case Fl.Val.ctor{+i1, +vs}:
      Fv.val.list_elim(vs, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => SpQ.At(own9, x, pt, room) -> @+n0: {Me9.Val.kind(Fl.Val.ctor{i1, z}) == Sl.Tree.none{} : Sl.Tree} -> @+g0: {Gv9.State.exp(own9, SpQ.Pt.state(own9, pt), Nt.Exp.loc{l}, Sp.Pt.ls(pt)) == Some{Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)} : Maybe<&2, Nt.Wd>} -> @+hl0: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{i1, z}), Sv.Val.cell(Fl.Val.ctor{i1, z}, a, ua)) -> {Fl.Val.length(z) == r : Nat} -> SpQ.At(own9, x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), Sp.Pt.n(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), Fl.Val.append(Sp.Pt.e(pt), z), Sp.Pt.fs(pt)}, room),
        Sg.view.good(Fl.Val.ctor{i1, vs}, good), {==},
        _ => at0 => _ => _ => _ => l0 => Me0.loads.none(own9, r, x, room, pt, at0, l, l0, ge),
        a1 => b1 => gd0 => at0 => n0 => g0 => hl0 => l0 => Me0.loads.at(own9, r, Fl.Val.con{a1, b1}, x, room, pt, at0, l, 0n, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, ua), Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), Fl.Val.con{a1, b1},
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

def arm.pass(+own9: Ow.Own, only: Bool, b: Bool, +i: List<&2, Word(8n)>, +r: Nat, +ea: Nt.Exp, +z1: Nt.Ins, +z2: Nt.Ins, +z3: Nt.Ins, +z: Nt.Ins, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t1: {Nt.Test.run(Nt.Test.ctor{i}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}, t2: Ss.T(b) -> {Nt.Test.run(Nt.Test.count{i, r}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t3: {Nt.Test.run(Nt.Test.exact{i, r}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  e2: Ss.T(b) -> {Gv9.Ins.run(own9, n, z2, ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, e3: {Gv9.Ins.run(own9, n, z3, ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}) ->
  {Gv9.Ins.run(own9, n, Sl.Arm.ins(only, i, r, ea, z1, z2, z3), ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  match only b:
    case True{} _:
      Equal.trans(Nt.Res, Gv9.Ins.run(own9, n, Nt.Ins.if{Nt.Test.exact{i, r}, ea, Sl.Exp.any(), z1, z3}, ls, SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, z3, ls, SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs), StQ0.run.one(own9, n, False{}, Nt.Test.exact{i, r}, ea, z1, z3, ls, h, fs, w, g, t3), e3)
    case False{} True{}:
      Equal.trans(Nt.Res, Gv9.Ins.run(own9, n, Nt.Ins.if{Nt.Test.ctor{i}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, ls, SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs),
        StQ0.run.one(own9, n, True{}, Nt.Test.ctor{i}, ea, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, fs, w, g, t1),
        Equal.trans(Nt.Res, Gv9.Ins.run(own9, n, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, ls, SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, z2, ls, SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs), StQ0.run.one(own9, n, False{}, Nt.Test.count{i, r}, ea, z1, z2, ls, h, fs, w, g, t2({==})), e2({==})))
    case False{} False{}:
      Equal.trans(Nt.Res, Gv9.Ins.run(own9, n, Nt.Ins.if{Nt.Test.ctor{i}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, z3, ls, SsQ.Here.state(own9, h), fs), Gv9.Ins.run(own9, n, z, ls, SsQ.Here.state(own9, h), fs),
        StQ0.run.one(own9, n, False{}, Nt.Test.ctor{i}, ea, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, fs, w, g, t1), e3)

def arm.apart(+own9: Ow.Own, same: Bool, +only: Bool, +i: List<&2, Word(8n)>, +q: Nat, +r: Nat, +o: Fl.Code, +ea: Nt.Exp, +z1: Nt.Ins, +z3: Nt.Ins, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +ij: {i1 == j : List<&2, Word(8n)>}, +named: Me9.Named(w, i1, r), +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +es: {Nat.is_eq(q, r) == same : Bool}, +t: Ss.T(Sl.Arm.is_apart(same, o, i, j)), e3: {Gv9.Ins.run(own9, n, z3, ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}) ->
  {Gv9.Ins.run(own9, n, Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3), ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  match same:
    case True{}:
      %Equal.sym(Nat, q, r, K.eq.nat(q, r, es)) : {Gv9.Ins.run(own9, n, Sl.Arm.ins(only, i, _, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3), ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}
      arm.pass(own9, only, Sd.Name.is_eq(i1, i), i, r, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3, Sl.Ins.stuck(), n, ls, h, fs, Sk.Seen(Sl.Tree.named(i), w), SkQ0.seen.exp(own9, Sl.Tree.named(i), h, ea, ls, w, g, Me9.named.known(w, i1, r, named)), Me9.named.ctor(w, i1, r, i, named), l => Me9.named.count(w, i1, r, i, named, l), Me9.named.exact.r(w, i1, r, i, named),
        _ => (%Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sl.Ins.stuck(), Me9.stuck.code(o, env, k, m, t)) : {Gv9.Ins.run(own9, n, _, ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}; {==}), e3)
    case False{}:
      +ne = {(%Equal.sym(List<&2, Word(8n)>, i1, j, ij) : {Sd.Name.is_eq(_, i) == False{} : Bool}; Np.name.sym(i, j, (%Np.name.and(i, True{}, j) : {_ == False{} : Bool}; Me9.not.false(Sd.Name.same(i, j), t) : {Sd.Name.is_eq(i, j) == False{} : Bool}))) : {Sd.Name.is_eq(i1, i) == False{} : Bool}}
      arm.pass(own9, only, False{}, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3, Sl.Ins.stuck(), n, ls, h, fs, Sk.Seen(Sl.Tree.named(i), w), SkQ0.seen.exp(own9, Sl.Tree.named(i), h, ea, ls, w, g, Me9.named.known(w, i1, r, named)), (%ne : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Me9.named.ctor(w, i1, r, i, named)), l => K.ff({Nt.Test.run(Nt.Test.count{i, q}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, l), Me9.named.exact(w, i1, r, i, q, ne, named),
        l => K.ff({Gv9.Ins.run(own9, n, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, l), e3)

def without.run(+own9: Ow.Own, l: Nat, c: Fl.Code, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +ij: {i1 == j : List<&2, Word(8n)>}, +named: Me9.Named(w, i1, r),
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Atom.exp(env, a), ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: Ss.T(Sl.Code.is_without(l, c, a, j, r))) ->
  {Gv9.Ins.run(own9, n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  match l:
    case 0n:
      Fv.code.at(Nu.n23(), c, z => Sl.Code.is_without(0n, z, a, j, r), z => {Gv9.Ins.run(own9, n, Sn.Gen.code(Sl.Code.gen(z, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, t, {==}, _ => {==})
    case 1n+(+p):
      Fv.code.at2(10n, Nu.n23(), c, z => Sl.Code.is_without(1n+p, z, a, j, r), z => {Gv9.Ins.run(own9, n, Sn.Gen.code(Sl.Code.gen(z, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}, t, {==},
        b => i => q => c1 => o1 => d1 => t0 =>
          (+x2 = Sl.Arm.is_apart(Nat.is_eq(q, r), o1, i, j); +x3 = Sl.Code.is_without(p, d1, a, j, r); +t2 = K.and.r(Sl.Atom.is_same(a, b), Bool.and(x2, x3), t0);
          +gb = {(%Me9.atom.same(a, b, K.and.l(Sl.Atom.is_same(a, b), Bool.and(x2, x3), t0)) : {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Atom.exp(env, _), ls) == Some{w} : Maybe<&2, Nt.Wd>}; g) : {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Atom.exp(env, b), ls) == Some{w} : Maybe<&2, Nt.Wd>}};
          +ea = Sl.Atom.exp(env, b); +g1 = Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(i)), Sl.Tree.of(i, q), q, i, ea, m, env, env2 => n2 => Sl.Code.gen(c1, env2, k, n2));
          +g2 = Sl.Code.gen(o1, env, k, m); +g3 = Sl.Code.gen(d1, env, k, m); +only = Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(i)), o1, d1, b, i, q);
          %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or3(g1, g2, g3, ch => co => cm => Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), ch, co, cm))), Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), Sn.Gen.code(g1), Sn.Gen.code(g2), Sn.Gen.code(g3)), Sn.code.or3(g1, g2, g3, ch => co => cm => Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), ch, co, cm))) : {Gv9.Ins.run(own9, n, _, ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) : Nt.Res};
          arm.apart(own9, Nat.is_eq(q, r), only, i, q, r, o1, ea, Sn.Gen.code(g1), Sn.Gen.code(g3), env, k, m, n, ls, h, fs, w, i1, j, ij, named, gb, {==}, K.and.l(x2, x3, t2),
            without.run(own9, p, d1, a, j, r, env, k, m, n, ls, h, fs, w, i1, ij, named, g, K.and.r(x2, x3, t2)))),
        _ => {==})

def out.same(+own9: Ow.Own, +l: Nat, +o: Fl.Code, +d: Fl.Code, +b: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +named: Me9.Named(w, i1, r), +ea: Nt.Exp, +eb: {Sl.Atom.exp(env, b) == ea : Nt.Exp},
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: Ss.T(Sl.Code.is_stuck(o) && Sl.Code.is_without(l, d, b, j, r)), +q: Ss.T(Sd.Name.is_eq(i1, j))) -> {Gv9.Ins.run(own9, n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sl.Ins.stuck(), Me9.stuck.code(o, env, k, m, K.and.l(Sl.Code.is_stuck(o), Sl.Code.is_without(l, d, b, j, r), t))) : {Gv9.Ins.run(own9, n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, SsQ.Here.state(own9, h), fs) == Gv9.Ins.run(own9, n, _, ls, SsQ.Here.state(own9, h), fs) : Nt.Res}
  without.run(own9, l, d, b, j, r, env, k, m, n, ls, h, fs, w, i1, Np.name.eq(i1, j, q), named,
    (%Equal.sym(Nt.Exp, Sl.Atom.exp(env, b), ea, eb) : {Gv9.State.exp(own9, SsQ.Here.state(own9, h), _, ls) == Some{w} : Maybe<&2, Nt.Wd>}; g), K.and.r(Sl.Code.is_stuck(o), Sl.Code.is_without(l, d, b, j, r), t))
