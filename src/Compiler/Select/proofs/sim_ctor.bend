# selection: the operation that makes a constructor
# =================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Vf
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_make.bend as Mk
import ./sim_op.bend as So
import ./rt_help.bend as Rh

# A cell with the fields
# ----------------------

def ctor.eq(n: Nat, +k0: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, pos: Ss.T(Nat.is_lt(0n, n))) -> {Gc.Tree.cell{Nt.Cell.ctor{k0, n}, d, xs} == Re.Ctor.tree(n, k0, d, xs) : Gc.Tree}:
  match n:
    case 0n:
      K.ff({Gc.Tree.cell{Nt.Cell.ctor{k0, 0n}, d, xs} == Re.Ctor.tree(0n, k0, d, xs) : Gc.Tree}, pos)
    case 1n+_:
      {==}

# the cell of the constructor k0 whose fields are vs
def ctor.tree(+k0: List<&2, Word(8n)>, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +len: {n == Fl.Val.length(vs) : Nat}, pos: Ss.T(Nat.is_lt(0n, Fl.Val.length(vs))), data: {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}) ->
  {Gc.Tree.cell{Nt.Cell.ctor{k0, n}, Nt.Cell.is_data(Nt.Cell.ctor{k0, n}, ws), Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{k0, vs}) : Gc.Tree}:
  %Equal.sym(Nat, n, Fl.Val.length(vs), len) : {Gc.Tree.cell{Nt.Cell.ctor{k0, _}, Nt.Wd.all_data(ws), Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{k0, vs}) : Gc.Tree}
  %Equal.sym(Bool, Nt.Wd.all_data(ws), Fl.Val.is_data.go(vs, True{}), data) : {Gc.Tree.cell{Nt.Cell.ctor{k0, Fl.Val.length(vs)}, _, Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{k0, vs}) : Gc.Tree}
  ctor.eq(Fl.Val.length(vs), k0, Fl.Val.is_data(Fl.Val.ctor{k0, vs}), Re.Val.tree(vs, True{}), pos)

def ctor.shape(+k0: List<&2, Word(8n)>, +n: Nat, +ws: List<&2, Nt.Wd>, len: {n == List.length(&2, Nt.Wd, ws) : Nat}, low: Ss.T(Nat.is_lt(0n, List.length(&2, Nt.Wd, ws))), high: Ss.T(Nat.is_lt(List.length(&2, Nt.Wd, ws), 16n))) -> Hp.Cell.shape(Nt.Cell.ctor{k0, n}, ws):
  (len, (K.lt.le(0n, List.length(&2, Nt.Wd, ws), low), K.lt.le(List.length(&2, Nt.Wd, ws), 16n, high)))

def ctor.good(+k0: List<&2, Word(8n)>, +vs: Fl.Val, high: Ss.T(Nat.is_lt(Fl.Val.length(vs), 16n)), terms: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})):
  K.and.i(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), high, terms)

def plain.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +vs: Fl.Val, +len: {Fl.Val.length(vs) == List.length(&2, Fl.Atom, as) : Nat},
  +low: Ss.T(Nat.is_lt(0n, List.length(&2, Fl.Atom, as))), +high: Ss.T(Nat.is_lt(List.length(&2, Fl.Atom, as), 16n)), +terms: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), w: Sa.Atoms.word(pt, as, vs), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{k0, vs}, Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as))}, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)}):
  match w:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}}:
      +lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), List.length(&2, Fl.Atom, as), Sa.all.length(Sp.Pt.h(pt), vs, ws, good, all), len)
      +le = Sa.exps.length(as, Sp.Pt.env(pt))
      So.cell.op(x, fine, n, d, List.length(&2, Fl.Atom, as), room, pt, at, Fl.Val.ctor{k0, vs}, Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as))}, Sp.Pt.exps(pt, as), ws, Re.Val.tree(vs, True{}), g, all,
        ctor.shape(k0, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), ws, Equal.trans(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), List.length(&2, Fl.Atom, as), List.length(&2, Nt.Wd, ws), le, Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw)),
          (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : Ss.T(Nat.is_lt(0n, _)); low), (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : Ss.T(Nat.is_lt(_, 16n)); high)),
        ctor.tree(k0, vs, ws, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), Equal.trans(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), List.length(&2, Fl.Atom, as), Fl.Val.length(vs), le, Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len)), (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Nat.is_lt(0n, _)); low), Sa.all.data(Sp.Pt.h(pt), vs, ws, terms, all)),
        lw, ctor.good(k0, vs, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Nat.is_lt(_, 16n)); high), terms), ih)

# A constructor that could be a number, but is none
# -------------------------------------------------

def some.of(+v: Fl.Val, +w: Nt.Wd, term: Ss.T(Fl.Val.is_term(v)), i: Hp.Ex(Sv.Ad, a => {w == Sv.Tree.word(Re.Tree.of(v), a) : Nt.Wd})) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  match i:
    case Tuple{+a, e}:
      %Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(v), a), e) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}
      Sv.test.none(v, a, Sv.Val.word(v, a), term)

# the word of the value of a term is not none
def some.word(+v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, term: Ss.T(Fl.Val.is_term(v)), holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  some.of(v, w, term, Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def box.end(+x: Ss.Fix, +p: Nat, +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, t: {Nt.State.test(Sp.Pt.state(pt), o, ex, ey, Sp.Pt.ls(pt)) == Some{False{}} : Maybe<&2, Bool>}, exps: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: Sn.Continue(x, 1n+p, d, room), +w: Nt.Wd, +i: Ss.Here, g: {Ss.Helper.run(x, p, Sl.Rt.box(Nt.Special.of(k0)), ws, Sp.Pt.h(pt)) == Nt.Res.ret{w, Ss.Here.state(i)} : Nt.Res},
  live: Ss.Here.live(x, i), after: Ss.Here.after(Fl.Val.length(vs), Sp.Pt.h(pt), i), +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.ctor{k0, vs}), w)) -> Sn.Pt.goal(x, 1n+p, d, pt, Fl.Val.ctor{k0, vs}, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}):
  St.ends.same(x, Sn.Code.steps(x), 1n, 1n+p, Sn.Pt.next(pt, d, Fl.Val.ctor{k0, vs}), Sn.Pt.run(x, pt, 1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}), Nt.Ins.run(1n+p, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x)),
    Equal.trans(Nt.Res, Sn.Pt.run(x, pt, 1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}), Nt.Res.need(Nt.Res.ret{w, Ss.Here.state(i)}, w => s2 => Nt.Ins.run(1n+p, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), s2, Ss.Fix.fs(x))), Nt.Ins.run(1n+p, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x)),
      Sr.run.fix.call(p, o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), ws, Nt.Res.ret{w, Ss.Here.state(i)}, t, exps, g),
      Sr.need.some(w, Ss.Here.state(i), w => s2 => Nt.Ins.run(1n+p, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), s2, Ss.Fix.fs(x)), some.word(Fl.Val.ctor{k0, vs}, w, i, {==}, holds))),
    Sa.bind.point(x, 1n+p, d, Fl.Val.length(vs), room, pt, at, Fl.Val.ctor{k0, vs}, i, live, after, w, holds, good, ih))

def box.use(+x: Ss.Fix, +p: Nat, +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, t: {Nt.State.test(Sp.Pt.state(pt), o, ex, ey, Sp.Pt.ls(pt)) == Some{False{}} : Maybe<&2, Bool>}, exps: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: Sn.Continue(x, 1n+p, d, room), r: Ss.Gives(x, Fl.Val.length(vs), Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{k0, vs}), Ss.Helper.run(x, p, Sl.Rt.box(Nt.Special.of(k0)), ws, Sp.Pt.h(pt)))) ->
  Sn.Pt.goal(x, 1n+p, d, pt, Fl.Val.ctor{k0, vs}, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}):
  match r:
    case Tuple{+w, Tuple{+i, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      box.end(x, p, k0, vs, d, room, pt, at, o, ex, ey, er, es, ws, t, exps, good, ih, w, i, g, live, after, holds)

def takes.one(s: Nt.Special) -> Ss.T(Nat.is_lt(0n, Ss.Box.takes(s))):
  match s:
    case Nt.Special.zero{}:
      {==}
    case Nt.Special.succ{}:
      {==}
    case Nt.Special.wnil{}:
      {==}
    case Nt.Special.wcon{}:
      {==}
    case Nt.Special.u32{}:
      {==}
    case Nt.Special.none{}:
      {==}

def takes.of(+n: Nat, +k1: Nat, e: {n == k1 : Nat}, h: Ss.T(Nat.is_lt(0n, k1))) -> Ss.T(Nat.is_lt(0n, n)):
  %Equal.sym(Nat, n, k1, e) : Ss.T(Nat.is_lt(0n, _))
  h

def takes.some(+s: Nt.Special, +n: Nat, count: {n == Ss.Box.takes(s) : Nat}) -> Ss.T(Nat.is_lt(0n, n)):
  takes.of(n, Ss.Box.takes(s), count, takes.one(s))

def box.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +t: {Nt.State.test(Sp.Pt.state(pt), o, ex, ey, Sp.Pt.ls(pt)) == Some{False{}} : Maybe<&2, Bool>}, exps: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +all: Ss.Here.all(Sp.Pt.h(pt), Re.Val.tree(vs, True{}), ws), +boxed: Ss.T(Ss.Box.is(Nt.Special.of(k0))), +count: {Fl.Val.length(vs) == Ss.Box.takes(Nt.Special.of(k0)) : Nat}, +terms: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{k0, vs}, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Sn.Pt.next(pt, d, Fl.Val.ctor{k0, vs}), Sn.Pt.run(x, pt, 0n, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}),
        Sr.res.fix(Nt.State.test(Sp.Pt.state(pt), o, ex, ey, Sp.Pt.ls(pt)), False{}, Nt.State.exp(Sp.Pt.state(pt), er, Sp.Pt.ls(pt)), w => Nt.Ins.run(0n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), Ss.Fix.fs(x)), u => Nt.Res.more{}, t), {==})
    case 1n+(+p):
      box.use(x, p, k0, vs, d, room, pt, at, o, ex, ey, er, es, ws, t, exps, good, ih, Ss.box(x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Fl.Val.length(vs), room), pt, at), k0, vs, boxed, count, Sa.at.room(x, Fl.Val.length(vs), room, pt, at, takes.some(Nt.Special.of(k0), Fl.Val.length(vs), count)), terms, ws, all, p))

# Numbers
# -------

# the code goes on with the number w0 in a new local, which is the value v
def fix.num(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(a, room)), +v: Fl.Val, +flat: Ss.T(Fl.Val.is_flat(v)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +u0: Nat, +es: List<&2, Nt.Exp>,
  t: {Nt.State.test(Sp.Pt.state(pt), o, ex, ey, Sp.Pt.ls(pt)) == Some{True{}} : Maybe<&2, Bool>}, g: {Nt.State.exp(Sp.Pt.state(pt), er, Sp.Pt.ls(pt)) == Some{Sl.Wd.of(v)} : Maybe<&2, Nt.Wd>}, ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, v, Nt.Ins.fix{o, ex, ey, er, u0, es, Sn.Pt.bind(pt, d)}):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), Sn.Pt.run(x, pt, n, Nt.Ins.fix{o, ex, ey, er, u0, es, Sn.Pt.bind(pt, d)}), Nt.Ins.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sl.Wd.of(v)), Sp.Pt.state(pt), Ss.Fix.fs(x)),
    Sr.run.fix.has(n, o, ex, ey, er, u0, es, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), Sl.Wd.of(v), t, g),
    Sa.bind.point(x, n, d, a, room, pt, at, v, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(a, room), pt, at), So.after.same(a, Sp.Pt.h(pt)), Sl.Wd.of(v), Sp.flat.holds(v, Sp.Pt.h(pt), flat), Sp.flat.good(v, flat), ih))

def all.nil(h: Ss.Here) -> Ss.Here.all(h, Gc.Tree.nil{}, Nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Unit{}

def one.good(+u: Fl.Val, term: Ss.T(Fl.Val.is_term(u)), good: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), term, good), {==})

def two.good(+u: Fl.Val, +v: Fl.Val, t1: Ss.T(Fl.Val.is_term(u)), g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), t2: Ss.T(Fl.Val.is_term(v)), g2: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) ->
  Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(Fl.Val.con{v, Fl.Val.nil{}}, Re.Place.fields{}), K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), t1, g1), one.good(v, t2, g2))

# Succ
# ----

def succ.box(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), no: {Sv.Is.small(u) == False{} : Bool}, ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}, Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  %es : Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}, Nt.Ins.fix{Nt.Test.small{}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, Sl.Rt.box(_), [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)})
  box.go(n, x, fine, k0, Fl.Val.con{u, Fl.Val.nil{}}, d, room, pt, at, Nt.Test.small{}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, [Sp.Pt.exp(pt, a)], [Sv.Val.word(u, i)],
    Sn.test.one(Sp.Pt.h(pt), Nt.Test.small{}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Sv.Val.word(u, i), False{}, g, (%no : {Nt.Test.run(Nt.Test.small{}, Sv.Val.word(u, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.small(u, i, Nt.Wd.none{}, term))),
    Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Sv.Val.word(u, i), g), Sa.all.con(Sp.Pt.h(pt), Re.Tree.of(u), Gc.Tree.nil{}, Sv.Val.word(u, i), Nil{}, holds, all.nil(Sp.Pt.h(pt))),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.succ{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.succ{}, es) : {1n == Ss.Box.takes(_) : Nat}; {==}),
    one.good(u, term, good), ctor.good(k0, Fl.Val.con{u, Fl.Val.nil{}}, {==}, one.good(u, term, good)), ih)

def top.false(a: Bool, b: Bool, h: Ss.T(a), e: {Bool.and(a, Bool.not(b)) == False{} : Bool}) -> Ss.T(b):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Equal.sym(Bool, True{}, False{}, e)
    case False{} +b0:
      K.ff(Ss.T(b0), h)

def succ.fits(+n1: Nat, fits: Ss.T(Nt.Nat.fits(n1))) -> {Nt.Op.run(Nt.Op.succ{}, Nt.Wd.nat{n1}, Nt.Wd.none{}) == Nt.Op.fit(Nt.Nat.fits(1n+n1), Nt.Wd.nat{1n+n1}) : Maybe<&2, Nt.Wd>}:
  {==}

def succ.nat(b: Bool, +n1: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +i: Sv.Ad, +eb: {Nt.Nat.is_top(n1) == b : Bool}, +term: Ss.T(Fl.Val.is_term(Fl.Val.nat{n1})), +good: Ss.T(Re.Val.is_good(Fl.Val.nat{n1}, Re.Place.value{})), +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.nat{n1}, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.nat{n1}), Sv.Val.word(Fl.Val.nat{n1}, i)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  match b:
    case False{}:
      +more = top.false(Nt.Nat.fits(n1), Nt.Nat.fits(1n+n1), good, eb)
      %Equal.sym(Bool, Nt.Nat.is_top(n1), False{}, eb) : Sn.Pt.goal(x, n, d, pt, Fl.Pack.nat(_, n1, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      fix.num(x, fine, n, d, 1n, room, pt, at, Fl.Val.nat{1n+n1}, more, Nt.Test.small{}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sp.Pt.exp(pt, a)],
        Sn.test.one(Sp.Pt.h(pt), Nt.Test.small{}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Nt.Wd.nat{n1}, True{}, g, (%Equal.sym(Bool, Nt.Nat.is_top(n1), False{}, eb) : {Some{Bool.not(_)} == Some{True{}} : Maybe<&2, Bool>}; {==})),
        So.op.one(Sp.Pt.h(pt), Nt.Op.succ{}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Nt.Wd.nat{n1}, Some{Nt.Wd.nat{1n+n1}}, g, (%Equal.sym(Bool, Nt.Nat.fits(1n+n1), True{}, more) : {Nt.Op.fit(_, Nt.Wd.nat{1n+n1}) == Some{Nt.Wd.nat{1n+n1}} : Maybe<&2, Nt.Wd>}; {==})), ih)
    case True{}:
      %Equal.sym(Bool, Nt.Nat.is_top(n1), True{}, eb) : Sn.Pt.goal(x, n, d, pt, Fl.Pack.nat(_, n1, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      succ.box(Fl.Val.nat{n1}, x, fine, n, k0, es, a, d, room, pt, at, i, term, good, g, holds, (%Equal.sym(Bool, Nt.Nat.is_top(n1), True{}, eb) : {Bool.not(_) == False{} : Bool}; {==}), ih)

type PackB is Data:
  PackB{val: Fl.Val, fl: Bool}

def PackB.val(r: PackB) -> Fl.Val:
  match r:
    case PackB{val, _}: val

def PackB.fl(r: PackB) -> Bool:
  match r:
    case PackB{_, fl}: fl

def succ.go(u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  Vf.val.at.f(5n, PackB, u,
    w => PackB{Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{w, Fl.Val.nil{}}), Sv.Is.small(w)},
    w => PackB{Fl.Val.ctor{k0, Fl.Val.con{w, Fl.Val.nil{}}}, False{}},
    w => r => @+t0: Ss.T(Fl.Val.is_term(w)) -> @+g0: Ss.T(Re.Val.is_good(w, Re.Place.value{})) -> @+e0: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(w, i)} : Maybe<&2, Nt.Wd>} -> @+h0: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(w), Sv.Val.word(w, i)) -> {PackB.fl(r) == Sv.Is.small(w) : Bool} -> (Sn.Continue(x, n, d, room)) ->
      Sn.Pt.goal(x, n, d, pt, PackB.val(r), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))),
    w => t0 => g0 => e0 => h0 => fl => ih0 => succ.box(w, x, fine, n, k0, es, a, d, room, pt, at, i, t0, g0, e0, h0, Equal.sym(Bool, False{}, Sv.Is.small(w), fl), ih0),
    {==},
    n1 => t0 => g0 => e0 => h0 => _ => ih0 => succ.nat(Nt.Nat.is_top(n1), n1, x, fine, n, k0, es, a, d, room, pt, at, i, {==}, t0, g0, e0, h0, ih0))(term, good, g, holds, {==}, ih)

# U32
# ---

def resize.same(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+(+p) WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), y => WCon{b, y}, Sd.Word.resize(p, p, t), t, resize.same(p, t))

def u32.box(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), no: {Fl.Val.is_num(Nt.Num.word{32n}, u) == False{} : Bool}, ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}, Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  %es : Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, Sl.Rt.box(_), [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)})
  box.go(n, x, fine, k0, Fl.Val.con{u, Fl.Val.nil{}}, d, room, pt, at, Nt.Test.num{Nt.Num.word{32n}}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, [Sp.Pt.exp(pt, a)], [Sv.Val.word(u, i)],
    Sn.test.one(Sp.Pt.h(pt), Nt.Test.num{Nt.Num.word{32n}}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Sv.Val.word(u, i), False{}, g, (%no : {Nt.Test.run(Nt.Test.num{Nt.Num.word{32n}}, Sv.Val.word(u, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.num(u, Nt.Num.word{32n}, i, Nt.Wd.none{}, term))),
    Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Sv.Val.word(u, i), g), Sa.all.con(Sp.Pt.h(pt), Re.Tree.of(u), Gc.Tree.nil{}, Sv.Val.word(u, i), Nil{}, holds, all.nil(Sp.Pt.h(pt))),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.u32{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.u32{}, es) : {1n == Ss.Box.takes(_) : Nat}; {==}),
    one.good(u, term, good), ctor.good(k0, Fl.Val.con{u, Fl.Val.nil{}}, {==}, one.good(u, term, good)), ih)

def u32.full(+w1: Word(32n), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(Fl.Val.word{32n, w1})), +good: Ss.T(Re.Val.is_good(Fl.Val.word{32n, w1}, Re.Place.value{})), +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.word{32n, w1}, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.word{32n, w1}), Sv.Val.word(Fl.Val.word{32n, w1}, i)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.u32{U32{w1}}, Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  fix.num(x, fine, n, d, 1n, room, pt, at, Fl.Val.u32{U32{w1}}, {==}, Nt.Test.num{Nt.Num.word{32n}}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sp.Pt.exp(pt, a)],
    Sn.test.one(Sp.Pt.h(pt), Nt.Test.num{Nt.Num.word{32n}}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Nt.Wd.word{32n, w1}, True{}, g, {==}),
    So.op.one(Sp.Pt.h(pt), Nt.Op.to_u32{}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Nt.Wd.word{32n, w1}, Some{Nt.Wd.u32{w1}}, g, (%Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, w1), w1, resize.same(32n, w1)) : {Some{Nt.Wd.u32{_}} == Some{Nt.Wd.u32{w1}} : Maybe<&2, Nt.Wd>}; {==})), ih)

def u32.word(n1: Nat, +w1: Word(n1), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(Fl.Val.word{n1, w1})), +good: Ss.T(Re.Val.is_good(Fl.Val.word{n1, w1}, Re.Place.value{})), +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.word{n1, w1}, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.word{n1, w1}), Sv.Val.word(Fl.Val.word{n1, w1}, i)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Pack.u32(n1, w1, k0, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  Vf.pack.u32.elim(n1, w1, k0, m0 => u0 => Fl.Val.con{Fl.Val.word{m0, u0}, Fl.Val.nil{}},
    m0 => u0 => r => @+t0: Ss.T(Fl.Val.is_term(Fl.Val.word{m0, u0})) -> @+g0: Ss.T(Re.Val.is_good(Fl.Val.word{m0, u0}, Re.Place.value{})) -> @+e0: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.word{m0, u0}, i)} : Maybe<&2, Nt.Wd>} -> @+h0: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.word{m0, u0}), Sv.Val.word(Fl.Val.word{m0, u0}, i)) -> (Sn.Continue(x, n, d, room)) ->
      Sn.Pt.goal(x, n, d, pt, r, Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))),
    u0 => t0 => g0 => e0 => h0 => ih0 => u32.full(u0, x, fine, n, k0, es, a, d, room, pt, at, i, t0, g0, e0, h0, ih0),
    m0 => u0 => ne => t0 => g0 => e0 => h0 => ih0 => u32.box(Fl.Val.word{m0, u0}, x, fine, n, k0, es, a, d, room, pt, at, i, t0, g0, e0, h0, ne, ih0))(term, good, g, holds, ih)

def u32.go(u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  Vf.val.at.f(7n, PackB, u,
    w => PackB{Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{w, Fl.Val.nil{}}), Fl.Val.is_num(Nt.Num.word{32n}, w)},
    w => PackB{Fl.Val.ctor{k0, Fl.Val.con{w, Fl.Val.nil{}}}, False{}},
    w => r => @+t0: Ss.T(Fl.Val.is_term(w)) -> @+g0: Ss.T(Re.Val.is_good(w, Re.Place.value{})) -> @+e0: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(w, i)} : Maybe<&2, Nt.Wd>} -> @+h0: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(w), Sv.Val.word(w, i)) -> {PackB.fl(r) == Fl.Val.is_num(Nt.Num.word{32n}, w) : Bool} -> (Sn.Continue(x, n, d, room)) ->
      Sn.Pt.goal(x, n, d, pt, PackB.val(r), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))),
    w => t0 => g0 => e0 => h0 => fl => ih0 => u32.box(w, x, fine, n, k0, es, a, d, room, pt, at, i, t0, g0, e0, h0, Equal.sym(Bool, False{}, Fl.Val.is_num(Nt.Num.word{32n}, w), fl), ih0),
    {==},
    n1 => w1 => t0 => g0 => e0 => h0 => _ => ih0 => u32.word(n1, w1, x, fine, n, k0, es, a, d, room, pt, at, i, t0, g0, e0, h0, ih0))(term, good, g, holds, {==}, ih)

# WCon
# ----

# u is a bit, and v is a Word that has place for one more
def Bits.if(b: Bool, n: Nat) -> Bool:
  b && Nat.is_lt(n, 32n)

def Bits.of(m: Maybe<&2, Bool>, v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.word{n, _}:
      Bits.if(Maybe.is_some(&2, Bool, m), n)
    case _:
      False{}

def bits.sort(+w: Nt.Wd, +y: Nt.Wd, +b: Bool, e: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}, t: {Nt.Test.calc(Nt.Test.bits{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Nt.Test.run(Nt.Test.bits{}, w, y) == Some{b} : Maybe<&2, Bool>}:
  %Equal.sym(Nt.Sort, Nt.Wd.sort(w), Nt.Sort.value{}, e) : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.bits{}, _), Nt.Test.calc(Nt.Test.bits{}, w, y)) == Some{b} : Maybe<&2, Bool>}
  t

def bits.ctor(n: Nat, +k1: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +w: Nt.Wd, +m: Maybe<&2, Bool>, +a: Sv.Ad) -> {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.Ctor.tree(n, k1, d, xs), a)) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Sv.either(u => {Nt.Test.calc(Nt.Test.bits{}, w, u) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k1, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k1, 1n+p}, d, Sv.Ad.a(a), Sv.Ad.u(a)}, {==}, b => s => k => u0 => {==})

def bits.fun(n: Nat, +f1: Nt.Fn, +xs: Gc.Tree, +w: Nt.Wd, +a: Sv.Ad) -> {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.Held.tree(n, Nt.Wd.fun{f1}, Nt.Cell.fun{}, f1, xs), a)) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def bits.exp(n: Nat, +f1: Nt.Fn, +xs: Gc.Tree, +w: Nt.Wd, +a: Sv.Ad) -> {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.Held.tree(n, Nt.Wd.exp{f1}, Nt.Cell.exp{}, f1, xs), a)) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def bits.calc(v: Fl.Val, +w: Nt.Wd, +m: Maybe<&2, Bool>, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), e: {Nt.Wd.bit(w) == m : Maybe<&2, Bool>}) -> {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(v, a)) == Some{Bits.of(m, v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.ctor{+k1, +vs1}:
      bits.ctor(Fl.Val.length(vs1), k1, Fl.Val.is_data(Fl.Val.ctor{k1, vs1}), Re.Val.tree(vs1, True{}), w, m, a)
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{U32{+u1}}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Wd.bit(w), m, e) : {Some{Maybe.is_some(&2, Bool, _) && Nat.is_lt(n1, 32n)} == Some{Bits.of(m, Fl.Val.word{n1, w1})} : Maybe<&2, Bool>}
      {==}
    case Fl.Val.odd{+k1}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(Fl.Val.odd{k1}, a)) == Some{Bits.of(m, Fl.Val.odd{k1})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f1, +vs1}:
      bits.fun(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), w, a)
    case Fl.Val.exp{+f1, +vs1}:
      bits.exp(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), w, a)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(Fl.Val.nil{}, a)) == Some{Bits.of(m, Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+a1, +b1}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(Fl.Val.con{a1, b1}, a)) == Some{Bits.of(m, Fl.Val.con{a1, b1})} : Maybe<&2, Bool>}, term)

def bits.test(+u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.bits{}, Sv.Val.word(u, i), Sv.Val.word(v, j)) == Some{Bits.of(Sv.Val.bit(u), v)} : Maybe<&2, Bool>}:
  bits.sort(Sv.Val.word(u, i), Sv.Val.word(v, j), Bits.of(Sv.Val.bit(u), v), Sv.word.sort(u, i, t1), bits.calc(v, Sv.Val.word(u, i), Sv.Val.bit(u), j, t2, Sv.word.bit(u, i, t1)))

def wcon.box(+u: Fl.Val, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), +h2: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, j)), no: {Bits.of(Sv.Val.bit(u), v) == False{} : Bool}, ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}, Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  %es : Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}, Nt.Ins.fix{Nt.Test.bits{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Nt.Exp.op{Nt.Op.cons{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)}, Sl.Rt.box(_), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
  box.go(n, x, fine, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, d, room, pt, at, Nt.Test.bits{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Nt.Exp.op{Nt.Op.cons{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], [Sv.Val.word(u, i), Sv.Val.word(v, j)],
    Sw.test.two(Sp.Pt.h(pt), Nt.Test.bits{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(u, i), Sv.Val.word(v, j), False{}, g1, g2,
      (%no : {Nt.Test.run(Nt.Test.bits{}, Sv.Val.word(u, i), Sv.Val.word(v, j)) == Some{_} : Maybe<&2, Bool>}; bits.test(u, v, i, j, t1, t2))),
    Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), Sv.Val.word(u, i), [Sv.Val.word(v, j)], g1, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(v, j), g2)),
    Sa.all.con(Sp.Pt.h(pt), Re.Tree.of(u), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}, Sv.Val.word(u, i), [Sv.Val.word(v, j)], h1, Sa.all.con(Sp.Pt.h(pt), Re.Tree.of(v), Gc.Tree.nil{}, Sv.Val.word(v, j), Nil{}, h2, all.nil(Sp.Pt.h(pt)))),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.wcon{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.wcon{}, es) : {2n == Ss.Box.takes(_) : Nat}; {==}),
    two.good(u, v, t1, o1, t2, o2), ctor.good(k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, {==}, two.good(u, v, t1, o1, t2, o2)), ih)

def bits.none(v: Fl.Val) -> {Bits.of(None{}, v) == False{} : Bool}:
  Vf.val.at.f(7n, Bool, v, u => Bits.of(None{}, u), _ => False{}, _ => r => {r == False{} : Bool}, _ => {==}, {==}, _ => _ => {==})

def word.fits(+n1: Nat, h: Ss.T(Nat.is_lt(n1, 32n))) -> Ss.T(Nat.is_le(1n+n1, 32n)):
  K.lt.le(n1, 32n, h)

# the bit c1 before the Word w1
def wcon.full(+j1: List<&2, Word(8n)>, +n1: Nat, +w1: Word(n1), +c1: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +eb: Ss.T(Nat.is_lt(n1, 32n)), +em: {Pg.Program.unbit(j1) == Some{c1} : Maybe<&2, Bool>}, +t1: Ss.T(Fl.Val.is_term(Fl.Val.ctor{j1, Fl.Val.nil{}})), +t2: Ss.T(Fl.Val.is_term(Fl.Val.word{n1, w1})), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{j1, Fl.Val.nil{}}, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(Fl.Val.word{n1, w1}, Re.Place.value{})), +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(Fl.Val.word{n1, w1}, j)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{j1, Fl.Val.nil{}}), Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)), +h2: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.word{n1, w1}), Sv.Val.word(Fl.Val.word{n1, w1}, j)), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.word{1n+n1, WCon{c1, w1}}, Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  fix.num(x, fine, n, d, 2n, room, pt, at, Fl.Val.word{1n+n1, WCon{c1, w1}}, word.fits(n1, eb), Nt.Test.bits{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Nt.Exp.op{Nt.Op.cons{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)],
    Sw.test.two(Sp.Pt.h(pt), Nt.Test.bits{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Nt.Wd.ctor{j1}, Nt.Wd.word{n1, w1}, True{}, g1, g2,
      (%Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(j1), Some{c1}, em) : {Some{Maybe.is_some(&2, Bool, _) && Nat.is_lt(n1, 32n)} == Some{True{}} : Maybe<&2, Bool>};
        %Equal.sym(Bool, Nat.is_lt(n1, 32n), True{}, eb) : {Some{True{} && _} == Some{True{}} : Maybe<&2, Bool>}; {==})),
    So.op.two(Sp.Pt.h(pt), Nt.Op.cons{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Nt.Wd.ctor{j1}, Nt.Wd.word{n1, w1}, Some{Nt.Wd.word{1n+n1, WCon{c1, w1}}}, g1, g2,
      (%Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(j1), Some{c1}, em) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.cons.of(_, n1, w1), w => Nt.Wd.fit(w)) == Some{Nt.Wd.word{1n+n1, WCon{c1, w1}}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Bool, Nat.is_le(1n+n1, 32n), True{}, word.fits(n1, eb)) : {Nt.Op.fit(_, Nt.Wd.word{1n+n1, WCon{c1, w1}}) == Some{Nt.Wd.word{1n+n1, WCon{c1, w1}}} : Maybe<&2, Nt.Wd>}; {==})), ih)

def wcon.word(b0: Bool, m0: Maybe<&2, Bool>, +j1: List<&2, Word(8n)>, +n1: Nat, +w1: Word(n1), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +eb: {Nat.is_lt(n1, 32n) == b0 : Bool}, +em: {Pg.Program.unbit(j1) == m0 : Maybe<&2, Bool>}, +t1: Ss.T(Fl.Val.is_term(Fl.Val.ctor{j1, Fl.Val.nil{}})), +t2: Ss.T(Fl.Val.is_term(Fl.Val.word{n1, w1})), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{j1, Fl.Val.nil{}}, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(Fl.Val.word{n1, w1}, Re.Place.value{})), +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(Fl.Val.word{n1, w1}, j)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{j1, Fl.Val.nil{}}), Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)), +h2: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.word{n1, w1}), Sv.Val.word(Fl.Val.word{n1, w1}, j)), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Pack.con(Nat.is_lt(n1, 32n), j1, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  match b0 m0:
    case True{} Some{+c1}:
      %Equal.sym(Bool, Nat.is_lt(n1, 32n), True{}, eb) : Sn.Pt.goal(x, n, d, pt, Fl.Pack.con(_, j1, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      %Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(j1), Some{c1}, em) : Sn.Pt.goal(x, n, d, pt, Fl.Pack.con.if(_, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      wcon.full(j1, n1, w1, c1, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, eb, em, t1, t2, o1, o2, g1, g2, h1, h2, ih)
    case True{} None{}:
      %Equal.sym(Bool, Nat.is_lt(n1, 32n), True{}, eb) : Sn.Pt.goal(x, n, d, pt, Fl.Pack.con(_, j1, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      %Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(j1), None{}, em) : Sn.Pt.goal(x, n, d, pt, Fl.Pack.con.if(_, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      wcon.box(Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.word{n1, w1}, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, (%Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(j1), None{}, em) : {Bits.if(Maybe.is_some(&2, Bool, _), n1) == False{} : Bool}; {==}), ih)
    case False{} _:
      %Equal.sym(Bool, Nat.is_lt(n1, 32n), False{}, eb) : Sn.Pt.goal(x, n, d, pt, Fl.Pack.con(_, j1, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      wcon.box(Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.word{n1, w1}, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, (%Equal.sym(Bool, Nat.is_lt(n1, 32n), False{}, eb) : {Bool.and(Maybe.is_some(&2, Bool, Pg.Program.unbit(j1)), _) == False{} : Bool}; K.and.f(Maybe.is_some(&2, Bool, Pg.Program.unbit(j1)))), ih)

def wcon.nil(v: Fl.Val, +j1: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +t1: Ss.T(Fl.Val.is_term(Fl.Val.ctor{j1, Fl.Val.nil{}})), +t2: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{j1, Fl.Val.nil{}}, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{j1, Fl.Val.nil{}}), Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)), +h2: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, j)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{v, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  Vf.val.at.f(7n, PackB, v,
    w => PackB{Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{w, Fl.Val.nil{}}}), Bits.of(Sv.Val.bit(Fl.Val.ctor{j1, Fl.Val.nil{}}), w)},
    w => PackB{Fl.Val.ctor{k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{w, Fl.Val.nil{}}}}, False{}},
    w => r => @+t0: Ss.T(Fl.Val.is_term(w)) -> @+o0: Ss.T(Re.Val.is_good(w, Re.Place.value{})) -> @+g0: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(w, j)} : Maybe<&2, Nt.Wd>} -> @+h0: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(w), Sv.Val.word(w, j)) -> {PackB.fl(r) == Bits.of(Sv.Val.bit(Fl.Val.ctor{j1, Fl.Val.nil{}}), w) : Bool} -> (Sn.Continue(x, n, d, room)) ->
      Sn.Pt.goal(x, n, d, pt, PackB.val(r), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))),
    w => t0 => o0 => g0 => h0 => fl => ih0 => wcon.box(Fl.Val.ctor{j1, Fl.Val.nil{}}, w, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, t1, t0, o1, o0, g1, g0, h1, h0, Equal.sym(Bool, False{}, Bits.of(Sv.Val.bit(Fl.Val.ctor{j1, Fl.Val.nil{}}), w), fl), ih0),
    {==},
    n1 => w1 => t0 => o0 => g0 => h0 => _ => ih0 => wcon.word(Nat.is_lt(n1, 32n), Pg.Program.unbit(j1), j1, n1, w1, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, {==}, {==}, t1, t0, o1, o0, g1, g0, h1, h0, ih0))(t2, o2, g2, h2, {==}, ih)

type PackM is Data:
  PackM{val: Fl.Val, bit: Maybe<&2, Bool>}

def PackM.val(r: PackM) -> Fl.Val:
  match r:
    case PackM{val, _}: val

def PackM.bit(r: PackM) -> Maybe<&2, Bool>:
  match r:
    case PackM{_, bit}: bit

def wcon.go(u: Fl.Val, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), +h2: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, j)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  Vf.val.at.f(4n, PackM, u,
    w => PackM{Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{w, Fl.Val.con{v, Fl.Val.nil{}}}), Sv.Val.bit(w)},
    w => PackM{Fl.Val.ctor{k0, Fl.Val.con{w, Fl.Val.con{v, Fl.Val.nil{}}}}, None{}},
    w => r => @+t0: Ss.T(Fl.Val.is_term(w)) -> @+o0: Ss.T(Re.Val.is_good(w, Re.Place.value{})) -> @+g0: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(w, i)} : Maybe<&2, Nt.Wd>} -> @+h0: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(w), Sv.Val.word(w, i)) -> {PackM.bit(r) == Sv.Val.bit(w) : Maybe<&2, Bool>} -> (Sn.Continue(x, n, d, room)) ->
      Sn.Pt.goal(x, n, d, pt, PackM.val(r), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))),
    w => t0 => o0 => g0 => h0 => bm => ih0 => wcon.box(w, v, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, t0, t2, o0, o2, g0, g2, h0, h2, (%bm : {Bits.of(_, v) == False{} : Bool}; bits.none(v)), ih0),
    {==},
    k1 => vs1 => t0 => o0 => g0 => h0 => _ => ih0 =>
      Vf.val.list_elim(vs1, z => Re.Val.is_good(Fl.Val.ctor{k1, z}, Re.Place.value{}),
        z => @+tz: Ss.T(Fl.Val.is_term(Fl.Val.ctor{k1, z})) -> @+gz: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.ctor{k1, z}, i)} : Maybe<&2, Nt.Wd>} -> @+hz: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{k1, z}), Sv.Val.word(Fl.Val.ctor{k1, z}, i)) -> (Sn.Continue(x, n, d, room)) ->
          Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{Fl.Val.ctor{k1, z}, Fl.Val.con{v, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))),
        o0, {==},
        oz => tz => gz => hz => ih1 => wcon.nil(v, k1, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, tz, t2, oz, o2, gz, g2, hz, h2, ih1),
        a1 => b1 => oz => tz => gz => hz => ih1 => wcon.box(Fl.Val.ctor{k1, Fl.Val.con{a1, b1}}, v, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, tz, t2, oz, o2, gz, g2, hz, h2, bits.none(v), ih1))(t0, g0, h0, ih0))(t1, o1, g1, h1, {==}, ih)

# All constructors
# ----------------

# the constructor s of n fields gets a cell in any case
def Plain(s: Nt.Special, +n: Nat) -> Bool:
  match s:
    case Nt.Special.zero{}:
      Nat.is_lt(0n, n)
    case Nt.Special.succ{}:
      Bool.not(Nat.is_eq(n, 1n))
    case Nt.Special.wnil{}:
      Nat.is_lt(0n, n)
    case Nt.Special.wcon{}:
      Bool.not(Nat.is_eq(n, 2n))
    case Nt.Special.u32{}:
      Bool.not(Nat.is_eq(n, 1n))
    case Nt.Special.none{}:
      True{}

def pack.plain(s: Nt.Special, +vs: Fl.Val, +k0: List<&2, Word(8n)>, h: Ss.T(Plain(s, Fl.Val.length(vs)))) -> {Fl.Val.pack.of(s, k0, vs) == Fl.Val.ctor{k0, vs} : Fl.Val}:
  Vf.pack.elim(s, k0, vs, s0 => u => r => Ss.T(Plain(s0, Fl.Val.length(u))) -> {r == Fl.Val.ctor{k0, u} : Fl.Val},
    h0 => K.ff({Fl.Val.nat{0n} == Fl.Val.ctor{k0, Fl.Val.nil{}} : Fl.Val}, h0),
    n => h0 => K.ff({Fl.Pack.nat(Nt.Nat.is_top(n), n, k0, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}) == Fl.Val.ctor{k0, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}} : Fl.Val}, h0),
    h0 => K.ff({Fl.Val.word{0n, WNil{}} == Fl.Val.ctor{k0, Fl.Val.nil{}} : Fl.Val}, h0),
    j => n => w => h0 => K.ff({Fl.Pack.con(Nat.is_lt(n, 32n), j, n, w, k0, Fl.Val.con{Fl.Val.ctor{j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}) == Fl.Val.ctor{k0, Fl.Val.con{Fl.Val.ctor{j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}} : Fl.Val}, h0),
    n => w => h0 => K.ff({Fl.Pack.u32(n, w, k0, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}) == Fl.Val.ctor{k0, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}} : Fl.Val}, h0),
    _ => _ => _ => {==})(h)

def special.plain(s: Nt.Special, es: List<&2, Nt.Exp>, +k0: List<&2, Word(8n)>, +c: Nt.Ins, h: Ss.T(Plain(s, List.length(&2, Nt.Exp, es)))) -> {Sl.Ctor.special(s, k0, es, c) == Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, es)}, es, c} : Nt.Ins}:
  match s es:
    case Nt.Special.zero{} _:
      {==}
    case Nt.Special.wnil{} _:
      {==}
    case Nt.Special.none{} _:
      {==}
    case Nt.Special.succ{} Nil{}:
      {==}
    case Nt.Special.succ{} Con{+e1, Nil{}}:
      K.ff({Sl.Ctor.special(Nt.Special.succ{}, k0, Con{e1, Nil{}}, c) == Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Con{e1, Nil{}})}, Con{e1, Nil{}}, c} : Nt.Ins}, h)
    case Nt.Special.succ{} Con{_, Con{_, _}}:
      {==}
    case Nt.Special.u32{} Nil{}:
      {==}
    case Nt.Special.u32{} Con{+e1, Nil{}}:
      K.ff({Sl.Ctor.special(Nt.Special.u32{}, k0, Con{e1, Nil{}}, c) == Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Con{e1, Nil{}})}, Con{e1, Nil{}}, c} : Nt.Ins}, h)
    case Nt.Special.u32{} Con{_, Con{_, _}}:
      {==}
    case Nt.Special.wcon{} Nil{}:
      {==}
    case Nt.Special.wcon{} Con{_, Nil{}}:
      {==}
    case Nt.Special.wcon{} Con{+e1, Con{+e2, Nil{}}}:
      K.ff({Sl.Ctor.special(Nt.Special.wcon{}, k0, Con{e1, Con{e2, Nil{}}}, c) == Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Con{e1, Con{e2, Nil{}}})}, Con{e1, Con{e2, Nil{}}}, c} : Nt.Ins}, h)
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}}:
      {==}

def atoms.held(p: Sp.Pt, -as: List<&2, Fl.Atom>, -vs: Fl.Val, w: Sa.Atoms.word(p, as, vs)) -> Ss.T(Re.Val.is_good(vs, Re.Place.held{})):
  match p w:
    case Sp.Pt{_, _, _, _, _, _, _} Tuple{good, _}:
      good

def ctor.plain(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +s: Nt.Special, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: Ss.T(Fl.Atoms.fit(as)),
  +size: Ss.T(Fl.Fields.fit(List.length(&2, Fl.Atom, as))), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: Ss.T(Fl.Atoms.are_terms(Sp.Pt.e(pt), as)), +pl: Ss.T(Plain(s, List.length(&2, Fl.Atom, as))), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(s, k0, vs), Sl.Ctor.special(s, k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d))):
  +len = Sa.vals.length(as, Sp.Pt.e(pt), vs, ev)
  +w = Sa.atoms.word(as, pt, x, fine, Nat.add(List.length(&2, Fl.Atom, as), room), at, fa, vs, ev)
  %Equal.sym(Fl.Val, Fl.Val.pack.of(s, k0, vs), Fl.Val.ctor{k0, vs}, pack.plain(s, vs, k0, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Plain(s, _)); pl))) : Sn.Pt.goal(x, n, d, pt, _, Sl.Ctor.special(s, k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)))
  %Equal.sym(Nt.Ins, Sl.Ctor.special(s, k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)), Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as))}, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)}, special.plain(s, Sp.Pt.exps(pt, as), k0, Sn.Pt.bind(pt, d), (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), List.length(&2, Fl.Atom, as), Sa.exps.length(as, Sp.Pt.env(pt))) : Ss.T(Plain(s, _)); pl))) : Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{k0, vs}, _)
  plain.go(x, fine, n, k0, as, d, room, pt, at, vs, len, K.and.l(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), Nat.is_lt(List.length(&2, Fl.Atom, as), 16n), size), K.and.r(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), Nat.is_lt(List.length(&2, Fl.Atom, as), 16n), size),
    Sa.vals.fields(as, Sp.Pt.e(pt), vs, ev, atoms.held(pt, as, vs, w), terms), w, ih)

def succ.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(u)), i: Hp.Ex(Sv.Ad, j => St.Given(pt, a, u, j)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+j, Tuple{good, Tuple{g, holds}}}:
      succ.go(u, x, fine, n, k0, es, a, d, room, pt, at, j, term, good, g, holds, ih)

def succ.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +vs: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, a), Some{Fl.Val.nil{}}, vs), +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, vs), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{+e1, Tuple{e2, e3}}}}:
      %e3 : Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, _), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      %K.some.inj(Fl.Val, Fl.Val.nil{}, us, e2) : Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, _}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      succ.given(x, fine, n, k0, es, a, d, room, pt, at, u, So.term.of(Sp.Pt.val(pt, a), u, e1, ta), St.given.word(pt, a, u, Sn.atom.word(a, pt, x, fine, Nat.add(1n, room), at, fa, u, e1)), ih)

def u32.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(u)), i: Hp.Ex(Sv.Ad, j => St.Given(pt, a, u, j)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+j, Tuple{good, Tuple{g, holds}}}:
      u32.go(u, x, fine, n, k0, es, a, d, room, pt, at, j, term, good, g, holds, ih)

def u32.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +vs: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, a), Some{Fl.Val.nil{}}, vs), +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, vs), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{+e1, Tuple{e2, e3}}}}:
      %e3 : Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, _), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      %K.some.inj(Fl.Val, Fl.Val.nil{}, us, e2) : Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u, _}), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      u32.given(x, fine, n, k0, es, a, d, room, pt, at, u, So.term.of(Sp.Pt.val(pt, a), u, e1, ta), St.given.word(pt, a, u, Sn.atom.word(a, pt, x, fine, Nat.add(1n, room), at, fa, u, e1)), ih)

def wcon.given(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), p1: Hp.Ex(Sv.Ad, j => St.Given(pt, a, u, j)), p2: Hp.Ex(Sv.Ad, j => St.Given(pt, b, v, j)), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  match p1 p2:
    case Tuple{+i, Tuple{o1, Tuple{g1, h1}}} Tuple{+j, Tuple{o2, Tuple{g2, h2}}}:
      wcon.go(u, v, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, ih)

def wcon.at2(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +fb: Ss.T(Fl.Atom.fits(b)), +u: Fl.Val, +e1: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +us: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, b), Some{Fl.Val.nil{}}, us),
  +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), +tb: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), b)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, us}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+v, Tuple{+zs, Tuple{+e2, Tuple{e3, e4}}}}:
      %e4 : Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, _}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      %K.some.inj(Fl.Val, Fl.Val.nil{}, zs, e3) : Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, _}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      wcon.given(x, fine, n, k0, es, a, b, d, room, pt, at, u, v, So.term.of(Sp.Pt.val(pt, a), u, e1, ta), So.term.of(Sp.Pt.val(pt, b), v, e2, tb),
        St.given.word(pt, a, u, Sn.atom.word(a, pt, x, fine, Nat.add(2n, room), at, fa, u, e1)), St.given.word(pt, b, v, Sn.atom.word(b, pt, x, fine, Nat.add(2n, room), at, fb, v, e2)), ih)

def wcon.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +fb: Ss.T(Fl.Atom.fits(b)), +vs: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, a), Fl.Atom.vals(Sp.Pt.e(pt), [b]), vs), +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), +tb: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), b)), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, vs), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{+e1, Tuple{e2, e3}}}}:
      %e3 : Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, _), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      wcon.at2(x, fine, n, k0, es, a, b, d, room, pt, at, fa, fb, u, e1, us, Sa.vals.con(Sp.Pt.val(pt, b), Some{Fl.Val.nil{}}, us, e2), ta, tb, ih)

def ctor.go(s: Nt.Special, as: List<&2, Fl.Atom>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: Ss.T(Fl.Atoms.fit(as)), +size: Ss.T(Fl.Fields.fit(List.length(&2, Fl.Atom, as))), +vs: Fl.Val,
  +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: Ss.T(Fl.Atoms.are_terms(Sp.Pt.e(pt), as)), +es: {Nt.Special.of(k0) == s : Nt.Special}, ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(s, k0, vs), Sl.Ctor.special(s, k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d))):
  match s as:
    case Nt.Special.zero{} Nil{}:
      K.ff(Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.zero{}, k0, vs), Sl.Ctor.special(Nt.Special.zero{}, k0, Sp.Pt.exps(pt, Nil{}), Sn.Pt.bind(pt, d))), size)
    case Nt.Special.zero{} Con{+a, +rest}:
      ctor.plain(x, fine, n, Nt.Special.zero{}, k0, Con{a, rest}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wnil{} Nil{}:
      K.ff(Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wnil{}, k0, vs), Sl.Ctor.special(Nt.Special.wnil{}, k0, Sp.Pt.exps(pt, Nil{}), Sn.Pt.bind(pt, d))), size)
    case Nt.Special.wnil{} Con{+a, +rest}:
      ctor.plain(x, fine, n, Nt.Special.wnil{}, k0, Con{a, rest}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.none{} +as0:
      ctor.plain(x, fine, n, Nt.Special.none{}, k0, as0, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.succ{} Nil{}:
      K.ff(Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, vs), Sl.Ctor.special(Nt.Special.succ{}, k0, Sp.Pt.exps(pt, Nil{}), Sn.Pt.bind(pt, d))), size)
    case Nt.Special.succ{} Con{+a, Nil{}}:
      succ.at(x, fine, n, k0, es, a, d, room, pt, at, K.and.l(Fl.Atom.fits(a), True{}, fa), vs, Sa.vals.con(Sp.Pt.val(pt, a), Some{Fl.Val.nil{}}, vs, ev), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), a), True{}, terms), ih)
    case Nt.Special.succ{} Con{+a, Con{+b, +rest}}:
      ctor.plain(x, fine, n, Nt.Special.succ{}, k0, Con{a, Con{b, rest}}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.u32{} Nil{}:
      K.ff(Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, vs), Sl.Ctor.special(Nt.Special.u32{}, k0, Sp.Pt.exps(pt, Nil{}), Sn.Pt.bind(pt, d))), size)
    case Nt.Special.u32{} Con{+a, Nil{}}:
      u32.at(x, fine, n, k0, es, a, d, room, pt, at, K.and.l(Fl.Atom.fits(a), True{}, fa), vs, Sa.vals.con(Sp.Pt.val(pt, a), Some{Fl.Val.nil{}}, vs, ev), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), a), True{}, terms), ih)
    case Nt.Special.u32{} Con{+a, Con{+b, +rest}}:
      ctor.plain(x, fine, n, Nt.Special.u32{}, k0, Con{a, Con{b, rest}}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wcon{} Nil{}:
      K.ff(Sn.Pt.goal(x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, vs), Sl.Ctor.special(Nt.Special.wcon{}, k0, Sp.Pt.exps(pt, Nil{}), Sn.Pt.bind(pt, d))), size)
    case Nt.Special.wcon{} Con{+a, Nil{}}:
      ctor.plain(x, fine, n, Nt.Special.wcon{}, k0, Con{a, Nil{}}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wcon{} Con{+a, Con{+b, Nil{}}}:
      wcon.at(x, fine, n, k0, es, a, b, d, room, pt, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa), K.and.l(Fl.Atom.fits(b), True{}, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa)), vs,
        Sa.vals.con(Sp.Pt.val(pt, a), Fl.Atom.vals(Sp.Pt.e(pt), [b]), vs, ev), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atoms.are_terms(Sp.Pt.e(pt), [b]), terms), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), b), True{}, K.and.r(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atoms.are_terms(Sp.Pt.e(pt), [b]), terms)), ih)
    case Nt.Special.wcon{} Con{+a, Con{+b, Con{+c, +rest}}}:
      ctor.plain(x, fine, n, Nt.Special.wcon{}, k0, Con{a, Con{b, Con{c, rest}}}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)

# the constructor ANode of the values us
def node.two(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +fb: Ss.T(Fl.Atom.fits(b)), +u: Fl.Val, +e1: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +us: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, b), Some{Fl.Val.nil{}}, us),
  +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), +tb: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), b)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, us}}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match i:
    case Tuple{+v, Tuple{+zs, Tuple{+e2, Tuple{e3, e4}}}}:
      %e4 : Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, _}}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
      %K.some.inj(Fl.Val, Fl.Val.nil{}, zs, e3) : Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, _}}}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
      Mk.node(x, fine, n, a, b, d, room, pt, at, u, v, Sn.atom.word(a, pt, x, fine, Nat.add(2n, room), at, fa, u, e1), Sn.atom.word(b, pt, x, fine, Nat.add(2n, room), at, fb, v, e2), So.term.of(Sp.Pt.val(pt, a), u, e1, ta), So.term.of(Sp.Pt.val(pt, b), v, e2, tb), ih)

def node.one(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +fb: Ss.T(Fl.Atom.fits(b)), +vs: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, a), Fl.Atom.vals(Sp.Pt.e(pt), [b]), vs),
  +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), +tb: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), b)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), vs}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{+e1, Tuple{e2, e3}}}}:
      %e3 : Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), _}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
      node.two(x, fine, n, a, b, d, room, pt, at, fa, fb, u, e1, us, Sa.vals.con(Sp.Pt.val(pt, b), Some{Fl.Val.nil{}}, us, e2), ta, tb, ih)

def node.op(as: List<&2, Fl.Atom>, two: {List.length(&2, Fl.Atom, as) == 2n : Nat}, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: Ss.T(Fl.Atoms.fit(as)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: Ss.T(Fl.Atoms.are_terms(Sp.Pt.e(pt), as)), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), vs}, Nt.Ins.call{Sl.Rt.node(), Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)}):
  match as two:
    case Nil{} t:
      K.zero.succ(Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), vs}, Nt.Ins.call{Sl.Rt.node(), Nil{}, Sn.Pt.bind(pt, d)}), 1n, t)
    case Con{+a, Nil{}} t:
      K.zero.succ(Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), vs}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)}), 0n, K.succ.inj(0n, 1n, t))
    case Con{+a, Con{+b, Nil{}}} _:
      node.one(x, fine, n, a, b, d, room, pt, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa), K.and.l(Fl.Atom.fits(b), True{}, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa)), vs, Sa.vals.con(Sp.Pt.val(pt, a), Fl.Atom.vals(Sp.Pt.e(pt), [b]), vs, ev), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atoms.are_terms(Sp.Pt.e(pt), [b]), terms), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), b), True{}, K.and.r(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atoms.are_terms(Sp.Pt.e(pt), [b]), terms)), ih)
    case Con{+a, Con{+b, Con{+c, +rest}}} t:
      K.zero.succ(Sn.Pt.goal(x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), vs}, Nt.Ins.call{Sl.Rt.node(), Sp.Pt.exps(pt, Con{a, Con{b, Con{c, rest}}}), Sn.Pt.bind(pt, d)}), List.length(&2, Fl.Atom, rest), Equal.sym(Nat, 1n+List.length(&2, Fl.Atom, rest), 0n, K.succ.inj(1n+List.length(&2, Fl.Atom, rest), 0n, K.succ.inj(2n+List.length(&2, Fl.Atom, rest), 1n, t))))

# the constructor k0 of the kind t
def ctor.kind(t: Sl.Tree, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: Ss.T(Fl.Atoms.fit(as)), +size: Ss.T(Fl.Fields.fit(List.length(&2, Fl.Atom, as))), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: Ss.T(Fl.Atoms.are_terms(Sp.Pt.e(pt), as)),
  ih: Sn.Continue(x, n, d, room), i: Mk.Is.of(t, k0, List.length(&2, Fl.Atom, as))) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.pack(k0, vs), Sl.Ctor.ins(t, k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d))):
  match t i:
    case Sl.Tree.none{} _:
      ctor.go(Nt.Special.of(k0), as, x, fine, n, k0, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Sl.Tree.leaf{} _:
      ctor.go(Nt.Special.of(k0), as, x, fine, n, k0, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Sl.Tree.node{} Tuple{name, two}:
      %Equal.sym(List<&2, Word(8n)>, k0, Sl.Name.node(), name) : Sn.Pt.goal(x, n, d, pt, Fl.Val.pack(_, vs), Nt.Ins.call{Sl.Rt.node(), Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)})
      node.op(as, two, x, fine, n, d, room, pt, at, fa, vs, ev, terms, ih)

def ctor.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.ctor{k0, as})), +v: Fl.Val, i: So.Mapped(Fl.Atom.vals(Sp.Pt.e(pt), as), vs => Fl.Val.pack(k0, vs), v),
  +terms: Ss.T(Fl.Op.is_fine(Fl.Op.ctor{k0, as}, Sp.Pt.e(pt))), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, v, Sl.Op.ins(Fl.Op.ctor{k0, as}, Sp.Pt.env(pt), Sp.Pt.n(pt), Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+vs, Tuple{+ev, e3}}:
      %e3 : Sn.Pt.goal(x, n, d, pt, _, Sl.Op.ins(Fl.Op.ctor{k0, as}, Sp.Pt.env(pt), Sp.Pt.n(pt), Sn.Pt.bind(pt, d)))
      %Equal.sym(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), List.length(&2, Fl.Atom, as), Sa.exps.length(as, Sp.Pt.env(pt))) : Sn.Pt.goal(x, n, d, pt, Fl.Val.pack(k0, vs), Sl.Ctor.ins(Sl.Tree.of(k0, _), k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)))
      ctor.kind(Sl.Tree.of(k0, List.length(&2, Fl.Atom, as)), x, fine, n, k0, as, d, room, pt, at, K.and.l(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), fits), K.and.r(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), fits), vs, ev, terms, ih, Mk.of(k0, List.length(&2, Fl.Atom, as)))

def sim.ctor(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, Nat.add(List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.ctor{k0, as})), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.ctor{k0, as}, d}, p):
  So.step.op(x, n, p, Fl.Op.ctor{k0, as}, d,
    +v => +ev => +terms => ctor.op(x, fine, n, k0, as, d, room, p, at, fits, v, So.mapped(Fl.Atom.vals(Sp.Pt.e(p), as), vs => Fl.Val.pack(k0, vs), v, ev), terms, ih))

# Lists
# -----

def con.use(+x: Ss.Fix, +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, good: Ss.T(Re.Val.is_good(Fl.Val.con{u, v}, Re.Place.value{})), ih: Sn.Continue(x, 1n+p, d, room),
  r: Ss.Gives(x, 2n, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.con{u, v}), Ss.Helper.run(x, p, Sl.Rt.cons(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt)))) -> Sn.Pt.goal(x, 1n+p, d, pt, Fl.Val.con{u, v}, Nt.Ins.call{Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match r:
    case Tuple{+w, Tuple{+l, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      Sc.call.ret(x, Sn.Code.steps(x), 1n, p, Sn.Pt.next(pt, d, Fl.Val.con{u, v}), Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), [Sv.Val.word(u, i), Sv.Val.word(v, j)], w, l,
        Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), Sv.Val.word(u, i), [Sv.Val.word(v, j)], g1, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(v, j), g2)), g,
        Sa.bind.point(x, 1n+p, d, 2n, room, pt, at, Fl.Val.con{u, v}, l, live, after, w, holds, good, ih))

def con.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(u)), i1: Hp.Ex(Sv.Ad, j => St.Given(pt, a, u, j)), i2: Hp.Ex(Sv.Ad, j => St.Given(pt, b, v, j)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.con{u, v}, Nt.Ins.call{Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match n i1 i2:
    case 0n _ _:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Sn.Pt.next(pt, d, Fl.Val.con{u, v}), Sn.Pt.run(x, pt, 0n, Nt.Ins.call{Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}), {==}, {==})
    case 1n+(+p) Tuple{+i, Tuple{+o1, Tuple{+g1, h1}}} Tuple{+j, Tuple{+o2, Tuple{+g2, h2}}}:
      +good = K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), term, o1), o2)
      con.use(x, p, a, b, d, room, pt, at, u, v, i, j, g1, g2, good, ih,
        Ss.cons(x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(2n, room), pt, at), Sa.at.room(x, 2n, room, pt, at, {==}), u, v, good, Sv.Val.word(u, i), Sv.Val.word(v, j), h1, h2, p))

def con.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.con{a, b})), +y: Fl.Val,
  i: So.Both(Sp.Pt.val(pt, a), Sp.Pt.val(pt, b), x => y => Some{Fl.Val.con{x, y}}, y), +terms: Ss.T(Fl.Op.is_fine(Fl.Op.con{a, b}, Sp.Pt.e(pt))), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, y, Nt.Ins.call{Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match i:
    case Tuple{+u, Tuple{+v, Tuple{+e1, Tuple{+e2, e3}}}}:
      %K.some.inj(Fl.Val, Fl.Val.con{u, v}, y, e3) : Sn.Pt.goal(x, n, d, pt, _, Nt.Ins.call{Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
      con.go(n, x, fine, a, b, d, room, pt, at, u, v, So.term.of(Sp.Pt.val(pt, a), u, e1, terms), St.given.word(pt, a, u, Sn.atom.word(a, pt, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u, e1)),
        St.given.word(pt, b, v, Sn.atom.word(b, pt, x, fine, Nat.add(2n, room), at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), v, e2)), ih)

def sim.con(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.con{a, b})), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.con{a, b}, d}, p):
  So.step.op(x, n, p, Fl.Op.con{a, b}, d,
    +v => +ev => +terms => con.op(x, fine, n, a, b, d, room, p, at, fits, v, So.both(Sp.Pt.val(p, a), Sp.Pt.val(p, b), x => y => Some{Fl.Val.con{x, y}}, v, ev), terms, ih))
