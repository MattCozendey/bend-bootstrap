# New blocks go to a role
# =======================
#
# Written by mkblocks2.py. A row brings a block with all that it needs and the role does not have. After it the role has the same blocks as the side of the link.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./opens.bend as Op
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt
import ./rows.bend as R
import ./line.bend as Ln

import ../../nest.bend as Ne
import ./tables.bend as Tb
import ./cut.bend as Cu
import ./cut_go.bend as Cg
import ./evict.bend as Ec
import ./over.bend as Ov
import ./sees.bend as Se
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./row_start.bend as Rw
import ./row_shut.bend as Rh

def So(b: Bool) -> Data:
  {b == True{} : Bool}

type Row is Data:
  Row{f: R.Fix, l: L.Link, v: L.View, g: Ro.Blocks(), u: Ro.Talk}

def with.know(q: Row) -> Data:
  match q:
    case Row{+f, _, v, g, _}:
      Cg.Has(g, v, R.Fix.d(f))

def with.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+f, +l, +v, +g, _}:
      {Ta.role4(R.Fix.d(f), Ec.with(l, R.Fix.w(f), v), R.Fix.w(f), k) == Rt.with4(Ta.role4(R.Fix.d(f), l, R.Fix.w(f), k), Ro.Table.get(~Bo.Item, g, k)) : Ta.Four}

def seen.with(s: L.Side, -v: L.View) -> {Ts.seen(L.Side.with_view(s, v)) == Ts.Seen{v, L.Side.keys(s), L.Side.open(s)} : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with.each(+q: Row, +h: with.know(q), +k: U32) -> with.goal(q, k):
  match q:
    case Row{+f, +l, +v, +g, _}:
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, g, k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item(R.Fix.d(f), i)), Ev.out(j => {Ro.Table.get(~Bo.Item, g, j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), j), i => I.item(R.Fix.d(f), i)) : Maybe<&2, Bo.Item>}, h, k)) : {Ta.role4(R.Fix.d(f), Ec.with(l, R.Fix.w(f), v), R.Fix.w(f), k) == Rt.with4(Ta.role4(R.Fix.d(f), l, R.Fix.w(f), k), _) : Ta.Four}
      %Equal.sym(Ta.Four, Ta.role4(R.Fix.d(f), Ec.with(l, R.Fix.w(f), v), R.Fix.w(f), k), Ln.role.of(R.Fix.d(f), L.Link.calls(Ec.with(l, R.Fix.w(f), v)), Ts.seen(L.Link.side(Ec.with(l, R.Fix.w(f), v), R.Fix.w(f))), R.Fix.w(f), k), Ln.role.is(R.Fix.d(f), Ec.with(l, R.Fix.w(f), v), R.Fix.w(f), k)) : {_ == Rt.with4(Ta.role4(R.Fix.d(f), l, R.Fix.w(f), k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item(R.Fix.d(f), i))) : Ta.Four}
      %Equal.sym(L.Dict(L.Call), L.Link.calls(Ec.with(l, R.Fix.w(f), v)), L.Link.calls(l), At.set.calls(l, R.Fix.w(f), L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v))) : {Ln.role.of(R.Fix.d(f), _, Ts.seen(L.Link.side(Ec.with(l, R.Fix.w(f), v), R.Fix.w(f))), R.Fix.w(f), k) == Rt.with4(Ta.role4(R.Fix.d(f), l, R.Fix.w(f), k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item(R.Fix.d(f), i))) : Ta.Four}
      %Equal.sym(L.Side, L.Link.side(Ec.with(l, R.Fix.w(f), v), R.Fix.w(f)), L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v), Rw.side.set(l, R.Fix.w(f), L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v))) : {Ln.role.of(R.Fix.d(f), L.Link.calls(l), Ts.seen(_), R.Fix.w(f), k) == Rt.with4(Ta.role4(R.Fix.d(f), l, R.Fix.w(f), k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item(R.Fix.d(f), i))) : Ta.Four}
      %Equal.sym(Ts.Seen, Ts.seen(L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v)), Ts.Seen{v, L.Side.keys(L.Link.side(l, R.Fix.w(f))), L.Side.open(L.Link.side(l, R.Fix.w(f)))}, seen.with(L.Link.side(l, R.Fix.w(f)), v)) : {Ln.role.of(R.Fix.d(f), L.Link.calls(l), _, R.Fix.w(f), k) == Rt.with4(Ta.role4(R.Fix.d(f), l, R.Fix.w(f), k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item(R.Fix.d(f), i))) : Ta.Four}
      {==}

# the talk with the new blocks
def talks(+f: R.Fix, +l: L.Link, +v: L.View, +g: Ro.Blocks(), +u: Ro.Talk, +hg: Cg.Has(g, v, R.Fix.d(f)), ho: Op.Once(~Bo.Item, g), ht: Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u)) -> Ta.Talks(Ec.with(l, R.Fix.w(f), v), R.Fix.d(f), R.Fix.w(f), Sa.with(u, g)):
  Rt.having(R.Fix.d(f), l, Ec.with(l, R.Fix.w(f), v), R.Fix.w(f), u, g, ho, ht, Ev.in(~Row, ~with.know, ~with.goal, ~with.each, Row{f, l, v, g, u}, hg))

def idle.with(s: L.Side, -v: L.View) -> {L.Side.is_idle(L.Side.with_view(s, v)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}

def awake(+l: L.Link, +w: L.Who, +v: L.View, h: R.Awake(l, w)) -> R.Awake(Ec.with(l, w, v), w):
  %Equal.sym(L.Side, L.Link.side(Ec.with(l, w, v), w), L.Side.with_view(L.Link.side(l, w), v), Rw.side.set(l, w, L.Side.with_view(L.Link.side(l, w), v))) : {L.Side.is_idle(_) == True{} : Bool}
  %Equal.sym(Bool, L.Side.is_idle(L.Side.with_view(L.Link.side(l, w), v)), L.Side.is_idle(L.Link.side(l, w)), idle.with(L.Link.side(l, w), v)) : {_ == True{} : Bool}
  h

def keeps(+f: R.Fix, +l: L.Link, +v: L.View, +over: Bool, +row: I.Row, +k: R.Keeps(f, l, over, row), fm: St.Fine(Ec.with(l, R.Fix.w(f), v), R.mid(f, over, row), Nil{}, 0n, 0n)) -> R.Keeps(f, Ec.with(l, R.Fix.w(f), v), over, row):
  R.keeps.of(f, l, Ec.with(l, R.Fix.w(f), v), over, row, over, row, k, fm, Ts.others.set(R.Fix.d(f), l, R.Fix.w(f), L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v)), R.fewer.bones(l, Ec.with(l, R.Fix.w(f), v), Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(Ec.with(l, R.Fix.w(f), v)), L.Link.shapes(l), At.set.shapes(l, R.Fix.w(f), L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v)))),
    R.quiet.set(l, R.Fix.w(f), L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v)), awake(l, R.Fix.w(f), v, R.keeps.awake(f, l, over, row, k)))

# where the block is
# ------------------

def dead.no(s: L.Side, h: {L.Side.is_idle(s) == True{} : Bool}) -> So(Bool.not(L.Side.is_dead(s))):
  match s h:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}} _:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}} e:
      e
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}} _:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}} e:
      e

def view.with(s: L.Side, -v: L.View) -> {L.Side.view(L.Side.with_view(s, v)) == v : L.View}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cells.of(+f: R.Fix, +l: L.Link, +v: L.View, +over: Bool, +row: I.Row, +n: U32, +c: U32, fm: St.Fine(Ec.with(l, R.Fix.w(f), v), R.mid(f, over, row), Nil{}, 0n, 0n)) -> So(Tt.so(I.is_at(Tr.Tree.get(~U32, L.View.has(v), n), c), I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), n))):
  +e = {Equal.trans(L.View, L.Side.view(L.Link.side(Ec.with(l, R.Fix.w(f), v), R.Fix.w(f))), L.Side.view(L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v)), v, Equal.cong(L.Side, L.View, z => L.Side.view(z), L.Link.side(Ec.with(l, R.Fix.w(f), v), R.Fix.w(f)), L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v), Rw.side.set(l, R.Fix.w(f), L.Side.with_view(L.Link.side(l, R.Fix.w(f)), v))), view.with(L.Link.side(l, R.Fix.w(f)), v)) : {L.Side.view(L.Link.side(Ec.with(l, R.Fix.w(f), v), R.Fix.w(f))) == v : L.View}}
  %e : So(Tt.so(I.is_at(Tr.Tree.get(~U32, L.View.has(_), n), c), I.is_at(Tr.Tree.get(~U32, L.View.cells(_), c), n)))
  Ge.node_cell(Ec.with(l, R.Fix.w(f), v), R.Fix.d(f), R.Fix.g(f), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, Some{row}}}, Fr.fine.spots(Ec.with(l, R.Fix.w(f), v), R.mid(f, over, row), Nil{}, 0n, 0n, fm), R.Fix.w(f), c, n, 0)

def same.cell(m: Maybe<&2, U32>, +n: U32, h: So(Maybe.is_some(&2, U32, m))) -> So(I.is_at(m, Maybe.default(&2, U32, m, 0))):
  match m:
    case Some{+c}:
      At.eq.refl(c)
    case None{}:
      K.ff(So(False{}), h)

def cell(+f: R.Fix, +l: L.Link, +v: L.View, +over: Bool, +row: I.Row, +g: Ro.Blocks(), +n: U32, +hg: Cg.Has(g, v, R.Fix.d(f)), hs: So(Cu.seen(v, n)), fm: St.Fine(Ec.with(l, R.Fix.w(f), v), R.mid(f, over, row), Nil{}, 0n, 0n)) -> {Ro.Table.get(~Bo.Item, g, L.View.cell(v, n)) == I.item(R.Fix.d(f), n) : Maybe<&2, Bo.Item>}:
  +c = {L.View.cell(v, n) : U32}
  Cg.cell.is(Tr.Tree.get(~U32, L.View.cells(v), c), v, g, R.Fix.d(f), n, c, {==}, Tt.so.get(I.is_at(Tr.Tree.get(~U32, L.View.has(v), n), c), I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), n), same.cell(Tr.Tree.get(~U32, L.View.has(v), n), n, hs), cells.of(f, l, v, over, row, n, c, fm)),
    Ev.out(j => {Ro.Table.get(~Bo.Item, g, j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), j), i => I.item(R.Fix.d(f), i)) : Maybe<&2, Bo.Item>}, hg, c))

# All of it
# ---------

def Cutted(+f: R.Fix, +l: L.Link, +v: L.View, +ss: Bl.Slices(), +over: Bool, +row: I.Row, +u: Ro.Talk, +n: U32, +g: Ro.Blocks()) -> Data:
  K.P2(R.Keeps(f, Ec.with(l, R.Fix.w(f), v), over, row), K.P2(Ta.Talks(Ec.with(l, R.Fix.w(f), v), R.Fix.d(f), R.Fix.w(f), Sa.with(u, g)), K.P2({Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{}, List.reverse(&2, Ro.Slice<L.Body>, ss), Ln.heap(f)), R.Fix.ns(f), Some{Ro.Talk.got(u)}) == Some{g} : Maybe<&2, Ro.Blocks()>}, {Ro.Table.get(~Bo.Item, g, L.View.cell(v, n)) == I.item(R.Fix.d(f), n) : Maybe<&2, Bo.Item>})))

# LAW: after the cut
def cutted(+f: R.Fix, +l: L.Link, +v: L.View, +ss: Bl.Slices(), -room: Nat, +over: Bool, +row: I.Row, +u: Ro.Talk, +n: U32, +k: R.Keeps(f, l, over, row), ht: Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u), h: Cg.Done(Some{L.Cut{v, ss, room}}, l, R.Fix.w(f), R.mid(f, over, row), Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u), n)) -> Cutted(f, l, v, ss, over, row, u, n, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u))):
  match h:
    case Tuple{Tuple{+fm, Tuple{+ha, Tuple{+hg, +ho}}}, hs}:
      Tuple{keeps(f, l, v, over, row, k, fm), Tuple{talks(f, l, v, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u)), u, hg, ho, ht), Tuple{Bl.slices.read(List.reverse(&2, Ro.Slice<L.Body>, ss), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f), Ro.Talk.got(u), Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u)), ha), cell(f, l, v, over, row, Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u)), n, hg, hs, fm)}}}

type Got is Data:
  Got{l: L.Link, d: I.Items(), w: L.Who, u: Ro.Talk}

def has.know(q: Got) -> Data:
  match q:
    case Got{l, d, w, u}:
      Ta.Talks(l, d, w, u)

def has.goal(q: Got, +k: U32) -> Data:
  match q:
    case Got{l, d, w, u}:
      {Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), i => I.item(d, i)) : Maybe<&2, Bo.Item>}

def has.each(+q: Got, +h: has.know(q), +k: U32) -> has.goal(q, k):
  match q:
    case Got{+l, +d, +w, +u}:
      Rh.got.at(l, d, w, u, h, k)

# LAW: the cut for a talk of the row
def cut(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, +u: Ro.Talk, +n: U32, +room: Nat, +k: R.Keeps(f, l, over, row), +ht: Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u), +hn: So(I.l.node(l, n))) -> Cg.Done(L.Link.cut(l, R.Fix.w(f), n, room), l, R.Fix.w(f), R.mid(f, over, row), Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u), n):
  Cg.cut(l, R.Fix.w(f), R.mid(f, over, row), Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u), R.Fix.a(f), n, room, dead.no(L.Link.side(l, R.Fix.w(f)), R.keeps.awake(f, l, over, row, k)), R.keeps.blocks(f, l, over, row, k), hn,
    Ev.in(~Got, ~has.know, ~has.goal, ~has.each, Got{l, R.Fix.d(f), R.Fix.w(f), u}, ht), Rh.once.got(u, Rh.talks.once(l, R.Fix.d(f), R.Fix.w(f), u, ht)), R.keeps.fine(f, l, over, row, k))
