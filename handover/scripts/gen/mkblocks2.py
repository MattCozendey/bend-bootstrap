# mkblocks2.py: writes row_cut.bend: new blocks go to the role
from talkhead import *
exec(open('mkshut.py').read().split("t=f'''")[0])
MM='R.mid(f, over, row)'
MD='Ec.with(l, '+W_+', v)'
GG='Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u))'
SW='L.Side.with_view(L.Link.side(l, '+W_+'), v)'
SIDE_='L.Link.side(l, '+W_+')'
KO='R.Keeps(f, l, over, row)'
RD=lambda g:f'{{Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{{}}, List.reverse(&2, Ro.Slice<L.Body>, ss), Ln.heap(f)), R.Fix.ns(f), Some{{Ro.Talk.got(u)}}) == Some{{{g}}} : Maybe<&2, Ro.Blocks()>}}'
CUT=lambda x:f'Cg.Done({x}, l, {W_}, {MM}, Nil{{}}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u), n)'
t=f'''# New blocks go to a role
# =======================
#
# Written by mkblocks2.py. A row brings a block with all that it needs and the role does not have. After it the role has the same blocks as the side of the link.

{imp}import ../../nest.bend as Ne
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
  {{b == True{{}} : Bool}}

type Row is Data:
  Row{{f: R.Fix, l: L.Link, v: L.View, g: Ro.Blocks(), u: Ro.Talk}}

def with.know(q: Row) -> Data:
  match q:
    case Row{{+f, _, v, g, _}}:
      Cg.Has(g, v, {D})

def with.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{{+f, +l, +v, +g, _}}:
      {{{T4(MD)} == Rt.with4({T4('l')}, Ro.Table.get(~Bo.Item, g, k)) : Ta.Four}}

def seen.with(s: L.Side, -v: L.View) -> {{Ts.seen(L.Side.with_view(s, v)) == Ts.Seen{{v, L.Side.keys(s), L.Side.open(s)}} : Ts.Seen}}:
  match s:
    case L.Side{{{', '.join(['_']*14)}}}:
      {{==}}

def with.each(+q: Row, +h: with.know(q), +k: U32) -> with.goal(q, k):
  match q:
    case Row{{+f, +l, +v, +g, _}}:
      %Equal.sym({IT}, Ro.Table.get(~Bo.Item, g, k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item({D}, i)), Ev.out(j => {{Ro.Table.get(~Bo.Item, g, j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), j), i => I.item({D}, i)) : {IT}}}, h, k)) : {{{T4(MD)} == Rt.with4({T4('l')}, _) : Ta.Four}}
      %Equal.sym(Ta.Four, {T4(MD)}, Ln.role.of({D}, L.Link.calls({MD}), Ts.seen(L.Link.side({MD}, {W_})), {W_}, k), Ln.role.is({D}, {MD}, {W_}, k)) : {{_ == Rt.with4({T4('l')}, I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item({D}, i))) : Ta.Four}}
      %Equal.sym(L.Dict(L.Call), L.Link.calls({MD}), L.Link.calls(l), At.set.calls(l, {W_}, {SW})) : {{Ln.role.of({D}, _, Ts.seen(L.Link.side({MD}, {W_})), {W_}, k) == Rt.with4({T4('l')}, I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item({D}, i))) : Ta.Four}}
      %Equal.sym(L.Side, L.Link.side({MD}, {W_}), {SW}, Rw.side.set(l, {W_}, {SW})) : {{Ln.role.of({D}, L.Link.calls(l), Ts.seen(_), {W_}, k) == Rt.with4({T4('l')}, I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item({D}, i))) : Ta.Four}}
      %Equal.sym(Ts.Seen, Ts.seen({SW}), Ts.Seen{{v, L.Side.keys({SIDE_}), L.Side.open({SIDE_})}}, seen.with({SIDE_}, v)) : {{Ln.role.of({D}, L.Link.calls(l), _, {W_}, k) == Rt.with4({T4('l')}, I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item({D}, i))) : Ta.Four}}
      {{==}}

# the talk with the new blocks
def talks(+f: R.Fix, +l: L.Link, +v: L.View, +g: Ro.Blocks(), +u: Ro.Talk, +hg: Cg.Has(g, v, {D}), ho: Op.Once(~Bo.Item, g), ht: Ta.Talks(l, {D}, {W_}, u)) -> Ta.Talks({MD}, {D}, {W_}, Sa.with(u, g)):
  Rt.having({D}, l, {MD}, {W_}, u, g, ho, ht, Ev.in(~Row, ~with.know, ~with.goal, ~with.each, Row{{f, l, v, g, u}}, hg))

def idle.with(s: L.Side, -v: L.View) -> {{L.Side.is_idle(L.Side.with_view(s, v)) == L.Side.is_idle(s) : Bool}}:
  match s:
    case L.Side{{{', '.join(['_']*12)}, False{{}}, False{{}}}}:
      {{==}}
    case L.Side{{{', '.join(['_']*12)}, False{{}}, True{{}}}}:
      {{==}}
    case L.Side{{{', '.join(['_']*12)}, True{{}}, _}}:
      {{==}}

def awake(+l: L.Link, +w: L.Who, +v: L.View, h: R.Awake(l, w)) -> R.Awake(Ec.with(l, w, v), w):
  %Equal.sym(L.Side, L.Link.side(Ec.with(l, w, v), w), L.Side.with_view(L.Link.side(l, w), v), Rw.side.set(l, w, L.Side.with_view(L.Link.side(l, w), v))) : {{L.Side.is_idle(_) == True{{}} : Bool}}
  %Equal.sym(Bool, L.Side.is_idle(L.Side.with_view(L.Link.side(l, w), v)), L.Side.is_idle(L.Link.side(l, w)), idle.with(L.Link.side(l, w), v)) : {{_ == True{{}} : Bool}}
  h

def keeps(+f: R.Fix, +l: L.Link, +v: L.View, +over: Bool, +row: I.Row, +k: {KO}, fm: St.Fine({MD}, {MM}, Nil{{}}, 0n, 0n)) -> R.Keeps(f, {MD}, over, row):
  R.keeps.of(f, l, {MD}, over, row, over, row, k, fm, Ts.others.set({D}, l, {W_}, {SW}), R.fewer.bones(l, {MD}, Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes({MD}), L.Link.shapes(l), At.set.shapes(l, {W_}, {SW}))),
    R.quiet.set(l, {W_}, {SW}), awake(l, {W_}, v, R.keeps.awake(f, l, over, row, k)))

# where the block is
# ------------------

def dead.no(s: L.Side, h: {{L.Side.is_idle(s) == True{{}} : Bool}}) -> So(Bool.not(L.Side.is_dead(s))):
  match s h:
    case L.Side{{{', '.join(['_']*12)}, False{{}}, False{{}}}} _:
      {{==}}
    case L.Side{{{', '.join(['_']*12)}, False{{}}, True{{}}}} e:
      e
    case L.Side{{{', '.join(['_']*12)}, True{{}}, False{{}}}} _:
      {{==}}
    case L.Side{{{', '.join(['_']*12)}, True{{}}, True{{}}}} e:
      e

def view.with(s: L.Side, -v: L.View) -> {{L.Side.view(L.Side.with_view(s, v)) == v : L.View}}:
  match s:
    case L.Side{{{', '.join(['_']*14)}}}:
      {{==}}

def cells.of(+f: R.Fix, +l: L.Link, +v: L.View, +over: Bool, +row: I.Row, +n: U32, +c: U32, fm: St.Fine({MD}, {MM}, Nil{{}}, 0n, 0n)) -> So(Tt.so(I.is_at(Tr.Tree.get(~U32, L.View.has(v), n), c), I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), n))):
  +e = {{Equal.trans(L.View, L.Side.view(L.Link.side({MD}, {W_})), L.Side.view({SW}), v, Equal.cong(L.Side, L.View, z => L.Side.view(z), L.Link.side({MD}, {W_}), {SW}, Rw.side.set(l, {W_}, {SW})), view.with({SIDE_}, v)) : {{L.Side.view(L.Link.side({MD}, {W_})) == v : L.View}}}}
  %e : So(Tt.so(I.is_at(Tr.Tree.get(~U32, L.View.has(_), n), c), I.is_at(Tr.Tree.get(~U32, L.View.cells(_), c), n)))
  Ge.node_cell({MD}, {D}, {G}, I.X{{Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, R.turn(over, {W_}), I.Due{{None{{}}, Some{{row}}}}}}, Fr.fine.spots({MD}, {MM}, Nil{{}}, 0n, 0n, fm), {W_}, c, n, 0)

def same.cell(m: {MU}, +n: U32, h: So(Maybe.is_some(&2, U32, m))) -> So(I.is_at(m, Maybe.default(&2, U32, m, 0))):
  match m:
    case Some{{+c}}:
      At.eq.refl(c)
    case None{{}}:
      K.ff(So(False{{}}), h)

def cell(+f: R.Fix, +l: L.Link, +v: L.View, +over: Bool, +row: I.Row, +g: Ro.Blocks(), +n: U32, +hg: Cg.Has(g, v, {D}), hs: So(Cu.seen(v, n)), fm: St.Fine({MD}, {MM}, Nil{{}}, 0n, 0n)) -> {{Ro.Table.get(~Bo.Item, g, L.View.cell(v, n)) == I.item({D}, n) : {IT}}}:
  +c = {{L.View.cell(v, n) : U32}}
  Cg.cell.is(Tr.Tree.get(~U32, L.View.cells(v), c), v, g, {D}, n, c, {{==}}, Tt.so.get(I.is_at(Tr.Tree.get(~U32, L.View.has(v), n), c), I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), n), same.cell(Tr.Tree.get(~U32, L.View.has(v), n), n, hs), cells.of(f, l, v, over, row, n, c, fm)),
    Ev.out(j => {{Ro.Table.get(~Bo.Item, g, j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), j), i => I.item({D}, i)) : {IT}}}, hg, c))

# All of it
# ---------

def Cutted(+f: R.Fix, +l: L.Link, +v: L.View, +ss: Bl.Slices(), +over: Bool, +row: I.Row, +u: Ro.Talk, +n: U32, +g: Ro.Blocks()) -> Data:
  K.P2(R.Keeps(f, {MD}, over, row), K.P2(Ta.Talks({MD}, {D}, {W_}, Sa.with(u, g)), K.P2({RD('g')}, {{Ro.Table.get(~Bo.Item, g, L.View.cell(v, n)) == I.item({D}, n) : {IT}}})))

# LAW: after the cut
def cutted(+f: R.Fix, +l: L.Link, +v: L.View, +ss: Bl.Slices(), -room: Nat, +over: Bool, +row: I.Row, +u: Ro.Talk, +n: U32, +k: {KO}, ht: Ta.Talks(l, {D}, {W_}, u), h: {CUT('Some{L.Cut{v, ss, room}}')}) -> Cutted(f, l, v, ss, over, row, u, n, {GG}):
  match h:
    case Tuple{{Tuple{{+fm, Tuple{{+ha, Tuple{{+hg, +ho}}}}}}, hs}}:
      Tuple{{keeps(f, l, v, over, row, k, fm), Tuple{{talks(f, l, v, {GG}, u, hg, ho, ht), Tuple{{Bl.slices.read(List.reverse(&2, Ro.Slice<L.Body>, ss), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f), Ro.Talk.got(u), {GG}, ha), cell(f, l, v, over, row, {GG}, n, hg, hs, fm)}}}}}}

type Got is Data:
  Got{{l: L.Link, d: I.Items(), w: L.Who, u: Ro.Talk}}

def has.know(q: Got) -> Data:
  match q:
    case Got{{l, d, w, u}}:
      Ta.Talks(l, d, w, u)

def has.goal(q: Got, +k: U32) -> Data:
  match q:
    case Got{{l, d, w, u}}:
      {{Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), i => I.item(d, i)) : {IT}}}

def has.each(+q: Got, +h: has.know(q), +k: U32) -> has.goal(q, k):
  match q:
    case Got{{+l, +d, +w, +u}}:
      Rh.got.at(l, d, w, u, h, k)

# LAW: the cut for a talk of the row
def cut(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, +u: Ro.Talk, +n: U32, +room: Nat, +k: {KO}, +ht: Ta.Talks(l, {D}, {W_}, u), +hn: So(I.l.node(l, n))) -> {CUT(f'L.Link.cut(l, {W_}, n, room)')}:
  Cg.cut(l, {W_}, {MM}, Nil{{}}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u), R.Fix.a(f), n, room, dead.no({SIDE_}, R.keeps.awake(f, l, over, row, k)), R.keeps.blocks(f, l, over, row, k), hn,
    Ev.in(~Got, ~has.know, ~has.goal, ~has.each, Got{{l, {D}, {W_}, u}}, ht), Rh.once.got(u, Rh.talks.once(l, {D}, {W_}, u, ht)), R.keeps.fine(f, l, over, row, k))
'''

t=t.replace('import ./rows.bend as R\n','import ./rows.bend as R\nimport ./line.bend as Ln\n').replace('import ./rest.bend as Re\nimport ./rest_steps.bend as Rs\n','')
open(B0+'row_cut.bend','w').write(t)
