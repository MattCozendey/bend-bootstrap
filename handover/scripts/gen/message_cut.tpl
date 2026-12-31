# A block goes to the outside
# ===========================
#
# The link cuts the block and all that it needs into slices. They are entries of the message, and the outside has them from now on.

IMPORTS

#def LW = Ec.with(l, L.Who.out{}, v)
#def SN = news(f, ss, u)
#def MD = Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), W.sent(u))
#def RV = List.reverse(&2, Ro.Slice<L.Body>, ss)
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Lent(u: Ro.Talk) -> List<&2, Ro.Spot>:
  match u:
    case Ro.Talk{_, _, lent, _, _, _, _, _}:
      lent

def sent.eta(u: Ro.Talk) -> {Ro.Sent{W.sent(u), Lent(u)} == Ro.Talk.sent(u) : Ro.Sent}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# all blocks of the outside after the slices ss
def news(+f: R.Fix, +ss: Bl.Slices(), +u: Ro.Talk) -> Ro.Sent:
  Ro.Sent{«MD», Et.lents(«RV», Lent(u))}

# No block is lost
# ----------------

def few.put(b: Bool, -A: Data, +m: Maybe<&2, A>, +x: A) -> So(Tt.so(Maybe.is_some(&2, A, m), Maybe.is_some(&2, A, Tb.pick(A, b, Some{x}, m)))):
  match b m:
    case True{} None{}:
      {==}
    case True{} Some{_}:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{_}:
      {==}

def has(+g: Ro.Blocks(), +k: U32) -> Bool:
  Maybe.is_some(&2, Bo.Item, Ro.Table.get(~Bo.Item, g, k))

def Kept(+g: Ro.Blocks(), +k: U32, m: Maybe<&2, Ro.Blocks()>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+h}:
      So(Tt.so(has(g, k), has(h, k)))

def so.then(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a, b)), g: So(Tt.so(b, c))) -> So(Tt.so(a, c)):
  match a b:
    case False{} _:
      {==}
    case True{} True{}:
      g
    case True{} False{}:
      K.ff(So(c), h)

def add.item(m: «MB», +g: Ro.Blocks(), +c: U32, +k: U32) -> Kept(g, k, Maybe.map(&2, Bo.Item, Ro.Blocks(), x => Ro.Table.put(~Bo.Item, g, c, x), m)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      %Equal.sym(«MB», Ro.Table.get(~Bo.Item, Ro.Table.put(~Bo.Item, g, c, x), k), Tb.pick(Bo.Item, U32.is_eq(c, k), Some{x}, Ro.Table.get(~Bo.Item, g, k)), Tb.table.put(~Bo.Item, g, c, x, k)) : So(Tt.so(has(g, k), Maybe.is_some(&2, Bo.Item, _)))
      few.put(U32.is_eq(c, k), Bo.Item, Ro.Table.get(~Bo.Item, g, k), x)

def kept.map(m: Maybe<&2, Ro.Blocks()>, +g: Ro.Blocks(), +j: Ro.Blocks(), +k: U32, +h: So(Tt.so(has(g, k), has(j, k))), i: Kept(j, k, m)) -> Kept(g, k, m):
  match m:
    case None{}:
      Unit{}
    case Some{+z}:
      so.then(has(g, k), has(j, k), has(z, k), h, i)

def kept.then(m: Maybe<&2, Ro.Blocks()>, +g: Ro.Blocks(), +k: U32, +r: Bl.Slices(), +ns: Bo.Names, +b: L.Dict(T.Bytes()), h: Kept(g, k, m), ih: @+j: Ro.Blocks() -> Kept(j, k, Bl.adds(r, ns, b, Some{j}))) -> Kept(g, k, Bl.adds(r, ns, b, m)):
  match m:
    case None{}:
      %Bl.adds.none(r, ns, b) : Kept(g, k, _)
      Unit{}
    case Some{+j}:
      kept.map(Bl.adds(r, ns, b, Some{j}), g, j, k, h, ih(j))

def adds.kept(ss: Bl.Slices(), +ns: Bo.Names, +b: L.Dict(T.Bytes()), +g: Ro.Blocks(), +k: U32) -> Kept(g, k, Bl.adds(ss, ns, b, Some{g})):
  match ss:
    case Nil{}:
      At.so.refl(has(g, k))
    case Con{Ro.Slice{+c, +ks, L.Body{+n, _}}, +r}:
      kept.then(Ro.Blocks.add(ns, g, c, ks, Tr.Tree.get(~T.Bytes(), b, n)), g, k, r, ns, b, add.item(Maybe.bind(&2, List<&2, Fl.Val>, Bo.Item, Ro.Blocks.values(g, ks), vs => Maybe.bind(&2, T.Bytes(), Bo.Item, Tr.Tree.get(~T.Bytes(), b, n), body => Bo.Body.is(ns, vs, body))), g, c, k), +j => adds.kept(r, ns, b, j, k))

# a cell of the outside is the number of its block
#def BY = I.by(U32, Bo.Item, m, i => I.item(d, i))
def own(m: «MU», +d: I.Items(), +k: U32, h: @+j: U32 -> So(Tt.so(I.is_at(m, j), U32.is_eq(j, k))), e: So(Maybe.is_some(&2, Bo.Item, «BY»))) -> {«BY» == I.item(d, k) : «MB»}:
  match m:
    case None{}:
      K.ff({None{} == I.item(d, k) : «MB»}, e)
    case Some{+j}:
      Equal.cong(U32, «MB», i => I.item(d, i), j, k, Q.eq.of(j, k, Tt.so.get(U32.is_eq(j, j), U32.is_eq(j, k), At.eq.refl(j), h(j))))

def few.of(a: «MB», b: «MB», -x: «MB», ha: So(Maybe.is_some(&2, Bo.Item, a)) -> {a == x : «MB»}, hb: So(Maybe.is_some(&2, Bo.Item, b)) -> {b == x : «MB»}, h: So(Tt.so(Maybe.is_some(&2, Bo.Item, a), Maybe.is_some(&2, Bo.Item, b)))) -> Tc.Few(Bo.Item, a, b):
  match a b:
    case None{} _:
      Unit{}
    case Some{+y} Some{+z}:
      Equal.trans(«MB», Some{z}, x, Some{y}, hb({==}), Equal.sym(«MB», Some{y}, x, ha({==})))
    case Some{+y} None{}:
      K.ff({None{} == Some{y} : «MB»}, h)

def cell.num(a: Bool, b: Bool, c: Bool, -d: Bool, h: So(Tt.so(a, b && (c && Tt.so(True{}, d))))) -> So(Tt.so(a, d)):
  match a b c:
    case False{} _ _:
      {==}
    case True{} False{} _:
      K.ff(So(d), h)
    case True{} True{} False{}:
      K.ff(So(d), h)
    case True{} True{} True{}:
      h

#def CL = I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, L.Who.out{}))), k), i => I.item(d, i))
def own.link(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +k: U32, +old: W.Spots(y => I.Local(l, d, g, x, y)), e: So(Maybe.is_some(&2, Bo.Item, «CL»))) -> {«CL» == I.item(d, k) : «MB»}:
  own(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, L.Who.out{}))), k), d, k, +j => cell.num(I.s.cell(l, L.Who.out{}, k, j), I.l.node(l, j), I.s.has(l, L.Who.out{}, j, k), U32.is_eq(j, k), Ge.cell_node(l, d, g, x, old, L.Who.out{}, k, j, 0)), e)

# The cut
# -------

type Row is Data:
  Row{f: R.Fix, l: L.Link, v: L.View, ss: Bl.Slices(), row: I.Row, u: Ro.Talk}

def cut.know(q: Row) -> Data:
  match q:
    case Row{+f, +l, +v, +ss, +row, +u}:
      K.P2(«OLD», K.P2(St.Spots(«LW», «MID», Nil{}), K.P2(Me.Talks(l, «D», u), K.P2(Cg.Has(«MD», v, «D»), {Bl.adds(«RV», R.Fix.ns(f), R.Fix.b(f), Some{W.sent(u)}) == Some{«MD»} : Maybe<&2, Ro.Blocks()>}))))

def grow.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+f, +l, +v, +ss, +row, +u}:
      Tc.Few(Bo.Item, Ro.Table.get(~Bo.Item, W.sent(u), k), Ro.Table.get(~Bo.Item, «MD», k))

def view.is(+l: L.Link, +v: L.View) -> {L.Side.view(L.Link.side(«LW», L.Who.out{})) == v : L.View}:
  Equal.trans(L.View, L.Side.view(L.Link.side(«LW», L.Who.out{})), L.Side.view(L.Side.with_view(L.Link.side(l, L.Who.out{}), v)), v, Equal.cong(L.Side, L.View, z => L.Side.view(z), L.Link.side(«LW», L.Who.out{}), L.Side.with_view(L.Link.side(l, L.Who.out{}), v), Rw.side.set(l, L.Who.out{}, L.Side.with_view(L.Link.side(l, L.Who.out{}), v))), Rc.view.with(L.Link.side(l, L.Who.out{}), v))

def grow.each(+q: Row, +h: cut.know(q), +k: U32) -> grow.goal(q, k):
  match q h:
    case Row{+f, +l, +v, +ss, +row, +u} Tuple{+old, Tuple{+new, Tuple{+ht, Tuple{+hg, +ha}}}}:
      +e = {Equal.trans(«MB», Ro.Table.get(~Bo.Item, «MD», k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item(«D», i)), I.role.got(«D», «LW», L.Who.out{}, k), Ev.out(j => {Ro.Table.get(~Bo.Item, «MD», j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), j), i => I.item(«D», i)) : «MB»}, hg, k),
        Equal.cong(L.View, «MB», z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(z), k), i => I.item(«D», i)), v, L.Side.view(L.Link.side(«LW», L.Who.out{})), Equal.sym(L.View, L.Side.view(L.Link.side(«LW», L.Who.out{})), v, view.is(l, v)))) : {Ro.Table.get(~Bo.Item, «MD», k) == I.role.got(«D», «LW», L.Who.out{}, k) : «MB»}}
      few.of(Ro.Table.get(~Bo.Item, W.sent(u), k), Ro.Table.get(~Bo.Item, «MD», k), I.item(«D», k),
        x => Equal.trans(«MB», Ro.Table.get(~Bo.Item, W.sent(u), k), I.role.got(«D», l, L.Who.out{}, k), I.item(«D», k), Me.sent.at(l, «D», u, ht, k), own.link(l, «D», «G», «XX», k, old, (%Me.sent.at(l, «D», u, ht, k) : So(Maybe.is_some(&2, Bo.Item, _)); x))),
        x => Equal.trans(«MB», Ro.Table.get(~Bo.Item, «MD», k), I.role.got(«D», «LW», L.Who.out{}, k), I.item(«D», k), e, own.link(«LW», «D», «G», «XX», k, new, (%e : So(Maybe.is_some(&2, Bo.Item, _)); x))),
        (%ha : Kept(W.sent(u), k, _); adds.kept(«RV», R.Fix.ns(f), R.Fix.b(f), W.sent(u), k)))

#def KD = Me.Do.have{«SN»}
def make.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+f, +l, +v, +ss, +row, +u}:
      {Ta.out4(«D», «LW», k) == Me.do4(«KD», Ta.out4(«D», l, k), k) : Ta.Four}

def keys.with(s: L.Side, -v: L.View) -> {L.Side.keys(L.Side.with_view(s, v)) == L.Side.keys(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def open.with(s: L.Side, -v: L.View) -> {L.Side.open(L.Side.with_view(s, v)) == L.Side.open(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def out.of(+d: I.Items(), +cs: L.Dict(L.Call), +ks: L.Dict(U32), +v: L.View, +os: L.Dict(U32), +k: U32) -> Ta.Four:
  Ta.Four{I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), i => I.item(d, i)), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), i => I.item(d, i)),
    I.by(L.Call, Ro.Open, Tr.Tree.get(~L.Call, cs, k), (+x) => Bool.pick(«OP», I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.by(U32, U32, L.Call.root(x), r => I.by(L.Call, U32, Tr.Tree.get(~L.Call, cs, r), y => Some{L.Call.t(y)})), I.offer(d, x)), None{})),
    I.by(U32, Pa.Offer, Tr.Tree.get(~U32, os, k), c => I.by(L.Call, Pa.Offer, Tr.Tree.get(~L.Call, cs, c), x => I.offer(d, x)))}

#def SO = L.Link.side(l, L.Who.out{})
#def SN2 = L.Side.with_view(«SO», v)
def out.with(+d: I.Items(), +l: L.Link, +v: L.View, +k: U32) -> {Ta.out4(d, «LW», k) == out.of(d, L.Link.calls(l), L.Side.keys(«SO»), v, L.Side.open(«SO»), k) : Ta.Four}:
  %At.set.calls(l, L.Who.out{}, «SN2») : {Ta.out4(d, «LW», k) == out.of(d, _, L.Side.keys(«SO»), v, L.Side.open(«SO»), k) : Ta.Four}
  %view.is(l, v) : {Ta.out4(d, «LW», k) == out.of(d, L.Link.calls(«LW»), L.Side.keys(«SO»), _, L.Side.open(«SO»), k) : Ta.Four}
  %keys.with(«SO», v) : {Ta.out4(d, «LW», k) == out.of(d, L.Link.calls(«LW»), _, L.Side.view(L.Link.side(«LW», L.Who.out{})), L.Side.open(«SO»), k) : Ta.Four}
  %open.with(«SO», v) : {Ta.out4(d, «LW», k) == out.of(d, L.Link.calls(«LW»), L.Side.keys(«SN2»), L.Side.view(L.Link.side(«LW», L.Who.out{})), _, k) : Ta.Four}
  %Rw.side.set(l, L.Who.out{}, «SN2») : {Ta.out4(d, «LW», k) == out.of(d, L.Link.calls(«LW»), L.Side.keys(_), L.Side.view(L.Link.side(«LW», L.Who.out{})), L.Side.open(_), k) : Ta.Four}
  {==}

def make.each(+q: Row, +h: cut.know(q), +k: U32) -> make.goal(q, k):
  match q h:
    case Row{+f, +l, +v, +ss, +row, +u} Tuple{_, Tuple{_, Tuple{_, Tuple{+hg, _}}}}:
      %Equal.sym(Ta.Four, Ta.out4(«D», «LW», k), out.of(«D», L.Link.calls(l), L.Side.keys(«SO»), v, L.Side.open(«SO»), k), out.with(«D», l, v, k)) : {_ == Me.do4(«KD», Ta.out4(«D», l, k), k) : Ta.Four}
      %Ev.out(j => {Ro.Table.get(~Bo.Item, «MD», j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), j), i => I.item(«D», i)) : «MB»}, hg, k) : {Ta.Four{I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(«SO»), k), i => I.item(«D», i)), _, I.out.open(«D», l, k), I.out.work(«D», l, k)} == Me.do4(«KD», Ta.out4(«D», l, k), k) : Ta.Four}
      {==}

type Sent is Data:
  Sent{l: L.Link, d: I.Items(), u: Ro.Talk}

def sent.know(q: Sent) -> Data:
  match q:
    case Sent{l, d, u}:
      Me.Talks(l, d, u)

def sent.goal(q: Sent, +k: U32) -> Data:
  match q:
    case Sent{+l, +d, +u}:
      {Ro.Table.get(~Bo.Item, W.sent(u), k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(«SO»)), k), i => I.item(d, i)) : «MB»}

def sent.each(+q: Sent, +h: sent.know(q), +k: U32) -> sent.goal(q, k):
  match q:
    case Sent{+l, +d, +u}:
      Me.sent.at(l, d, u, h, k)

def once.sent(+u: Ro.Talk, h: W.Once(u)) -> Op.Once(~Bo.Item, W.sent(u)):
  match h:
    case Tuple{_, Tuple{b, _}}:
      b

# what the slices ss bring
def Cutted(+f: R.Fix, +l: L.Link, +v: L.View, +ss: Bl.Slices(), +row: I.Row, +u: Ro.Talk, +n: U32) -> Data:
  K.P2(R.Keeps(Ot.outside(f), «LW», True{}, row), K.P2(Me.Talks(«LW», «D», Me.act(«KD», u)), K.P2({Et.reads(L.Slices.entries(«RV», Nil{}), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(u)}) == Some{«SN»} : Maybe<&2, Ro.Sent>},
    K.P2(Nn.Grows(W.sent(u), Nn.Sent.of(«SN»)), {Ro.Table.get(~Bo.Item, Nn.Sent.of(«SN»), L.View.cell(v, n)) == I.item(«D», n) : «MB»}))))

# LAW: after the cut
def cutted(+f: R.Fix, +l: L.Link, +v: L.View, +ss: Bl.Slices(), -room: Nat, +row: I.Row, +u: Ro.Talk, +n: U32, +k: R.Keeps(Ot.outside(f), l, True{}, row), +ht: Me.Talks(l, «D», u), h: Cg.Done(Some{L.Cut{v, ss, room}}, l, L.Who.out{}, «MID», Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), W.sent(u), n), +hs: Et.All(ss, R.Fix.b(f))) -> Cutted(f, l, v, ss, row, u, n):
  match h:
    case Tuple{Tuple{+fm, Tuple{+ha, Tuple{+hg, +ho}}}, hs2}:
      +old = {Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)) : «OLD»}
      +kn = {Tuple{old, Tuple{Fr.fine.spots(«LW», «MID», Nil{}, 0n, 0n, fm), Tuple{ht, Tuple{hg, ha}}}} : cut.know(Row{f, l, v, ss, row, u})}
      Tuple{Rc.keeps(Ot.outside(f), l, v, True{}, row, k, fm), Tuple{Me.talks(«D», l, «LW», u, «KD», ht, Ev.in(~Row, ~cut.know, ~make.goal, ~make.each, Row{f, l, v, ss, row, u}, kn), ho),
        Tuple{(%sent.eta(u) : {Et.reads(L.Slices.entries(«RV», Nil{}), R.Fix.ns(f), R.Fix.b(f), Some{_}) == Some{«SN»} : Maybe<&2, Ro.Sent>}; Et.slices(«RV», Nil{}, R.Fix.ns(f), R.Fix.b(f), W.sent(u), Lent(u), «MD», ha, Et.all.rev(ss, Nil{}, R.Fix.b(f), hs, Unit{}))),
          Tuple{Ev.in(~Row, ~cut.know, ~grow.goal, ~grow.each, Row{f, l, v, ss, row, u}, kn), Rc.cell(Ot.outside(f), l, v, True{}, row, «MD», n, hg, hs2, fm)}}}}

# LAW: the cut for the outside
def cut(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, +n: U32, +room: Nat, +k: R.Keeps(Ot.outside(f), l, True{}, row), +ht: Me.Talks(l, «D», u), +hn: So(I.l.node(l, n))) -> Cg.Done(L.Link.cut(l, L.Who.out{}, n, room), l, L.Who.out{}, «MID», Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), W.sent(u), n):
  Cg.cut(l, L.Who.out{}, «MID», Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), W.sent(u), R.Fix.a(f), n, room, Rc.dead.no(«SO», R.keeps.awake(Ot.outside(f), l, True{}, row, k)), R.keeps.blocks(Ot.outside(f), l, True{}, row, k), hn,
    Ev.in(~Sent, ~sent.know, ~sent.goal, ~sent.each, Sent{l, «D», u}, ht), once.sent(u, Me.talks.once(l, «D», u, ht)), R.keeps.fine(Ot.outside(f), l, True{}, row, k))

# LAW: all slices have the size of their bytes
def cut.sizes(+f: R.Fix, +l: L.Link, +row: I.Row, +n: U32, +room: Nat, +k: R.Keeps(Ot.outside(f), l, True{}, row), +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f))) -> Et.Done(L.Link.cut(l, L.Who.out{}, n, room), R.Fix.b(f)):
  Et.go(2n+room, [L.Job.visit{n}], L.Link.shapes(l), True{}, L.Link.slots(l), L.Cut{L.Side.view(«SO»), Nil{}, room}, R.Fix.b(f), Et.sizes(l, R.Fix.h(f), R.Fix.b(f), 0n, 0n, Fr.fine.rest(l, «MID», Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)), hz), Tuple{Unit{}, Unit{}}, Unit{})
