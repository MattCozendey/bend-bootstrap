# The talks, the blocks and the tokens with more in the tables
# ============================================================

IMPORTS
#def CTX = +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: «OLX», +d2: I.Items(), +kd: Rb.Items(l, d, d2)
#def CTV = l, d, g, x, old, d2, kd
#def CT0 = l, d, g, x, old
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The tables of a side
# --------------------

def got(«CTX», +v: L.Who, +k: U32) -> {I.role.got(d2, l, v, k) == I.role.got(d, l, v, k) : «MI»}:
  Rb.by.same(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, v))), k), n => I.item(d2, n), n => I.item(d, n), +n => e => Rb.item(l, d, d2, kd, n, Rb.cell.node(«CT0», v, k, n, e)))

def sent(«CTX», +v: L.Who, +k: U32) -> {I.role.sent(d2, l, v, k) == I.role.sent(d, l, v, k) : «MI»}:
  Rb.by.same(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, v)), k), n => I.item(d2, n), n => I.item(d, n), +n => e => Rb.item(l, d, d2, kd, n, Rb.key.node(«CT0», v, k, n, e)))

def open(«CTX», +v: L.Who, +k: U32) -> {I.role.open(d2, l, v, k) == I.role.open(d, l, v, k) : «OP»}:
  Rb.by.same(U32, Ro.Open, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), c => I.by(L.Call, Ro.Open, I.call(l, c), (+y) => I.opened(L.Call.under(y), I.offer(d2, y))), c => I.by(L.Call, Ro.Open, I.call(l, c), (+y) => I.opened(L.Call.under(y), I.offer(d, y))),
    +c => _ => Rb.by.same(L.Call, Ro.Open, I.call(l, c), (+y) => I.opened(L.Call.under(y), I.offer(d2, y)), (+y) => I.opened(L.Call.under(y), I.offer(d, y)), +y => e => Equal.cong(«MO», «OP», z => I.opened(L.Call.under(y), z), I.offer(d2, y), I.offer(d, y), Rb.offer(«CTV», c, y, e))))

def work(«CTX», +v: L.Who, +c: U32) -> {I.role.work(d2, l, v, c) == I.role.work(d, l, v, c) : «MO»}:
  Rb.by.same(L.Call, Pa.Offer, I.call(l, c), (+y) => Bool.pick(«MO», I.is_with(L.Call.runs(y), v), I.offer(d2, y), None{}), (+y) => Bool.pick(«MO», I.is_with(L.Call.runs(y), v), I.offer(d, y), None{}),
    +y => e => Equal.cong(«MO», «MO», z => Bool.pick(«MO», I.is_with(L.Call.runs(y), v), z, None{}), I.offer(d2, y), I.offer(d, y), Rb.offer(«CTV», c, y, e)))

def out.open(«CTX», +c: U32) -> {I.out.open(d2, l, c) == I.out.open(d, l, c) : «OP»}:
  Rb.by.same(L.Call, Ro.Open, I.call(l, c), (+y) => Bool.pick(«OP», I.is_with(L.Call.runs(y), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(y)), I.offer(d2, y)), None{}), (+y) => Bool.pick(«OP», I.is_with(L.Call.runs(y), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(y)), I.offer(d, y)), None{}),
    +y => e => Equal.cong(«MO», «OP», z => Bool.pick(«OP», I.is_with(L.Call.runs(y), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(y)), z), None{}), I.offer(d2, y), I.offer(d, y), Rb.offer(«CTV», c, y, e)))

def out.work(«CTX», +t: U32) -> {I.out.work(d2, l, t) == I.out.work(d, l, t) : «MO»}:
  Rb.by.same(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, L.Who.out{})), t), c => I.by(L.Call, Pa.Offer, I.call(l, c), y => I.offer(d2, y)), c => I.by(L.Call, Pa.Offer, I.call(l, c), y => I.offer(d, y)),
    +c => _ => Rb.by.same(L.Call, Pa.Offer, I.call(l, c), y => I.offer(d2, y), y => I.offer(d, y), +y => e => Rb.offer(«CTV», c, y, e)))

def side(«CTX», v: L.Who, +k: U32) -> {Ta.side4(d2, l, v, k) == Ta.side4(d, l, v, k) : Ta.Four}:
  match v:
    case L.Who.one{}:
      Ta.four.eq(I.role.got(d2, l, L.Who.one{}, k), I.role.got(d, l, L.Who.one{}, k), I.role.sent(d2, l, L.Who.one{}, k), I.role.sent(d, l, L.Who.one{}, k), I.role.open(d2, l, L.Who.one{}, k), I.role.open(d, l, L.Who.one{}, k), I.role.work(d2, l, L.Who.one{}, k), I.role.work(d, l, L.Who.one{}, k), got(«CTV», L.Who.one{}, k), sent(«CTV», L.Who.one{}, k), open(«CTV», L.Who.one{}, k), work(«CTV», L.Who.one{}, k))
    case L.Who.two{}:
      Ta.four.eq(I.role.got(d2, l, L.Who.two{}, k), I.role.got(d, l, L.Who.two{}, k), I.role.sent(d2, l, L.Who.two{}, k), I.role.sent(d, l, L.Who.two{}, k), I.role.open(d2, l, L.Who.two{}, k), I.role.open(d, l, L.Who.two{}, k), I.role.work(d2, l, L.Who.two{}, k), I.role.work(d, l, L.Who.two{}, k), got(«CTV», L.Who.two{}, k), sent(«CTV», L.Who.two{}, k), open(«CTV», L.Who.two{}, k), work(«CTV», L.Who.two{}, k))
    case L.Who.out{}:
      Ta.four.eq(I.out.got(d2, l, k), I.out.got(d, l, k), I.out.sent(d2, l, k), I.out.sent(d, l, k), I.out.open(d2, l, k), I.out.open(d, l, k), I.out.work(d2, l, k), I.out.work(d, l, k), sent(«CTV», L.Who.out{}, k), got(«CTV», L.Who.out{}, k), out.open(«CTV», k), out.work(«CTV», k))

# The tokens
# ----------

def new.at(m: «MC», +r: Ro.Run, «CTX», +c: U32, +e: {I.call(l, c) == m : «MC»}, t: Tk.New(r, d, I.by(L.Call, Tc.Has, m, Tc.Call.new))) -> Tk.New(r, d2, I.by(L.Call, Tc.Has, m, Tc.Call.new)):
  match m:
    case Some{L.Call{+a1, +a2, +a3, +a4, +a5, +a6, L.Runs.new{+w}, +a8, +a9, +a10}}:
      +y = {L.Call{a1, a2, a3, a4, a5, a6, L.Runs.new{w}, a8, a9, a10} : L.Call}
      %Equal.sym(«MI», I.item(d2, a1), I.item(d, a1), Rb.item(l, d, d2, kd, a1, Rb.call.node(«CT0», c, y, e))) : Tk.Real(r, Ro.Item.offer(_))
      t
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}}:
      Unit{}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}}:
      Unit{}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      Unit{}
    case None{}:
      Unit{}

def val.at(m: «MC», +r: Ro.Run, «CTX», +c: U32, +e: {I.call(l, c) == m : «MC»}, t: Tk.Val(r, d, I.by(L.Call, Tc.Val, m, Tc.Call.val))) -> Tk.Val(r, d2, I.by(L.Call, Tc.Val, m, Tc.Call.val)):
  match m:
    case Some{L.Call{+a1, +a2, +a3, +a4, +a5, True{}, +a7, L.Answer.value{+n}, +a9, +a10}}:
      +y = {L.Call{a1, a2, a3, a4, a5, True{}, a7, L.Answer.value{n}, a9, a10} : L.Call}
      %Equal.sym(«MI», I.item(d2, a1), I.item(d, a1), Rb.item(l, d, d2, kd, a1, Rb.call.node(«CT0», c, y, e))) : Tk.Gives(r, Ro.Item.offer(_), Ro.Item.value(I.item(d2, n)))
      %Equal.sym(«MI», I.item(d2, n), I.item(d, n), Rb.item(l, d, d2, kd, n, Rb.value.node(«CT0», c, y, n, e, {==}))) : Tk.Gives(r, Ro.Item.offer(I.item(d, a1)), Ro.Item.value(_))
      t
    case Some{L.Call{_, _, _, _, _, True{}, _, L.Answer.none{}, _, _}}:
      Unit{}
    case Some{L.Call{_, _, _, _, _, True{}, _, L.Answer.local{}, _, _}}:
      Unit{}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      Unit{}
    case None{}:
      Unit{}

def tok(b: Bool, +r: Ro.Run, «CTX», +c: U32, t: Tk.Tok.if(b, r, l, d, c)) -> Tk.Tok.if(b, r, l, d2, c):
  match b t:
    case True{} _:
      Unit{}
    case False{} Tuple{a, u}:
      Tuple{new.at(I.call(l, c), r, «CTV», c, {==}, a), val.at(I.call(l, c), r, «CTV», c, {==}, u)}

def toks(cs: L.Us(), +xs: L.Us(), +r: Ro.Run, «CTX», t: Tk.Toks(cs, xs, r, l, d)) -> Tk.Toks(cs, xs, r, l, d2):
  match cs t:
    case Nil{} _:
      Unit{}
    case Con{+c, +rest} Tuple{a, b}:
      Tuple{tok(I.has(xs, c), r, «CTV», c, a), toks(rest, Con{c, xs}, r, «CTV», b)}

# LAW: the tokens stay
def tokens(+r: Ro.Run, «CTX», t: Tk.Tokens(r, l, d)) -> Tk.Tokens(r, l, d2):
  match t:
    case Tuple{+cs, Tuple{a, b}}:
      Tuple{cs, Tuple{a, toks(cs, Nil{}, r, «CTV», b)}}

# The blocks
# ----------

def Nodes(-l: L.Link, +ks: L.Us()) -> Data:
  Ev.Every(k => So(Tt.so(I.has(ks, k), I.l.node(l, k))))

type Tail is Data:
  Tail{l: L.Link, j: U32, r: L.Us()}

def tail.know(q: Tail) -> Data:
  match q:
    case Tail{l, j, r}:
      Nodes(l, Con{j, r})

def tail.goal(q: Tail, +k: U32) -> Data:
  match q:
    case Tail{+l, _, +r}:
      So(Tt.so(I.has(r, k), I.l.node(l, k)))

def or.r(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a || b, c))) -> So(Tt.so(b, c)):
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      {==}
    case False{} _:
      h

def tail.each(+q: Tail, +h: tail.know(q), +k: U32) -> tail.goal(q, k):
  match q:
    case Tail{+l, +j, +r}:
      or.r(U32.is_eq(j, k), I.has(r, k), I.l.node(l, k), Ev.out(i => So(Tt.so(I.has(Con{j, r}, i), I.l.node(l, i))), h, k))

def head(+j: U32, +r: L.Us(), +l: L.Link, +h: Nodes(l, Con{j, r})) -> So(I.l.node(l, j)):
  Rb.mp(I.has(Con{j, r}, j), I.l.node(l, j), Ev.out(i => So(Tt.so(I.has(Con{j, r}, i), I.l.node(l, i))), h, j), (%Equal.sym(Bool, U32.is_eq(j, j), True{}, At.eq.refl(j)) : So(_ || I.has(r, j)); {==}))

def vals(ks: L.Us(), +l: L.Link, +d: I.Items(), +d2: I.Items(), +kd: Rb.Items(l, d, d2), +h: Nodes(l, ks)) -> {Bl.vals(ks, d2) == Bl.vals(ks, d) : Maybe<&2, Bl.Vals()>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +r}:
      %Equal.sym(«MI», I.item(d2, j), I.item(d, j), Rb.item(l, d, d2, kd, j, head(j, r, l, h))) : {Maybe.bind(&2, Fl.Val, Bl.Vals(), Ro.Item.value(_), v => Maybe.map(&2, Bl.Vals(), Bl.Vals(), vs => Con{v, vs}, Bl.vals(r, d2))) == Bl.vals(Con{j, r}, d) : Maybe<&2, Bl.Vals()>}
      %Equal.sym(Maybe<&2, Bl.Vals()>, Bl.vals(r, d2), Bl.vals(r, d), vals(r, l, d, d2, kd, Ev.in(~Tail, ~tail.know, ~tail.goal, ~tail.each, Tail{l, j, r}, h))) : {Maybe.bind(&2, Fl.Val, Bl.Vals(), Ro.Item.value(I.item(d, j)), v => Maybe.map(&2, Bl.Vals(), Bl.Vals(), vs => Con{v, vs}, _)) == Bl.vals(Con{j, r}, d) : Maybe<&2, Bl.Vals()>}
      {==}

#def BY = L.Dict(T.Bytes())
#def MBY = Maybe<&2, T.Bytes()>
def Bodies(-l: L.Link, -b: «BY», -b2: «BY») -> Data:
  Ev.Every(n => Rb.On(I.l.node(l, n), {Tr.Tree.get(~T.Bytes(), b2, n) == Tr.Tree.get(~T.Bytes(), b, n) : «MBY»}))

def Olds(-l: L.Link, -o: I.Ranks(), -o2: I.Ranks()) -> Data:
  Ev.Every(n => Rb.On(I.l.node(l, n), {I.rank(o2, n) == I.rank(o, n) : Nat}))

type Kin is Data:
  Kin{l: L.Link, n: U32, ks: L.Us(), o: I.Ranks(), o2: I.Ranks()}

def kin.know(q: Kin) -> Data:
  match q:
    case Kin{+l, +n, +ks, +o, +o2}:
      K.P2(Nodes(l, ks), K.P2(So(I.l.node(l, n)), K.P2(Olds(l, o, o2), Ev.Every(k => So(Tt.so(I.has(ks, k), I.g.less(o, k, n)))))))

def kin.goal(q: Kin, +k: U32) -> Data:
  match q:
    case Kin{_, +n, +ks, _, +o2}:
      So(Tt.so(I.has(ks, k), I.g.less(o2, k, n)))

def old(+l: L.Link, +o: I.Ranks(), +o2: I.Ranks(), +ko: Olds(l, o, o2), +n: U32, h: So(I.l.node(l, n))) -> {I.rank(o2, n) == I.rank(o, n) : Nat}:
  Rb.on(I.l.node(l, n), {I.rank(o2, n) == I.rank(o, n) : Nat}, Ev.out(j => Rb.On(I.l.node(l, j), {I.rank(o2, j) == I.rank(o, j) : Nat}), ko, n), h)

def kin.each(+q: Kin, +h: kin.know(q), +k: U32) -> kin.goal(q, k):
  match q h:
    case Kin{+l, +n, +ks, +o, +o2} Tuple{+a, Tuple{+b, Tuple{+ko, +c}}}:
      Rb.so.map(I.has(ks, k), I.g.less(o, k, n), I.g.less(o2, k, n), Ev.out(j => So(Tt.so(I.has(ks, j), I.g.less(o, j, n))), c, k), +i => z =>
        (%Equal.sym(Nat, I.rank(o2, k), I.rank(o, k), old(l, o, o2, ko, k, Rb.mp(I.has(ks, k), I.l.node(l, k), Ev.out(j => So(Tt.so(I.has(ks, j), I.l.node(l, j))), a, k), i))) : So(Nat.is_lt(_, I.rank(o2, n))); %Equal.sym(Nat, I.rank(o2, n), I.rank(o, n), old(l, o, o2, ko, n, b)) : So(Nat.is_lt(I.rank(o, k), _)); z))

type Bk is Data:
  Bk{l: L.Link, d: I.Items(), d2: I.Items(), g: I.Ranks(), x: I.X, b: «BY», b2: «BY», o: I.Ranks(), o2: I.Ranks(), ns: Bo.Names}

def bk.know(q: Bk) -> Data:
  match q:
    case Bk{+l, +d, +d2, +g, +x, +b, +b2, +o, +o2, +ns}:
      K.P2(«OLX», K.P2(Rb.Items(l, d, d2), K.P2(Bodies(l, b, b2), K.P2(Olds(l, o, o2), Bl.Blocks(l, Bl.Mean{d, b, o, ns})))))

def bk.goal(q: Bk, +n: U32) -> Data:
  match q:
    case Bk{+l, _, +d2, _, _, _, +b2, _, +o2, +ns}:
      Bl.Block.at(Tc.bone(Unit{}, I.shape(l, n)), Bl.Mean{d2, b2, o2, ns}, n)

type Kd is Data:
  Kd{l: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, n: U32, y: L.Shape}

def kd.know(q: Kd) -> Data:
  match q:
    case Kd{+l, +d, +g, +x, n, y}:
      K.P2(«OLX», {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>})

def kd.goal(q: Kd, +k: U32) -> Data:
  match q:
    case Kd{+l, _, _, _, _, +y}:
      So(Tt.so(I.has(L.Shape.kids(y), k), I.l.node(l, k)))

def kd.each(+q: Kd, +h: kd.know(q), +k: U32) -> kd.goal(q, k):
  match q h:
    case Kd{+l, +d, +g, +x, +n, +y} Tuple{+old, +e}:
      Rb.so.map(I.has(L.Shape.kids(y), k), I.l.node(l, k) && I.d.value(d, k), I.l.node(l, k), (%e : So(Tt.so(I.there(L.Shape, _, z => I.has(L.Shape.kids(z), k)), I.l.node(l, k) && I.d.value(d, k))); Ge.kids(l, d, g, x, old, L.Who.one{}, n, k, 0)), _ => i => Se.and.l(I.l.node(l, k), I.d.value(d, k), i))

# the kids of a node are nodes
def kids(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: «OLX», +n: U32, +y: L.Shape, +e: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}) -> Nodes(l, L.Shape.kids(y)):
  Ev.in(~Kd, ~kd.know, ~kd.goal, ~kd.each, Kd{l, d, g, x, n, y}, Tuple{old, e})

def block(m: Maybe<&2, L.Shape>, +l: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), +x: I.X, +b: «BY», +b2: «BY», +o: I.Ranks(), +o2: I.Ranks(), +ns: Bo.Names, +n: U32, +e: {I.shape(l, n) == m : Maybe<&2, L.Shape>}, +old: «OLX», +kd: Rb.Items(l, d, d2), +kb: Bodies(l, b, b2), +ko: Olds(l, o, o2),
  h: Bl.Block.at(Tc.bone(Unit{}, m), Bl.Mean{d, b, o, ns}, n)) -> Bl.Block.at(Tc.bone(Unit{}, m), Bl.Mean{d2, b2, o2, ns}, n):
  match m h:
    case None{} _:
      Unit{}
    case Some{L.Shape{+ks, +size, +us}} Tuple{p, q}:
      +hn = {(%Equal.sym(Maybe<&2, L.Shape>, I.shape(l, n), Some{L.Shape{ks, size, us}}, e) : So(Maybe.is_some(&2, L.Shape, _)); {==}) : So(I.l.node(l, n))}
      +hk = {kids(l, d, g, x, old, n, L.Shape{ks, size, us}, e) : Nodes(l, ks)}
      Tuple{(%Equal.sym(Maybe<&2, Bl.Vals()>, Bl.vals(ks, d2), Bl.vals(ks, d), vals(ks, l, d, d2, kd, hk)) : {Bl.says(ns, _, Tr.Tree.get(~T.Bytes(), b2, n)) == I.item(d2, n) : «MI»};
          %Equal.sym(«MBY», Tr.Tree.get(~T.Bytes(), b2, n), Tr.Tree.get(~T.Bytes(), b, n), Rb.on(I.l.node(l, n), {Tr.Tree.get(~T.Bytes(), b2, n) == Tr.Tree.get(~T.Bytes(), b, n) : «MBY»}, Ev.out(j => Rb.On(I.l.node(l, j), {Tr.Tree.get(~T.Bytes(), b2, j) == Tr.Tree.get(~T.Bytes(), b, j) : «MBY»}), kb, n), hn)) : {Bl.says(ns, Bl.vals(ks, d), _) == I.item(d2, n) : «MI»};
          %Equal.sym(«MI», I.item(d2, n), I.item(d, n), Rb.item(l, d, d2, kd, n, hn)) : {Bl.says(ns, Bl.vals(ks, d), Tr.Tree.get(~T.Bytes(), b, n)) == _ : «MI»}; p),
        Ev.in(~Kin, ~kin.know, ~kin.goal, ~kin.each, Kin{l, n, ks, o, o2}, Tuple{hk, Tuple{hn, Tuple{ko, q}}})}

def bk.each(+q: Bk, +h: bk.know(q), +n: U32) -> bk.goal(q, n):
  match q h:
    case Bk{+l, +d, +d2, +g, +x, +b, +b2, +o, +o2, +ns} Tuple{+old, Tuple{+kd, Tuple{+kb, Tuple{+ko, +z}}}}:
      block(I.shape(l, n), l, d, d2, g, x, b, b2, o, o2, ns, n, {==}, old, kd, kb, ko, Ev.out(j => Bl.Block.at(Tc.bone(Unit{}, I.shape(l, j)), Bl.Mean{d, b, o, ns}, j), z, n))

# LAW: the blocks mean what they meant
def blocks(+l: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), +x: I.X, +b: «BY», +b2: «BY», +o: I.Ranks(), +o2: I.Ranks(), +ns: Bo.Names, +old: «OLX», +kd: Rb.Items(l, d, d2), +kb: Bodies(l, b, b2), +ko: Olds(l, o, o2), +h: Bl.Blocks(l, Bl.Mean{d, b, o, ns})) -> Bl.Blocks(l, Bl.Mean{d2, b2, o2, ns}):
  Ev.in(~Bk, ~bk.know, ~bk.goal, ~bk.each, Bk{l, d, d2, g, x, b, b2, o, o2, ns}, Tuple{old, Tuple{kd, Tuple{kb, Tuple{ko, h}}}})
