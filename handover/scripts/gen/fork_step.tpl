# A role offers a call
# ====================
#
# When the law of what a role says (Told.fork) holds, the bond holds after Link.fork.

IMPORTS
#def XN = I.X{«NX», None{}, I.Due{None{}, None{}}}
#def SPL = W.Spots(y => I.Local(l, d, g, «XN», y))
#def SPR = Re.spare(Re.seen(l))
#def C = L.Supply.next(«SPR»)
#def W0 = Bd.P.w(p)
#def HU = {Rn.hush(m) == Rn.hush(l) : Rn.Hush}
#def ROOT = L.Under.root(under, l)
#def NY = L.Call{node, «W0», t, under, «ROOT», True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}
#def L3 = L.Link.part(L.Link.open(Nb.born(l, L.Supply.take(«SPR»), «C», «NY»), «W0», t, «C»), under, «C»)
#def G2 = Tr.Tree.add(~Nat, g, «C», 1n+Fs9.above(under, g))
#def OUTS = L.Who.is_same(w, L.Who.out{})
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A step that changes no call
# ---------------------------

# a bond without its links
def Half(+p: Bd.P, +l: L.Link, +z: Bd.Z, -u: Ro.Talk) -> Data:
  K.P2(Bl.Blocks(l, Bd.mean(p, z)), K.P2(Et.Weighs(Bd.Z.h(z), Bd.Z.b(z)), K.P2(Bd.Own(l, Bd.Z.d(z), «W0», u), K.P2(R.Awake(l, «W0»), K.P2(Bd.Seats(l, Bd.Z.d(z), «W0», p), {Gs.left(l) == Bd.P.left(p) : Gs.Left})))))

def half.own(-p: Bd.P, -l: L.Link, -z: Bd.Z, -u: Ro.Talk, x: Half(p, l, z, u)) -> Bd.Own(l, Bd.Z.d(z), «W0», u):
  match x:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def half.seats(-p: Bd.P, -l: L.Link, -z: Bd.Z, -u: Ro.Talk, x: Half(p, l, z, u)) -> Bd.Seats(l, Bd.Z.d(z), «W0», p):
  match x:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}:
      a

type Th is Data:
  Th{l: L.Link, m: L.Link, d: I.Items(), w: L.Who, u: Ro.Talk}

def th.know(q: Th) -> Data:
  match q:
    case Th{+l, +m, +d, +w, +u}:
      K.P2(Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(d, l, w, k) : Ta.Four}), «HU»)

def th.goal(q: Th, +k: U32) -> Data:
  match q:
    case Th{_, +m, +d, +w, +u}:
      {Ta.talk4(u, k) == Ta.side4(d, m, w, k) : Ta.Four}

def th.each(+q: Th, +h: th.know(q), +k: U32) -> th.goal(q, k):
  match q h:
    case Th{+l, +m, +d, +w, +u} Tuple{+a, +e}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.side4(d, l, w, k), Ta.side4(d, m, w, k), Ev.out(i => {Ta.talk4(u, i) == Ta.side4(d, l, w, i) : Ta.Four}, a, k), Equal.sym(Ta.Four, Ta.side4(d, m, w, k), Ta.side4(d, l, w, k), Ts.same.at(d, l, m, w, k, Rn.calls.eq(l, m, e), Ts.seen.hush(l, m, w, e))))

def tabs.near(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +e: «HU», h: Bd.Tabs(l, d, w, u)) -> Bd.Tabs(m, d, w, u):
  match h:
    case Tuple{+a, b}:
      Tuple{Ev.in(~Th, ~th.know, ~th.goal, ~th.each, Th{l, m, d, w, u}, Tuple{a, e}), b}

def half.near(+p: Bd.P, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +u: Ro.Talk, +n: Go.Near(l, m), +old: W.Spots(y => I.Local(m, d, g, «XN», y)), x: Half(p, l, Bd.Z{d, g, h, b, o}, u)) -> Half(p, m, Bd.Z{d, g, h, b, o}, u):
  match x:
    case Tuple{+hb, Tuple{+wg, Tuple{ow, Tuple{aw, Tuple{st, lf}}}}}:
      +e = {Ky.near.hush(l, m, n) : «HU»}
      Tuple{Bl.fewer(l, m, Bl.Mean{d, b, o, Bd.P.ns(p)}, Ky.near.fewer(l, m, n), hb), Tuple{wg, Tuple{Bd.own.of(m, d, «W0», u, tabs.near(l, m, d, «W0», u, e, Bd.own.to(l, d, «W0», u, ow))), Tuple{Ky.hush.idle(l, m, «W0», e, aw),
        Tuple{Bd.seats(l, m, d, g, «W0», p, Rw.quiet.hush(l, m, «W0», e), Ts.others.hush(d, l, m, «W0», e), old, st), Equal.trans(Gs.Left, Gs.left(m), Gs.left(l), Bd.P.left(p), Ky.near.left(l, m, n), lf)}}}}}

# What the talk says
# ------------------

def in.role(-P: Data, w: L.Who, nw: So(Bool.not(«OUTS»)), a: {w == L.Who.one{} : L.Who} -> P, b: {w == L.Who.two{} : L.Who} -> P) -> P:
  match w:
    case L.Who.one{}:
      a({==})
    case L.Who.two{}:
      b({==})
    case L.Who.out{}:
      K.ff(P, nw)

def open.at(w: L.Who, +l: L.Link, +d: I.Items(), +u: Ro.Talk, +t: U32, nw: So(Bool.not(«OUTS»)), h: {Ta.talk4(u, t) == Ta.side4(d, l, w, t) : Ta.Four}, e: {Ro.Table.get(~Ro.Open, W.open(u), t) == None{} : «OP»}) -> {I.role.open(d, l, w, t) == None{} : «OP»}:
  match w:
    case L.Who.one{}:
      Equal.trans(«OP», I.role.open(d, l, L.Who.one{}, t), Ro.Table.get(~Ro.Open, W.open(u), t), None{}, Equal.sym(«OP», Ro.Table.get(~Ro.Open, W.open(u), t), I.role.open(d, l, L.Who.one{}, t), Equal.cong(Ta.Four, «OP», z => Ta.Four.open(z), Ta.talk4(u, t), Ta.role4(d, l, L.Who.one{}, t), h)), e)
    case L.Who.two{}:
      Equal.trans(«OP», I.role.open(d, l, L.Who.two{}, t), Ro.Table.get(~Ro.Open, W.open(u), t), None{}, Equal.sym(«OP», Ro.Table.get(~Ro.Open, W.open(u), t), I.role.open(d, l, L.Who.two{}, t), Equal.cong(Ta.Four, «OP», z => Ta.Four.open(z), Ta.talk4(u, t), Ta.role4(d, l, L.Who.two{}, t), h)), e)
    case L.Who.out{}:
      K.ff({I.role.open(d, l, L.Who.out{}, t) == None{} : «OP»}, nw)

def work.at(w: L.Who, +l: L.Link, +d: I.Items(), +u: Ro.Talk, +k: U32, nw: So(Bool.not(«OUTS»)), h: {Ta.talk4(u, k) == Ta.side4(d, l, w, k) : Ta.Four}, e: So(Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, W.work(u), k)))) -> So(Maybe.is_some(&2, Pa.Offer, I.role.work(d, l, w, k))):
  match w:
    case L.Who.one{}:
      %Equal.cong(Ta.Four, «MO», z => Ta.Four.work(z), Ta.talk4(u, k), Ta.role4(d, l, L.Who.one{}, k), h) : So(Maybe.is_some(&2, Pa.Offer, _))
      e
    case L.Who.two{}:
      %Equal.cong(Ta.Four, «MO», z => Ta.Four.work(z), Ta.talk4(u, k), Ta.role4(d, l, L.Who.two{}, k), h) : So(Maybe.is_some(&2, Pa.Offer, _))
      e
    case L.Who.out{}:
      K.ff(So(Maybe.is_some(&2, Pa.Offer, I.role.work(d, l, L.Who.out{}, k))), nw)

# The block
# ---------

def node.none(-of: Pa.Offer, m: «MB», e: {m == None{} : «MB»}, h: {Ro.Item.offer(m) == Some{of} : «MO»}) -> Empty:
  match m:
    case Some{x}:
      K.none.some(Bo.Item, Empty, x, Equal.sym(«MB», Some{x}, None{}, e))
    case None{}:
      K.none.some(Pa.Offer, Empty, of, h)

def node.of(m: «MU», +d: I.Items(), -of: Pa.Offer, +a: «MB», e: {a == I.by(U32, Bo.Item, m, n => I.item(d, n)) : «MB»}, h: {Ro.Item.offer(a) == Some{of} : «MO»}) -> K.P2({Ro.Item.offer(I.item(d, Maybe.default(&2, U32, m, 0))) == Some{of} : «MO»}, So(I.is_at(m, Maybe.default(&2, U32, m, 0)))):
  match m:
    case Some{+n}:
      Tuple{(%e : {Ro.Item.offer(_) == Some{of} : «MO»}; h), At.eq.refl(n)}
    case None{}:
      Empty.absurd(K.P2({Ro.Item.offer(I.item(d, 0)) == Some{of} : «MO»}, So(False{})), node.none(of, a, e, h))

# The parent
# ----------

def and.fst(a: Bool, x: Bool, -y: Bool, h: So(Tt.so(a, x && y))) -> So(Tt.so(a, x)):
  match a x:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} _:
      {==}

def with.has(a: Bool, -b: Bool, -c: Bool, ha: So(a), h: So(Tt.so(a && b, c))) -> So(Tt.so(b, c)):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(So(Tt.so(b, c)), ha)

def root.some(m: «MC», +k: U32, hp: So(Maybe.is_some(&2, L.Call, m))) -> {Maybe.is_some(&2, U32, L.Call.root_of(Maybe.default(&2, L.Call, m, L.Call.none()), k)) == (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.out{})) || I.there(L.Call, m, x => Maybe.is_some(&2, U32, L.Call.root(x)))) : Bool}:
  match m:
    case Some{+y}:
      Fr9.out.root(y, k)
    case None{}:
      K.ff({Maybe.is_some(&2, U32, L.Call.root_of(L.Call.none(), k)) == False{} : Bool}, hp)

def fw.root(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +old: «SPL», +k: U32, +hp: So(I.c.has(l, k))) -> So(Tt.same(Maybe.is_some(&2, U32, L.Under.root(Some{k}, l)), Bool.not(L.Link.main(l)))):
  %Equal.sym(Bool, Maybe.is_some(&2, U32, L.Under.root(Some{k}, l)), I.c.from(l, k, L.Who.out{}) || I.c.is_rooted(l, k), root.some(I.call(l, k), k, hp)) : So(Tt.same(_, Bool.not(L.Link.main(l))))
  Fr9.rooted.if(I.c.from(l, k, L.Who.out{}), I.c.is_rooted(l, k), L.Link.main(l), and.fst(I.c.from(l, k, L.Who.out{}), Bool.not(L.Link.main(l)), Bool.not(I.c.is_part(l, k)) && Bool.not(I.c.is_rooted(l, k)), Ge.top(l, d, g, «XN», old, L.Who.one{}, k, 0, 0)),
    with.has(I.c.has(l, k), Bool.not(I.c.from(l, k, L.Who.out{})), Tt.same(I.c.is_rooted(l, k), Bool.not(L.Link.main(l))), hp, Ge.rooted(l, d, g, «XN», old, L.Who.one{}, k, 0, 0)))

def in.pick(b: Bool, -x: Bool, y: Bool, h: So(Bool.not(b)), g: So(y)) -> So(Tt.pick(b, x, y)):
  match b:
    case True{}:
      K.ff(So(x), h)
    case False{}:
      g

#def TOP = Bool.not(L.Link.main(l)) && (Bool.not(Maybe.is_some(&2, U32, under)) && Bool.not(Maybe.is_some(&2, U32, «ROOT»)))
#def BOT = Tt.same(Maybe.is_some(&2, U32, «ROOT»), Bool.not(L.Link.main(l))) && Tt.same(Maybe.is_some(&2, U32, under), Bool.not(L.Link.main(l) && L.Who.is_same(w, L.Who.one{})))
def none.fw(m: Bool, o: Bool, e: {True{} == m && o : Bool}) -> So(Tt.same(False{}, Bool.not(m)) && Tt.same(False{}, Bool.not(m && o))):
  match m o:
    case True{} True{}:
      {==}
    case True{} False{}:
      Equal.sym(Bool, True{}, False{}, e)
    case False{} _:
      Equal.sym(Bool, True{}, False{}, e)

def work.has(m: «MC», +w: L.Who, -d: I.Items(), h: So(Maybe.is_some(&2, Pa.Offer, I.by(L.Call, Pa.Offer, m, (+x) => Bool.pick(«MO», I.is_with(L.Call.runs(x), w), I.offer(d, x), None{}))))) -> So(Maybe.is_some(&2, L.Call, m)):
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

#def OKP = {Ro.Parent.is_ok(main, under, W.work(u)) == True{} : Bool}
def parent(under: «MU», main: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +old: «SPL», +w: L.Who, +u: Ro.Talk, +nw: So(Bool.not(«OUTS»)), +tb: Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(d, l, w, k) : Ta.Four}), ok: «OKP», hm: {main == L.Link.main(l) && L.Who.is_same(w, L.Who.one{}) : Bool}) -> K.P2(Fr9.Works(l, d, w, under), So(«BOT»)):
  match under main:
    case Some{+k} True{}:
      K.ff(K.P2(Fr9.Works(l, d, w, Some{k}), So(Tt.same(Maybe.is_some(&2, U32, L.Under.root(Some{k}, l)), Bool.not(L.Link.main(l))) && Tt.same(True{}, Bool.not(L.Link.main(l) && L.Who.is_same(w, L.Who.one{}))))), ok)
    case Some{+k} False{}:
      +wk = {work.at(w, l, d, u, k, nw, Ev.out(i => {Ta.talk4(u, i) == Ta.side4(d, l, w, i) : Ta.Four}, tb, k), ok) : So(Maybe.is_some(&2, Pa.Offer, I.role.work(d, l, w, k)))}
      Tuple{wk, Kr.and.of(Tt.same(Maybe.is_some(&2, U32, L.Under.root(Some{k}, l)), Bool.not(L.Link.main(l))), Tt.same(True{}, Bool.not(L.Link.main(l) && L.Who.is_same(w, L.Who.one{}))), fw.root(l, d, g, old, k, work.has(I.call(l, k), w, d, wk)), (%hm : So(Tt.same(True{}, Bool.not(_))); {==}))}
    case None{} True{}:
      Tuple{Unit{}, none.fw(L.Link.main(l), L.Who.is_same(w, L.Who.one{}), hm)}
    case None{} False{}:
      K.ff(K.P2(Unit, So(Tt.same(False{}, Bool.not(L.Link.main(l))) && Tt.same(False{}, Bool.not(L.Link.main(l) && L.Who.is_same(w, L.Who.one{}))))), ok)

# The parent still goes on
# ------------------------

type Uq is Data:
  Uq{l: L.Link, w: L.Who, under: «MU»}

def uq.know(q: Uq) -> Data:
  match q:
    case Uq{+l, +w, +under}:
      So(L.Under.is_ok(under, l, w))

def uq.goal(q: Uq, +j: U32) -> Data:
  match q:
    case Uq{+l, _, +under}:
      So(Tt.so(I.is_at(under, j), I.c.has(l, j) && Bool.not(I.c.stops(l, j))))

def at.goes(r: L.Runs, +w: L.Who, h: So(L.Runs.is_at(r, w))) -> So(Bool.not(I.Runs.stops(r))):
  match r:
    case L.Runs.at{_}:
      {==}
    case L.Runs.stop{_}:
      h
    case L.Runs.new{_}:
      {==}
    case L.Runs.none{}:
      {==}

def uq.call(m: «MC», +w: L.Who, h: So(L.Runs.is_at(L.Call.runs(Maybe.default(&2, L.Call, m, L.Call.none())), w))) -> So(Maybe.is_some(&2, L.Call, m) && Bool.not(I.there(L.Call, m, x => I.Runs.stops(L.Call.runs(x))))):
  match m:
    case Some{+y}:
      at.goes(L.Call.runs(y), w, h)
    case None{}:
      h

def uq.at(b: Bool, +l: L.Link, +w: L.Who, +k: U32, +j: U32, e: {U32.is_eq(k, j) == b : Bool}, h: So(L.Under.is_ok(Some{k}, l, w))) -> So(Tt.so(b, I.c.has(l, j) && Bool.not(I.c.stops(l, j)))):
  match b:
    case True{}:
      %Q.eq.of(k, j, e) : So(I.c.has(l, _) && Bool.not(I.c.stops(l, _)))
      uq.call(I.call(l, k), w, h)
    case False{}:
      {==}

def uq.if(under: «MU», +l: L.Link, +w: L.Who, +j: U32, h: So(L.Under.is_ok(under, l, w))) -> So(Tt.so(I.is_at(under, j), I.c.has(l, j) && Bool.not(I.c.stops(l, j)))):
  match under:
    case Some{+k}:
      uq.at(U32.is_eq(k, j), l, w, k, j, {==}, h)
    case None{}:
      {==}

def uq.each(+q: Uq, +h: uq.know(q), +j: U32) -> uq.goal(q, j):
  match q:
    case Uq{+l, +w, +under}:
      uq.if(under, l, w, j, h)

def goes(+l: L.Link, +w: L.Who, +under: «MU», +h: So(L.Under.is_ok(under, l, w))) -> Fc9.Ups(l, under):
  Ev.in(~Uq, ~uq.know, ~uq.goal, ~uq.each, Uq{l, w, under}, h)

# The parts of the link
# ---------------------

def add.is(l: L.Link, x: L.Call) -> {L.Link.add(l, x) == L.Named{Nb.born(l, L.Supply.take(L.Link.names(l)), L.Supply.next(L.Link.names(l)), x), L.Supply.next(L.Link.names(l))} : L.Named}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def use.names(l: L.Link, -n: U32, -y: L.Shape) -> {L.Link.names(Us.use.link(l, n, y)) == L.Link.names(l) : L.Supply}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def root.calls(under: «MU», +cs: L.Dict(L.Call)) -> «MU»:
  match under:
    case None{}:
      None{}
    case Some{+k}:
      L.Call.root_of(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, cs, k), L.Call.none()), k)

def root.is(under: «MU», l: L.Link) -> {L.Under.root(under, l) == root.calls(under, L.Link.calls(l)) : «MU»}:
  match under:
    case None{}:
      {==}
    case Some{k}:
      {==}

def root.eq(+under: «MU», +l: L.Link, +m: L.Link, e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> {L.Under.root(under, m) == L.Under.root(under, l) : «MU»}:
  %Equal.sym(«MU», L.Under.root(under, m), root.calls(under, L.Link.calls(m)), root.is(under, m)) : {_ == L.Under.root(under, l) : «MU»}
  %Equal.sym(«MU», L.Under.root(under, l), root.calls(under, L.Link.calls(l)), root.is(under, l)) : {root.calls(under, L.Link.calls(m)) == _ : «MU»}
  Equal.cong(L.Dict(L.Call), «MU», z => root.calls(under, z), L.Link.calls(m), L.Link.calls(l), e)

def ok.calls(under: «MU», +cs: L.Dict(L.Call), +w: L.Who) -> Bool:
  match under:
    case None{}:
      True{}
    case Some{+k}:
      L.Runs.is_at(L.Call.runs(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, cs, k), L.Call.none())), w)

def ok.is(under: «MU», l: L.Link, -w: L.Who) -> {L.Under.is_ok(under, l, w) == ok.calls(under, L.Link.calls(l), w) : Bool}:
  match under:
    case None{}:
      {==}
    case Some{k}:
      {==}

def ok.eq(+under: «MU», +l: L.Link, +m: L.Link, +w: L.Who, e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> {L.Under.is_ok(under, m, w) == L.Under.is_ok(under, l, w) : Bool}:
  %Equal.sym(Bool, L.Under.is_ok(under, m, w), ok.calls(under, L.Link.calls(m), w), ok.is(under, m, w)) : {_ == L.Under.is_ok(under, l, w) : Bool}
  %Equal.sym(Bool, L.Under.is_ok(under, l, w), ok.calls(under, L.Link.calls(l), w), ok.is(under, l, w)) : {ok.calls(under, L.Link.calls(m), w) == _ : Bool}
  Equal.cong(L.Dict(L.Call), Bool, z => ok.calls(under, z, w), L.Link.calls(m), L.Link.calls(l), e)

# the outside lives
def out.live.at(b: Bool, +l: L.Link, -d: I.Items(), -u: Ro.Talk, no: So(Bool.not(b)), h: W.Unless(b, Bd.Seat(l, d, L.Who.out{}, u))) -> So(Bool.not(I.s.dead(l, L.Who.out{}))):
  match b h:
    case True{} _:
      K.ff(So(Bool.not(I.s.dead(l, L.Who.out{}))), no)
    case False{} Tuple{_, a}:
      Rc0.dead.no(L.Link.side(l, L.Who.out{}), a)

def out.live(+l: L.Link, +d: I.Items(), +w: L.Who, +p: Bd.P, nw: So(Bool.not(«OUTS»)), h: Bd.Seats(l, d, w, p)) -> So(Bool.not(I.s.dead(l, L.Who.out{}))):
  match h:
    case W.Three{_, _, c}:
      out.live.at(«OUTS», l, d, Bd.talk(p, L.Who.out{}), nw, c)

# All of it
# ---------

#def GOALAT(L9,R9,B9) = K9
def Next(+p: Bd.P, +n: L.Link, -d: I.Items(), -h: I.Ranks(), -b: L.Dict(T.Bytes()), -o: I.Ranks(), -v: Ro.Talk) -> Type:
  Sigma<&2, &1, I.Ranks(), g => Bd.Bonds(p, n, Bd.Z{d, g, h, b, o}, v)>

#def BOTW = Tt.same(Maybe.is_some(&2, U32, «ROOT»), Bool.not(L.Link.main(l))) && Tt.same(Maybe.is_some(&2, U32, under), Bool.not(L.Link.main(l) && L.Who.is_same(«W0», L.Who.one{})))
#def OKQ = {Ro.Parent.is_ok(main, under, W.work(u)) == True{} : Bool}
#def HMQ = {main == L.Link.main(l) && L.Who.is_same(«W0», L.Who.one{}) : Bool}
#def NWQ = So(Bool.not(L.Who.is_same(«W0», L.Who.out{})))
#def FTQ = {Ro.Table.get(~Ro.Open, W.open(u), t) == None{} : «OP»}
#def TBQ = Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(d, l, «W0», k) : Ta.Four})
#def HOQ = {Ro.Item.offer(I.item(d, node)) == Some{of} : «MO»}
def offered(+p: Bd.P, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +u: Ro.Talk, +node: U32, +t: U32, +under: «MU», +of: Pa.Offer, +fd: So(I.l.node(l, node)), +ho: «HOQ», +ne: Su9.Fa(L.Supply.is_full(«SPR»)), +ft: Ev.Every(j => So(Bool.not(I.s.open(l, «W0», t, j)))), +wk: Fr9.Works(l, d, «W0», under), +fw: So(Tt.pick(L.Who.is_same(«W0», L.Who.out{}), «TOP», Tt.same(Maybe.is_some(&2, U32, «ROOT»), Bool.not(L.Link.main(l))) && Tt.same(Maybe.is_some(&2, U32, under), Bool.not(L.Link.main(l) && L.Who.is_same(«W0», L.Who.one{}))))), +lo: So(Bool.not(I.s.dead(l, L.Who.out{}))),
  +f: Go.Going(l, d, g, h, Nil{}, [node]), x: Half(p, l, Bd.Z{d, g, h, b, o}, u), t0: Ro.Claim.holds(Bd.P.r(p), Ro.Claim.real{of}), tk: Tk.Tokens(Bd.P.r(p), l, d)) ->
  Bd.Bonds(p, L.Link.offer(L.Under.is_ok(under, l, «W0»), «L3», «C», «W0»), Bd.Z{d, «G2», h, b, o}, Ft9.add(«W0», u, t, under, of)):
  match x:
    case Tuple{+hb, Tuple{+wg, Tuple{ow, Tuple{+aw, Tuple{st, lf}}}}}:
      +old = {Go.spots(l, d, g, h, Nil{}, [node], f) : «SPL»}
      +hn = {Fs9.fresh(l, d, g, h, Nil{}, [node], f) : Fo.New(l, «C»)}
      +fu = {Fr9.ups(l, d, «W0», under, wk) : Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.at(l, j, «W0») || I.c.stop(l, j, «W0»))))}
      Fs9.close(p, l, L.Link.offer(L.Under.is_ok(under, l, «W0»), «L3», «C», «W0»), d, g, «G2», h, b, o, u, «C», node, t, under, «ROOT», of, old, hn, hb, wg, ow, aw, st, lf, ho, t0, tk,
        Fc9.offer(L.Under.is_ok(under, l, «W0»), l, «L3», d, «G2», h, «C», node, «W0», t, under, «ROOT», Tr.Tree.none{}, Tr.Tree.none{}, Fs9.known(l, d, g, old, «W0», «C», hn, aw, lo), +a => goes(l, «W0», under, a),
          Fs9.mid(l, d, g, h, node, «W0», t, under, «ROOT», fd, (%Equal.sym(«MO», Ro.Item.offer(I.item(d, node)), Some{of}, ho) : So(Maybe.is_some(&2, Pa.Offer, _)); {==}), ne, ft, Rc0.dead.no(L.Link.side(l, «W0»), aw), fu, fw, Fr9.roots(l, under, Ev.in(~Fs9.Uh, ~Fs9.uh.know, ~Fs9.uh.goal, ~Fs9.uh.each, Fs9.Uh{l, «W0», under}, fu)), f)))

#def CALL = L.Call{node, «W0», t, under, «ROOT», True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}
#def NEXT = Next(p, L.Named.fork(L.Link.add(l, «CALL»), «W0», t, under, L.Under.is_ok(under, l, «W0»)), d, h, b, o, Ft9.add(«W0», u, t, under, of))

# the block has its new user
def with.user(+p: Bd.P, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +u: Ro.Talk, +node: U32, +t: U32, +under: «MU», +of: Pa.Offer, +main: Bool, +nw: «NWQ», +hm: «HMQ», +ok: «OKQ», +fe: «FTQ», +fd: So(I.l.node(l, node)), +ho: «HOQ», +ne: Su9.Fa(L.Supply.is_full(«SPR»)), +f: Go.Going(l, d, g, h, Nil{}, [node]), +x: Half(p, l, Bd.Z{d, g, h, b, o}, u), t0: Ro.Claim.holds(Bd.P.r(p), Ro.Claim.real{of}), tk: Tk.Tokens(Bd.P.r(p), l, d)) -> «NEXT»:
  +old = {Go.spots(l, d, g, h, Nil{}, [node], f) : «SPL»}
  +tb = {Go.fst(«TBQ», W.Once(u), Bd.own.to(l, d, «W0», u, half.own(p, l, Bd.Z{d, g, h, b, o}, u, x))) : «TBQ»}
  +pa = {parent(under, main, l, d, g, old, «W0», u, nw, tb, ok, hm) : K.P2(Fr9.Works(l, d, «W0», under), So(«BOTW»))}
  %Equal.sym(L.Named, L.Link.add(l, «CALL»), L.Named{Nb.born(l, L.Supply.take(L.Link.names(l)), L.Supply.next(L.Link.names(l)), «CALL»), L.Supply.next(L.Link.names(l))}, add.is(l, «CALL»)) : Next(p, L.Named.fork(_, «W0», t, under, L.Under.is_ok(under, l, «W0»)), d, h, b, o, Ft9.add(«W0», u, t, under, of))
  Tuple{«G2», offered(p, l, d, g, h, b, o, u, node, t, under, of, fd, ho, ne, Fr9.ticks.no(l, d, g, old, «W0», t, open.at(«W0», l, d, u, t, nw, Ev.out(k => {Ta.talk4(u, k) == Ta.side4(d, l, «W0», k) : Ta.Four}, tb, t), fe)), Go.fst(Fr9.Works(l, d, «W0», under), So(«BOTW»), pa), in.pick(L.Who.is_same(«W0», L.Who.out{}), «TOP», Tt.same(Maybe.is_some(&2, U32, «ROOT»), Bool.not(L.Link.main(l))) && Tt.same(Maybe.is_some(&2, U32, under), Bool.not(L.Link.main(l) && L.Who.is_same(«W0», L.Who.one{}))), nw, Go.snd(Fr9.Works(l, d, «W0», under), So(«BOTW»), pa)),
    out.live(l, d, «W0», p, nw, half.seats(p, l, Bd.Z{d, g, h, b, o}, u, x)), f, x, t0, tk)}

#def ND = L.Link.node(l, «W0», at)
#def FG = Go.Going(Us.use.link(l, L.Link.node(l, «W0», at), y), d, g, h, Nil{}, [L.Link.node(l, «W0», at)])
#def FN = Go.Near(l, Us.use.link(l, L.Link.node(l, «W0», at), y))
#def L1 = Us.use.link(l, «ND», y)
#def ARGS = +p: Bd.P, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +b: L.Dict(T.Bytes()), +o: I.Ranks(), +u: Ro.Talk, +at: U32, +t: U32, +under: «MU», +of: Pa.Offer, +main: Bool, +nw: «NWQ», +hm: «HMQ», +ok: «OKQ», +fe: «FTQ»
#def ARGV = p, l, d, g, h, b, o, u, at, t, under, of, main, nw, hm, ok, fe
#def HON = {Ro.Item.offer(I.item(d, «ND»)) == Some{of} : «MO»}
def main.now(+l: L.Link, +m: L.Link, +w: L.Who, +main: Bool, +e: «HU», h: {main == L.Link.main(l) && L.Who.is_same(w, L.Who.one{}) : Bool}) -> {main == L.Link.main(m) && L.Who.is_same(w, L.Who.one{}) : Bool}:
  %Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Rn.main.eq(l, m, e)) : {main == _ && L.Who.is_same(w, L.Who.one{}) : Bool}
  h

def with.block(m: Maybe<&2, L.Shape>, «ARGS», +hy: {I.shape(l, «ND») == m : Maybe<&2, L.Shape>}, +ho: «HON», +ne: Su9.Fa(L.Supply.is_full(«SPR»)), fd: So(Maybe.is_some(&2, L.Shape, m)), +fi: Bd.Fine(l, Bd.Z{d, g, h, b, o}), +x: Half(p, l, Bd.Z{d, g, h, b, o}, u), t0: Ro.Claim.holds(Bd.P.r(p), Ro.Claim.real{of}), tk: Tk.Tokens(Bd.P.r(p), l, d)) -> Next(p, L.Link.fork(l, «W0», under, t, at), d, h, b, o, Ft9.add(«W0», u, t, under, of)):
  match m:
    case Some{+y}:
      +fn = {Fk.use.early(l, d, g, h, «ND», y, hy, Go.open(l, d, g, h, fi)) : K.P2(«FG», «FN»)}
      +f = {Go.fst(«FG», «FN», fn) : «FG»}
      +n = {Go.snd(«FG», «FN», fn) : «FN»}
      +e = {Ky.near.hush(l, «L1», n) : {Rn.hush(«L1») == Rn.hush(l) : Rn.Hush}}
      +ec = {Rn.calls.eq(l, «L1», e) : {L.Link.calls(«L1») == L.Link.calls(l) : L.Dict(L.Call)}}
      %root.eq(under, l, «L1», ec) : Next(p, L.Named.fork(L.Link.add(L.Link.use(l, «ND»), L.Call{«ND», «W0», t, under, _, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), «W0», t, under, L.Under.is_ok(under, l, «W0»)), d, h, b, o, Ft9.add(«W0», u, t, under, of))
      %ok.eq(under, l, «L1», «W0», ec) : Next(p, L.Named.fork(L.Link.add(L.Link.use(l, «ND»), L.Call{«ND», «W0», t, under, L.Under.root(under, «L1»), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), «W0», t, under, _), d, h, b, o, Ft9.add(«W0», u, t, under, of))
      %Equal.sym(L.Link, L.Link.use(l, «ND»), «L1», Us.use.is(l, «ND», y, hy)) : Next(p, L.Named.fork(L.Link.add(_, L.Call{«ND», «W0», t, under, L.Under.root(under, «L1»), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), «W0», t, under, L.Under.is_ok(under, «L1», «W0»)), d, h, b, o, Ft9.add(«W0», u, t, under, of))
      with.user(p, «L1», d, g, h, b, o, u, «ND», t, under, of, main, nw, main.now(l, «L1», «W0», main, e, hm), ok, fe,
        (%Equal.sym(Bool, I.l.node(«L1», «ND»), I.l.node(l, «ND»), Us.use.node(l, «ND», y, «ND», hy)) : So(_); %Equal.sym(Maybe<&2, L.Shape>, I.shape(l, «ND»), Some{y}, hy) : So(Maybe.is_some(&2, L.Shape, _)); {==}), ho,
        (%Equal.sym(L.Supply, L.Link.names(«L1»), L.Link.names(l), use.names(l, «ND», y)) : Su9.Fa(L.Supply.is_full(_)); ne), f, half.near(p, l, «L1», d, g, h, b, o, u, n, Go.spots(«L1», d, g, h, Nil{}, [«ND»], f), x), t0,
        Ln.tokens.calls(Bd.P.r(p), l, «L1», d, ec, tk))
    case None{}:
      Empty.absurd(Next(p, L.Link.fork(l, «W0», under, t, at), d, h, b, o, Ft9.add(«W0», u, t, under, of)), K.ff(Empty, fd))

#def KEYAT = Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, «W0»)), at)
# LAW: an offer that the law allows keeps the bond
def fork(«ARGS», +hs: {Ro.Item.offer(Ro.Table.get(~Bo.Item, Kr.said(«W0», u), at)) == Some{of} : «MO»}, +ne: Su9.Fa(L.Supply.is_full(«SPR»)), t0: Ro.Claim.holds(Bd.P.r(p), Ro.Claim.real{of}), x: Bd.Bonds(p, l, Bd.Z{d, g, h, b, o}, u)) -> Next(p, L.Link.fork(l, «W0», under, t, at), d, h, b, o, Ft9.add(«W0», u, t, under, of)):
  match x:
    case Tuple{Tuple{+fi, +y}, tk}:
      +nh = {node.of(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, «W0»)), at), d, of, Ro.Table.get(~Bo.Item, Kr.said(«W0», u), at), Ev.out(k => {Ro.Table.get(~Bo.Item, Kr.said(«W0», u), k) == Kr.key(d, L.Side.keys(L.Link.side(l, «W0»)), k) : «MB»}, Kr.reads(«W0», l, d, u, Bd.own.to(l, d, «W0», u, half.own(p, l, Bd.Z{d, g, h, b, o}, u, y))), at), hs) : K.P2(«HON», So(I.is_at(«KEYAT», «ND»)))}
      with.block(I.shape(l, «ND»), «ARGV», {==}, Go.fst(«HON», So(I.is_at(«KEYAT», «ND»)), nh), ne, Rb.mp(I.is_at(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, «W0»)), at), «ND»), I.l.node(l, «ND»), Ge.key_node(l, d, g, «XN», Go.spots(l, d, g, h, Nil{}, Nil{}, Go.open(l, d, g, h, fi)), «W0», at, «ND», 0), Go.snd(«HON», So(I.is_at(«KEYAT», «ND»)), nh)), fi, y, t0, tk)
