# What the talks see of a new call
# ================================
#
# One call more, with a ticket of w. Nobody has it, so only the one who offered it sees something new. What a call lists is no matter for the talks.

IMPORTS
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A call without its list
# -----------------------

def bare(x: L.Call) -> Maybe<&2, L.Call>:
  match x:
    case L.Call{a, b, c, d, e, f, g, h, _, i}:
      Some{L.Call{a, b, c, d, e, f, g, h, Tr.Tree.none{}, i}}

def look(l: L.Link, j: U32) -> «MC»:
  Tc.ask(L.Call, l, j, bare)

# m is l with the call c, that is y
def Grew(-l: L.Link, -m: L.Link, +c: U32, +y: L.Call) -> Data:
  Ev.Every(j => {look(m, j) == Tb.pick(L.Call, U32.is_eq(c, j), bare(y), look(l, j)) : «MC»})

# a question that does not see the list
def Blind(-B: Data, -q: L.Call -> Maybe<&2, B>) -> Type:
  @-a: U32 -> @-b: L.Who -> @-c: U32 -> @-d: Maybe<&2, U32> -> @-e: Maybe<&2, U32> -> @-f: Bool -> @-g: L.Runs -> @-h: L.Answer -> @-p: L.Marks() -> @-i: L.Marks() -> {q(L.Call{a, b, c, d, e, f, g, h, p, i}) == q(L.Call{a, b, c, d, e, f, g, h, Tr.Tree.none{}, i}) : Maybe<&2, B>}

def by.look(-B: Data, m: «MC», -q: L.Call -> Maybe<&2, B>, e: Blind(B, q)) -> {I.by(L.Call, B, m, q) == I.by(L.Call, B, I.by(L.Call, L.Call, m, bare), q) : Maybe<&2, B>}:
  match m:
    case Some{L.Call{a, b, c, d, z, f, g, h, p, i}}:
      e(a)(b)(c)(d)(z)(f)(g)(h)(p)(i)
    case None{}:
      {==}

def pick.by(-B: Data, b: Bool, -u: «MC», -a: «MC», -q: L.Call -> Maybe<&2, B>) -> {I.by(L.Call, B, Tb.pick(L.Call, b, u, a), q) == Tb.pick(B, b, I.by(L.Call, B, u, q), I.by(L.Call, B, a, q)) : Maybe<&2, B>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bare.ask(-B: Data, y: L.Call, -q: L.Call -> Maybe<&2, B>, e: Blind(B, q)) -> {I.by(L.Call, B, bare(y), q) == q(y) : Maybe<&2, B>}:
  match y:
    case L.Call{a, b, c, d, z, f, g, h, p, i}:
      Equal.sym(Maybe<&2, B>, q(L.Call{a, b, c, d, z, f, g, h, p, i}), q(L.Call{a, b, c, d, z, f, g, h, Tr.Tree.none{}, i}), e(a)(b)(c)(d)(z)(f)(g)(h)(p)(i))

# LAW: each such question, after the call came
def ask(-B: Data, +l: L.Link, +m: L.Link, +c: U32, +y: L.Call, +j: U32, -q: L.Call -> Maybe<&2, B>, +h: Grew(l, m, c, y), e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) -> {Tc.ask(B, m, j, q) == Tb.pick(B, U32.is_eq(c, j), q(y), Tc.ask(B, l, j, q)) : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, B>, Tc.ask(B, m, j, q), I.by(L.Call, B, look(m, j), q), by.look(B, I.call(m, j), q, e1)) : {_ == Tb.pick(B, U32.is_eq(c, j), q(y), Tc.ask(B, l, j, q)) : Maybe<&2, B>}
  %Equal.sym(Maybe<&2, B>, Tc.ask(B, l, j, q), I.by(L.Call, B, look(l, j), q), by.look(B, I.call(l, j), q, e2)) : {I.by(L.Call, B, look(m, j), q) == Tb.pick(B, U32.is_eq(c, j), q(y), _) : Maybe<&2, B>}
  %Equal.sym(«MC», look(m, j), Tb.pick(L.Call, U32.is_eq(c, j), bare(y), look(l, j)), Ev.out(i => {look(m, i) == Tb.pick(L.Call, U32.is_eq(c, i), bare(y), look(l, i)) : «MC»}, h, j)) : {I.by(L.Call, B, _, q) == Tb.pick(B, U32.is_eq(c, j), q(y), I.by(L.Call, B, look(l, j), q)) : Maybe<&2, B>}
  %bare.ask(B, y, q, e3) : {I.by(L.Call, B, Tb.pick(L.Call, U32.is_eq(c, j), bare(y), look(l, j)), q) == Tb.pick(B, U32.is_eq(c, j), _, I.by(L.Call, B, look(l, j), q)) : Maybe<&2, B>}
  pick.by(B, U32.is_eq(c, j), bare(y), look(l, j), q)

# The call is new
# ---------------

def New(+l: L.Link, +c: U32) -> Data:
  So(Bool.not(I.c.has(l, c)))

def two.no(a: Bool, x: So(a), y: So(Bool.not(a))) -> Empty:
  match a:
    case True{}:
      K.ff(Empty, y)
    case False{}:
      K.ff(Empty, x)

def other.if(b: Bool, +l: L.Link, +c: U32, +j: U32, e: {U32.is_eq(c, j) == b : Bool}, hn: New(l, c), hp: So(I.c.has(l, j))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, two.no(I.c.has(l, c), (%Equal.sym(U32, c, j, Q.eq.of(c, j, e)) : So(I.c.has(l, _)); hp), hn))
    case False{}:
      {==}

def other(+l: L.Link, +c: U32, +j: U32, hn: New(l, c), hp: So(I.c.has(l, j))) -> {U32.is_eq(c, j) == False{} : Bool}:
  other.if(U32.is_eq(c, j), l, c, j, {==}, hn, hp)

# an old call
def ask.old(-B: Data, +l: L.Link, +m: L.Link, +c: U32, +y: L.Call, +j: U32, -q: L.Call -> Maybe<&2, B>, +h: Grew(l, m, c, y), +hn: New(l, c), hp: So(I.c.has(l, j)), e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) -> {Tc.ask(B, m, j, q) == Tc.ask(B, l, j, q) : Maybe<&2, B>}:
  %other(l, c, j, hn, hp) : {Tc.ask(B, m, j, q) == Tb.pick(B, _, q(y), Tc.ask(B, l, j, q)) : Maybe<&2, B>}
  ask(B, l, m, c, y, j, q, h, e1, e2, e3)

def none.is(m: «MC», h: So(Bool.not(Maybe.is_some(&2, L.Call, m)))) -> {m == None{} : «MC»}:
  match m:
    case Some{+x}:
      K.ff({Some{x} == None{} : «MC»}, h)
    case None{}:
      {==}

def none.pick(-B: Data, b: Bool, -l: L.Link, +c: U32, +j: U32, -q: L.Call -> Maybe<&2, B>, e: {U32.is_eq(c, j) == b : Bool}, hn: {I.call(l, c) == None{} : «MC»}) -> {Tb.pick(B, b, None{}, Tc.ask(B, l, j, q)) == Tc.ask(B, l, j, q) : Maybe<&2, B>}:
  match b:
    case True{}:
      %Q.eq.of(c, j, e) : {None{} == Tc.ask(B, l, _, q) : Maybe<&2, B>}
      %Equal.sym(«MC», I.call(l, c), None{}, hn) : {None{} == I.by(L.Call, B, _, q) : Maybe<&2, B>}
      {==}
    case False{}:
      {==}

# a question that has no answer for the new call
def ask.none(-B: Data, +l: L.Link, +m: L.Link, +c: U32, +y: L.Call, +j: U32, -q: L.Call -> Maybe<&2, B>, +h: Grew(l, m, c, y), hn: New(l, c), hq: {q(y) == None{} : Maybe<&2, B>}, e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) -> {Tc.ask(B, m, j, q) == Tc.ask(B, l, j, q) : Maybe<&2, B>}:
  Equal.trans(Maybe<&2, B>, Tc.ask(B, m, j, q), Tb.pick(B, U32.is_eq(c, j), q(y), Tc.ask(B, l, j, q)), Tc.ask(B, l, j, q), ask(B, l, m, c, y, j, q, h, e1, e2, e3),
    (%Equal.sym(Maybe<&2, B>, q(y), None{}, hq) : {Tb.pick(B, U32.is_eq(c, j), _, Tc.ask(B, l, j, q)) == Tc.ask(B, l, j, q) : Maybe<&2, B>}; none.pick(B, U32.is_eq(c, j), l, c, j, q, {==}, none.is(I.call(l, c), hn))))

# The tickets
# -----------

#def Y = L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}
#def CTX = +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: «OLX», +c: U32, +node: U32, +w: L.Who, +t: U32, +under: «MU», +root: «MU», +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, «Y»), +hn: New(l, c)
#def CTV = l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn
#def BL = z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}
def ticket.there(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: «OLX», +v: L.Who, +k: U32, +i: U32, e: {Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k) == Some{i} : «MU»}) -> So(I.c.has(l, i)):
  Rb.has.of(I.call(l, i), y => L.Call.is_open(y), Se.and.l(I.c.open(l, i), I.c.from(l, i, v) && I.c.ticket(l, i, k), Rb.mp(I.s.open(l, v, k, i), I.c.open(l, i) && (I.c.from(l, i, v) && I.c.ticket(l, i, k)), Ge.names(l, d, g, x, old, v, i, k, 0), Rb.at.self(Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i, e))))

# by the tickets that were there
def by.old(-B: Data, «CTX», +v: L.Who, +k: U32, -q: L.Call -> Maybe<&2, B>, e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) ->
  {I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i => Tc.ask(B, m, i, q)) == I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i => Tc.ask(B, l, i, q)) : Maybe<&2, B>}:
  Rb.by.same(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i => Tc.ask(B, m, i, q), i => Tc.ask(B, l, i, q), +i => e => ask.old(B, l, m, c, «Y», i, q, hg, hn, ticket.there(l, d, g, x, old, v, k, i, e), e1, e2, e3))

def here(-B: Data, +l: L.Link, +m: L.Link, +c: U32, +y: L.Call, -q: L.Call -> Maybe<&2, B>, +h: Grew(l, m, c, y), e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) -> {Tc.ask(B, m, c, q) == q(y) : Maybe<&2, B>}:
  %At.eq.refl(c) : {Tc.ask(B, m, c, q) == Tb.pick(B, _, q(y), Tc.ask(B, l, c, q)) : Maybe<&2, B>}
  ask(B, l, m, c, y, c, q, h, e1, e2, e3)

def by.pick(-B: Data, b: Bool, -a: «MU», +c: U32, -f: U32 -> Maybe<&2, B>, -u: Maybe<&2, B>, e: {f(c) == u : Maybe<&2, B>}) -> {I.by(U32, B, Tb.pick(U32, b, Some{c}, a), f) == Tb.pick(B, b, u, I.by(U32, B, a, f)) : Maybe<&2, B>}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

# by the tickets of w, with the new one
def by.new(-B: Data, «CTX», +k: U32, -q: L.Call -> Maybe<&2, B>, e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q), f1: Blind(B, q), f2: Blind(B, q), f3: Blind(B, q)) ->
  {I.by(U32, B, Tr.Tree.get(~U32, Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c), k), i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(«Y»), I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), i => Tc.ask(B, l, i, q))) : Maybe<&2, B>}:
  %Equal.sym(«MU», Tr.Tree.get(~U32, Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c), k), Tb.pick(U32, U32.is_eq(t, k), Some{c}, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k)), Tb.dict.add(~U32, L.Side.open(L.Link.side(l, w)), t, c, k)) :
    {I.by(U32, B, _, i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(«Y»), I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), i => Tc.ask(B, l, i, q))) : Maybe<&2, B>}
  %by.old(B, «CTV», w, k, q, e1, e2, e3) : {I.by(U32, B, Tb.pick(U32, U32.is_eq(t, k), Some{c}, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k)), i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(«Y»), _) : Maybe<&2, B>}
  by.pick(B, U32.is_eq(t, k), Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), c, i => Tc.ask(B, m, i, q), q(«Y»), here(B, l, m, c, «Y», q, hg, f1, f2, f3))

# The tables
# ----------

def opens(b: Bool, o: L.Dict(U32), +t: U32, +c: U32) -> L.Dict(U32):
  match b:
    case True{}:
      Tr.Tree.add(~U32, o, t, c)
    case False{}:
      o

# the sides: only w has a ticket more
def Side.at(-l: L.Link, -m: L.Link, +w: L.Who, +t: U32, +c: U32, v: L.Who) -> Data:
  {Ts.seen(L.Link.side(m, v)) == Ts.Seen{L.Side.view(L.Link.side(l, v)), L.Side.keys(L.Link.side(l, v)), opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c)} : Ts.Seen}

def Nobody(+r: L.Runs) -> Data:
  W.Sides(v => {I.is_with(r, v) == False{} : Bool})

#def Q1 = (+z) => I.opened(L.Call.under(z), I.offer(d, z))
#def Q2 = (+z) => Bool.pick(«MO», I.is_with(L.Call.runs(z), v), I.offer(d, z), None{})
#def Q4 = z => I.offer(d, z)
def work(«CTX», +v: L.Who, +k: U32, hr: {I.is_with(runs, v) == False{} : Bool}) -> {I.role.work(d, m, v, k) == I.role.work(d, l, v, k) : «MO»}:
  ask.none(Pa.Offer, l, m, c, «Y», k, «Q2», hg, hn, (%Equal.sym(Bool, I.is_with(runs, v), False{}, hr) : {Bool.pick(«MO», _, I.offer(d, «Y»), None{}) == None{} : «MO»}; {==}), «BL», «BL», «BL»)

# the ticket of a root is an old one
#def TQ = z => Some{L.Call.t(z)}
def or.false(a: Bool, h: So(a)) -> So(a || False{}):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def with.two(r: L.Runs, h: So(I.is_with(r, L.Who.out{}))) -> So(L.Runs.is_at(r, L.Who.out{}) || L.Runs.is_stop(r, L.Who.out{})):
  match r:
    case L.Runs.at{+v}:
      or.false(L.Who.is_same(v, L.Who.out{}), h)
    case L.Runs.stop{_}:
      h
    case L.Runs.new{_}:
      K.ff(So(L.Runs.is_at(r, L.Who.out{}) || L.Runs.is_stop(r, L.Who.out{})), h)
    case L.Runs.none{}:
      K.ff(So(L.Runs.is_at(r, L.Who.out{}) || L.Runs.is_stop(r, L.Who.out{})), h)

def root.there(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: «OLX», +k: U32, +y: L.Call, +r: U32, +e: {I.call(l, k) == Some{y} : «MC»}, er: {L.Call.root(y) == Some{r} : «MU»}, hw: So(I.is_with(L.Call.runs(y), L.Who.out{}))) -> So(I.c.has(l, r)):
  Rb.has.of(I.call(l, r), z => L.Call.is_open(z), Se.and.l(I.c.open(l, r), I.c.from(l, r, L.Who.out{}), Rb.mp(I.c.root(l, k, r) && (I.c.at(l, k, L.Who.out{}) || I.c.stop(l, k, L.Who.out{})), I.c.open(l, r) && I.c.from(l, r, L.Who.out{}), Ge.root(l, d, g, x, old, L.Who.one{}, k, r, 0),
    (%Equal.sym(«MC», I.call(l, k), Some{y}, e) : So(I.there(L.Call, _, z => I.is_at(L.Call.root(z), r)) && (I.there(L.Call, _, z => L.Runs.is_at(L.Call.runs(z), L.Who.out{})) || I.there(L.Call, _, z => L.Runs.is_stop(L.Call.runs(z), L.Who.out{}))));
      %Equal.sym(«MU», L.Call.root(y), Some{r}, er) : So(I.is_at(_, r) && (L.Runs.is_at(L.Call.runs(y), L.Who.out{}) || L.Runs.is_stop(L.Call.runs(y), L.Who.out{})));
      %Equal.sym(Bool, U32.is_eq(r, r), True{}, At.eq.refl(r)) : So(_ && (L.Runs.is_at(L.Call.runs(y), L.Who.out{}) || L.Runs.is_stop(L.Call.runs(y), L.Who.out{}))); with.two(L.Call.runs(y), hw)))))

def ticket(«CTX», +k: U32, +y: L.Call, +e: {I.call(l, k) == Some{y} : «MC»}, +hw: So(I.is_with(L.Call.runs(y), L.Who.out{}))) -> {I.ticket(m, L.Call.root(y)) == I.ticket(l, L.Call.root(y)) : «MU»}:
  Rb.by.same(U32, U32, L.Call.root(y), r => Tc.ask(U32, m, r, «TQ»), r => Tc.ask(U32, l, r, «TQ»), +r => er => ask.old(U32, l, m, c, «Y», r, «TQ», hg, hn, root.there(l, d, g, x, old, k, y, r, e, er, hw), «BL», «BL», «BL»))

def out.pick(b: Bool, -A: Data, -u: Maybe<&2, A>, -v: Maybe<&2, A>, h: So(b) -> {u == v : Maybe<&2, A>}) -> {Bool.pick(Maybe<&2, A>, b, u, None{}) == Bool.pick(Maybe<&2, A>, b, v, None{}) : Maybe<&2, A>}:
  match b:
    case True{}:
      h({==})
    case False{}:
      {==}

#def Q3M = (+z) => Bool.pick(«OP», I.is_with(L.Call.runs(z), L.Who.out{}), I.opened(I.ticket(m, L.Call.root(z)), I.offer(d, z)), None{})
#def Q3L = (+z) => Bool.pick(«OP», I.is_with(L.Call.runs(z), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(z)), I.offer(d, z)), None{})
def out.open(«CTX», +k: U32, hr: {I.is_with(runs, L.Who.out{}) == False{} : Bool}) -> {I.out.open(d, m, k) == I.out.open(d, l, k) : «OP»}:
  Equal.trans(«OP», Tc.ask(Ro.Open, m, k, «Q3M»), Tc.ask(Ro.Open, l, k, «Q3M»), Tc.ask(Ro.Open, l, k, «Q3L»),
    ask.none(Ro.Open, l, m, c, «Y», k, «Q3M», hg, hn, (%Equal.sym(Bool, I.is_with(runs, L.Who.out{}), False{}, hr) : {Bool.pick(«OP», _, I.opened(I.ticket(m, root), I.offer(d, «Y»)), None{}) == None{} : «OP»}; {==}), «BL», «BL», «BL»),
    Rb.by.same(L.Call, Ro.Open, I.call(l, k), «Q3M», «Q3L», +y => e => out.pick(I.is_with(L.Call.runs(y), L.Who.out{}), Ro.Open, I.opened(I.ticket(m, L.Call.root(y)), I.offer(d, y)), I.opened(I.ticket(l, L.Call.root(y)), I.offer(d, y)),
      +i => Equal.cong(«MU», «OP», z => I.opened(z, I.offer(d, y)), I.ticket(m, L.Call.root(y)), I.ticket(l, L.Call.root(y)), ticket(«CTV», k, y, e, i)))))

# The sides
# ---------

def Seen.view(s: Ts.Seen) -> L.View:
  match s:
    case Ts.Seen{v, _, _}:
      v

def Seen.keys(s: Ts.Seen) -> L.Dict(U32):
  match s:
    case Ts.Seen{_, k, _}:
      k

def Seen.open(s: Ts.Seen) -> L.Dict(U32):
  match s:
    case Ts.Seen{_, _, o}:
      o

def view.is(s: L.Side) -> {Seen.view(Ts.seen(s)) == L.Side.view(s) : L.View}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keys.is(s: L.Side) -> {Seen.keys(Ts.seen(s)) == L.Side.keys(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def open.is(s: L.Side) -> {Seen.open(Ts.seen(s)) == L.Side.open(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

#def SA = +l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +v: L.Who, +s: Side.at(l, m, w, t, c, v)
#def SV = L.Link.side(m, v)
#def LV = L.Link.side(l, v)
#def SX5 = Ts.Seen{L.Side.view(«LV»), L.Side.keys(«LV»), opens(L.Who.is_same(w, v), L.Side.open(«LV»), t, c)}
def view.eq(«SA») -> {L.Side.view(«SV») == L.Side.view(«LV») : L.View}:
  %view.is(«SV») : {_ == L.Side.view(«LV») : L.View}
  Equal.cong(Ts.Seen, L.View, z => Seen.view(z), Ts.seen(«SV»), «SX5», s)

def keys.eq(«SA») -> {L.Side.keys(«SV») == L.Side.keys(«LV») : L.Dict(U32)}:
  %keys.is(«SV») : {_ == L.Side.keys(«LV») : L.Dict(U32)}
  Equal.cong(Ts.Seen, L.Dict(U32), z => Seen.keys(z), Ts.seen(«SV»), «SX5», s)

def open.eq(«SA») -> {L.Side.open(«SV») == opens(L.Who.is_same(w, v), L.Side.open(«LV»), t, c) : L.Dict(U32)}:
  %open.is(«SV») : {_ == opens(L.Who.is_same(w, v), L.Side.open(«LV»), t, c) : L.Dict(U32)}
  Equal.cong(Ts.Seen, L.Dict(U32), z => Seen.open(z), Ts.seen(«SV»), «SX5», s)

def got(«SA», +d: I.Items(), +k: U32) -> {I.role.got(d, m, v, k) == I.role.got(d, l, v, k) : «MI»}:
  %Equal.sym(L.View, L.Side.view(«SV»), L.Side.view(«LV»), view.eq(l, m, w, t, c, v, s)) : {I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(_), k), n => I.item(d, n)) == I.role.got(d, l, v, k) : «MI»}
  {==}

def sent(«SA», +d: I.Items(), +k: U32) -> {I.role.sent(d, m, v, k) == I.role.sent(d, l, v, k) : «MI»}:
  %Equal.sym(L.Dict(U32), L.Side.keys(«SV»), L.Side.keys(«LV»), keys.eq(l, m, w, t, c, v, s)) : {I.by(U32, Bo.Item, Tr.Tree.get(~U32, _, k), n => I.item(d, n)) == I.role.sent(d, l, v, k) : «MI»}
  {==}

#def SS = +v: L.Who, +s: Side.at(l, m, w, t, c, v), +k: U32
# the tickets of another side
def by.other(-B: Data, «CTX», «SS», +e: {L.Who.is_same(w, v) == False{} : Bool}, -q: L.Call -> Maybe<&2, B>, e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) ->
  {I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(«SV»), k), i => Tc.ask(B, m, i, q)) == I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(«LV»), k), i => Tc.ask(B, l, i, q)) : Maybe<&2, B>}:
  %Equal.sym(L.Dict(U32), L.Side.open(«SV»), opens(L.Who.is_same(w, v), L.Side.open(«LV»), t, c), open.eq(l, m, w, t, c, v, s)) : {I.by(U32, B, Tr.Tree.get(~U32, _, k), i => Tc.ask(B, m, i, q)) == I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(«LV»), k), i => Tc.ask(B, l, i, q)) : Maybe<&2, B>}
  %Equal.sym(Bool, L.Who.is_same(w, v), False{}, e) : {I.by(U32, B, Tr.Tree.get(~U32, opens(_, L.Side.open(«LV»), t, c), k), i => Tc.ask(B, m, i, q)) == I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(«LV»), k), i => Tc.ask(B, l, i, q)) : Maybe<&2, B>}
  by.old(B, «CTV», v, k, q, e1, e2, e3)

# the tickets of w
def by.own(-B: Data, «CTX», +s: Side.at(l, m, w, t, c, w), +k: U32, -q: L.Call -> Maybe<&2, B>, e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q), f1: Blind(B, q), f2: Blind(B, q), f3: Blind(B, q)) ->
  {I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(m, w)), k), i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(«Y»), I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), i => Tc.ask(B, l, i, q))) : Maybe<&2, B>}:
  %Equal.sym(L.Dict(U32), L.Side.open(L.Link.side(m, w)), opens(L.Who.is_same(w, w), L.Side.open(L.Link.side(l, w)), t, c), open.eq(l, m, w, t, c, w, s)) :
    {I.by(U32, B, Tr.Tree.get(~U32, _, k), i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(«Y»), I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), i => Tc.ask(B, l, i, q))) : Maybe<&2, B>}
  %Equal.sym(Bool, L.Who.is_same(w, w), True{}, At.who.refl(w)) :
    {I.by(U32, B, Tr.Tree.get(~U32, opens(_, L.Side.open(L.Link.side(l, w)), t, c), k), i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(«Y»), I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), i => Tc.ask(B, l, i, q))) : Maybe<&2, B>}
  by.new(B, «CTV», k, q, e1, e2, e3, f1, f2, f3)

#def RV9 = I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k)
#def RS9 = got(l, m, w, t, c, v, s, d, k), sent(l, m, w, t, c, v, s, d, k)
def role.other(«CTX», «SS», +e: {L.Who.is_same(w, v) == False{} : Bool}, hr: {I.is_with(runs, v) == False{} : Bool}) -> {Ta.role4(d, m, v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  Ta.four.eq(«RV9», I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), I.role.work(d, l, v, k), «RS9», by.other(Ro.Open, «CTV», v, s, k, e, «Q1», «BL», «BL», «BL»), work(«CTV», v, k, hr))

def out.other(«CTX», +s: Side.at(l, m, w, t, c, L.Who.out{}), +k: U32, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, hr: {I.is_with(runs, L.Who.out{}) == False{} : Bool}) -> {Ta.out4(d, m, k) == Ta.out4(d, l, k) : Ta.Four}:
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), I.out.work(d, l, k),
    sent(l, m, w, t, c, L.Who.out{}, s, d, k), got(l, m, w, t, c, L.Who.out{}, s, d, k), out.open(«CTV», k, hr), by.other(Pa.Offer, «CTV», L.Who.out{}, s, k, e, «Q4», «BL», «BL», «BL»))

# LAW: another side sees nothing
def other.side(v: L.Who, «CTX», +s: Side.at(l, m, w, t, c, v), +k: U32, +e: {L.Who.is_same(w, v) == False{} : Bool}, hr: {I.is_with(runs, v) == False{} : Bool}) -> Ta.Same.at(d, l, m, v, k):
  match v:
    case L.Who.one{}:
      role.other(«CTV», L.Who.one{}, s, k, e, hr)
    case L.Who.two{}:
      role.other(«CTV», L.Who.two{}, s, k, e, hr)
    case L.Who.out{}:
      out.other(«CTV», s, k, e, hr)

# what w sees: its offer o with the ticket t
def offered(w: L.Who, z: Ta.Four, b: Bool, under: «MU», o: Pa.Offer) -> Ta.Four:
  match w z:
    case L.Who.one{} Ta.Four{a, s, p, q}:
      Ta.Four{a, s, Tb.pick(Ro.Open, b, Some{Ro.Open{under, o}}, p), q}
    case L.Who.two{} Ta.Four{a, s, p, q}:
      Ta.Four{a, s, Tb.pick(Ro.Open, b, Some{Ro.Open{under, o}}, p), q}
    case L.Who.out{} Ta.Four{a, s, p, q}:
      Ta.Four{a, s, p, Tb.pick(Pa.Offer, b, Some{o}, q)}

#def OF = {I.offer(d, «Y») == Some{o} : «MO»}
def role.own(«CTX», +s: Side.at(l, m, w, t, c, w), +k: U32, +o: Pa.Offer, +ho: «OF», hr: {I.is_with(runs, w) == False{} : Bool}) ->
  {Ta.role4(d, m, w, k) == Ta.Four{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), Tb.pick(Ro.Open, U32.is_eq(t, k), Some{Ro.Open{under, o}}, I.role.open(d, l, w, k)), I.role.work(d, l, w, k)} : Ta.Four}:
  Ta.four.eq(I.role.got(d, m, w, k), I.role.got(d, l, w, k), I.role.sent(d, m, w, k), I.role.sent(d, l, w, k), I.role.open(d, m, w, k), Tb.pick(Ro.Open, U32.is_eq(t, k), Some{Ro.Open{under, o}}, I.role.open(d, l, w, k)), I.role.work(d, m, w, k), I.role.work(d, l, w, k),
    got(l, m, w, t, c, w, s, d, k), sent(l, m, w, t, c, w, s, d, k),
    (%Equal.cong(«MO», «OP», z => I.opened(under, z), I.offer(d, «Y»), Some{o}, ho) : {I.role.open(d, m, w, k) == Tb.pick(Ro.Open, U32.is_eq(t, k), _, I.role.open(d, l, w, k)) : «OP»}; by.own(Ro.Open, «CTV», s, k, «Q1», «BL», «BL», «BL», «BL», «BL», «BL»)), work(«CTV», w, k, hr))

def out.own(«CTX», +s: Side.at(l, m, w, t, c, w), +k: U32, +o: Pa.Offer, +ho: «OF», hr: {I.is_with(runs, L.Who.out{}) == False{} : Bool}, +ew: {w == L.Who.out{} : L.Who}) ->
  {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), I.out.sent(d, l, k), I.out.open(d, l, k), Tb.pick(Pa.Offer, U32.is_eq(t, k), Some{o}, I.out.work(d, l, k))} : Ta.Four}:
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), Tb.pick(Pa.Offer, U32.is_eq(t, k), Some{o}, I.out.work(d, l, k)),
    (%ew : {I.role.sent(d, m, _, k) == I.role.sent(d, l, _, k) : «MI»}; sent(l, m, w, t, c, w, s, d, k)), (%ew : {I.role.got(d, m, _, k) == I.role.got(d, l, _, k) : «MI»}; got(l, m, w, t, c, w, s, d, k)), out.open(«CTV», k, hr),
    (%ho : {I.out.work(d, m, k) == Tb.pick(Pa.Offer, U32.is_eq(t, k), _, I.out.work(d, l, k)) : «MO»};
      %ew : {I.by(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(m, _)), k), i => Tc.ask(Pa.Offer, m, i, «Q4»)) == Tb.pick(Pa.Offer, U32.is_eq(t, k), I.offer(d, «Y»), I.by(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, _)), k), i => Tc.ask(Pa.Offer, l, i, «Q4»))) : «MO»};
      by.own(Pa.Offer, «CTV», s, k, «Q4», «BL», «BL», «BL», «BL», «BL», «BL»)))
