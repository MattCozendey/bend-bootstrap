# The outside has a new call
# ==========================
#
# What stays when the call c goes to the outside: the invariant, the roles, the tokens of the other calls. The note names a parent that the outside knows.

IMPORTS

#def MM = Os.started(l, «CV»)
#def PU = L.Link.put(l, c, «AT»)
#def IK = {I.call(l, c) == Some{«NEW»} : «MC»}
#def KEEP = R.Keeps(Ot.outside(f), l, True{}, row)
#def CO = So(I.c.open(l, c) && I.c.silent(l, c))
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Nobody else sees it
# -------------------

def edit.aside(b: Bool, +l: L.Link, -r: U32, -y: L.Call) -> {R.aside(Tc.calm(L.Link.edit.if(b, l, r, y)), L.Who.out{}) == R.aside(Tc.calm(l), L.Who.out{}) : Tc.Calm}:
  match b:
    case True{}:
      Su.put.aside(l, L.Who.out{}, r, y)
    case False{}:
      {==}

def away.aside(+l: L.Link, root: «MU», +c: U32) -> {R.aside(Tc.calm(L.Link.away(l, L.Who.out{}, root, c)), L.Who.out{}) == R.aside(Tc.calm(l), L.Who.out{}) : Tc.Calm}:
  match root:
    case Some{+r}:
      edit.aside(L.Dict.has(~L.Call, L.Link.calls(l), r), l, r, Ed.sent.f(c, L.Link.call(l, r)))
    case None{}:
      {==}

type Row is Data:
  Row{l: L.Link, c: U32, node: U32, w1: L.Who, j: U32, under: «MU», root: «MU», is_open: Bool, ans: L.Answer, parts: L.Marks(), away: L.Marks()}

def row.know(q: Row) -> Data:
  match q:
    case Row{+l, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      «IK»

def opn.blind(x: L.Call, -a: L.Marks()) -> {Tc.Call.opn(L.Call.with_away(x, a)) == Tc.Call.opn(x) : Maybe<&2, Tc.Opn>}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def new.blind(x: L.Call, -a: L.Marks()) -> {Tc.Call.new(L.Call.with_away(x, a)) == Tc.Call.new(x) : Maybe<&2, Tc.Has>}:
  match x:
    case L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}:
      {==}

def val.blind(x: L.Call, -a: L.Marks()) -> {Tc.Call.val(L.Call.with_away(x, a)) == Tc.Call.val(x) : Maybe<&2, Tc.Val>}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.value{_}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.none{}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, _, L.Answer.local{}, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      {==}

def older.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+l, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      Tc.Few(Tc.Opn, Tc.opn(«MM», k), Tc.opn(l, k))

def older.each(+q: Row, +h: row.know(q), +k: U32) -> older.goal(q, k):
  match q:
    case Row{+l, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      Tc.few.eq(Tc.Opn, Tc.opn(«MM», k), Tc.opn(l, k), Os.ask.stay(Tc.Opn, l, «CV», k, Tc.Call.opn, h, +x => +a => opn.blind(x, a), Su.opn.is(is_open, node, w1, j, under, root, L.Runs.new{L.Who.out{}}, L.Runs.at{L.Who.out{}}, ans, parts, away)))

def tok.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+l, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      Tk.Ok.at(I.has(Nil{}, k), I.has(Nil{}, k), «PU», «MM», k)

def tok.each(+q: Row, +h: row.know(q), +k: U32) -> tok.goal(q, k):
  match q:
    case Row{+l, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      Tuple{Tc.few.eq(Tc.Has, Tc.new(«MM», k), Tc.new(«PU», k), Os.ask.sent(Tc.Has, «PU», root, c, k, Tc.Call.new, +x => +a => new.blind(x, a))), Tc.few.eq(Tc.Val, Tc.val(«MM», k), Tc.val(«PU», k), Os.ask.sent(Tc.Val, «PU», root, c, k, Tc.Call.val, +x => +a => val.blind(x, a)))}

def quiet(+l: L.Link, «CP», +hx: «HNEW») -> R.Quiet(l, «MM», L.Who.out{}):
  Tuple{Equal.trans(Tc.Calm, R.aside(Tc.calm(«MM»), L.Who.out{}), R.aside(Tc.calm(«PU»), L.Who.out{}), R.aside(Tc.calm(l), L.Who.out{}), away.aside(«PU», root, c), Su.put.aside(l, L.Who.out{}, c, «AT»)),
    Ev.in(~Row, ~row.know, ~older.goal, ~older.each, Row{l, «CV»}, hx)}

# LAW: the link after the call went outside
def keeps(+f: R.Fix, +l: L.Link, +row: I.Row, «CP», +hx: «HNEW», +ho: «CO», +k: «KEEP») -> R.Keeps(Ot.outside(f), «MM», True{}, row):
  R.keeps.of(Ot.outside(f), l, «MM», True{}, row, True{}, row, k, Ot.started(l, «MID», «CV», Nil{}, hx, ho, R.keeps.fine(Ot.outside(f), l, True{}, row, k), {==}), Os.others(«D», l, «CV», hx),
    R.fewer.bones(l, «MM», Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(«MM»), L.Link.shapes(l), Equal.trans(L.Dict(L.Shape), L.Link.shapes(«MM»), L.Link.shapes(«PU»), L.Link.shapes(l), Ed.sent.shapes(«PU», L.Who.out{}, root, c), At.put.shapes(l, c, «AT»)))),
    quiet(l, «CV», hx), (%Equal.sym(L.Side, L.Link.side(«MM», L.Who.out{}), L.Link.side(l, L.Who.out{}), Os.side(l, «CV», L.Who.out{})) : {L.Side.is_idle(_) == True{} : Bool}; R.keeps.awake(Ot.outside(f), l, True{}, row, k)))

def tok.on(+r: Ro.Run, +l: L.Link, +d: I.Items(), «CP», +hx: «HNEW», h: Tk.Tok(r, l, d, c) & Tk.Tokens(r, «PU», d)) -> Tk.Tok(r, l, d, c) & Tk.Tokens(r, «MM», d):
  match h:
    case Tuple{a, b}:
      Tuple{a, Tk.move(r, «PU», «MM», d, Ev.in(~Row, ~row.know, ~tok.goal, ~tok.each, Row{l, «CV»}, hx), b)}

# LAW: the token of the call is taken
def tokens(+r: Ro.Run, +l: L.Link, +d: I.Items(), «CP», +o: Pa.Offer, +hx: «HNEW», +hs: {L.Answer.is_none(ans) == True{} : Bool}, k: Tk.Tokens(r, l, d)) -> Tk.Tok(r, l, d, c) & Tk.Tokens(r, «MM», d):
  tok.on(r, l, d, «CV», hx, Su.claim(r, l, d, «CV», L.Who.out{}, o, hx, hs, k))

# The parent of the note
# ----------------------

def some.eq(m: «MO», +w: «MO», e: {m == w : «MO»}, h: So(Maybe.is_some(&2, Pa.Offer, w))) -> So(Maybe.is_some(&2, Pa.Offer, m)):
  %Equal.sym(«MO», m, w, e) : So(Maybe.is_some(&2, Pa.Offer, _))
  h

def and.pair(a: Bool, b: Bool, h: So(a && b)) -> K.P2(So(a), So(b)):
  match a b:
    case True{} True{}:
      Tuple{{==}, {==}}
    case True{} False{}:
      K.ff(K.P2(So(True{}), So(False{})), h)
    case False{} +b1:
      K.ff(K.P2(So(False{}), So(b1)), h)

def ticket.of(m: «MC», +l: L.Link, +r: U32, +e: {I.call(l, r) == m : «MC»}, h: So(I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.out{})))) -> So(Se.is_of(Tc.opn(l, r), L.Who.out{}, L.Call.t(L.Link.call(l, r)))):
  match m:
    case None{}:
      K.ff(So(Se.is_of(Tc.opn(l, r), L.Who.out{}, L.Call.t(L.Link.call(l, r)))), h)
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      K.ff(So(Se.is_of(Tc.opn(l, r), L.Who.out{}, L.Call.t(L.Link.call(l, r)))), h)
    case Some{L.Call{+node, +w1, +j, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      %Equal.sym(«MC», I.call(l, r), Some{L.Call{node, w1, j, under, root, True{}, runs, ans, parts, away}}, e) : So(Se.is_of(I.by(L.Call, Tc.Opn, _, Tc.Call.opn), L.Who.out{}, L.Call.t(Maybe.default(&2, L.Call, _, L.Call.none()))))
      Wt.and.in(L.Who.is_same(w1, L.Who.out{}), U32.is_eq(j, j), h, At.eq.refl(j))

def offer.some(m: «MC», +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +r: U32, +e: {I.call(l, r) == m : «MC»}, +old: Se.Fine(l, d, g, x), h: So(I.there(L.Call, m, y => L.Call.is_open(y)))) -> So(Maybe.is_some(&2, Pa.Offer, I.by(L.Call, Pa.Offer, I.call(l, r), y => I.offer(d, y)))):
  match m:
    case None{}:
      K.ff(So(Maybe.is_some(&2, Pa.Offer, I.by(L.Call, Pa.Offer, I.call(l, r), y => I.offer(d, y)))), h)
    case Some{+y}:
      %Equal.sym(«MC», I.call(l, r), Some{y}, e) : So(Maybe.is_some(&2, Pa.Offer, I.by(L.Call, Pa.Offer, _, z => I.offer(d, z))))
      %At.of.at(l, r, y, z => Maybe.is_some(&2, Pa.Offer, I.offer(d, z)), e) : So(_)
      Tt.so.get(I.c.has(l, r), I.d.offer(l, d, r), (%Equal.sym(«MC», I.call(l, r), Some{y}, e) : So(Maybe.is_some(&2, L.Call, _)); {==}), Ge.offer(l, d, g, x, old, L.Who.one{}, r, 0, 0))

def work.some(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +r: U32, +old: Se.Fine(l, d, g, x), +h: So(I.c.open(l, r) && I.c.from(l, r, L.Who.out{}))) -> So(Maybe.is_some(&2, Pa.Offer, I.out.work(d, l, L.Call.t(L.Link.call(l, r))))):
  %Equal.sym(«MU», Se.tick(l, L.Who.out{}, L.Call.t(L.Link.call(l, r))), Some{r}, Se.ticket(l, d, g, x, old, L.Who.out{}, L.Call.t(L.Link.call(l, r)), r, ticket.of(I.call(l, r), l, r, {==}, h))) : So(Maybe.is_some(&2, Pa.Offer, I.by(U32, Pa.Offer, _, c => I.by(L.Call, Pa.Offer, I.call(l, c), y => I.offer(d, y)))))
  offer.some(I.call(l, r), l, d, g, x, r, {==}, old, Wt.and.l(I.c.open(l, r), I.c.from(l, r, L.Who.out{}), h))

# with a root the pair is a helper, and without one it is main
def main.is(+m: Bool, h: So(Tt.same(False{}, Bool.not(m)))) -> {m == True{} : Bool}:
  match m:
    case True{}:
      {==}
    case False{}:
      h

def main.not(+m: Bool, h: So(Tt.same(True{}, Bool.not(m)))) -> {m == False{} : Bool}:
  match m:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def not.out(a: Bool, b: Bool, h: So(Tt.so(a, Bool.not(b))), g: So(b)) -> {a == False{} : Bool}:
  match a b:
    case False{} _:
      {==}
    case True{} True{}:
      K.ff({True{} == False{} : Bool}, h)
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, g)

def from.no(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, «CP», +hx: «HNEW», +old: Se.Fine(l, d, g, x)) -> {I.c.from(l, c, L.Who.out{}) == False{} : Bool}:
  not.out(I.c.from(l, c, L.Who.out{}), I.c.new(l, c, L.Who.out{}) || (I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{})), Ge.own(l, d, g, x, old, L.Who.out{}, c, 0, 0),
    Su.or.first(I.c.new(l, c, L.Who.out{}), I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{}), Fr.at.is(l, c, «NEW», y => L.Runs.is_new(L.Call.runs(y), L.Who.out{}), True{}, hx, {==})))

def rooted.is(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, «CP», +hx: «HNEW», +old: Se.Fine(l, d, g, x)) -> So(Tt.same(Maybe.is_some(&2, U32, root), Bool.not(L.Link.main(l)))):
  %At.of.at(l, c, «NEW», y => Maybe.is_some(&2, U32, L.Call.root(y)), hx) : So(Tt.same(_, Bool.not(L.Link.main(l))))
  Tt.so.get(I.c.has(l, c) && Bool.not(I.c.from(l, c, L.Who.out{})), Tt.same(I.c.is_rooted(l, c), Bool.not(L.Link.main(l))),
    (%Equal.sym(«MC», I.call(l, c), Some{«NEW»}, hx) : So(Maybe.is_some(&2, L.Call, _) && Bool.not(I.c.from(l, c, L.Who.out{}))); %Equal.sym(Bool, I.c.from(l, c, L.Who.out{}), False{}, from.no(l, d, g, x, «CV», hx, old)) : So(True{} && Bool.not(_)); {==}), Ge.rooted(l, d, g, x, old, L.Who.one{}, c, 0, 0))

def parent.at(root: «MU», +main: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +u: Ro.Talk, +hm: {main == L.Link.main(l) : Bool}, +ht: Me.Talks(l, d, u), +old: Se.Fine(l, d, g, x), +hr: Ev.Every(i => {Tt.so(I.is_at(root, i), I.c.open(l, i) && I.c.from(l, i, L.Who.out{})) == True{} : Bool}), h: So(Tt.same(Maybe.is_some(&2, U32, root), Bool.not(L.Link.main(l))))) -> So(Ro.Parent.is_ok(main, L.Root.ticket(root, l), W.work(u))):
  match root:
    case None{}:
      %Equal.sym(Bool, main, True{}, Equal.trans(Bool, main, L.Link.main(l), True{}, hm, main.is(L.Link.main(l), h))) : So(Ro.Parent.is_ok(_, None{}, W.work(u)))
      {==}
    case Some{+r}:
      %Equal.sym(Bool, main, False{}, Equal.trans(Bool, main, L.Link.main(l), False{}, hm, main.not(L.Link.main(l), h))) : So(Ro.Parent.is_ok(_, Some{L.Call.t(L.Link.call(l, r))}, W.work(u)))
      some.eq(Ro.Table.get(~Pa.Offer, W.work(u), L.Call.t(L.Link.call(l, r))), I.out.work(d, l, L.Call.t(L.Link.call(l, r))), Me.work.at(l, d, u, ht, L.Call.t(L.Link.call(l, r))),
        work.some(l, d, g, x, r, old, Tt.so.get(U32.is_eq(r, r), I.c.open(l, r) && I.c.from(l, r, L.Who.out{}), At.eq.refl(r), Ev.out(i => {Tt.so(I.is_at(Some{r}, i), I.c.open(l, i) && I.c.from(l, i, L.Who.out{})) == True{} : Bool}, hr, r))))

#def FX = +l: L.Link, +row: I.Row
# LAW: the note names a call that the pair runs for the outside
def parent(+f: R.Fix, «FX», «CP», +u: Ro.Talk, +hx: «HNEW», +ho: «CO», +hm: {«MAIN» == L.Link.main(l) : Bool}, +ht: Me.Talks(l, «D», u), +old: «OLD») -> So(Ro.Parent.is_ok(«MAIN», L.Root.ticket(root, l), W.work(u))):
  parent.at(root, «MAIN», l, «D», «G», «XX», u, hm, ht, old, Ot.rooted(l, «D», «G», Some{L.Who.out{}}, I.Due{None{}, Some{row}}, c, root, old, ho, (%Equal.sym(«MC», I.call(l, c), Some{«NEW»}, hx) : {I.by(L.Call, U32, _, x => L.Call.root(x)) == root : «MU»}; {==})),
    rooted.is(l, «D», «G», «XX», «CV», hx, old))

# The ticket of the call is free
# ------------------------------

def free(+f: R.Fix, «FX», «CP», +u: Ro.Talk, +hx: «HNEW», +ht: Me.Talks(l, «D», u)) -> {Ro.Table.get(~Ro.Open, W.open(u), c) == None{} : «OP»}:
  Equal.trans(«OP», Ro.Table.get(~Ro.Open, W.open(u), c), I.out.open(«D», l, c), None{}, Me.open.at(l, «D», u, ht, c), (%Equal.sym(«MC», I.call(l, c), Some{«NEW»}, hx) :
    {I.by(L.Call, Ro.Open, _, (+x) => Bool.pick(«OP», I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(x)), I.offer(«D», x)), None{})) == None{} : «OP»}; {==}))

# LAW: the talk after the note
type Tl is Data:
  Tl{l: L.Link, d: I.Items(), o: Pa.Offer, c: U32, node: U32, w1: L.Who, j: U32, under: «MU», root: «MU», is_open: Bool, ans: L.Answer, parts: L.Marks(), away: L.Marks()}

def make.know(q: Tl) -> Data:
  match q:
    case Tl{+l, +d, +o, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      K.P2(«IK», K.P2({Ro.Item.offer(I.item(d, node)) == Some{o} : «MO»}, {L.Root.ticket(root, l) == I.ticket(l, root) : «MU»}))

def make.goal(q: Tl, +k: U32) -> Data:
  match q:
    case Tl{+l, +d, +o, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      {Ta.out4(d, «MM», k) == Me.do4(Me.Do.fork{c, L.Root.ticket(root, l), o}, Ta.out4(d, l, k), k) : Ta.Four}

def make.each(+q: Tl, +h: make.know(q), +k: U32) -> make.goal(q, k):
  match q h:
    case Tl{+l, +d, +o, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away} Tuple{+hx, Tuple{+ho, +et}}:
      %Equal.sym(«MU», L.Root.ticket(root, l), I.ticket(l, root), et) : {Ta.out4(d, «MM», k) == Me.do4(Me.Do.fork{c, _, o}, Ta.out4(d, l, k), k) : Ta.Four}
      Os.out(d, l, «CV», o, k, hx, ho)

def ticket.same.at(m: «MC», h: So(I.there(L.Call, m, x => L.Call.is_open(x)))) -> {Some{L.Call.t(Maybe.default(&2, L.Call, m, L.Call.none()))} == I.by(L.Call, U32, m, x => Some{L.Call.t(x)}) : «MU»}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff({Some{0} == None{} : «MU»}, h)

def ticket.same(root: «MU», +l: L.Link, +hr: Ev.Every(i => {Tt.so(I.is_at(root, i), I.c.open(l, i) && I.c.from(l, i, L.Who.out{})) == True{} : Bool})) -> {L.Root.ticket(root, l) == I.ticket(l, root) : «MU»}:
  match root:
    case None{}:
      {==}
    case Some{+r}:
      ticket.same.at(I.call(l, r), Wt.and.l(I.c.open(l, r), I.c.from(l, r, L.Who.out{}), Tt.so.get(U32.is_eq(r, r), I.c.open(l, r) && I.c.from(l, r, L.Who.out{}), At.eq.refl(r), Ev.out(i => {Tt.so(I.is_at(Some{r}, i), I.c.open(l, i) && I.c.from(l, i, L.Who.out{})) == True{} : Bool}, hr, r))))

def talks(+f: R.Fix, «FX», «CP», +u: Ro.Talk, +o: Pa.Offer, +hx: «HNEW», +ho: «CO», +hn: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, +ht: Me.Talks(l, «D», u), +old: «OLD») -> Me.Talks(«MM», «D», Me.act(Me.Do.fork{c, L.Root.ticket(root, l), o}, u)):
  Me.talks(«D», l, «MM», u, Me.Do.fork{c, L.Root.ticket(root, l), o}, ht, Ev.in(~Tl, ~make.know, ~make.goal, ~make.each, Tl{l, «D», o, «CV»}, Tuple{hx, Tuple{hn, ticket.same(root, l, Ot.rooted(l, «D», «G», Some{L.Who.out{}}, I.Due{None{}, Some{row}}, c, root, old, ho,
    (%Equal.sym(«MC», I.call(l, c), Some{«NEW»}, hx) : {I.by(L.Call, U32, _, x => L.Call.root(x)) == root : «MU»}; {==})))}}), Unit{})
