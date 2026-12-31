# A new call goes outside
# =======================
#
# The message has its blocks and one note. When the row has no room for the blocks, nobody runs the call there and its offer has an answer.

IMPORTS

#def LW = Ec.with(l, L.Who.out{}, v)
#def SN = Mc.news(f, ss, u)
#def RV = List.reverse(&2, Ro.Slice<L.Body>, ss)
#def KEEP = R.Keeps(Ot.outside(f), l, True{}, row)
#def LN = L.Line{l, rev, room, over}
#def BASE = +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row
#def BV = f, l, rev, room, over, row
#def KN = z => Su.Known(L.Line.link(z), c, L.Who.out{})
#def HZ = +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f))
#def HM = +hm: {«MAIN» == L.Link.main(R.Fix.l0(f)) : Bool}
#def TK = L.Root.ticket(root, l)
#def PT = L.Put.call{«TK», c, L.View.cell(v, node), «RV»}
#def FK = Me.Do.fork{c, «TK», o}
#def V = Me.act(«FK», Me.act(Me.Do.have{«SN»}, u))
#def MM = Os.started(«LW», «CV»)
#def FB = l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}})), L.Who.out{}, root, c)
#def LONG = «LN», True{}, L.Who.out{}, node, «FB», cell => ss => L.Put.call{«TK», c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# After one step. P: what is so after it. None: the message has no room, and says something
def Did(-P: L.Line -> Data, +f: R.Fix, m: Maybe<&2, L.Line>, +x: L.Line, +row: I.Row) -> Type:
  match m:
    case None{}:
      Mn.Ok(f, x, row) & {L.Line.is_empty(x) == False{} : Bool}
    case Some{+z}:
      Mn.Ok(f, z, row) & P(z)

def real.open(r: Ro.Run, -o: Pa.Offer, h: Ro.Claims.hold(r, [Ro.Claim.real{o}])) -> Ro.Offer.is_real(r, o):
  match r h:
    case Ro.Run{_, _, _, _} Tuple{a, _}:
      a

def item.offer(m: «MB», +o: Pa.Offer, h: {Ro.Item.offer(m) == Some{o} : «MO»}) -> {m == Some{Bo.Item.call{o}} : «MB»}:
  match m:
    case Some{Bo.Item.call{+t}}:
      Equal.cong(Pa.Offer, «MB», z => Some{Bo.Item.call{z}}, t, o, K.some.inj(Pa.Offer, t, o, h))
    case Some{Bo.Item.val{+w}}:
      K.none.some(Pa.Offer, {Some{Bo.Item.val{w}} == Some{Bo.Item.call{o}} : «MB»}, o, h)
    case Some{Bo.Item.hole{}}:
      K.none.some(Pa.Offer, {Some{Bo.Item.hole{}} == Some{Bo.Item.call{o}} : «MB»}, o, h)
    case None{}:
      K.none.some(Pa.Offer, {None{} == Some{Bo.Item.call{o}} : «MB»}, o, h)

def fork.to(u: Ro.Talk, s0: Ro.Sent, -c: U32, -p: «MU», -o: Pa.Offer) -> {s0 == Ro.Talk.sent(Me.act(Me.Do.fork{c, p, o}, Me.act(Me.Do.have{s0}, u))) : Ro.Sent}:
  match u s0:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

def ticket.calls(root: «MU», +l: L.Link, +m: L.Link, e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> {L.Root.ticket(root, m) == L.Root.ticket(root, l) : «MU»}:
  match root:
    case None{}:
      {==}
    case Some{+r}:
      Equal.cong(L.Dict(L.Call), «MU», z => Some{L.Call.t(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, z, r), L.Call.none()))}, L.Link.calls(m), L.Link.calls(l), e)

# With its blocks
# ---------------

def known.sent(+l: L.Link, «CP», +hx: «HNEW») -> Su.Known(Os.started(l, «CV»), c, L.Who.out{}):
  Su.new.know(I.call(Os.started(l, «CV»), c), L.Who.out{}, Equal.trans(Maybe<&2, Tc.Has>, Tc.new(Os.started(l, «CV»), c), Tc.new(L.Link.put(l, c, «AT»), c), None{}, Os.ask.sent(Tc.Has, L.Link.put(l, c, «AT»), root, c, c, Tc.Call.new, +x => +a => Mt.new.blind(x, a)),
    Equal.trans(Maybe<&2, Tc.Has>, Tc.new(L.Link.put(l, c, «AT»), c), Tb.pick(Tc.Has, U32.is_eq(c, c), None{}, Tc.new(l, c)), None{}, Tc.ask.put(Tc.Has, l, c, «AT», c, Tc.Call.new),
      (%Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : {Tb.pick(Tc.Has, _, None{}, Tc.new(l, c)) == None{} : Maybe<&2, Tc.Has>}; {==}))))

def sent.end(+f: R.Fix, +rev: List<&2, L.Put>, +row: I.Row, +p: L.Put, +n: Ro.Note, +m: L.Link, -room: Nat, +x: L.Line, +c: U32, +u: Ro.Talk, +v: Ro.Talk, -A: Type, +en: {Me.one.ns(p) == [n] : List<&2, Ro.Note>}, e: {Mn.read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>}, h: Nn.Right(Me.notes(rev), «R», «MAIN», «T», u),
  ep: {Et.reads(Me.one.es(p), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(u)}) == Some{Ro.Talk.sent(v)} : Maybe<&2, Ro.Sent>}, g: Nn.Grows(W.sent(u), W.sent(v)), s: A -> Nn.Step(n, «R», «MAIN», u, v), fa: Mn.Facts(f, m, row, v), -P: L.Line -> Data, +hp: P(L.Line{m, Con{p, rev}, room, True{}}), a: A & Tk.Tokens(«R», m, «D»)) -> Did(P, f, Some{L.Line{m, Con{p, rev}, room, True{}}}, x, row):
  match a:
    case Tuple{b, tok}:
      Tuple{Mn.put(f, rev, row, p, n, m, room, u, v, en, e, h, ep, g, s(b), tok, fa), hp}

def sent(«BASE», +room2: Nat, «CP», +o: Pa.Offer, +v: L.View, +ss: Bl.Slices(), +u: Ro.Talk, +hx: «HNEW», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, +hs: So(is_open && L.Answer.is_none(ans)), «HM», hc: Mc.Cutted(f, l, v, ss, row, u, node),
  e: {Mn.read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>}, h: Nn.Right(Me.notes(rev), «R», «MAIN», «T», u), tok: Tk.Tokens(«R», l, «D»), +k: «KEEP», +ht: Me.Talks(l, «D», u)) ->
  Did(«KN», f, Some{L.Line{L.Link.away(L.Link.edit(«LW», c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}})), L.Who.out{}, root, c), Con{«PT», rev}, room2, over || True{}}}, «LN», row):
  match hc:
    case Tuple{+k1, Tuple{+h1, Tuple{+hr, Tuple{+hg, +hi}}}}:
      +ec = {At.set.calls(l, L.Who.out{}, L.Side.with_view(L.Link.side(l, L.Who.out{}), v)) : {L.Link.calls(«LW») == L.Link.calls(l) : L.Dict(L.Call)}}
      +hx1 = {St.call.to(l, «LW», c, Some{«NEW»}, ec, hx) : {I.call(«LW», c) == Some{«NEW»} : «MC»}}
      +co1 = {(%Equal.sym(Bool, I.c.open(«LW», c), is_open, At.of.at(«LW», c, «NEW», y => L.Call.is_open(y), hx1)) : So(_ && I.c.silent(«LW», c)); %Equal.sym(Bool, I.c.silent(«LW», c), L.Answer.is_none(ans), At.of.at(«LW», c, «NEW», y => L.Answer.is_none(L.Call.answer(y)), hx1)) : So(is_open && _); hs) : So(I.c.open(«LW», c) && I.c.silent(«LW», c))}
      +co = {(%Equal.sym(Bool, I.c.open(l, c), is_open, At.of.at(l, c, «NEW», y => L.Call.is_open(y), hx)) : So(_ && I.c.silent(l, c)); %Equal.sym(Bool, I.c.silent(l, c), L.Answer.is_none(ans), At.of.at(l, c, «NEW», y => L.Answer.is_none(L.Call.answer(y)), hx)) : So(is_open && _); hs) : So(I.c.open(l, c) && I.c.silent(l, c))}
      +old = {Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)) : «OLD»}
      +old1 = {Fr.fine.spots(«LW», «MID», Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), «LW», True{}, row, k1)) : St.Spots(«LW», «MID», Nil{})}
      +hp = {Mt.parent(f, l, row, «CV», u, hx, co, Equal.trans(Bool, «MAIN», L.Link.main(R.Fix.l0(f)), L.Link.main(l), hm, Equal.sym(Bool, L.Link.main(l), L.Link.main(R.Fix.l0(f)), Rd.main.keeps(Ot.outside(f), l, True{}, row, k))), ht, old) : So(Ro.Parent.is_ok(«MAIN», «TK», W.work(u)))}
      +hf = {Mt.free(f, l, row, «CV», u, hx, ht) : {Ro.Table.get(~Ro.Open, W.open(u), c) == None{} : «OP»}}
      +tl = {(%ticket.calls(root, l, «LW», ec) : Me.Talks(«MM», «D», Me.act(Me.Do.fork{c, _, o}, Me.act(Me.Do.have{«SN»}, u))); Mt.talks(f, «LW», row, «CV», Me.act(Me.Do.have{«SN»}, u), o, hx1, co1, ho, h1, old1)) : Me.Talks(«MM», «D», «V»)}
      %Equal.sym(L.Link, L.Link.edit(«LW», c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}})), L.Link.put(«LW», c, «AT»), Su.edited(«LW», Ot.outside(f), «CV», hx1)) : Did(«KN», f, Some{L.Line{L.Link.away(_, L.Who.out{}, root, c), Con{«PT», rev}, room2, over || True{}}}, «LN», row)
      %Equal.sym(Bool, over || True{}, True{}, Su.or.yes(over)) : Did(«KN», f, Some{L.Line{«MM», Con{«PT», rev}, room2, _}}, «LN», row)
      sent.end(f, rev, row, «PT», Ro.Note.fork{«TK», c, L.View.cell(v, node)}, «MM», room2, «LN», c, u, «V», Tk.Tok(«R», «LW», «D», c), {==}, e, h,
        (%fork.to(u, «SN», c, «TK», o) : {Et.reads(Me.one.es(«PT»), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(u)}) == Some{_} : Maybe<&2, Ro.Sent>}; hr),
        (%Equal.sym(Ro.Blocks(), W.sent(«V»), Nn.Sent.of(«SN»), Mn.fork.sent(u, «SN», c, «TK», o)) : Nn.Grows(W.sent(u), _); hg),
        t => Mn.fork(«R», «MAIN», u, «SN», c, «TK», L.View.cell(v, node), o, o, hp, hf, Equal.trans(«MB», Ro.Table.get(~Bo.Item, Nn.Sent.of(«SN»), L.View.cell(v, node)), I.item(«D», node), Some{Bo.Item.call{o}}, hi, item.offer(I.item(«D», node), o, ho)),
          real.open(«R», o, Su.real.of(«R», «LW», «D», c, node, L.Who.out{}, root, o, Tc.ask.at(Tc.Has, «LW», c, «NEW», Tc.Call.new, hx1), ho, t))),
        Tuple{Mt.keeps(f, «LW», row, «CV», hx1, co1, k1), tl}, «KN», known.sent(«LW», «CV», hx1),
        Mt.tokens(«R», «LW», «D», «CV», o, hx1, Wt.and.r(is_open, L.Answer.is_none(ans), hs), Ln.tokens.calls(«R», l, «LW», «D», ec, tok)))

# Without
# -------

type Sm is Data:
  Sm{l: L.Link, m: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, u: Ro.Talk}

def same.know(q: Sm) -> Data:
  match q:
    case Sm{l, m, d, g, x, u}:
      K.P2(Me.Talks(l, d, u), K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, x), Tc.Turn(l, m, Nil{}, Nil{}))))

def same.goal(q: Sm, +k: U32) -> Data:
  match q:
    case Sm{+l, +m, +d, _, _, +u}:
      {Ta.talk4(u, k) == Ta.out4(d, m, k) : Ta.Four}

def same.each(+q: Sm, +h: same.know(q), +k: U32) -> same.goal(q, k):
  match q h:
    case Sm{+l, +m, +d, +g, +x, +u} Tuple{+ht, Tuple{+a, Tuple{+b, +t}}}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.out4(d, l, k), Ta.out4(d, m, k), Me.talks.at(l, d, u, ht, k), Equal.sym(Ta.Four, Ta.out4(d, m, k), Ta.out4(d, l, k), Sl.out(l, m, d, g, x, x, k, a, b, t)))

# LAW: a step that the outside does not see
def still(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +u: Ro.Talk, +ht: Me.Talks(l, d, u), +a: Se.Fine(l, d, g, x), +b: Se.Fine(m, d, g, x), +t: Tc.Turn(l, m, Nil{}, Nil{})) -> Me.Talks(m, d, u):
  Tuple{Ev.in(~Sm, ~same.know, ~same.goal, ~same.each, Sm{l, m, d, g, x, u}, Tuple{ht, Tuple{a, Tuple{b, t}}}), Me.talks.once(l, d, u, ht)}

def back(«BASE», «CP», +hx: «HNEW», +hs: So(is_open && L.Answer.is_none(ans)), x: Mn.Ok(f, «LN», row)) -> Did(«KN», f, Some{L.Line{L.Link.no(L.Link.free(l, c), c), rev, room, over}}, «LN», row):
  match x:
    case Tuple{ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, +ht}}}}}}:
      +m = {L.Link.no(L.Link.free(l, c), c) : L.Link}
      +fl = {R.keeps.fine(Ot.outside(f), l, True{}, row, k) : St.Fine(l, «MID», Nil{}, 0n, 0n)}
      +old = {Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, fl) : «OLD»}
      +g = {Su.refused(Ot.outside(f), l, True{}, row, «CV», hx, hs, fl) : Fr.Then(l, m, «MID», Nil{}, 0n, 0n, Nil{}, [c])}
      +t1 = {Fr.then.turn(l, m, «MID», Nil{}, 0n, 0n, Nil{}, [c], g) : Tc.Turn(l, m, Nil{}, [c])}
      +fm = {Fr.then.fine(l, m, «MID», Nil{}, 0n, 0n, Nil{}, [c], g) : St.Fine(m, «MID», Nil{}, 0n, 0n)}
      +hm = {Fr.fine.spots(m, «MID», Nil{}, 0n, 0n, fm) : St.Spots(m, «MID», Nil{})}
      +t = {Sl.nil(l, m, c, t1, Tc.ask.at(Tc.Has, l, c, «NEW», Tc.Call.has, hx)) : Tc.Turn(l, m, Nil{}, Nil{})}
      Tuple{Tuple{ov, Tuple{u, Tuple{e, Tuple{h, Tuple{Tk.turn(«R», l, m, «D», Nil{}, Nil{}, t, tok), Tuple{R.keeps.turn(Ot.outside(f), l, m, True{}, row, True{}, row, Nil{}, Nil{}, k, fm, t, Sl.others(l, m, «D», «G», «XX», «XX», L.Who.out{}, old, hm, t)), still(l, m, «D», «G», «XX», u, ht, old, hm, t)}}}}}},
        Su.known.gone(l, m, c, L.Who.out{}, t1)}

# One call of the queue
# ---------------------

def skip(«BASE», +c: U32, h: Su.Known(l, c, L.Who.out{}), x: Mn.Ok(f, «LN», row)) -> Did(«KN», f, Some{«LN»}, «LN», row):
  Tuple{x, h}

def none.fits(b: Bool, «BASE», «CP», +e: {L.Line.is_empty(«LN») == b : Bool}, +hx: «HNEW», +hs: So(is_open && L.Answer.is_none(ans)), x: Mn.Ok(f, «LN», row)) -> Did(«KN», f, L.Line.long(None{}, b, «LONG»), «LN», row):
  match b:
    case True{}:
      back(«BV», «CV», hx, hs, x)
    case False{}:
      Tuple{x, e}

def cut.done(m: Maybe<&2, L.Cut>, «BASE», «CP», +o: Pa.Offer, +hx: «HNEW», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, +hs: So(is_open && L.Answer.is_none(ans)), +hl: So(I.l.node(l, node)), «HM», «HZ», +ec: {L.Link.cut(l, L.Who.out{}, node, room) == m : Maybe<&2, L.Cut>}, x: Mn.Ok(f, «LN», row)) -> Did(«KN», f, L.Line.long(m, L.Line.is_empty(«LN»), «LONG»), «LN», row):
  match m:
    case Some{L.Cut{+v, +ss, +room2}}:
      match x:
        case Tuple{_, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, +ht}}}}}}:
          sent(«BV», Nat.sub(room2, 16n), «CV», o, v, ss, u, hx, ho, hs, hm, Mc.cutted(f, l, v, ss, room2, row, u, node, k, ht, (%ec : Cg.Done(_, l, L.Who.out{}, «MID», Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), W.sent(u), node); Mc.cut(f, l, row, u, node, room, k, ht, hl)),
            (%ec : Et.Done(_, R.Fix.b(f)); Mc.cut.sizes(f, l, row, node, room, k, hz))), e, h, tok, k, ht)
    case None{}:
      none.fits(L.Line.is_empty(«LN»), «BV», «CV», {==}, hx, hs, x)

def with.keeps(«BASE», x: Mn.Ok(f, «LN», row), -A: Type, k: @+a: «KEEP» -> Mn.Ok(f, «LN», row) -> A) -> A:
  match x:
    case Tuple{ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+a, +ht}}}}}}:
      k(a)(Tuple{ov, Tuple{u, Tuple{e, Tuple{h, Tuple{tok, Tuple{a, ht}}}}}})

def due(«BASE», «CP», «HM», «HZ», +hx: «HNEW», +k: «KEEP», x: Mn.Ok(f, «LN», row)) -> Did(«KN», f, L.Line.long(L.Link.cut(l, L.Who.out{}, node, room), L.Line.is_empty(«LN»), «LONG»), «LN», row):
  +old = {Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)) : «OLD»}
  cut.done(L.Link.cut(l, L.Who.out{}, node, room), «BV», «CV», Ra.offered(Ro.Item.offer(I.item(«D», node))), hx, Ra.offer.of(Ro.Item.offer(I.item(«D», node)), Ot.outside(f), l, c, «NEW», hx, True{}, row, old, {==}),
    Su.none.is(Ot.outside(f), l, True{}, row, «CV», hx, old), Su.node.of(Ot.outside(f), l, True{}, row, «CV», hx, old), hm, hz, {==}, x)

#def ANY = L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}
def submit.from(b: Bool, «BASE», «CP», «HM», «HZ», +v: L.Who, +e: {L.Who.is_same(v, L.Who.out{}) == b : Bool}, +hx: {I.call(l, c) == Some{«ANY»} : «MC»}, x: Mn.Ok(f, «LN», row)) -> Did(«KN», f, L.Line.submit(b, «LN», L.Who.out{}, c, «ANY»), «LN», row):
  match b:
    case False{}:
      skip(«BV», c, (%Equal.sym(Bool, I.c.new(l, c, L.Who.out{}), False{}, Fr.at.is(l, c, «ANY», y => L.Runs.is_new(L.Call.runs(y), L.Who.out{}), False{}, hx, e)) : So(Bool.not(_)); {==}), x)
    case True{}:
      +hy = {(%Se.who.is(v, L.Who.out{}, e) : {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{_}, ans, parts, away}} : «MC»}; hx) : «HNEW»}
      with.keeps(«BV», x, Did(«KN», f, L.Line.submit(True{}, «LN», L.Who.out{}, c, «ANY»), «LN», row), +k => y => due(«BV», «CV», hm, hz, hy, k, y))

#def CA = +node, +w1, +j, +under, +root, +is_open
# LAW: one new call, or none
def submit(m: «MC», «BASE», +c: U32, «HM», «HZ», +hx: {I.call(l, c) == m : «MC»}, x: Mn.Ok(f, «LN», row)) -> Did(«KN», f, L.Line.one.of(L.What.submit{}, L.Who.out{}, «LN», c, St.read(m)), «LN», row):
  match m:
    case None{}:
      skip(«BV», c, (%Equal.sym(«MC», I.call(l, c), None{}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{«CA», L.Runs.none{}, +ans, +parts, +away}}:
      skip(«BV», c, (%Equal.sym(«MC», I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.none{}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{«CA», L.Runs.stop{+v}, +ans, +parts, +away}}:
      skip(«BV», c, (%Equal.sym(«MC», I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{«CA», L.Runs.at{+v}, +ans, +parts, +away}}:
      skip(«BV», c, (%Equal.sym(«MC», I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.at{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{«CA», L.Runs.new{+v}, +ans, +parts, +away}}:
      submit.from(L.Who.is_same(v, L.Who.out{}), «BV», «CV», hm, hz, v, {==}, hx, x)
