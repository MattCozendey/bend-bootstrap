# An answer goes outside
# ======================
#
# The outside gave the call. It gets the value with its blocks, or hears that there is none. With it ends all that the pair offered for the call.

IMPORTS

#def LW = Ec.with(l, L.Who.out{}, v)
#def SN = Mc.news(f, ss, u)
#def RV = List.reverse(&2, Ro.Slice<L.Body>, ss)
#def KEEP = R.Keeps(Ot.outside(f), l, True{}, row)
#def LN = L.Line{l, rev, room, over}
#def BASE = +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row
#def BV = f, l, rev, room, over, row
#def KN = z => Rh.Told(L.Line.link(z), c, L.Who.out{})
#def HZ = +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f))
#def OP2 = +c: U32, +node: U32, +j: U32, +under: «MU», +root: «MU», +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks()
#def OV = c, node, j, under, root, runs, ans, parts, away
#def OX = L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}
#def HO = {I.call(l, c) == Some{«OX»} : «MC»}
#def OW = L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.value{n}, parts, away}
#def HW = {I.call(l, c) == Some{«OW»} : «MC»}
#def DN = Fr.undone(Tr.Tree.keys(~Unit, away))
#def EN = L.Side.ends(L.Link.side(l, L.Who.out{}), c)
#def FB = z => L.Link.close(z, c)
#def LOC = z => L.Line.short(z, «EN», «FB», L.Put.local{j})
#def LONG = «LN», «EN», L.Who.out{}, n, «FB», cell => ss => L.Put.value{j, cell, ss}, «LOC»
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The end of the call
# -------------------

def ended(+l: L.Link, +q: St.Mid, «OP2», +hx: «HO», +fl: St.Fine(l, Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n)) -> Fr.Then(l, L.Link.close(l, c), Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, [c], «DN»):
  %Equal.sym(«MC», I.call(l, c), Some{«OX»}, hx) : Fr.Then(l, Ov.closed.at(_, l, c), Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, [c], «DN»)
  Cs.close.out(l, q, c, Nil{}, node, j, under, root, runs, ans, parts, away, 0n, hx, fl)

def cut.opn(+l: L.Link, +m: L.Link, +c: U32, +done: L.Us(), t: Tc.Turn(l, m, [c], done)) -> {Tc.opn(m, c) == None{} : Maybe<&2, Tc.Opn>}:
  Equal.trans(Maybe<&2, Tc.Opn>, Tc.opn(m, c), Tb.pick(Tc.Opn, I.has([c], c), None{}, Tc.opn(l, c)), None{}, Se.turn.opn(l, m, [c], done, Ov.turn.every(l, m, [c], done, t), c),
    (%Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : {Tb.pick(Tc.Opn, _ || False{}, None{}, Tc.opn(l, c)) == None{} : Maybe<&2, Tc.Opn>}; {==}))

def told(+l: L.Link, +m: L.Link, +c: U32, +done: L.Us(), t: Tc.Turn(l, m, [c], done)) -> Rh.Told(m, c, L.Who.out{}):
  Rh.not.and(I.c.open(m, c), I.c.from(m, c, L.Who.out{}) && Bool.not(I.c.silent(m, c)), Rh.not.due(Tc.opn(m, c), m, c, L.Who.out{}, I.call(m, c), {==}, cut.opn(l, m, c, done, t)))

def tick(+f: R.Fix, +l: L.Link, +row: I.Row, «OP2», +hx: «HO», +old: «OLD») -> {Se.tick(l, L.Who.out{}, j) == Some{c} : «MU»}:
  Rh.tick(Ot.outside(f), l, row, c, node, j, under, root, runs, ans, parts, away, hx, old)

def fit.away(-parts: L.Marks(), -away: L.Marks(), h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> Ks.Fit(Unit, away):
  match h:
    case Tuple{_, b}:
      b

# LAW: after the end of the call that the outside gave
def shut(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, «OP2», +hx: «HO», +k: «KEEP», +ht: Me.Talks(l, «D», u)) -> K.P2(Mn.Facts(f, L.Link.close(l, c), row, Me.act(Me.Do.stop{j}, u)), Tc.Turn(l, L.Link.close(l, c), [c], «DN»)):
  +m = {L.Link.close(l, c) : L.Link}
  +fl = {R.keeps.fine(Ot.outside(f), l, True{}, row, k) : St.Fine(l, «MID», Nil{}, 0n, 0n)}
  +old = {Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, fl) : «OLD»}
  +g = {ended(l, «MID», «OV», hx, fl) : Fr.Then(l, m, «MID», Nil{}, 0n, 0n, [c], «DN»)}
  +fm = {Fr.then.fine(l, m, «MID», Nil{}, 0n, 0n, [c], «DN», g) : St.Fine(m, «MID», Nil{}, 0n, 0n)}
  +t = {Fr.then.turn(l, m, «MID», Nil{}, 0n, 0n, [c], «DN», g) : Tc.Turn(l, m, [c], «DN»)}
  +hm = {Fr.fine.spots(m, «MID», Nil{}, 0n, 0n, fm) : St.Spots(m, «MID», Nil{})}
  +kn = {Tuple{hx, Tuple{fit.away(parts, away, Rs.fits.of(l, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, c, «OX», hx, Fr.fine.rest(l, «MID», Nil{}, 0n, 0n, fl))), Tuple{old, Tuple{hm, Tuple{tick(f, l, row, «OV», hx, old), Tuple{t, Unit{}}}}}}} :
    Oh.know(Oh.Sh{l, m, «D», «G», «XX», «XX», L.Who.out{}, c, node, j, under, root, runs, ans, parts, away})}
  Tuple{Tuple{R.keeps.turn(Ot.outside(f), l, m, True{}, row, True{}, row, [c], «DN», k, fm, t, Oh.others(l, m, «D», «G», «XX», «XX», «OV», kn)),
    Me.talks(«D», l, m, u, Me.Do.stop{j}, ht, Oh.outside(l, m, «D», «G», «XX», «XX», «OV», kn), Unit{})}, t}

# What the talk has of it
# -----------------------

def work.is(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, «OP2», +o: Pa.Offer, +hx: «HO», +old: «OLD», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, +ht: Me.Talks(l, «D», u)) -> {Ro.Table.get(~Pa.Offer, W.work(u), j) == Some{o} : «MO»}:
  Equal.trans(«MO», Ro.Table.get(~Pa.Offer, W.work(u), j), I.out.work(«D», l, j), Some{o}, Me.work.at(l, «D», u, ht, j),
    (%Equal.sym(«MU», Se.tick(l, L.Who.out{}, j), Some{c}, tick(f, l, row, «OV», hx, old)) : {I.by(U32, Pa.Offer, _, k => I.by(L.Call, Pa.Offer, I.call(l, k), x => I.offer(«D», x))) == Some{o} : «MO»};
      %Equal.sym(«MC», I.call(l, c), Some{«OX»}, hx) : {I.by(L.Call, Pa.Offer, _, x => I.offer(«D», x)) == Some{o} : «MO»}; ho))

def is.some(-m: «MO», -o: Pa.Offer, h: {m == Some{o} : «MO»}) -> So(Maybe.is_some(&2, Pa.Offer, m)):
  %Equal.sym(«MO», m, Some{o}, h) : So(Maybe.is_some(&2, Pa.Offer, _))
  {==}

def sent.keeps(u: Ro.Talk, -j: U32) -> {Ro.Talk.sent(u) == Ro.Talk.sent(Me.act(Me.Do.stop{j}, u)) : Ro.Sent}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def table.keeps(u: Ro.Talk, -j: U32) -> {W.sent(u) == W.sent(Me.act(Me.Do.stop{j}, u)) : Ro.Blocks()}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# There is no value
# -----------------

def local.some(«BASE», +room2: Nat, +over2: Bool, «OP2», +o: Pa.Offer, +hx: «HO», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, Some{L.Line{L.Link.close(l, c), Con{L.Put.local{j}, rev}, room2, over || over2}}, «LN», row):
  match x:
    case Tuple{+ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, +ht}}}}}}:
      +old = {Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)) : «OLD»}
      +r = {shut(f, l, row, u, «OV», hx, k, ht) : K.P2(Mn.Facts(f, L.Link.close(l, c), row, Me.act(Me.Do.stop{j}, u)), Tc.Turn(l, L.Link.close(l, c), [c], «DN»))}
      +t = {K.p2.snd(Mn.Facts(f, L.Link.close(l, c), row, Me.act(Me.Do.stop{j}, u)), Tc.Turn(l, L.Link.close(l, c), [c], «DN»), r) : Tc.Turn(l, L.Link.close(l, c), [c], «DN»)}
      %Equal.sym(Bool, over || over2, True{}, Fr.or.left(over, over2, ov)) : Ms.Did(«KN», f, Some{L.Line{L.Link.close(l, c), Con{L.Put.local{j}, rev}, room2, _}}, «LN», row)
      Tuple{Mn.put(f, rev, row, L.Put.local{j}, Ro.Note.none{j}, L.Link.close(l, c), room2, u, Me.act(Me.Do.stop{j}, u), {==}, e, h, Equal.cong(Ro.Sent, Maybe<&2, Ro.Sent>, z => Some{z}, Ro.Talk.sent(u), Ro.Talk.sent(Me.act(Me.Do.stop{j}, u)), sent.keeps(u, j)),
          (%table.keeps(u, j) : Nn.Grows(W.sent(u), _); Nn.grows.same(W.sent(u))), Mn.none(«R», «MAIN», u, j, is.some(Ro.Table.get(~Pa.Offer, W.work(u), j), o, work.is(f, l, row, u, «OV», o, hx, old, ho, ht))),
          Tk.turn(«R», l, L.Link.close(l, c), «D», [c], «DN», t, tok), K.p2.fst(Mn.Facts(f, L.Link.close(l, c), row, Me.act(Me.Do.stop{j}, u)), Tc.Turn(l, L.Link.close(l, c), [c], «DN»), r)),
        told(l, L.Link.close(l, c), c, «DN», t)}

def local(b: Bool, «BASE», +over2: Bool, «OP2», +o: Pa.Offer, +hx: «HO», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, +e: {L.Line.is_empty(«LN») || Nat.is_le(16n, room) == b : Bool}, x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, L.Line.short.if(b, «LN», over2, «FB», L.Put.local{j}), «LN», row):
  match b:
    case True{}:
      local.some(«BV», Nat.sub(room, 16n), over2, «OV», o, hx, ho, x)
    case False{}:
      Tuple{x, Ra.or.false(L.Line.is_empty(«LN»), Nat.is_le(16n, room), e)}

# The value and its blocks
# ------------------------

type Cn is Data:
  Cn{l: L.Link, m: L.Link, c: U32, done: L.Us()}

def taken.know(q: Cn) -> Data:
  match q:
    case Cn{l, m, c, done}:
      K.P2(Ev.Every(k => Tc.Turn.at(l, m, [c], done, k)), {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>})

def taken.goal(q: Cn, +k: U32) -> Data:
  match q:
    case Cn{l, m, +c, _}:
      Tk.Ok.at(I.has(Nil{}, k), I.has([c], k), l, m, k)

def opn.of(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), +k: U32, h: Tc.Turn.at(l, m, cut, done, k)) -> {Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}:
  match h:
    case Tuple{e, _}:
      e

def taken.if(b: Bool, +l: L.Link, +m: L.Link, +c: U32, +done: L.Us(), +k: U32, +e: {U32.is_eq(c, k) == b : Bool}, +h: Tc.Turn.at(l, m, [c], done, k), n: {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}) -> Tk.Ok.at(False{}, b || False{}, l, m, k):
  match b:
    case True{}:
      +ek = {Q.eq.of(c, k, e) : {c == k : U32}}
      Tuple{Ra.few.none(Tc.Has, Tc.new(m, k), Tc.new(l, k), Ra.fst(Tc.Few(Tc.Has, Tc.new(m, k), Tc.new(l, k)), Tc.Few(Tc.Val, Tc.val(m, k), Tc.val(l, k)), Tk.turn.at(l, m, [c], done, k, h)), (%ek : {Tc.new(l, _) == None{} : Maybe<&2, Tc.Has>}; n)),
        Ra.val.none(I.call(m, k), Equal.trans(Maybe<&2, Tc.Opn>, Tc.opn(m, k), Tb.pick(Tc.Opn, I.has([c], k), None{}, Tc.opn(l, k)), None{}, opn.of(l, m, [c], done, k, h), (%Equal.sym(Bool, U32.is_eq(c, k), True{}, e) : {Tb.pick(Tc.Opn, _ || False{}, None{}, Tc.opn(l, k)) == None{} : Maybe<&2, Tc.Opn>}; {==})))}
    case False{}:
      Tk.turn.at(l, m, [c], done, k, h)

def taken.each(+q: Cn, +h: taken.know(q), +k: U32) -> taken.goal(q, k):
  match q h:
    case Cn{+l, +m, +c, +done} Tuple{+a, +n}:
      taken.if(U32.is_eq(c, k), l, m, c, done, k, {==}, Ev.out(j => Tc.Turn.at(l, m, [c], done, j), a, k), n)

def turn.all(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Tc.Turn(l, m, cut, done)) -> Ev.Every(k => Tc.Turn.at(l, m, cut, done, k)):
  match t:
    case Tuple{_, e}:
      e

def claim(+r: Ro.Run, +l: L.Link, +m: L.Link, +d: I.Items(), +c: U32, +done: L.Us(), +node: U32, +n: U32, +t: Tc.Turn(l, m, [c], done), +hn: {Tc.new(l, c) == None{} : Maybe<&2, Tc.Has>}, +hv: {Tc.val(l, c) == Some{Tc.Val{node, n}} : Maybe<&2, Tc.Val>}, k: Tk.Tokens(r, l, d)) -> Tk.Tok(r, l, d, c) & Tk.Tokens(r, m, d):
  Tk.take(r, l, m, d, c, Ev.in(~Cn, ~taken.know, ~taken.goal, ~taken.each, Cn{l, m, c, done}, Tuple{turn.all(l, m, [c], done, t), hn}),
    (%Equal.sym(Maybe<&2, Tc.Val>, Tc.val(l, c), Some{Tc.Val{node, n}}, hv) : So(Maybe.is_some(&2, Tc.Has, Tc.new(l, c)) || Maybe.is_some(&2, Tc.Val, _)); Wt.or.r(Maybe.is_some(&2, Tc.Has, Tc.new(l, c)), True{}, {==})), k)

def gives.open(r: Ro.Run, -o: Pa.Offer, -y: Fl.Val, h: Ro.Claims.hold(r, [Ro.Claim.gives{o, y}])) -> Ro.Offer.gives(r, o, y):
  match r h:
    case Ro.Run{_, _, _, _} Tuple{a, _}:
      a

def item.value(m: «MB», +y: Fl.Val, h: {Ro.Item.value(m) == Some{y} : Maybe<&2, Fl.Val>}) -> {m == Some{Bo.Item.val{y}} : «MB»}:
  match m:
    case Some{Bo.Item.val{+t}}:
      Equal.cong(Fl.Val, «MB», z => Some{Bo.Item.val{z}}, t, y, K.some.inj(Fl.Val, t, y, h))
    case Some{Bo.Item.call{+w}}:
      K.none.some(Fl.Val, {Some{Bo.Item.call{w}} == Some{Bo.Item.val{y}} : «MB»}, y, h)
    case Some{Bo.Item.hole{}}:
      K.none.some(Fl.Val, {Some{Bo.Item.hole{}} == Some{Bo.Item.val{y}} : «MB»}, y, h)
    case None{}:
      K.none.some(Fl.Val, {None{} == Some{Bo.Item.val{y}} : «MB»}, y, h)

def stop.to(u: Ro.Talk, s0: Ro.Sent, -j: U32) -> {s0 == Ro.Talk.sent(Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{s0}, u))) : Ro.Sent}:
  match u s0:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

#def VP = +c: U32, +node: U32, +j: U32, +under: «MU», +root: «MU», +runs: L.Runs, +parts: L.Marks(), +away: L.Marks()
#def VV = c, node, j, under, root, runs, parts, away
#def VO = c, node, j, under, root, runs, L.Answer.value{n}, parts, away
#def PT = L.Put.value{j, L.View.cell(v, n), «RV»}
#def V = Me.act(Me.Do.stop{j}, Me.act(Me.Do.have{«SN»}, u))
#def MM = L.Link.close(«LW», c)
#def FF = Mn.Facts(f, «MM», row, «V»)
#def TT = Tc.Turn(«LW», «MM», [c], «DN»)
def value(«BASE», +room2: Nat, +over2: Bool, «VP», +n: U32, +o: Pa.Offer, +y: Fl.Val, +v: L.View, +ss: Bl.Slices(), +u: Ro.Talk, +hx: «HW», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, +hy: {Ro.Item.value(I.item(«D», n)) == Some{y} : Maybe<&2, Fl.Val>}, +hg: So(Bool.not(I.Runs.goes(runs))), +ov: {over == True{} : Bool}, hc: Mc.Cutted(f, l, v, ss, row, u, n),
  e: {Mn.read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>}, h: Nn.Right(Me.notes(rev), «R», «MAIN», «T», u), tok: Tk.Tokens(«R», l, «D»), +k: «KEEP», +ht: Me.Talks(l, «D», u)) ->
  Ms.Did(«KN», f, Some{L.Line{«MM», Con{«PT», rev}, room2, over || over2}}, «LN», row):
  match hc:
    case Tuple{+k1, Tuple{+h1, Tuple{+hr, Tuple{+hg2, +hi}}}}:
      +ec = {At.set.calls(l, L.Who.out{}, L.Side.with_view(L.Link.side(l, L.Who.out{}), v)) : {L.Link.calls(«LW») == L.Link.calls(l) : L.Dict(L.Call)}}
      +hx1 = {St.call.to(l, «LW», c, Some{«OW»}, ec, hx) : {I.call(«LW», c) == Some{«OW»} : «MC»}}
      +old = {Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)) : «OLD»}
      +r = {shut(f, «LW», row, Me.act(Me.Do.have{«SN»}, u), «VO», hx1, k1, h1) : K.P2(«FF», «TT»)}
      +t = {K.p2.snd(«FF», «TT», r) : «TT»}
      +hw = {work.is(f, l, row, u, «VO», o, hx, old, ho, ht) : {Ro.Table.get(~Pa.Offer, W.work(u), j) == Some{o} : «MO»}}
      +hv = {Tc.ask.at(Tc.Val, «LW», c, «OW», Tc.Call.val, hx1) : {Tc.val(«LW», c) == Some{Tc.Val{node, n}} : Maybe<&2, Tc.Val>}}
      %Equal.sym(Bool, over || over2, True{}, Fr.or.left(over, over2, ov)) : Ms.Did(«KN», f, Some{L.Line{«MM», Con{«PT», rev}, room2, _}}, «LN», row)
      Ms.sent.end(f, rev, row, «PT», Ro.Note.ready{j, L.View.cell(v, n)}, «MM», room2, «LN», c, u, «V», Tk.Tok(«R», «LW», «D», c), {==}, e, h,
        (%stop.to(u, «SN», j) : {Et.reads(Me.one.es(«PT»), R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(u)}) == Some{_} : Maybe<&2, Ro.Sent>}; hr),
        (%Equal.sym(Ro.Blocks(), W.sent(«V»), Nn.Sent.of(«SN»), Mn.stop.sent(u, «SN», j)) : Nn.Grows(W.sent(u), _); hg2),
        t2 => Mn.ready(«R», «MAIN», u, «SN», j, L.View.cell(v, n), o, y, hw, Equal.trans(«MB», Ro.Table.get(~Bo.Item, Nn.Sent.of(«SN»), L.View.cell(v, n)), I.item(«D», n), Some{Bo.Item.val{y}}, hi, item.value(I.item(«D», n), y, hy)),
          gives.open(«R», o, y, Ra.gives.of(«R», «LW», «D», c, node, n, o, y, hv, ho, hy, t2))),
        K.p2.fst(«FF», «TT», r), «KN», told(«LW», «MM», c, «DN», t),
        claim(«R», «LW», «MM», «D», c, «DN», node, n, t, Ra.new.none(runs, «LW», c, node, L.Who.out{}, j, under, root, n, parts, away, hx1, hg), hv, Ln.tokens.calls(«R», l, «LW», «D», ec, tok)))

# One call of the queue
# ---------------------

def cut.none(b: Bool, «BASE», «VP», +n: U32, +o: Pa.Offer, +hx: «HW», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, +e: {L.Line.is_empty(«LN») == b : Bool}, x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, L.Line.long(None{}, b, «LONG»), «LN», row):
  match b:
    case True{}:
      local(L.Line.is_empty(«LN») || Nat.is_le(16n, room), «BV», «EN», «VO», o, hx, ho, {==}, x)
    case False{}:
      Tuple{x, e}

def cut.done(m: Maybe<&2, L.Cut>, «BASE», «VP», +n: U32, «HZ», +hx: «HW», +ec: {L.Link.cut(l, L.Who.out{}, n, room) == m : Maybe<&2, L.Cut>}, +old: «OLD», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{Ra.offered(Ro.Item.offer(I.item(«D», node)))} : «MO»}, x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, L.Line.long(m, L.Line.is_empty(«LN»), «LONG»), «LN», row):
  match m:
    case Some{L.Cut{+v, +ss, +room2}}:
      match x:
        case Tuple{+ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, +ht}}}}}}:
          value(«BV», Nat.sub(room2, 16n), «EN», «VV», n, Ra.offered(Ro.Item.offer(I.item(«D», node))), Ra.valued(Ro.Item.value(I.item(«D», n))), v, ss, u, hx, ho, Ra.value.of(Ro.Item.value(I.item(«D», n)), Ot.outside(f), l, c, «OW», n, hx, {==}, True{}, row, old, {==}),
            Ra.rest.of(Ot.outside(f), l, c, «OW», hx, {==}, True{}, row, old), ov, Mc.cutted(f, l, v, ss, room2, row, u, n, k, ht, (%ec : Cg.Done(_, l, L.Who.out{}, «MID», Nil{}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), W.sent(u), n); Mc.cut(f, l, row, u, n, room, k, ht, Ra.node.of(Ot.outside(f), l, c, «OW», n, hx, {==}, True{}, row, old))),
              (%ec : Et.Done(_, R.Fix.b(f)); Mc.cut.sizes(f, l, row, n, room, k, hz))), e, h, tok, k, ht)
    case None{}:
      cut.none(L.Line.is_empty(«LN»), «BV», «VV», n, Ra.offered(Ro.Item.offer(I.item(«D», node))), hx, ho, {==}, x)

def skip(«BASE», +c: U32, h: Rh.Told(l, c, L.Who.out{}), x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, Some{«LN»}, «LN», row):
  Tuple{x, h}

#def AT2 = L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ANS, parts, away}
#def LAX = L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.local{}, parts, away}
def due(ans: L.Answer, «BASE», «VP», «HZ», +hx: «HO», +old: «OLD», x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, L.Line.answer(True{}, ans, «LN», «EN», L.Who.out{}, c, j), «LN», row):
  match ans:
    case L.Answer.none{}:
      skip(«BV», c, Ra.told.silent(l, c, L.Who.out{}, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, L.Answer.none{}, parts, away}, hx, {==}), x)
    case L.Answer.local{}:
      local(L.Line.is_empty(«LN») || Nat.is_le(16n, room), «BV», «EN», c, node, j, under, root, runs, L.Answer.local{}, parts, away, Ra.offered(Ro.Item.offer(I.item(«D», node))), hx, Ra.offer.of(Ro.Item.offer(I.item(«D», node)), Ot.outside(f), l, c, «LAX», hx, True{}, row, old, {==}), {==}, x)
    case L.Answer.value{+n}:
      cut.done(L.Link.cut(l, L.Who.out{}, n, room), «BV», «VV», n, hz, hx, {==}, old, Ra.offer.of(Ro.Item.offer(I.item(«D», node)), Ot.outside(f), l, c, «OW», hx, True{}, row, old, {==}), x)

#def FX = L.Call{node, w1, j, under, root, True{}, runs, ans, parts, away}
def answer.from(b: Bool, «BASE», +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: «MU», +root: «MU», +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), «HZ», +e: {L.Who.is_same(w1, L.Who.out{}) == b : Bool}, +hx: {I.call(l, c) == Some{«FX»} : «MC»}, x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, L.Line.answer(b, ans, «LN», «EN», L.Who.out{}, c, j), «LN», row):
  match b:
    case False{}:
      skip(«BV», c, Ra.no.from(l, c, L.Who.out{}, Fr.at.is(l, c, «FX», y => L.Who.is_same(L.Call.from(y), L.Who.out{}), False{}, hx, e)), x)
    case True{}:
      +hy = {(%Se.who.is(w1, L.Who.out{}, e) : {I.call(l, c) == Some{L.Call{node, _, j, under, root, True{}, runs, ans, parts, away}} : «MC»}; hx) : «HO»}
      Ms.with.keeps(«BV», x, Ms.Did(«KN», f, L.Line.answer(True{}, ans, «LN», «EN», L.Who.out{}, c, j), «LN», row), +k => y => due(ans, «BV», «VV», hz, hy, Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)), y))

# LAW: one answer, or none
def answer(m: «MC», «BASE», +c: U32, «HZ», +hx: {I.call(l, c) == m : «MC»}, x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, L.Line.one.of(L.What.answer{}, L.Who.out{}, «LN», c, St.read(m)), «LN», row):
  match m:
    case None{}:
      skip(«BV», c, Ra.no.open(l, c, L.Who.out{}, (%Equal.sym(«MC», I.call(l, c), None{}, hx) : {I.there(L.Call, _, y => L.Call.is_open(y)) == False{} : Bool}; {==})), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, False{}, +runs, +ans, +parts, +away}}:
      skip(«BV», c, Ra.no.open(l, c, L.Who.out{}, Fr.at.is(l, c, L.Call{node, w1, j, under, root, False{}, runs, ans, parts, away}, y => L.Call.is_open(y), False{}, hx, {==})), x)
    case Some{L.Call{+node, +w1, +j, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      answer.from(L.Who.is_same(w1, L.Who.out{}), «BV», c, node, w1, j, under, root, runs, ans, parts, away, hz, {==}, hx, x)
