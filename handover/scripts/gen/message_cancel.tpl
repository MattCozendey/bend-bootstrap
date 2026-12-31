# The outside hears that nobody needs a call
# ==========================================
#
# It gives the call up. Nothing was offered for it here, for the call runs there.

IMPORTS

#def KEEP = R.Keeps(Ot.outside(f), l, True{}, row)
#def LN = L.Line{l, rev, room, over}
#def BASE = +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row
#def BV = f, l, rev, room, over, row
#def KN = z => Rd.Kept(L.Line.link(z), c, L.Who.out{})
#def KS = Tr.Tree.keys(~Unit, parts)
#def CT = List.append(&2, U32, Fr.undone(«KS»), Nil{})
#def MM = L.Link.tidy(L.Link.over(l, c), c)
#def FC = z => L.Link.tidy(L.Link.over(z, c), c)
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# It has no parts
# ---------------

type Bare is Data:
  Bare{l: L.Link, d: I.Items(), g: I.Ranks(), di: I.Due, c: U32, x: L.Call}

def bare.know(q: Bare) -> Data:
  match q:
    case Bare{+l, +d, +g, +di, +c, +x}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X{«NX», Some{L.Who.out{}}, di}, y)), K.P2({I.call(l, c) == Some{x} : «MC»}, K.P2(So(I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{})), Ks.Fit(Unit, L.Call.parts(x)))))

def bare.goal(q: Bare, +k: U32) -> Data:
  match q:
    case Bare{_, _, _, _, _, +x}:
      {I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), k) == False{} : Bool}

def bare.each(+q: Bare, +h: bare.know(q), +k: U32) -> bare.goal(q, k):
  match q h:
    case Bare{+l, +d, +g, +di, +c, +x} Tuple{+old, Tuple{+hx, Tuple{+hw, +hf}}}:
      Equal.trans(Bool, I.has(Tr.Tree.keys(~Unit, L.Call.parts(x)), k), L.Dict.has(~Unit, L.Call.parts(x), k), False{}, Ks.keys(~Unit, L.Call.parts(x), k, hf), Cs.not.false(L.Dict.has(~Unit, L.Call.parts(x), k),
        (%At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), k), hx) : So(Bool.not(_));
          Tt.so.get(I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{}), Bool.not(I.c.part(l, c, k)), hw, Fc.facts.out_part(l, d, g, c, «NX», Some{L.Who.out{}}, di, old, L.Who.one{}, 0, k, 0)))))

def cut.nil(+ks: L.Us(), h: {ks == Nil{} : L.Us()}) -> {List.append(&2, U32, Fr.undone(ks), Nil{}) == Nil{} : L.Us()}:
  %Equal.sym(L.Us(), ks, Nil{}, h) : {List.append(&2, U32, Fr.undone(_), Nil{}) == Nil{} : L.Us()}
  {==}

# The talk after it
# -----------------

type Dr is Data:
  Dr{l: L.Link, m: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, c: U32}

def drop.know(q: Dr) -> Data:
  match q:
    case Dr{l, m, d, g, x, c}:
      K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, x), Tc.Turn(l, m, Nil{}, [c])))

def drop.goal(q: Dr, +k: U32) -> Data:
  match q:
    case Dr{+l, +m, +d, _, _, +c}:
      {Ta.out4(d, m, k) == Me.do4(Me.Do.drop{c}, Ta.out4(d, l, k), k) : Ta.Four}

def one.pick(+c: U32, +k: U32, -m: «OP») -> {Tb.pick(Ro.Open, I.has([c], k), None{}, m) == Tb.pick(Ro.Open, U32.is_eq(c, k), None{}, m) : «OP»}:
  Equal.cong(Bool, «OP», z => Tb.pick(Ro.Open, z, None{}, m), U32.is_eq(c, k) || False{}, U32.is_eq(c, k), To.or.right(U32.is_eq(c, k)))

def drop.each(+q: Dr, +h: drop.know(q), +k: U32) -> drop.goal(q, k):
  match q h:
    case Dr{+l, +m, +d, +g, +x, +c} Tuple{+hl, Tuple{+hm, +t}}:
      +u = {Ov.turn.every(l, m, Nil{}, [c], t) : Se.Turns(l, m, Nil{}, [c])}
      +e = {Es.side.turn(l, m, Nil{}, [c], L.Who.out{}, t) : {Tc.calm.side(L.Link.side(m, L.Who.out{})) == Tc.calm.side(L.Link.side(l, L.Who.out{})) : Tc.CalmSide}}
      Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), Tb.pick(Ro.Open, U32.is_eq(c, k), None{}, I.out.open(d, l, k)), I.out.work(d, m, k), I.out.work(d, l, k),
        Ta.sent.calm(d, l, m, L.Who.out{}, k, e), Ta.got.calm(d, l, m, L.Who.out{}, k, e), Equal.trans(«OP», I.out.open(d, m, k), Tb.pick(Ro.Open, I.has([c], k), None{}, I.out.open(d, l, k)), Tb.pick(Ro.Open, U32.is_eq(c, k), None{}, I.out.open(d, l, k)), Se.out.open.turn(l, m, d, g, x, x, hl, hm, Nil{}, [c], u, k), one.pick(c, k, I.out.open(d, l, k))),
        Equal.trans(«MO», I.out.work(d, m, k), Se.cut.at(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, Nil{}, o => Se.see.offer(d, o)), I.out.work(d, l, k), Se.out.work.turn(l, m, d, g, x, x, hl, hm, Nil{}, [c], u, k),
          Equal.trans(«MO», Se.cut.at(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, Nil{}, o => Se.see.offer(d, o)), Se.by.tick(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, o => Se.see.offer(d, o)), I.out.work(d, l, k), Sl.cut.none(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, o => Se.see.offer(d, o)),
            Equal.sym(«MO», I.out.work(d, l, k), Se.by.tick(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, o => Se.see.offer(d, o)), Se.out.work(l, d, g, x, hl, k)))))

#def TU = Tc.Turn(l, «MM», Nil{}, [c])
#def FA = Mn.Facts(f, «MM», row, Me.act(Me.Do.drop{c}, u))
# LAW: after the call is over
def gone(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, «CP», +hx: «HSTOP», +k: «KEEP», +ht: Me.Talks(l, «D», u)) -> K.P2(«FA», «TU»):
  +m = {«MM» : L.Link}
  +fl = {R.keeps.fine(Ot.outside(f), l, True{}, row, k) : St.Fine(l, «MID», Nil{}, 0n, 0n)}
  +old = {Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, fl) : «OLD»}
  +hf = {Ov.fit.parts(parts, away, Rs.fits.of(l, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, c, «STOP», hx, Fr.fine.rest(l, «MID», Nil{}, 0n, 0n, fl))) : Ks.Fit(Unit, parts)}
  +en = {cut.nil(«KS», Cs.nil.of(«KS», Ev.in(~Bare, ~bare.know, ~bare.goal, ~bare.each, Bare{l, «D», «G», I.Due{None{}, Some{row}}, c, «STOP»}, Tuple{old, Tuple{hx, Tuple{Wt.or.r(I.c.at(l, c, L.Who.out{}), I.c.stop(l, c, L.Who.out{}), Fr.at.is(l, c, «STOP», y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{}), True{}, hx, {==})), hf}}}))) : {«CT» == Nil{} : L.Us()}}
  +n = {Nd.over(l, c, c, Rd.quiet(Ot.outside(f), l, row, «CV», hx, old)) : Nd.No(L.Link.over(l, c), c)}
  +g = {(%en : Fr.Then(l, m, «MID», Nil{}, 0n, 0n, _, [c]); %Nd.answer(L.Link.over(l, c), c, n) : Fr.Then(l, L.Link.tidy(_, c), «MID», Nil{}, 0n, 0n, «CT», [c]);
    En.ended.stop(l, «MID», c, Nil{}, node, w1, j, under, root, is_open, L.Who.out{}, ans, parts, away, L.Answer.local{}, 0n, hx, Rd.or.mid(I.s.runs(l, L.Who.out{}), I.x.over(«XX», L.Who.out{}), Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, L.Who.out{}))))), Rh.over.is(L.Who.out{}, Nil{}, I.Due{None{}, Some{row}})), Unit{}, fl)) : Fr.Then(l, m, «MID», Nil{}, 0n, 0n, Nil{}, [c])}
  +fm = {Fr.then.fine(l, m, «MID», Nil{}, 0n, 0n, Nil{}, [c], g) : St.Fine(m, «MID», Nil{}, 0n, 0n)}
  +t = {Fr.then.turn(l, m, «MID», Nil{}, 0n, 0n, Nil{}, [c], g) : «TU»}
  +hm = {Fr.fine.spots(m, «MID», Nil{}, 0n, 0n, fm) : St.Spots(m, «MID», Nil{})}
  +hc = {Tc.ask.at(Tc.Has, l, c, «STOP», Tc.Call.has, hx) : {Tc.has(l, c) == Some{Tc.Has{node, L.Who.out{}, root}} : Maybe<&2, Tc.Has>}}
  +hp = {(%en : Se.Parts(l, _, c); Ev.in(~Rd.Pt, ~Rd.part.know, ~Rd.part.goal, ~Rd.part.each, Rd.Pt{Ot.outside(f), l, row, c, «STOP»}, Tuple{old, Tuple{hx, hf}})) : Se.Parts(l, Nil{}, c)}
  Tuple{Tuple{R.keeps.turn(Ot.outside(f), l, m, True{}, row, True{}, row, Nil{}, [c], k, fm, t, To.others.over(«D», l, m, «G», «XX», «XX», Nil{}, c, node, L.Who.out{}, root, Tuple{old, Tuple{hm, Tuple{hp, Tuple{hc, t}}}})),
    Me.talks(«D», l, m, u, Me.Do.drop{c}, ht, Ev.in(~Dr, ~drop.know, ~drop.goal, ~drop.each, Dr{l, m, «D», «G», «XX», c}, Tuple{old, Tuple{hm, t}}), Unit{})}, t}

# The command
# -----------

def open.some(+f: R.Fix, +l: L.Link, +u: Ro.Talk, «CP», +o: Pa.Offer, +hx: «HSTOP», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, +ht: Me.Talks(l, «D», u)) -> So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(u), c))):
  %Equal.sym(«OP», Ro.Table.get(~Ro.Open, W.open(u), c), I.out.open(«D», l, c), Me.open.at(l, «D», u, ht, c)) : So(Maybe.is_some(&2, Ro.Open, _))
  %Equal.sym(«MC», I.call(l, c), Some{«STOP»}, hx) : So(Maybe.is_some(&2, Ro.Open, I.by(L.Call, Ro.Open, _, (+x) => Bool.pick(«OP», I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(x)), I.offer(«D», x)), None{}))))
  %Equal.sym(«MO», Ro.Item.offer(I.item(«D», node)), Some{o}, ho) : So(Maybe.is_some(&2, Ro.Open, I.opened(I.ticket(l, root), _)))
  {==}

def drop.sent(u: Ro.Talk, -c: U32) -> {Ro.Talk.sent(u) == Ro.Talk.sent(Me.act(Me.Do.drop{c}, u)) : Ro.Sent}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def drop.table(u: Ro.Talk, -c: U32) -> {W.sent(u) == W.sent(Me.act(Me.Do.drop{c}, u)) : Ro.Blocks()}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def stop.some(«BASE», +room2: Nat, «CP», +o: Pa.Offer, +hx: «HSTOP», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, Some{L.Line{«MM», Con{L.Put.stop{c}, rev}, room2, over || False{}}}, «LN», row):
  match x:
    case Tuple{+ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, +ht}}}}}}:
      +r = {gone(f, l, row, u, «CV», hx, k, ht) : K.P2(«FA», «TU»)}
      +t = {K.p2.snd(«FA», «TU», r) : «TU»}
      %Equal.sym(Bool, over || False{}, True{}, Fr.or.left(over, False{}, ov)) : Ms.Did(«KN», f, Some{L.Line{«MM», Con{L.Put.stop{c}, rev}, room2, _}}, «LN», row)
      Tuple{Mn.put(f, rev, row, L.Put.stop{c}, Ro.Note.drop{c}, «MM», room2, u, Me.act(Me.Do.drop{c}, u), {==}, e, h, Equal.cong(Ro.Sent, Maybe<&2, Ro.Sent>, z => Some{z}, Ro.Talk.sent(u), Ro.Talk.sent(Me.act(Me.Do.drop{c}, u)), drop.sent(u, c)),
          (%drop.table(u, c) : Nn.Grows(W.sent(u), _); Nn.grows.same(W.sent(u))), Mn.drop(«R», «MAIN», u, c, open.some(f, l, u, «CV», o, hx, ho, ht)), Tk.turn(«R», l, «MM», «D», Nil{}, [c], t, tok), K.p2.fst(«FA», «TU», r)),
        Rd.kept.done(l, «MM», Nil{}, c, L.Who.out{}, t)}

def stop.if(b: Bool, «BASE», «CP», +o: Pa.Offer, +hx: «HSTOP», +ho: {Ro.Item.offer(I.item(«D», node)) == Some{o} : «MO»}, +e: {L.Line.is_empty(«LN») || Nat.is_le(16n, room) == b : Bool}, x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, L.Line.short.if(b, «LN», False{}, «FC», L.Put.stop{c}), «LN», row):
  match b:
    case True{}:
      stop.some(«BV», Nat.sub(room, 16n), «CV», o, hx, ho, x)
    case False{}:
      Tuple{x, Ra.or.false(L.Line.is_empty(«LN»), Nat.is_le(16n, room), e)}

def skip(«BASE», +c: U32, h: Rd.Kept(l, c, L.Who.out{}), x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, Some{«LN»}, «LN», row):
  Tuple{x, h}

#def ANY = L.Call{node, w1, j, under, root, is_open, L.Runs.stop{v}, ans, parts, away}
def cancel.from(b: Bool, «BASE», «CP», +v: L.Who, +e: {L.Who.is_same(v, L.Who.out{}) == b : Bool}, +hx: {I.call(l, c) == Some{«ANY»} : «MC»}, x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, L.Line.cancel(b, «LN», c), «LN», row):
  match b:
    case False{}:
      skip(«BV», c, (%Equal.sym(Bool, I.c.stop(l, c, L.Who.out{}), False{}, Fr.at.is(l, c, «ANY», y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{}), False{}, hx, e)) : So(Bool.not(_)); {==}), x)
    case True{}:
      +hy = {(%Se.who.is(v, L.Who.out{}, e) : {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.stop{_}, ans, parts, away}} : «MC»}; hx) : «HSTOP»}
      Ms.with.keeps(«BV», x, Ms.Did(«KN», f, L.Line.cancel(True{}, «LN», c), «LN», row), +k => y =>
        stop.if(L.Line.is_empty(«LN») || Nat.is_le(16n, room), «BV», «CV», Ra.offered(Ro.Item.offer(I.item(«D», node))), hy, Ra.offer.of(Ro.Item.offer(I.item(«D», node)), Ot.outside(f), l, c, «STOP», hy, True{}, row, Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)), {==}), {==}, y))

#def CA = +node, +w1, +j, +under, +root, +is_open
# LAW: one call that nobody needs, or none
def cancel(m: «MC», «BASE», +c: U32, +hx: {I.call(l, c) == m : «MC»}, x: Mn.Ok(f, «LN», row)) -> Ms.Did(«KN», f, L.Line.one.of(L.What.cancel{}, L.Who.out{}, «LN», c, St.read(m)), «LN», row):
  match m:
    case None{}:
      skip(«BV», c, (%Equal.sym(«MC», I.call(l, c), None{}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{«CA», L.Runs.none{}, +ans, +parts, +away}}:
      skip(«BV», c, (%Equal.sym(«MC», I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.none{}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{«CA», L.Runs.new{+v}, +ans, +parts, +away}}:
      skip(«BV», c, (%Equal.sym(«MC», I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{«CA», L.Runs.at{+v}, +ans, +parts, +away}}:
      skip(«BV», c, (%Equal.sym(«MC», I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.at{v}, ans, parts, away}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_stop(L.Call.runs(y), L.Who.out{})))); {==}), x)
    case Some{L.Call{«CA», L.Runs.stop{+v}, +ans, +parts, +away}}:
      cancel.from(L.Who.is_same(v, L.Who.out{}), «BV», «CV», v, {==}, hx, x)
