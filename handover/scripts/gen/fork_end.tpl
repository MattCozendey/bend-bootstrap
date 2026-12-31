# Who gets the new call
# =====================
#
# The call goes to a side, or it is answered at once: nobody has a value for it, so who offered it must run it.

IMPORTS
#def XM = I.X{[c], [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}
#def X0 = I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}
#def XN = I.X{«NX», None{}, I.Due{None{}, None{}}}
#def PC = +node: U32, +w: L.Who, +t: U32, +under: «MU», +root: «MU», +parts: L.Marks(), +away: L.Marks()
#def PV = node, w, t, under, root, parts, away
#def Y0 = L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.none{}, parts, away}
#def YR = L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}
#def YL = L.Call{node, w, t, under, root, True{}, L.Runs.none{}, L.Answer.local{}, parts, away}
#def RH = Rs.Rest(m, Re.Held{h, Nil{}}, 0n, 0n)
#def SM = W.Spots(y => I.Local(m, d, g, «XM», y))
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the call c is there, and nobody has it
def Mid(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, «PC») -> Data:
  K.P2(«SM», K.P2(«RH», K.P2({I.call(m, c) == Some{«Y0»} : «MC»}, Fb.Born(l, m, w, t, c, «Y0»))))

# to: who got it. None: it has the answer that nobody has a value for it
def gone(to: Maybe<&2, L.Who>, «PC») -> L.Call:
  match to:
    case Some{w2}:
      L.Call{node, w, t, under, root, True{}, L.Runs.new{w2}, L.Answer.none{}, parts, away}
    case None{}:
      «YL»

def End(+l: L.Link, +n: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, «PC») -> Data:
  Sigma<&2, &2, Maybe<&2, L.Who>, to => K.P2(St.Fine(n, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n), Fb.Born(l, n, w, t, c, gone(to, «PV»)))>

# Steps that change no call
# -------------------------

def set.if(b: Bool, +l: L.Link, +w: L.Who, +v: L.Who, +s: L.Side, e: {L.Who.is_same(w, v) == b : Bool}, h: {Fb.face(s) == Fb.face(L.Link.side(l, w)) : Fb.Face}) -> {Fb.face(L.Link.side(L.Link.set(l, w, s), v)) == Fb.face(L.Link.side(l, v)) : Fb.Face}:
  match b:
    case True{}:
      %Se.who.is(w, v, e) : {Fb.face(L.Link.side(L.Link.set(l, w, s), _)) == Fb.face(L.Link.side(l, _)) : Fb.Face}
      %Equal.sym(L.Side, L.Link.side(L.Link.set(l, w, s), w), s, Rw.side.set(l, w, s)) : {Fb.face(_) == Fb.face(L.Link.side(l, w)) : Fb.Face}
      h
    case False{}:
      %Equal.sym(L.Side, L.Link.side(L.Link.set(l, w, s), v), L.Link.side(l, v), Ts.set.other(l, w, v, s, e)) : {Fb.face(_) == Fb.face(L.Link.side(l, v)) : Fb.Face}
      {==}

def set.calm(+l: L.Link, +w: L.Who, +s: L.Side, +h: {Fb.face(s) == Fb.face(L.Link.side(l, w)) : Fb.Face}, o: {Gs.old(s) == Gs.old(L.Link.side(l, w)) : Gs.Old}) -> Fb.Calm(l, L.Link.set(l, w, s)):
  Tuple{At.set.calls(l, w, s), Tuple{W.Three{set.if(L.Who.is_same(w, L.Who.one{}), l, w, L.Who.one{}, s, {==}, h), set.if(L.Who.is_same(w, L.Who.two{}), l, w, L.Who.two{}, s, {==}, h), set.if(L.Who.is_same(w, L.Who.out{}), l, w, L.Who.out{}, s, {==}, h)},
    Tuple{Gs.set(l, w, s, L.Who.one{}, o), At.set.shapes(l, w, s)}}}

def self.calm(+l: L.Link) -> Fb.Calm(l, l):
  Tuple{{==}, Tuple{W.Three{{==}, {==}, {==}}, Tuple{{==}, {==}}}}

def near.face(s: L.Side, -t: L.Marks()) -> {Fb.face(L.Side.with_near(s, t)) == Fb.face(s) : Fb.Face}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def near.old(s: L.Side, -t: L.Marks()) -> {Gs.old(L.Side.with_near(s, t)) == Gs.old(s) : Gs.Old}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def near.calm(+l: L.Link, +w: L.Who, +t: L.Marks()) -> Fb.Calm(l, L.Link.set(l, w, L.Side.with_near(L.Link.side(l, w), t))):
  set.calm(l, w, L.Side.with_near(L.Link.side(l, w), t), near.face(L.Link.side(l, w), t), near.old(L.Link.side(l, w), t))

def work.face(s: L.Side, -c: U32) -> {Fb.face(L.Side.add_work(s, c)) == Fb.face(s) : Fb.Face}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def work.old(s: L.Side, -c: U32) -> {Gs.old(L.Side.add_work(s, c)) == Gs.old(s) : Gs.Old}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def push.face(s: L.Side, -f: Bool, x: L.What, -c: U32) -> {Fb.face(L.Side.push(s, f, x, c)) == Fb.face(s) : Fb.Face}:
  match s x:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _} L.What.answer{}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _} L.What.submit{}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _} L.What.cancel{}:
      {==}

def push.if(b: Bool, +l: L.Link, +w: L.Who, +s: L.Side, +h: {Fb.face(s) == Fb.face(L.Link.side(l, w)) : Fb.Face}, o: {Gs.old(s) == Gs.old(L.Link.side(l, w)) : Gs.Old}) -> Fb.Calm(l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      self.calm(l)
    case False{}:
      set.calm(l, w, s, h, o)

def push.calm(+l: L.Link, +w: L.Who, +f: Bool, +x: L.What, +c: U32) -> Fb.Calm(l, L.Link.push(l, w, f, x, c)):
  push.if(I.s.dead(l, w), l, w, L.Side.push(L.Link.side(l, w), f, x, c), push.face(L.Link.side(l, w), f, x, c), Gs.keep.push(L.Link.side(l, w), f, x, c))

# No side takes it
# ----------------

#def MCX = +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, «PC»
#def MCV = l, m, d, g, h, c, «PV»
#def N1 = L.Link.put(m, c, «YL»)
#def N2 = L.Link.far(«N1», w, c)
#def AWT = L.Dict.has(~Unit, L.Side.awaits(L.Link.side(«N2», w)), c)
#def N3 = L.Link.push(«N2», w, «AWT», L.What.answer{}, c)
def no.calls(«MCX») -> {L.Link.calls(«N3») == L.Link.calls(«N1») : L.Dict(L.Call)}:
  Equal.trans(L.Dict(L.Call), L.Link.calls(«N3»), L.Link.calls(«N2»), L.Link.calls(«N1»), At.push.calls(«N2», w, «AWT», L.What.answer{}, c), At.set.calls(«N1», w, L.Side.with_near(L.Link.side(«N1», w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(«N1», w)), c))))

def no.call(«MCX») -> {I.call(«N3», c) == Some{«YL»} : «MC»}:
  St.call.to(«N1», «N3», c, Some{«YL»}, no.calls(«MCV»), St.call.put(m, c, «YL»))

def no.spots(«MCX», +hx: {I.call(m, c) == Some{«Y0»} : «MC»}, +s: «SM») -> W.Spots(y => I.Local(«N3», d, g, «XN», y)):
  +a = {An1.answer(m, d, g, c, node, w, t, under, root, L.Runs.none{}, parts, away, [c], [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, hx, s, {==}) : W.Spots(y => I.Local(«N3», d, g, «XM», y))}
  +hy = {no.call(«MCV») : {I.call(«N3», c) == Some{«YL»} : «MC»}}
  +b = {Sn1.stop_no(«N3», d, g, c, Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, a, (%Equal.sym(«MC», I.call(«N3», c), Some{«YL»}, hy) : So(Bool.not(I.there(L.Call, _, z => I.Runs.goes(L.Call.runs(z))))); {==}),
    (%Equal.sym(«MC», I.call(«N3», c), Some{«YL»}, hy) : So(Bool.not(I.there(L.Call, _, z => L.Call.is_open(z)) && I.there(L.Call, _, z => L.Answer.is_none(L.Call.answer(z))))); {==})) : W.Spots(y => I.Local(«N3», d, g, «X0», y))}
  Tn1.tidy_no(«N3», d, g, c, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, b,
    (%Equal.sym(«MC», I.call(«N3», c), Some{«YL»}, hy) : So(Bool.not(Maybe.is_some(&2, L.Call, _)) || (I.there(L.Call, _, z => L.Call.is_open(z)) || Bool.not(I.there(L.Call, _, z => L.Runs.is_none(L.Call.runs(z)))))); {==}), En.done.due(«N3», c, «YL», hy, {==}, I.x.freed(«N3», «X0», c)))

def no.rest(«MCX», +hx: {I.call(m, c) == Some{«Y0»} : «MC»}, +r: «RH») -> Rs.Rest(«N3», Re.Held{h, Nil{}}, 0n, 0n):
  Rs.rest.push(«N2», w, «AWT», L.What.answer{}, c, Re.Held{h, Nil{}}, 0n, 0n, Rs.rest.far(«N1», w, c, Re.Held{h, Nil{}}, 0n, 0n, Rs.rest.put(m, Re.Held{h, Nil{}}, c, «Y0», «YL», 0n, 0n, 0n, 0n, hx, {==}, Rs.fits.of(m, Re.Held{h, Nil{}}, 0n, 0n, c, «Y0», hx, r),
    Rs.step.same(W.count(~Unit, parts), I.one_if(Maybe.is_some(&2, U32, under)), 0n, 0n), r)))

def no.is(«MCX», hx: {I.call(m, c) == Some{«Y0»} : «MC»}) -> {L.Link.no(m, c) == «N3» : L.Link}:
  %Equal.sym(«MC», I.call(m, c), Some{«Y0»}, hx) : {L.Link.answer.if(L.Call.is_open(Maybe.default(&2, L.Call, _, L.Call.none())) && L.Answer.is_none(L.Call.answer(Maybe.default(&2, L.Call, _, L.Call.none()))), m, c, Maybe.default(&2, L.Call, _, L.Call.none()), L.Answer.local{}) == «N3» : L.Link}
  {==}

# LAW: nobody has a value for it
def no(«MCX», x: Mid(«MCV»)) -> End(l, L.Link.no(m, c), d, g, h, c, «PV»):
  match x:
    case Tuple{+s, Tuple{+r, Tuple{+hx, b}}}:
      %Equal.sym(L.Link, L.Link.no(m, c), «N3», no.is(«MCV», hx)) : End(l, _, d, g, h, c, «PV»)
      (None{}, Tuple{Tuple{no.spots(«MCV», hx, s), no.rest(«MCV», hx, r)}, Fb.born.calm(l, «N1», «N3», w, t, c, «YL», Fb.born.put(l, m, w, t, c, «Y0», «YL», b),
        Fb.calm.then(«N1», «N2», «N3», near.calm(«N1», w, Tr.Tree.del(~Unit, L.Side.near(L.Link.side(«N1», w)), c)), push.calm(«N2», w, «AWT», L.What.answer{}, c)))})

# w2 takes it
# -----------

#def R1 = L.Link.put(m, c, «YR»)
#def WS = L.Side.add_work(L.Link.side(«R1», w2), c)
#def R2 = L.Link.set(«R1», w2, «WS»)
#def R3 = L.Link.push(«R2», w2, False{}, L.What.submit{}, c)
def edit.is(«MCX», +w2: L.Who, hx: {I.call(m, c) == Some{«Y0»} : «MC»}) -> {L.Link.edit(m, c, z => L.Call.with_runs(z, L.Runs.new{w2})) == «R1» : L.Link}:
  %Equal.sym(«MC», I.call(m, c), Some{«Y0»}, hx) : {L.Link.edit.if(Maybe.is_some(&2, L.Call, _), m, c, L.Call.with_runs(Maybe.default(&2, L.Call, _, L.Call.none()), L.Runs.new{w2})) == «R1» : L.Link}
  {==}

def fit.work(s: L.Side, +c: U32, h: W.Fits.side(s)) -> W.Fits.side(L.Side.add_work(s, c)):
  match s h:
    case L.Side{_, _, _, +ws, _, _, _, _, _, _, _, _, _, _} Tuple{a, b}:
      Tuple{Ks.fit.add(~Unit, ws, c, Unit{}, a), b}

def work.kept(s: L.Side, -c: U32) -> {Re.kept(L.Side.add_work(s, c)) == Re.kept(s) : Re.Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rest.side(+l: L.Link, +w: L.Who, +s: L.Side, +h: Re.Held, ek: {Re.kept(s) == Re.kept(L.Link.side(l, w)) : Re.Kept}, f: W.Fits.side(L.Link.side(l, w)) -> W.Fits.side(s), r: Rs.Rest(l, h, 0n, 0n)) -> Rs.Rest(L.Link.set(l, w, s), h, 0n, 0n):
  match r:
    case Tuple{a, +b}:
      Rs.rest.keep(l, L.Link.set(l, w, s), h, 0n, 0n, Re.set.seen(l, w, s, ek), At.set.calls(l, w, s), Rs.fitted.set(l, w, s, f(Rs.fitted.at(l, w, b)), b), a)

def take.rest(«MCX», +w2: L.Who, +hx: {I.call(m, c) == Some{«Y0»} : «MC»}, +r: «RH») -> Rs.Rest(«R3», Re.Held{h, Nil{}}, 0n, 0n):
  Rs.rest.push(«R2», w2, False{}, L.What.submit{}, c, Re.Held{h, Nil{}}, 0n, 0n, rest.side(«R1», w2, «WS», Re.Held{h, Nil{}}, work.kept(L.Link.side(«R1», w2), c), z => fit.work(L.Link.side(«R1», w2), c, z),
    Rs.rest.put(m, Re.Held{h, Nil{}}, c, «Y0», «YR», 0n, 0n, 0n, 0n, hx, {==}, Rs.fits.of(m, Re.Held{h, Nil{}}, 0n, 0n, c, «Y0», hx, r), Rs.step.same(W.count(~Unit, parts), I.one_if(Maybe.is_some(&2, U32, under)), 0n, 0n), r)))

def take.born(«MCX», +w2: L.Who, b: Fb.Born(l, m, w, t, c, «Y0»)) -> Fb.Born(l, «R3», w, t, c, «YR»):
  Fb.born.calm(l, «R1», «R3», w, t, c, «YR», Fb.born.put(l, m, w, t, c, «Y0», «YR», b), Fb.calm.then(«R1», «R2», «R3», set.calm(«R1», w2, «WS», work.face(L.Link.side(«R1», w2), c), work.old(L.Link.side(«R1», w2), c)), push.calm(«R2», w2, False{}, L.What.submit{}, c)))

#def GO = +hw: So(Bool.not(L.Who.is_same(w, w2))), +hd: So(Bool.not(I.s.dead(m, w2))), +hm: So(Tt.so(L.Who.is_same(w2, L.Who.one{}), Bool.not(L.Link.main(m)))), +hr: So(L.Who.is_same(w2, L.Who.out{}) || (L.Who.is_same(w, L.Who.out{}) || I.s.near(m, w, c))), +hu: Ev.Every(j => So(Tt.so(I.is_at(under, j), Bool.not(I.c.stops(m, j))))), +hn: So(Bool.not(I.s.named(m, w, c)))
#def GV = hw, hd, hm, hr, hu, hn
# LAW: w2 gets it
def take(«MCX», +w2: L.Who, «GO», -other: L.Link -> L.Link, x: Mid(«MCV»)) -> End(l, L.Link.send(True{}, m, c, w2, other), d, g, h, c, «PV»):
  match x:
    case Tuple{+s, Tuple{+r, Tuple{+hx, b}}}:
      %Equal.sym(L.Link, L.Link.edit(m, c, z => L.Call.with_runs(z, L.Runs.new{w2})), «R1», edit.is(«MCV», w2, hx)) : End(l, L.Link.push(L.Link.set(_, w2, L.Side.add_work(L.Link.side(_, w2), c)), w2, False{}, L.What.submit{}, c), d, g, h, c, «PV»)
      (Some{w2}, Tuple{Tuple{Sd.send_new(m, d, g, c, node, w, t, under, root, w2, parts, away, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, hx, s, «GV»), take.rest(«MCV», w2, hx, r)}, take.born(«MCV», w2, b)})
