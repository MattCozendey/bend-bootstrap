# The message to the outside
# ==========================
#
# First the keys that nobody needs, then all that has room. What has no room is in the queues again. So the message is right, and the link is as before.

IMPORTS

#def NIL6 = «NX»
#def HZ = +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f))
#def HM = +hm: {«MAIN» == L.Link.main(R.Fix.l0(f)) : Bool}
#def SO = L.Link.side(l, L.Who.out{})
#def MB0 = St.Mid{«D», «G», Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}
#def BY = I.by(U32, Bo.Item, m, i => I.item(d, i))
#def OLDN = {Fh.old(L.Link.side(L.Line.link(x), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# All that is known between two steps. over: whether the outside is in its turn
def Sent.at(+f: R.Fix, +l: L.Link, +over: Bool, +rev: List<&2, L.Put>, +u: Ro.Talk) -> Type:
  {Mn.read(f, rev) == Some{Ro.Talk.sent(u)} : Maybe<&2, Ro.Sent>} & Nn.Right(Me.notes(rev), «R», «MAIN», «T», u) & Tk.Tokens(«R», l, «D») & K.P2(Ed0.Holds(Ot.outside(f), l, over), K.P2(Me.Talks(l, «D», u), K.P2(R.Awake(l, L.Who.out{}), {L.Side.user(«SO») == None{} : Maybe<&2, Ro.Say<L.Body>>})))

def Sent(+f: R.Fix, x: L.Line, +over: Bool) -> Type:
  match x:
    case L.Line{+l, +rev, _, o}:
      {o == True{} : Bool} & Sigma<Ro.Talk, u => Sent.at(f, l, over, rev, u)>

# A change of the side of the outside
# -----------------------------------

type Ch is Data:
  Ch{d: I.Items(), l: L.Link, m: L.Link, u: Ro.Talk, x: Me.Do}

def look(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, {Ts.seen(L.Link.side(m, L.Who.out{})) == Ts.seen(«SO») : Ts.Seen})

def same.know(q: Ch) -> Data:
  match q:
    case Ch{d, l, m, u, _}:
      K.P2(Me.Talks(l, d, u), look(l, m))

def same.goal(q: Ch, +k: U32) -> Data:
  match q:
    case Ch{+d, _, +m, +u, _}:
      {Ta.talk4(u, k) == Ta.out4(d, m, k) : Ta.Four}

def of.seen(+d: I.Items(), +cs: L.Dict(L.Call), s: Ts.Seen, +k: U32) -> Ta.Four:
  match s:
    case Ts.Seen{+v, +ks, +os}:
      Mc.out.of(d, cs, ks, v, os, k)

def seen.is(+d: I.Items(), +l: L.Link, +k: U32) -> {of.seen(d, L.Link.calls(l), Ts.seen(«SO»), k) == Ta.out4(d, l, k) : Ta.Four}:
  %Ln.seen.is(«SO») : {of.seen(d, L.Link.calls(l), _, k) == Ta.out4(d, l, k) : Ta.Four}
  {==}

def out.same(+d: I.Items(), +l: L.Link, +m: L.Link, +k: U32, h: look(l, m)) -> {Ta.out4(d, m, k) == Ta.out4(d, l, k) : Ta.Four}:
  match h:
    case Tuple{+a, +b}:
      %seen.is(d, m, k) : {_ == Ta.out4(d, l, k) : Ta.Four}
      %seen.is(d, l, k) : {of.seen(d, L.Link.calls(m), Ts.seen(L.Link.side(m, L.Who.out{})), k) == _ : Ta.Four}
      %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), a) : {of.seen(d, _, Ts.seen(L.Link.side(m, L.Who.out{})), k) == of.seen(d, L.Link.calls(l), Ts.seen(«SO»), k) : Ta.Four}
      %Equal.sym(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.out{})), Ts.seen(«SO»), b) : {of.seen(d, L.Link.calls(l), _, k) == of.seen(d, L.Link.calls(l), Ts.seen(«SO»), k) : Ta.Four}
      {==}

def same.each(+q: Ch, +h: same.know(q), +k: U32) -> same.goal(q, k):
  match q h:
    case Ch{+d, +l, +m, +u, _} Tuple{+a, +b}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.out4(d, l, k), Ta.out4(d, m, k), Me.talks.at(l, d, u, a, k), Equal.sym(Ta.Four, Ta.out4(d, m, k), Ta.out4(d, l, k), out.same(d, l, m, k, b)))

def talks.same(+d: I.Items(), +l: L.Link, +m: L.Link, +u: Ro.Talk, +h: Me.Talks(l, d, u), +b: look(l, m)) -> Me.Talks(m, d, u):
  Tuple{Ev.in(~Ch, ~same.know, ~same.goal, ~same.each, Ch{d, l, m, u, Me.Do.drop{0}}, Tuple{h, b}), Me.talks.once(l, d, u, h)}

# The keys that nobody needs
# --------------------------

type Gv is Data:
  Gv{d: I.Items(), l: L.Link, m: L.Link, u: Ro.Talk, ks: L.Us()}

def kept(+u: Ro.Talk, +ks: L.Us()) -> Ro.Sent:
  Ro.Sent{Et.gone(ks, W.sent(u)), Mc.Lent(u)}

def gave.know(q: Gv) -> Data:
  match q:
    case Gv{d, l, m, u, ks}:
      K.P2(Me.Talks(l, d, u), Ec.Gave(l, m, L.Who.out{}, ks))

def gave.goal(q: Gv, +k: U32) -> Data:
  match q:
    case Gv{+d, +l, +m, +u, +ks}:
      {Ta.out4(d, m, k) == Me.do4(Me.Do.have{kept(u, ks)}, Ta.out4(d, l, k), k) : Ta.Four}

#def DK = Tr.Tree.get(~U32, Ec.cells(l, L.Who.out{}), k)
def gave.rest(+d: I.Items(), +l: L.Link, +m: L.Link, +k: U32, +ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, +ek: {L.Side.keys(L.Link.side(m, L.Who.out{})) == L.Side.keys(«SO») : L.Dict(U32)}, +eo: {L.Side.open(L.Link.side(m, L.Who.out{})) == L.Side.open(«SO») : L.Dict(U32)}) ->
  {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), I.out.sent(d, m, k), I.out.open(d, l, k), I.out.work(d, l, k)} : Ta.Four}:
  %ec : {Ta.out4(d, m, k) == Mc.out.of(d, _, L.Side.keys(«SO»), L.Side.view(L.Link.side(m, L.Who.out{})), L.Side.open(«SO»), k) : Ta.Four}
  %ek : {Ta.out4(d, m, k) == Mc.out.of(d, L.Link.calls(m), _, L.Side.view(L.Link.side(m, L.Who.out{})), L.Side.open(«SO»), k) : Ta.Four}
  %eo : {Ta.out4(d, m, k) == Mc.out.of(d, L.Link.calls(m), L.Side.keys(L.Link.side(m, L.Who.out{})), L.Side.view(L.Link.side(m, L.Who.out{})), _, k) : Ta.Four}
  {==}

def gave.each(+q: Gv, +h: gave.know(q), +k: U32) -> gave.goal(q, k):
  match q h:
    case Gv{+d, +l, +m, +u, +ks} Tuple{+ht, Tuple{+v, Tuple{+c, _}}}:
      %Equal.sym(«MB», Ro.Table.get(~Bo.Item, Et.gone(ks, W.sent(u)), k), Tb.pick(Bo.Item, I.has(ks, k), None{}, Ro.Table.get(~Bo.Item, W.sent(u), k)), Et.gone.get(ks, W.sent(u), k)) : {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), _, I.out.open(d, l, k), I.out.work(d, l, k)} : Ta.Four}
      %Equal.sym(«MB», Ro.Table.get(~Bo.Item, W.sent(u), k), I.out.sent(d, l, k), Me.sent.at(l, d, u, ht, k)) : {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), Tb.pick(Bo.Item, I.has(ks, k), None{}, _), I.out.open(d, l, k), I.out.work(d, l, k)} : Ta.Four}
      %Rg.gone.item(I.has(ks, k), «DK», d) : {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), _, I.out.open(d, l, k), I.out.work(d, l, k)} : Ta.Four}
      %Ev.out(j => {Tr.Tree.get(~U32, Ec.cells(m, L.Who.out{}), j) == Tb.pick(U32, I.has(ks, j), None{}, Tr.Tree.get(~U32, Ec.cells(l, L.Who.out{}), j)) : «MU»}, c, k) : {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), I.by(U32, Bo.Item, _, n => I.item(d, n)), I.out.open(d, l, k), I.out.work(d, l, k)} : Ta.Four}
      gave.rest(d, l, m, k, Rg.calls.eq(l, m, L.Who.out{}, v), Rg.keys.eq(l, m, L.Who.out{}, v), Rg.open.eq(l, m, L.Who.out{}, v))

def read.evict(ks: L.Us(), +f: R.Fix) -> {Mn.read(f, L.Puts.evict(ks, Nil{})) == Some{kept(«T», ks)} : Maybe<&2, Ro.Sent>}:
  match ks:
    case Nil{}:
      Equal.cong(Ro.Sent, Maybe<&2, Ro.Sent>, z => Some{z}, Ro.Talk.sent(«T»), Ro.Sent{W.sent(«T»), Mc.Lent(«T»)}, Equal.sym(Ro.Sent, Ro.Sent{W.sent(«T»), Mc.Lent(«T»)}, Ro.Talk.sent(«T»), Mc.sent.eta(«T»)))
    case Con{+k, +r}:
      %Mc.sent.eta(«T») : {Et.reads(L.Us.retire(Con{k, r}, Nil{}), R.Fix.ns(f), R.Fix.b(f), Some{_}) == Some{kept(«T», Con{k, r})} : Maybe<&2, Ro.Sent>}
      Et.retired(Con{k, r}, Nil{}, R.Fix.ns(f), R.Fix.b(f), W.sent(«T»), Mc.Lent(«T»))

def notes.evict(ks: L.Us()) -> {Me.notes(L.Puts.evict(ks, Nil{})) == Nil{} : List<&2, Ro.Note>}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def sent.have(u: Ro.Talk, s: Ro.Sent) -> {s == Ro.Talk.sent(Me.act(Me.Do.have{s}, u)) : Ro.Sent}:
  match u s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

def once.sent(+u: Ro.Talk, h: W.Once(u)) -> Op.Once(~Bo.Item, W.sent(u)):
  match h:
    case Tuple{_, Tuple{b, _}}:
      b

#def U1 = Me.act(Me.Do.have{kept(«T», ks)}, «T»)
def evict.at(+f: R.Fix, +l: L.Link, +m: L.Link, +ks: L.Us(), -room: Nat, +e0: {R.Fix.l0(f) == l : L.Link}, hb: Bl.Blocks(m, R.mean(f)), +aw: R.Awake(l, L.Who.out{}), +ht: Me.Talks(l, «D», «T»), +us: {L.Side.user(«SO») == None{} : Maybe<&2, Ro.Say<L.Body>>},
  g: K.P2(St.Fine(m, «MB0», Nil{}, 0n, 0n), Ec.Gave(l, m, L.Who.out{}, ks)), tok: Tk.Tokens(«R», l, «D»)) -> Sent(f, L.Line{m, L.Puts.evict(ks, Nil{}), room, True{}}, False{}):
  match g:
    case Tuple{+fm, Tuple{+v, Tuple{+c, +fw}}}:
      Tuple{{==}, Tuple{«U1», Tuple{Equal.trans(Maybe<&2, Ro.Sent>, Mn.read(f, L.Puts.evict(ks, Nil{})), Some{kept(«T», ks)}, Some{Ro.Talk.sent(«U1»)}, read.evict(ks, f), Equal.cong(Ro.Sent, Maybe<&2, Ro.Sent>, z => Some{z}, kept(«T», ks), Ro.Talk.sent(«U1»), sent.have(«T», kept(«T», ks)))),
        Tuple{(%Equal.sym(List<&2, Ro.Note>, Me.notes(L.Puts.evict(ks, Nil{})), Nil{}, notes.evict(ks)) : Nn.Right(_, «R», «MAIN», «T», «U1»); Nn.right.nil(«R», «MAIN», «T», kept(«T», ks))), Tuple{Ln.tokens.calls(«R», l, m, «D», Rg.calls.eq(l, m, L.Who.out{}, v), tok),
          Tuple{(%Equal.sym(L.Link, R.Fix.l0(f), l, e0) : K.P2(St.Fine(m, «MB0», Nil{}, 0n, 0n), K.P2(Ta.Others(«D», _, m, L.Who.out{}), K.P2(Bl.Blocks(m, R.mean(f)), R.Quiet(_, m, L.Who.out{})))); Tuple{fm, Tuple{Rg.others.veil(«D», l, m, L.Who.out{}, v), Tuple{hb, Rg.quiet.veil(l, m, L.Who.out{}, v)}}}),
            Tuple{Me.talks(«D», l, m, «T», Me.Do.have{kept(«T», ks)}, ht, Ev.in(~Gv, ~gave.know, ~gave.goal, ~gave.each, Gv{«D», l, m, «T», ks}, Tuple{ht, Tuple{v, Tuple{c, fw}}}), Et.gone.once(ks, W.sent(«T»), once.sent(«T», Me.talks.once(l, «D», «T», ht)))),
              Tuple{(%Equal.sym(Bool, L.Side.is_idle(L.Link.side(m, L.Who.out{})), L.Side.is_idle(«SO»), Rg.idle.eq(l, m, L.Who.out{}, v)) : {_ == True{} : Bool}; aw), (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, L.Who.out{})), L.Side.user(«SO»), Rg.user.eq(l, m, L.Who.out{}, v)) : {_ == None{} : Maybe<&2, Ro.Say<L.Body>>}; us)}}}}}}}}

#def AF = Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{})
#def GI = Ec.given(Ec.turned(l, L.Who.out{}))
# LAW: the outside does not have these keys any longer
def evict(+f: R.Fix, +l: L.Link, +e0: {R.Fix.l0(f) == l : L.Link}, +fl: St.Fine(l, «MB0», Nil{}, 0n, 0n), hb: Bl.Blocks(«AF», R.mean(f)), +aw: R.Awake(l, L.Who.out{}), +ht: Me.Talks(l, «D», «T»), tok: Tk.Tokens(«R», l, «D»)) -> Sent(f, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}), False{}):
  %Equal.sym(L.Line, L.Evicted.line(Ec.turned(l, L.Who.out{}), L.Who.out{}, Nil{}, L.Link.cap(l), True{}), L.Line{«AF», L.Puts.evict(«GI», Nil{}), L.Link.cap(l), True{}}, Ec.line.is(Ec.turned(l, L.Who.out{}), L.Who.out{}, Nil{}, L.Link.cap(l), True{})) : Sent(f, _, False{})
  evict.at(f, l, «AF», «GI», L.Link.cap(l), e0, hb, aw, ht, Rw.heard.main(l, L.Who.out{}, «D», «G», I.X{«NIL6», None{}, I.Due{None{}, None{}}}, Fr.fine.spots(l, «MB0», Nil{}, 0n, 0n, fl)), Ec.evict(l, L.Who.out{}, «MB0», Nil{}, 0n, 0n, fl), tok)

# The queues are taken
# --------------------

def moved(+f: R.Fix, +l: L.Link) -> R.Fix:
  R.Fix{R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), l, L.Who.out{}, R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f)}

def keeps.moved(+f: R.Fix, +l: L.Link, +m: L.Link, +row: I.Row, a: Ed0.Holds(Ot.outside(f), l, False{}), b: R.Keeps(moved(f, l), m, True{}, row)) -> R.Keeps(Ot.outside(f), m, True{}, row):
  match a b:
    case Tuple{_, Tuple{o, Tuple{_, q}}} Tuple{f1, Tuple{o1, Tuple{b1, Tuple{q1, w1}}}}:
      Tuple{f1, Tuple{Ts.others.then(«D», R.Fix.l0(f), l, m, L.Who.out{}, o, o1), Tuple{b1, Tuple{R.quiet.then(R.Fix.l0(f), l, m, L.Who.out{}, q, q1), w1}}}}

def holds.blocks(+f: R.Fix, +l: L.Link, +over: Bool, k: Ed0.Holds(Ot.outside(f), l, over)) -> Bl.Blocks(l, R.mean(f)):
  match k:
    case Tuple{_, Tuple{_, Tuple{b, _}}}:
      b

#def ST = Rw.started(l, L.Who.out{})
def start.look(+l: L.Link) -> look(l, «ST»):
  Tuple{Rw.calls.is(l, L.Who.out{}), Equal.trans(Ts.Seen, Ts.seen(L.Link.side(«ST», L.Who.out{})), Ts.seen(L.Side.unheard(«SO»)), Ts.seen(«SO»), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(«ST», L.Who.out{}), L.Side.unheard(«SO»), Rw.started.side(l, L.Who.out{})), Ln.seen.unheard(«SO»))}

def gone.nil(l: L.Link) -> {L.Link.gone_too(l, Nil{}) == l : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user.none(m: Maybe<&2, Ro.Say<L.Body>>, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, h: {m == None{} : Maybe<&2, Ro.Say<L.Body>>}) -> {L.Line.user(L.Line{l, rev, room, True{}}, m) == L.Line{L.Link.gone_too(l, I.user.body(m)), rev, room, True{}} : L.Line}:
  match m:
    case None{}:
      Equal.cong(L.Link, L.Line, z => L.Line{z, rev, room, True{}}, l, L.Link.gone_too(l, Nil{}), Equal.sym(L.Link, L.Link.gone_too(l, Nil{}), l, gone.nil(l)))
    case Some{+y}:
      K.none.some(Ro.Say<L.Body>, {L.Line.user(L.Line{l, rev, room, True{}}, Some{y}) == L.Line{L.Link.gone_too(l, I.user.body(Some{y})), rev, room, True{}} : L.Line}, y, Equal.sym(Maybe<&2, Ro.Say<L.Body>>, Some{y}, None{}, h))

#def X0 = L.Line.user(L.Line{L.Link.set(l, L.Who.out{}, L.Side.unheard(«SO»)), rev, room, True{}}, L.Side.user(«SO»))
#def R0 = Rw.row0(l, L.Who.out{})
def start(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +u: Ro.Talk, h: Sent.at(f, l, False{}, rev, u)) -> Mn.Ok(f, «X0», «R0»):
  match h:
    case Tuple{e, Tuple{n, Tuple{tok, Tuple{+k, Tuple{+ht, Tuple{+aw, +us}}}}}}:
      +fl = {Ed0.holds.fine(Ot.outside(f), l, False{}, k) : St.Fine(l, «MB0», Nil{}, 0n, 0n)}
      %Equal.sym(L.Line, «X0», L.Line{«ST», rev, room, True{}}, user.none(L.Side.user(«SO»), L.Link.set(l, L.Who.out{}, L.Side.unheard(«SO»)), rev, room, us)) : Mn.Ok(f, _, «R0»)
      Tuple{{==}, Tuple{u, Tuple{e, Tuple{n, Tuple{Ln.tokens.calls(«R», l, «ST», «D», Rw.calls.is(l, L.Who.out{}), tok), Tuple{keeps.moved(f, l, «ST», «R0», k, Rw.keeps(moved(f, l), l, True{}, fl, holds.blocks(f, l, False{}, k), aw, us, {==})), talks.same(«D», l, «ST», u, ht, start.look(l))}}}}}}

# What is left goes back
# ----------------------

#def AN = I.Row{L.Who.out{}, Rw.order(a), Rw.order(s), Rw.order(c), qf}
#def MK = St.Mid{«D», «G», Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{L.Who.out{}}, I.Due{None{}, Some{«AN»}}}
def over.of(qf: L.Us()) -> Ed0.Over(qf, True{}):
  match qf:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      {==}

def keep.at(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +a: L.Queue, +s: L.Queue, +c: L.Queue, +qf: L.Us(), +e: {Fh.old(«SO») == Fh.Old{L.News.none(), None{}} : Fh.Old}, x1: Mn.Ok(f, L.Line{l, rev, room, over}, «AN»)) -> Sent(f, L.Line.keep(L.Line{l, rev, room, over}, L.Who.out{}, L.News{a, s, c}), True{}):
  match x1:
    case Tuple{ov, Tuple{+u, Tuple{eh, Tuple{hn, Tuple{tok, Tuple{Tuple{+fl, Tuple{o0, Tuple{b0, Tuple{q0, +aw}}}}, +ht}}}}}}:
      +n1 = {L.News.join(L.News{a, s, c}, L.Side.news(«SO»)) : L.News}
      +sn = {L.Side.with_news(«SO», n1) : L.Side}
      +m = {L.Link.set(l, L.Who.out{}, sn) : L.Link}
      +lf = {Ed0.Lf{l, L.Who.out{}, a, s, c, qf} : Ed0.Lf}
      +es = {Rw.side.set(l, L.Who.out{}, sn) : {L.Link.side(m, L.Who.out{}) == sn : L.Side}}
      Tuple{ov, Tuple{u, Tuple{eh, Tuple{hn, Tuple{Ln.tokens.calls(«R», l, m, «D», At.set.calls(l, L.Who.out{}, sn), tok),
        Tuple{Tuple{Tuple{Kp.keep(l, «D», «G», L.Who.out{}, n1, Rw.order(a), Rw.order(s), Rw.order(c), qf, «NIL6», Some{L.Who.out{}}, Fr.fine.spots(l, «MK», Nil{}, 0n, 0n, fl), Ev.in(~Ed0.Lf, ~Ed0.left.know, ~Ed0.left.answers.goal, ~Ed0.left.answers, lf, Tuple{e, Unit{}}), Ev.in(~Ed0.Lf, ~Ed0.left.know, ~Ed0.left.submits.goal, ~Ed0.left.submits, lf, Tuple{e, Unit{}}), Ev.in(~Ed0.Lf, ~Ed0.left.know, ~Ed0.left.cancels.goal, ~Ed0.left.cancels, lf, Tuple{e, Unit{}}), Ev.in(~Ed0.Fr2, ~Ed0.first.know, ~Ed0.first.goal, ~Ed0.first.each, Ed0.Fr2{qf, True{}, L.Who.out{}}, over.of(qf))),
              Ed0.rest.side(l, L.Who.out{}, sn, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, Ed0.news.kept(«SO», n1), z => Ed0.news.fits(«SO», n1, z), Fr.fine.rest(l, «MK», Nil{}, 0n, 0n, fl))},
            Tuple{Ts.others.then(«D», R.Fix.l0(f), l, m, L.Who.out{}, o0, Ts.others.set(«D», l, L.Who.out{}, sn)), Tuple{Bl.fewer(l, m, R.mean(f), Ed0.shapes.set(l, L.Who.out{}, sn), b0), R.quiet.then(R.Fix.l0(f), l, m, L.Who.out{}, q0, R.quiet.set(l, L.Who.out{}, sn))}}},
          Tuple{talks.same(«D», l, m, u, ht, Tuple{At.set.calls(l, L.Who.out{}, sn), Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, L.Who.out{})), Ts.seen(sn), Ts.seen(«SO»), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(m, L.Who.out{}), sn, es), Ed0.news.seen(«SO», n1))}),
            Tuple{(%Equal.sym(L.Side, L.Link.side(m, L.Who.out{}), sn, es) : {L.Side.is_idle(_) == True{} : Bool}; %Equal.sym(Bool, L.Side.is_idle(sn), L.Side.is_idle(«SO»), Ed0.news.idle(«SO», n1)) : {_ == True{} : Bool}; aw),
              (%Equal.sym(L.Side, L.Link.side(m, L.Who.out{}), sn, es) : {L.Side.user(_) == None{} : Maybe<&2, Ro.Say<L.Body>>}; %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(sn), L.Side.user(«SO»), Ed0.news.user(«SO», n1)) : {_ == None{} : Maybe<&2, Ro.Say<L.Body>>};
                %Ed0.side.old(«SO») : {_ == None{} : Maybe<&2, Ro.Say<L.Body>>}; Equal.cong(Fh.Old, Maybe<&2, Ro.Say<L.Body>>, z => Ed0.Old.user(z), Fh.old(«SO»), Fh.Old{L.News.none(), None{}}, e))}}}}}}}}

def keep(+f: R.Fix, x: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +qf: L.Us(), +e: «OLDN», x1: Mn.Ok(f, x, «AN»)) -> Sent(f, L.Line.keep(x, L.Who.out{}, L.News{a, s, c}), True{}):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      keep.at(f, l, rev, room, over, a, s, c, qf, e, x1)

# All queues
# ----------

#def EE = +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +y: Ml.Young(x0, x)
def old.then(+x0: L.Line, +x: L.Line, +z: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +y: Ml.Young(x0, x), +y2: Ml.Young(x, z)) -> {Fh.old(L.Link.side(L.Line.link(z), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}:
  Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link(z), L.Who.out{})), Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})), Fh.Old{L.News.none(), None{}}, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), L.Who.out{}, y, y2), e)

def cancels(+f: R.Fix, t: L.Taken, +x: L.Line, +a: L.Queue, +s: L.Queue, «EE», h: Ml.Taken.cancel(f, t, x, Rw.order(a), Rw.order(s), Nil{})) -> Sent(f, L.Taken.cancels(t, L.Who.out{}, a, s), True{}):
  match t h:
    case L.Taken{+z, +c} Tuple{k, +y2}:
      keep(f, z, a, s, c, Nil{}, old.then(x0, x, z, e, y, y2), k)

def answers(+f: R.Fix, t: L.Taken, +x: L.Line, +s: L.Queue, +c: L.Queue, «EE», «HZ», h: Ml.Taken.answer(f, t, x, Rw.order(s), Rw.order(c), Nil{})) -> Sent(f, L.Taken.answers(t, L.Who.out{}, s, c), True{}):
  match t h:
    case L.Taken{+z, +a} Tuple{k, +y2}:
      cancels(f, L.Line.queue.if(L.Line.is_over(z), c, z, L.What.cancel{}, L.Who.out{}), z, a, s, x0, e, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), L.Who.out{}, y, y2), Ml.queue.if.cancel(L.Line.is_over(z), c, f, z, Rw.order(a), Rw.order(s), Nil{}, k))

def submits(+f: R.Fix, t: L.Taken, +x: L.Line, +a: L.Queue, +c: L.Queue, «EE», «HZ», h: Ml.Taken.submit(f, t, x, Rw.order(a), Rw.order(c), Nil{})) -> Sent(f, L.Taken.submits(t, L.Who.out{}, a, c), True{}):
  match t h:
    case L.Taken{+z, +s} Tuple{k, +y2}:
      +b = {L.Line.is_over(z) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(z), L.Who.out{}))) : Bool}
      answers(f, L.Line.queue.if(b, a, z, L.What.answer{}, L.Who.out{}), z, s, c, x0, e, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), L.Who.out{}, y, y2), hz, Ml.queue.if.answer(b, a, f, z, Rw.order(s), Rw.order(c), Nil{}, hz, k))

def first.nil(+f: R.Fix, +x: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, «HM», «HZ», h: Ml.Went.first(f, L.Went{x, Nil{}}, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c))) -> Sent(f, L.Taken.submits(L.Line.queue(s, x, L.What.submit{}, L.Who.out{}), L.Who.out{}, a, c), True{}):
  match h:
    case Tuple{k, +y}:
      submits(f, L.Line.queue(s, x, L.What.submit{}, L.Who.out{}), x, a, c, x0, e, y, hz, Ml.queue.submit(s, f, x, Rw.order(a), Rw.order(c), Nil{}, hm, hz, k))

def first.con(+f: R.Fix, +x: L.Line, +k0: U32, +r: L.Us(), +a: L.Queue, +s: L.Queue, +c: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, h: Ml.Went.first(f, L.Went{x, Con{k0, r}}, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c))) -> Sent(f, L.Line.keep(x, L.Who.out{}, L.News{a, s, c}), True{}):
  match h:
    case Tuple{k, +y}:
      keep(f, x, a, s, c, Con{k0, List.append(&2, U32, r, Nil{})}, Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link(x), L.Who.out{})), Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})), Fh.Old{L.News.none(), None{}}, y, e), k)

def first(+f: R.Fix, g: L.Went, n: L.News, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}, «HM», «HZ», h: @+a: L.Queue -> @+s: L.Queue -> @+c: L.Queue -> {n == L.News{a, s, c} : L.News} -> Ml.Went.first(f, g, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c))) -> Sent(f, L.Went.first(g, L.Who.out{}, n), True{}):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      first.nil(f, x, a, s, c, x0, e, hm, hz, h(a)(s)(c)({==}))
    case L.Went{+x, Con{+k, +r}} L.News{+a, +s, +c}:
      first.con(f, x, k, r, a, s, c, x0, e, h(a)(s)(c)({==}))

#def QF = L.Side.first(«SO»)
def whole(+f: R.Fix, +l: L.Link, +x0: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +en: {L.Side.news(«SO») == L.News{a, s, c} : L.News}, «HZ», x1: Mn.Ok(f, x0, «R0»)) -> Ml.Went.first(f, L.Line.go(«QF», L.What.answer{}, L.Who.out{}, x0), x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c)):
  Ml.go.first(«QF», f, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c), hz, (%Equal.sym(L.Us(), List.append(&2, U32, «QF», Nil{}), «QF», K.app.nil(U32, «QF»)) : Mn.Ok(f, x0, I.Row{L.Who.out{}, Rw.order(a), Rw.order(s), Rw.order(c), _});
    %en : Mn.Ok(f, x0, I.Row{L.Who.out{}, Rw.order(I.answers(_)), Rw.order(I.submits(_)), Rw.order(I.cancels(_)), «QF»}); x1))

def user.link(m: Maybe<&2, Ro.Say<L.Body>>, l: L.Link, -rev: List<&2, L.Put>, -room: Nat) -> {L.Link.side(L.Line.link(L.Line.user(L.Line{l, rev, room, True{}}, m)), L.Who.out{}) == L.Link.side(l, L.Who.out{}) : L.Side}:
  match m:
    case Some{+u}:
      Rw.side.gone(l, L.Say.body(u), L.Who.out{})
    case None{}:
      {==}

def old.start(+l: L.Link, +rev: List<&2, L.Put>, +room: Nat) -> {Fh.old(L.Link.side(L.Line.link(«X0»), L.Who.out{})) == Fh.Old{L.News.none(), None{}} : Fh.Old}:
  Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link(«X0»), L.Who.out{})), Fh.old(L.Side.unheard(«SO»)), Fh.Old{L.News.none(), None{}}, Equal.cong(L.Side, Fh.Old, z => Fh.old(z), L.Link.side(L.Line.link(«X0»), L.Who.out{}), L.Side.unheard(«SO»),
    Equal.trans(L.Side, L.Link.side(L.Line.link(«X0»), L.Who.out{}), L.Link.side(L.Link.set(l, L.Who.out{}, L.Side.unheard(«SO»)), L.Who.out{}), L.Side.unheard(«SO»), user.link(L.Side.user(«SO»), L.Link.set(l, L.Who.out{}, L.Side.unheard(«SO»)), rev, room), Rw.side.set(l, L.Who.out{}, L.Side.unheard(«SO»)))), Ed0.old.unheard(«SO»))

# The turn of the outside is over
def calm(+f: R.Fix, x: L.Line, h: Sent(f, x, True{})) -> Sent(f, x, False{}):
  match x h:
    case L.Line{+l, _, _, _} Tuple{ov, Tuple{+u, Tuple{e, Tuple{n, Tuple{tok, Tuple{Tuple{+fl, k}, r}}}}}}:
      Tuple{ov, Tuple{u, Tuple{e, Tuple{n, Tuple{tok, Tuple{Tuple{Tuple{Oo.out_over(l, «D», «G», «NIL6», I.Due{None{}, None{}}, Fr.fine.spots(l, Ed0.mid0(Ot.outside(f), True{}), Nil{}, 0n, 0n, fl)), Fr.fine.rest(l, Ed0.mid0(Ot.outside(f), True{}), Nil{}, 0n, 0n, fl)}, k}, r}}}}}}

# LAW: the message has what has room
def line(+f: R.Fix, x: L.Line, «HM», «HZ», h: Sent(f, x, False{})) -> Sent(f, L.Link.line(L.Who.out{}, x), False{}):
  match x h:
    case L.Line{+l, +rev, +room, True{}} Tuple{_, Tuple{+u, h1}}:
      calm(f, L.Link.line(L.Who.out{}, L.Line{l, rev, room, True{}}), first(f, L.Line.go(«QF», L.What.answer{}, L.Who.out{}, «X0»), L.Side.news(«SO»), «X0», old.start(l, rev, room), hm, hz, +a => +s => +c => en => whole(f, l, «X0», a, s, c, en, hz, start(f, l, rev, room, u, h1))))
    case L.Line{+l, +rev, +room, False{}} Tuple{e, _}:
      K.ff(Sent(f, L.Link.line(L.Who.out{}, L.Line{l, rev, room, False{}}), False{}), e)

# LAW: the whole message
def message(+f: R.Fix, +l: L.Link, +e0: {R.Fix.l0(f) == l : L.Link}, +fl: St.Fine(l, «MB0», Nil{}, 0n, 0n), hb: Bl.Blocks(«AF», R.mean(f)), +aw: R.Awake(l, L.Who.out{}), +ht: Me.Talks(l, «D», «T»), «HM», «HZ», tok: Tk.Tokens(«R», l, «D»)) -> Sent(f, L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})), False{}):
  line(f, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}), hm, hz, evict(f, l, e0, fl, hb, aw, ht, tok))
