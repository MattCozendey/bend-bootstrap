# The marks through all that a role or the outside says, and the wake of a take
# =============================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./marks.bend as Ma
import ./marks_end.bend as Me
import ./marks_new.bend as Mn
import ./marks_call.bend as Mc
import ./marks_row.bend as Mr
import ./looks.bend as Lk
import ./looks_row.bend as Lr
import ./due_told.bend as Dt
import ./hits.bend as Hi
import ./goes.bend as G

def notes(ns: List<&2, Ro.Note>, +v: L.Who, +w: L.Who, +l: L.Link, +h: Ma.Marks(v, l), f: Dt.Frees(ns, w, l)) -> Ma.Marks(v, L.Link.notes(ns, w, l)):
  match ns f:
    case Nil{} _:
      h
    case Con{+n, +rest} Tuple{a, b}:
      notes(rest, v, w, L.Link.note(n, w, l), Mc.note(n, v, w, l, h, a), b)

# LAW: all that a role says in a step
def told(+v: L.Who, +l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>, h: Ma.Marks(v, l), f: Dt.Frees(ns, w, L.Link.parts(ps, w, l))) -> Ma.Marks(v, L.Link.told(l, w, ps, ns, x, q)):
  +m = {L.Link.parts(ps, w, l) : L.Link}
  Mn.last(x, v, w, L.Link.notes(ns, w, m), q, notes(ns, v, w, m, Mn.parts(ps, v, w, l, h), f))

# a call of the outside gets a free number (Supplies of whole.bend)
def Free.say(s: Ro.Say<L.Body>, l: L.Link) -> Data:
  match s:
    case Ro.Say.submit{_, Ro.Handle{_, ss}}:
      Mc.Free(L.Link.blocks(ss, L.Who.out{}, l))
    case _:
      Unit

def Free.says(ss: List<&2, Ro.Say<L.Body>>, +l: L.Link) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{+s, rest}:
      K.P2(Free.say(s, l), Free.says(rest, L.Link.say(s, l)))

def say(s: Ro.Say<L.Body>, +v: L.Who, +l: L.Link, h: Ma.Marks(v, l), f: Free.say(s, l)) -> Ma.Marks(v, L.Link.say(s, l)):
  match s:
    case Ro.Say.begin{+i}:
      Mn.user(v, l, Ro.Say.begin{i}, h)
    case Ro.Say.response{+r}:
      Mn.user(v, l, Ro.Say.response{r}, h)
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}}:
      Mc.submit(v, L.Link.blocks(ss, L.Who.out{}, l), t, root, Mn.blocks(ss, v, L.Who.out{}, l, h), f)
    case Ro.Say.cancel{+t}:
      Mn.drop(L.Link.by_ticket(l, L.Who.out{}, t), v, l, h)
    case Ro.Say.local{+c}:
      Me.ended(v, l, c, L.Answer.local{}, h)
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      +m = {L.Link.blocks(ss, L.Who.out{}, l) : L.Link}
      Me.ended(v, m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}, Mn.blocks(ss, v, L.Who.out{}, l, h))
    case Ro.Say.evict{+cells}:
      Mn.unkeys(cells, v, L.Who.out{}, l, h)
    case Ro.Say.welcome{_}:
      h

# LAW: all that the outside says
def says(ss: List<&2, Ro.Say<L.Body>>, +v: L.Who, +l: L.Link, h: Ma.Marks(v, l), f: Free.says(ss, l)) -> Ma.Marks(v, L.Link.says(ss, l)):
  match ss f:
    case Nil{} _:
      h
    case Con{+s, +rest} Tuple{a, b}:
      says(rest, v, L.Link.say(s, l), say(s, v, l, h, a), b)

# The wake of a take
# ------------------

# a wake is for an offer that one of the two roles waits for
def Woke(x: L.Acting) -> Data:
  match x:
    case L.Acting{+m, L.Act.wake{+c}}:
      G.Alt<Hi.Awaits(L.Who.one{}, m, c), Hi.Awaits(L.Who.two{}, m, c)>
    case L.Acting{_, L.Act.take{_}}:
      Unit
    case L.Acting{_, L.Act.idle{}}:
      Unit

def Both(-l: L.Link) -> Data:
  K.P2(K.P2(Ma.Marks(L.Who.one{}, l), Ma.Marks(L.Who.two{}, l)), K.P2(Lk.Looks(L.Who.one{}, l), Lk.Looks(L.Who.two{}, l)))

def role(-m: L.Link, +c: U32, w: L.Who, g: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, h: Hi.Awaits(w, m, c)) -> G.Alt<Hi.Awaits(L.Who.one{}, m, c), Hi.Awaits(L.Who.two{}, m, c)>:
  match w:
    case L.Who.one{}:
      G.Alt.l{h}
    case L.Who.two{}:
      G.Alt.r{h}
    case L.Who.out{}:
      K.ft(G.Alt<Hi.Awaits(L.Who.one{}, m, c), Hi.Awaits(L.Who.two{}, m, c)>, g)

def woken(x: L.Woken, +w: L.Who, -next: L.Link -> L.Acting, a: Both(G.Woken.link(x)), b: Hi.Hit(x, w), g: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, ih: @+m: L.Link -> Both(m) -> Woke(next(m))) -> Woke(L.Woken.act(x, next)):
  match x:
    case L.Woken{+m, Some{+c}}:
      role(m, c, w, g, b)
    case L.Woken{+m, None{}}:
      ih(m)(a)

def looked(+l: L.Link, +w: L.Who, h: Both(l)) -> Both(G.Woken.link(L.Link.near(l, w))):
  match h:
    case Tuple{Tuple{a, b}, Tuple{c, d}}:
      Tuple{Tuple{Mr.looked(L.Who.one{}, l, w, a), Mr.looked(L.Who.two{}, l, w, b)}, Tuple{Lr.looked(L.Who.one{}, l, w, c), Lr.looked(L.Who.two{}, l, w, d)}}

def hits(w: L.Who, +l: L.Link, h: Both(l), g: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}) -> Hi.Hit(L.Link.near(l, w), w):
  match w h:
    case L.Who.one{} Tuple{Tuple{a, _}, Tuple{c, _}}:
      Hi.hit(L.Who.one{}, l)(a)(c)
    case L.Who.two{} Tuple{Tuple{_, b}, Tuple{_, d}}:
      Hi.hit(L.Who.two{}, l)(b)(d)
    case L.Who.out{} _:
      K.ft(Hi.Hit(L.Link.near(l, L.Who.out{}), L.Who.out{}), g)

def runs(b: Bool, +l: L.Link, +w: L.Who, -next: L.Link -> L.Acting, +h: Both(l), +g: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, ih: @+m: L.Link -> Both(m) -> Woke(next(m))) -> Woke(L.Runs.act(b, l, w, next)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      woken(L.Link.near(l, w), w, next, looked(l, w, h), hits(w, l, h, g), g, ih)

# LAW
def act(+l: L.Link, +w: L.Who, h: Both(l), g: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}) -> Woke(L.Link.act(l, w)):
  runs(L.Side.runs(L.Link.side(l, w)), l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), h, g,
    +m => i => runs(L.Side.runs(L.Link.side(m, L.Who.other(w))), m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, i, Dt.other.role(w), +k => j => Unit{}))
