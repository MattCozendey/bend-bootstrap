# The message to the outside is right
# ===================================
#
# This is L2. The entries have a meaning, each note is right, and so is the last word. After it the link says of all talks what they say.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./traces.bend as Tc
import ./rest.bend as Re
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./waits.bend as Wt
import ./evict.bend as Ec
import ./release_run.bend as Rn
import ./rows.bend as R
import ./row_start.bend as Rw
import ./line.bend as Ln
import ./row_end.bend as Ed0
import ./row_go.bend as Rg
import ./notes.bend as Nn
import ./entries.bend as Et
import ./outside.bend as Ot
import ./message_make.bend as Me
import ./message_note.bend as Mn
import ./message_end.bend as Mz
import ./wake.bend as Wa
import ./near.bend as Nr
import ./rest_word.bend as Lt
import ./stuck.bend as Sk
import ./roles.bend as Rk
import ./left.bend as Gs
import ./words.bend as Wo
import ../../../../Session/impl.bend as Sn

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# No body goes
# ------------

def Stays(-l: L.Link, -m: L.Link) -> Data:
  {Gs.left(m) == Gs.left(l) : Gs.Left}

def stays.then(-l: L.Link, -m: L.Link, -n: L.Link, a: Stays(l, m), b: Stays(m, n)) -> Stays(l, n):
  Equal.trans(Gs.Left, Gs.left(n), Gs.left(m), Gs.left(l), b, a)

def Went.link(g: L.Went) -> L.Link:
  match g:
    case L.Went{x, _}:
      L.Line.link(x)

def Taken.link(g: L.Taken) -> L.Link:
  match g:
    case L.Taken{x, _}:
      L.Line.link(x)

def next.stays(m: Maybe<&2, L.Line>, +x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: Gs.Step(x, m, L.Who.out{}), ih: @+z: L.Line -> Stays(L.Line.link(z), Went.link(more(z)))) -> Stays(L.Line.link(x), Went.link(L.Went.next(m, x, all, more))):
  match m:
    case Some{+z}:
      stays.then(L.Line.link(x), L.Line.link(z), Went.link(more(z)), h, ih(z))
    case None{}:
      {==}

def go.stays(cs: L.Us(), +d: L.What, +w: L.Who, +x: L.Line) -> Stays(L.Line.link(x), Went.link(L.Line.go(cs, d, w, x))):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      next.stays(L.Line.one(d, w, x, c), x, Con{c, r}, y => L.Line.go(r, d, w, y), Gs.one(d, w, x, c, L.Who.out{}), +z => go.stays(r, d, w, z))

def done.stays(g: L.Went) -> Stays(Went.link(g), Taken.link(L.Went.done(g))):
  match g:
    case L.Went{_, _}:
      {==}

def late.stays(g: L.Went, +late: L.Us(), +d: L.What, +w: L.Who) -> Stays(Went.link(g), Taken.link(L.Went.late(g, late, d, w))):
  match g:
    case L.Went{+x, Nil{}}:
      stays.then(L.Line.link(x), Went.link(L.Line.go(List.reverse(&2, U32, late), d, w, x)), Taken.link(L.Went.done(L.Line.go(List.reverse(&2, U32, late), d, w, x))), go.stays(List.reverse(&2, U32, late), d, w, x), done.stays(L.Line.go(List.reverse(&2, U32, late), d, w, x)))
    case L.Went{+x, Con{_, _}}:
      {==}

def queue.stays(b: Bool, q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who) -> Stays(L.Line.link(x), Taken.link(L.Line.queue.if(b, q, x, d, w))):
  match b q:
    case True{} L.Queue{+todo, +late}:
      stays.then(L.Line.link(x), Went.link(L.Line.go(todo, d, w, x)), Taken.link(L.Went.late(L.Line.go(todo, d, w, x), late, d, w)), go.stays(todo, d, w, x), late.stays(L.Line.go(todo, d, w, x), late, d, w))
    case False{} _:
      {==}

def set.stays(l: L.Link, w: L.Who, -s: L.Side) -> Stays(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keep.stays(x: L.Line, +w: L.Who, -n: L.News) -> Stays(L.Line.link(x), L.Line.link(L.Line.keep(x, w, n))):
  match x:
    case L.Line{+l, _, _, _}:
      set.stays(l, w, L.Side.with_news(L.Link.side(l, w), L.News.join(n, L.Side.news(L.Link.side(l, w)))))

def cancels.stays(t: L.Taken, +w: L.Who, -a: L.Queue, -s: L.Queue) -> Stays(Taken.link(t), L.Line.link(L.Taken.cancels(t, w, a, s))):
  match t:
    case L.Taken{+x, +c}:
      keep.stays(x, w, L.News{a, s, c})

def answers.stays(t: L.Taken, +w: L.Who, -s: L.Queue, +c: L.Queue) -> Stays(Taken.link(t), L.Line.link(L.Taken.answers(t, w, s, c))):
  match t:
    case L.Taken{+x, +a}:
      stays.then(L.Line.link(x), Taken.link(L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w)), L.Line.link(L.Taken.cancels(L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), w, a, s)), queue.stays(L.Line.is_over(x), c, x, L.What.cancel{}, w), cancels.stays(L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), w, a, s))

def submits.stays(t: L.Taken, +w: L.Who, +a: L.Queue, +c: L.Queue) -> Stays(Taken.link(t), L.Line.link(L.Taken.submits(t, w, a, c))):
  match t:
    case L.Taken{+x, +s}:
      stays.then(L.Line.link(x), Taken.link(L.Line.queue.if(L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))), a, x, L.What.answer{}, w)), L.Line.link(L.Taken.answers(L.Line.queue.if(L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))), a, x, L.What.answer{}, w), w, s, c)), queue.stays(L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))), a, x, L.What.answer{}, w), answers.stays(L.Line.queue.if(L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))), a, x, L.What.answer{}, w), w, s, c))

def first.stays(g: L.Went, +w: L.Who, n: L.News) -> Stays(Went.link(g), L.Line.link(L.Went.first(g, w, n))):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      stays.then(L.Line.link(x), Taken.link(L.Line.queue(s, x, L.What.submit{}, w)), L.Line.link(L.Taken.submits(L.Line.queue(s, x, L.What.submit{}, w), w, a, c)), queue.stays(True{}, s, x, L.What.submit{}, w), submits.stays(L.Line.queue(s, x, L.What.submit{}, w), w, a, c))
    case L.Went{+x, Con{+p, +q}} +n1:
      keep.stays(x, w, n1)

def user.stays(m: Maybe<&2, Ro.Say<L.Body>>, x: L.Line, h: {m == None{} : Maybe<&2, Ro.Say<L.Body>>}) -> Stays(L.Line.link(x), L.Line.link(L.Line.user(x, m))):
  match m x:
    case None{} L.Line{_, _, _, _}:
      {==}
    case Some{+y} +x1:
      K.none.some(Ro.Say<L.Body>, Stays(L.Line.link(x1), L.Line.link(L.Line.user(x1, Some{y}))), y, Equal.sym(Maybe<&2, Ro.Say<L.Body>>, Some{y}, None{}, h))

def with.link(x: L.Line, -m: L.Link) -> {L.Line.link(L.Line.with_link(x, m)) == m : L.Link}:
  match x:
    case L.Line{_, _, _, _}:
      {==}

# LAW: a row without a word of the user lets no body go
def line.stays(+w: L.Who, +x: L.Line, +h: {L.Side.user(L.Link.side(L.Line.link(x), w)) == None{} : Maybe<&2, Ro.Say<L.Body>>}) -> Stays(L.Line.link(x), L.Line.link(L.Link.line(w, x))):
  stays.then(L.Line.link(x), L.Line.link(L.Line.user(L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w)))), L.Side.user(L.Link.side(L.Line.link(x), w)))), L.Line.link(L.Link.line(w, x)),
    stays.then(L.Line.link(x), L.Line.link(L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w))))), L.Line.link(L.Line.user(L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w)))), L.Side.user(L.Link.side(L.Line.link(x), w)))), (%Equal.sym(L.Link, L.Line.link(L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w))))), L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w))), with.link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w))))) : Stays(L.Line.link(x), _); set.stays(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w)))), user.stays(L.Side.user(L.Link.side(L.Line.link(x), w)), L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w)))), h)),
    stays.then(L.Line.link(L.Line.user(L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w)))), L.Side.user(L.Link.side(L.Line.link(x), w)))), Went.link(L.Line.go(L.Side.first(L.Link.side(L.Line.link(x), w)), L.What.answer{}, w, L.Line.user(L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w)))), L.Side.user(L.Link.side(L.Line.link(x), w))))), L.Line.link(L.Link.line(w, x)), go.stays(L.Side.first(L.Link.side(L.Line.link(x), w)), L.What.answer{}, w, L.Line.user(L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w)))), L.Side.user(L.Link.side(L.Line.link(x), w)))), first.stays(L.Line.go(L.Side.first(L.Link.side(L.Line.link(x), w)), L.What.answer{}, w, L.Line.user(L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w)))), L.Side.user(L.Link.side(L.Line.link(x), w)))), w, L.Side.news(L.Link.side(L.Line.link(x), w)))))

# The last word
# -------------

def Last0(x: Ro.Last, +r: Ro.Run, main: Bool, +b: L.Dict(T.Bytes()), t: Ro.Talk, next: Nn.Talks()) -> Type:
  match x:
    case Ro.Last.go{}:
      next(t)
    case Ro.Last.ask{Ro.Spot{+a, +n}}:
      Ro.Told.ask(r, main, t, Et.at(b, a, n), next)
    case Ro.Last.wait{+ts}:
      Ro.Told.wait(ts, t, next)

def Gives(r: Ro.Run, +as: List<&2, T.Bytes()>, q: T.Bytes(), ns: List<&2, Nat>) -> Data:
  match r:
    case Ro.Run{_, p, i, rs}:
      {Sn.Session.gives(p, i, List.take(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), as)), ns) == Some{Sn.Session.Trace.yield{List.append(&2, T.Bytes(), as, [q])}} : Maybe<&2, Sn.Session.Trace>}

# the request is the next one of the program
def Asks(ask: Maybe<&2, L.Body>, +r: Ro.Run, main: Bool, +b: L.Dict(T.Bytes()), +as: List<&2, T.Bytes()>) -> Type:
  match ask:
    case None{}:
      Unit
    case Some{L.Body{+n, +size}}:
      {main == True{} : Bool} & Sigma<T.Bytes(), q => Sigma<List<&2, Nat>, ns => {Et.at(b, U32.to_nat(n), size) == Some{q} : Maybe<&2, T.Bytes()>} & Gives(r, as, q, ns)>>

def with.last(t: Ro.Talk, x: Ro.Wait, as: List<&2, T.Bytes()>) -> Ro.Talk:
  match t:
    case Ro.Talk{got, sent, lent, _, open, work, rest, _}:
      Ro.Talk{got, sent, lent, x, open, work, rest, as}

# the talk after the last word
def close(ask: Maybe<&2, L.Body>, on: Maybe<&2, L.Us()>, +b: L.Dict(T.Bytes()), +t: Ro.Talk) -> Ro.Talk:
  match ask on:
    case Some{L.Body{n, size}} _:
      with.last(t, Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(t), [Maybe.default(&2, T.Bytes(), Et.at(b, U32.to_nat(n), size), Nil{})]))
    case None{} Some{cs}:
      with.last(t, Ro.Wait.any{Ro.Waits.of(cs, W.open(t))}, W.asked(t))
    case None{} None{}:
      t

def ask.right(r: Ro.Run, t: Ro.Talk, -main: Bool, -bs: Maybe<&2, T.Bytes()>, +q: T.Bytes(), +ns: List<&2, Nat>, hm: {main == True{} : Bool}, hb: {bs == Some{q} : Maybe<&2, T.Bytes()>}, hg: Gives(r, W.asked(t), q, ns), -N: Nn.Talks(), nx: N(with.last(t, Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(t), [q])))) -> Ro.Told.ask(r, main, t, bs, N):
  match r t:
    case Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      Tuple{hm, Tuple{q, Tuple{ns, Tuple{hb, Tuple{hg, nx}}}}}

def wait.right(+ts: L.Us(), t: Ro.Talk, h: So(Ro.List.has_one(Ro.Waits.of(ts, W.open(t))) && Ro.Opens.have_all(ts, W.open(t))), -N: Nn.Talks(), nx: N(with.last(t, Ro.Wait.any{Ro.Waits.of(ts, W.open(t))}, W.asked(t)))) -> Ro.Told.wait(ts, t, N):
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      Tuple{h, nx}

def last.right(ask: Maybe<&2, L.Body>, on: Maybe<&2, L.Us()>, +r: Ro.Run, +main: Bool, +b: L.Dict(T.Bytes()), +t: Ro.Talk, ha: Asks(ask, r, main, b, W.asked(t)), hg: Lt.Good(on, t), -N: Nn.Talks(), nx: N(close(ask, on, b, t))) -> Last0(L.Last.of(ask, on), r, main, b, t, N):
  match ask on ha hg:
    case Some{L.Body{+n, +size}} +o Tuple{hm, Tuple{+q, Tuple{+ns, Tuple{+hb, g}}}} _:
      ask.right(r, t, main, Et.at(b, U32.to_nat(n), size), q, ns, hm, hb, g, N, (%Equal.cong(Maybe<&2, T.Bytes()>, T.Bytes(), z => Maybe.default(&2, T.Bytes(), z, Nil{}), Et.at(b, U32.to_nat(n), size), Some{q}, hb) : N(with.last(t, Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(t), [_]))); nx))
    case None{} Some{+cs} _ Tuple{a, c}:
      wait.right(cs, t, Wt.and.in(Ro.List.has_one(Ro.Waits.of(cs, W.open(t))), Ro.Opens.have_all(cs, W.open(t)), c, a), N, nx)
    case None{} None{} _ _:
      nx

# The message
# -----------

def Told(+f: R.Fix, w: Ro.Tell, next: Nn.Talks()) -> Type:
  match w:
    case Ro.Tell{es, ns, +last}:
      Sigma<Ro.Sent, s => {Et.reads(es, R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(R.Fix.t(f))}) == Some{s} : Maybe<&2, Ro.Sent>} & Ro.Sent.next(R.Fix.t(f), s, u => Ro.Notes.are_right(ns, R.Fix.r(f), R.Fix.main(f), u, v => Last0(last, R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), v, next)))>

def under.self(t: Ro.Talk) -> {t == Nn.under(t, Ro.Talk.sent(t)) : Ro.Talk}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def sent.self(t: Ro.Talk) -> {W.sent(t) == Nn.Sent.of(Ro.Talk.sent(t)) : Ro.Blocks()}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def next.is(t: Ro.Talk, s: Ro.Sent, -N: Nn.Talks(), h: N(Nn.under(t, s))) -> Ro.Sent.next(t, s, N):
  match t s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      h

def told.at(+f: R.Fix, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +last: Ro.Last, +v: Ro.Talk, e: {Et.reads(es, R.Fix.ns(f), R.Fix.b(f), Some{Ro.Talk.sent(R.Fix.t(f))}) == Some{Ro.Talk.sent(v)} : Maybe<&2, Ro.Sent>}, h: Nn.Right(ns, R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), v), -N: Nn.Talks(), nx: Last0(last, R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), v, N)) -> Told(f, Ro.Tell{es, ns, last}, N):
  match h:
    case Tuple{_, h1}:
      Tuple{Ro.Talk.sent(v), Tuple{e, next.is(R.Fix.t(f), Ro.Talk.sent(v), u => Ro.Notes.are_right(ns, R.Fix.r(f), R.Fix.main(f), u, z => Last0(last, R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), z, N)),
        h1(Ro.Talk.sent(v))((%sent.self(v) : Nn.Grows(W.sent(v), _); Nn.grows.same(W.sent(v))))(z => Last0(last, R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), z, N))((%under.self(v) : Last0(last, R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), _, N); nx)))}}

# The talk after the last word
# ----------------------------

def with.tab(t: Ro.Talk, -x: Ro.Wait, -as: List<&2, T.Bytes()>, -k: U32) -> {Ta.talk4(with.last(t, x, as), k) == Ta.talk4(t, k) : Ta.Four}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def with.once(t: Ro.Talk, -x: Ro.Wait, -as: List<&2, T.Bytes()>, h: W.Once(t)) -> W.Once(with.last(t, x, as)):
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def close.tab(ask: Maybe<&2, L.Body>, on: Maybe<&2, L.Us()>, +b: L.Dict(T.Bytes()), +t: Ro.Talk, +k: U32) -> {Ta.talk4(close(ask, on, b, t), k) == Ta.talk4(t, k) : Ta.Four}:
  match ask on:
    case Some{L.Body{+n, +size}} _:
      with.tab(t, Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(t), [Maybe.default(&2, T.Bytes(), Et.at(b, U32.to_nat(n), size), Nil{})]), k)
    case None{} Some{+cs}:
      with.tab(t, Ro.Wait.any{Ro.Waits.of(cs, W.open(t))}, W.asked(t), k)
    case None{} None{}:
      {==}

def close.once(ask: Maybe<&2, L.Body>, on: Maybe<&2, L.Us()>, +b: L.Dict(T.Bytes()), +t: Ro.Talk, h: W.Once(t)) -> W.Once(close(ask, on, b, t)):
  match ask on:
    case Some{L.Body{+n, +size}} _:
      with.once(t, Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(t), [Maybe.default(&2, T.Bytes(), Et.at(b, U32.to_nat(n), size), Nil{})]), h)
    case None{} Some{+cs}:
      with.once(t, Ro.Wait.any{Ro.Waits.of(cs, W.open(t))}, W.asked(t), h)
    case None{} None{}:
      h

type Cl is Data:
  Cl{ask: Maybe<&2, L.Body>, on: Maybe<&2, L.Us()>, b: L.Dict(T.Bytes()), t: Ro.Talk, l: L.Link, d: I.Items()}

def close.know(q: Cl) -> Data:
  match q:
    case Cl{_, _, _, t, l, d}:
      Me.Talks(l, d, t)

def close.goal(q: Cl, +k: U32) -> Data:
  match q:
    case Cl{+ask, +on, +b, +t, +l, +d}:
      {Ta.talk4(close(ask, on, b, t), k) == Ta.out4(d, l, k) : Ta.Four}

def close.each(+q: Cl, +h: close.know(q), +k: U32) -> close.goal(q, k):
  match q:
    case Cl{+ask, +on, +b, +t, +l, +d}:
      Equal.trans(Ta.Four, Ta.talk4(close(ask, on, b, t), k), Ta.talk4(t, k), Ta.out4(d, l, k), close.tab(ask, on, b, t, k), Me.talks.at(l, d, t, h, k))

def close.talks(+ask: Maybe<&2, L.Body>, +on: Maybe<&2, L.Us()>, +b: L.Dict(T.Bytes()), +t: Ro.Talk, +l: L.Link, +d: I.Items(), +h: Me.Talks(l, d, t)) -> Me.Talks(l, d, close(ask, on, b, t)):
  Tuple{Ev.in(~Cl, ~close.know, ~close.goal, ~close.each, Cl{ask, on, b, t, l, d}, h), close.once(ask, on, b, t, Me.talks.once(l, d, t, h))}

# The link after it
# -----------------

def left.blur(l: L.Link) -> {Gs.left(Nr.blur(l)) == Gs.left(l) : Gs.Left}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def looks.stays(+l: L.Link, +m: L.Link, e: Nr.Looks(l, m)) -> Stays(l, m):
  %left.blur(m) : {_ == Gs.left(l) : Gs.Left}
  %left.blur(l) : {Gs.left(Nr.blur(m)) == _ : Gs.Left}
  Equal.cong(L.Link, Gs.Left, z => Gs.left(z), Nr.blur(m), Nr.blur(l), e)

def shapes.blur(l: L.Link) -> {L.Link.shapes(Nr.blur(l)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def looks.shapes(+l: L.Link, +m: L.Link, e: Nr.Looks(l, m)) -> {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  %shapes.blur(m) : {_ == L.Link.shapes(l) : L.Dict(L.Shape)}
  %shapes.blur(l) : {L.Link.shapes(Nr.blur(m)) == _ : L.Dict(L.Shape)}
  Equal.cong(L.Link, L.Dict(L.Shape), z => L.Link.shapes(z), Nr.blur(m), Nr.blur(l), e)

def Left.ask(x: Gs.Left) -> Maybe<&2, L.Body>:
  match x:
    case Gs.Left{_, _, _, a, _, _}:
      a

def Left.asked(x: Gs.Left) -> L.Us():
  match x:
    case Gs.Left{_, _, _, _, a, _}:
      a

def ask.see(l: L.Link) -> {Left.ask(Gs.left(l)) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def asked.see(l: L.Link) -> {Left.asked(Gs.left(l)) == I.asked(l) : L.Us()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ask.eq(+l: L.Link, +m: L.Link, e: Stays(l, m)) -> {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  %ask.see(m) : {_ == L.Link.ask(l) : Maybe<&2, L.Body>}
  %ask.see(l) : {Left.ask(Gs.left(m)) == _ : Maybe<&2, L.Body>}
  Equal.cong(Gs.Left, Maybe<&2, L.Body>, z => Left.ask(z), Gs.left(m), Gs.left(l), e)

def asked.eq(+l: L.Link, +m: L.Link, e: Stays(l, m)) -> {I.asked(m) == I.asked(l) : L.Us()}:
  %asked.see(m) : {_ == I.asked(l) : L.Us()}
  %asked.see(l) : {Left.asked(Gs.left(m)) == _ : L.Us()}
  Equal.cong(Gs.Left, L.Us(), z => Left.asked(z), Gs.left(m), Gs.left(l), e)

# the request is said
def said.left(x: Gs.Left) -> Gs.Left:
  match x:
    case Gs.Left{main, cap, slots, ask, _, gone}:
      Gs.Left{main, cap, slots, None{}, L.Body.name(ask), gone}

def left.said(m: L.Link) -> {Gs.left(L.Link.ask_said(m)) == said.left(Gs.left(m)) : Gs.Left}:
  match m:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# what is so between two messages. a and b: the talks of the roles, v: that of the outside
def After(+f: R.Fix, +l: L.Link, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk) -> Data:
  K.P2(St.Fine(l, Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n), K.P2(Me.Talks(l, R.Fix.d(f), v), K.P2(Sk.Rl(l, R.Fix.d(f), L.Who.one{}, a), K.P2(Sk.Rl(l, R.Fix.d(f), L.Who.two{}, b), Bl.Blocks(l, R.mean(f))))))

def Right.at(+f: R.Fix, +w: Ro.Tell, +l: L.Link, +a: Ro.Talk, +b: Ro.Talk, +ask: Maybe<&2, L.Body>, +was: Gs.Left, +on: Maybe<&2, L.Us()>, +v: Ro.Talk) -> Type:
  Nn.Kin(R.Fix.t(f), v) & (@-N: Nn.Talks() -> N(close(ask, on, R.Fix.b(f), v)) -> Told(f, w, N)) & Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)) & K.P2(After(f, l, a, b, close(ask, on, R.Fix.b(f), v)), {Gs.left(l) == said.left(was) : Gs.Left})

# the message is right. ask: the request. was: what the link kept
def Right(+f: R.Fix, o: L.Out, +a: Ro.Talk, +b: Ro.Talk, +ask: Maybe<&2, L.Body>, +was: Gs.Left) -> Type:
  match o:
    case L.Out{+l, +w}:
      Sigma<Maybe<&2, L.Us()>, on => Sigma<Ro.Talk, v => Right.at(f, w, l, a, b, ask, was, on, v)>>

def Ends2(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, y: L.Rest) -> Data:
  match y:
    case L.Rest{+m, +on}:
      K.P2(Nr.Looks(l, m), K.P2(Lt.Al(m, d, g, sz, a, b, v, fr), Lt.Good(on, v)))

def ends.all(y: L.Rest, fr: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, h: Lt.Ends(l, d, g, sz, a, b, v, fr, y)) -> Ends2(l, d, g, sz, a, b, v, fr, L.Rest.all(y, fr)):
  match y fr h:
    case L.Rest{+m, +on} True{} k:
      k
    case L.Rest{+m, +on} False{} Tuple{k, Tuple{x, _}}:
      Tuple{k, Tuple{x, Unit{}}}

def al.talks(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, al: Lt.Al(l, d, g, sz, a, b, v, fr)) -> Me.Talks(l, d, v):
  match al:
    case Tuple{_, Tuple{t, _}}:
      t

def after.at(+f: R.Fix, +l: L.Link, +m: L.Link, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, +on: Maybe<&2, L.Us()>, +ask: Maybe<&2, L.Body>, +hn: {I.asked(m) == Nil{} : L.Us()}, +k: Nr.Looks(l, m), +al: Lt.Al(m, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, a, b, v, fr), +hb: Bl.Blocks(l, R.mean(f))) -> After(f, L.Link.ask_said(m), a, b, close(ask, on, R.Fix.b(f), v)):
  +ak = {L.Body.name(L.Link.ask(m)) : L.Us()}
  +gn = {L.Link.gone(m) : L.Us()}
  +pl = {Wo.places(m) : List<&2, L.Who>}
  +n = {Wo.words(m, pl, None{}, ak, gn) : L.Link}
  +s = {Wo.same(m, pl, None{}, ak, gn) : Lt.Same(m, n)}
  %Equal.sym(L.Link, L.Link.ask_said(m), n, Wo.ask.is(m)) : After(f, _, a, b, close(ask, on, R.Fix.b(f), v))
  Tuple{Wo.fine(m, pl, None{}, ak, gn, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Wo.ask.moved(m, hn), Lt.al.fine(m, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, a, b, v, fr, al)),
    Tuple{Mz.talks.same(R.Fix.d(f), m, n, close(ask, on, R.Fix.b(f), v), close.talks(ask, on, R.Fix.b(f), v, m, R.Fix.d(f), al.talks(m, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, a, b, v, fr, al)), Tuple{Lt.calls.eq(m, n, s), Lt.seen.eq(m, n, L.Who.out{}, s)}),
      Tuple{Lt.rl.looks(m, n, R.Fix.d(f), L.Who.one{}, a, s, Lt.al.one(m, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, a, b, v, fr, al)), Tuple{Lt.rl.looks(m, n, R.Fix.d(f), L.Who.two{}, b, s, Lt.al.two(m, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, a, b, v, fr, al)),
        Bl.fewer(l, n, R.mean(f), R.fewer.bones(l, n, Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(n), L.Link.shapes(l), Equal.trans(L.Dict(L.Shape), L.Link.shapes(n), L.Link.shapes(m), L.Link.shapes(l), Wo.shapes.is(m, pl, None{}, ak, gn), looks.shapes(l, m, k)))), hb)}}}}

def said.calls(m: L.Link) -> {L.Link.calls(L.Link.ask_said(m)) == L.Link.calls(m) : L.Dict(L.Call)}:
  match m:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def Frame.asked(x: Nn.Frame) -> List<&2, T.Bytes()>:
  match x:
    case Nn.Frame{_, _, _, a}:
      a

def frame.asked(t: Ro.Talk) -> {Frame.asked(Nn.frame(t)) == W.asked(t) : List<&2, T.Bytes()>}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def kin.asked(-t: Ro.Talk, -v: Ro.Talk, k: Nn.Kin(t, v)) -> {Frame.asked(Nn.frame(v)) == Frame.asked(Nn.frame(t)) : List<&2, T.Bytes()>}:
  Equal.cong(Nn.Frame, List<&2, T.Bytes()>, z => Frame.asked(z), Nn.frame(v), Nn.frame(t), k)

def asks.kin(+t: Ro.Talk, +v: Ro.Talk, +k: Nn.Kin(t, v), +ask: Maybe<&2, L.Body>, +r: Ro.Run, +main: Bool, +b: L.Dict(T.Bytes()), h: Asks(ask, r, main, b, W.asked(t))) -> Asks(ask, r, main, b, W.asked(v)):
  %Equal.trans(List<&2, T.Bytes()>, W.asked(t), Frame.asked(Nn.frame(t)), W.asked(v), Equal.sym(List<&2, T.Bytes()>, Frame.asked(Nn.frame(t)), W.asked(t), frame.asked(t)), Equal.trans(List<&2, T.Bytes()>, Frame.asked(Nn.frame(t)), Frame.asked(Nn.frame(v)), W.asked(v), Equal.sym(List<&2, T.Bytes()>, Frame.asked(Nn.frame(v)), Frame.asked(Nn.frame(t)), kin.asked(t, v, k)), frame.asked(v))) : Asks(ask, r, main, b, _)
  h

def out.at(y: L.Rest, +f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, +ask: Maybe<&2, L.Body>, +ea: {L.Link.ask(l) == ask : Maybe<&2, L.Body>}, +hn: {I.asked(l) == Nil{} : L.Us()}, +hb: Bl.Blocks(l, R.mean(f)), +ki: Nn.Kin(R.Fix.t(f), v),
  h: Ends2(l, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, a, b, v, fr, y), e: {Mn.read(f, rev) == Some{Ro.Talk.sent(v)} : Maybe<&2, Ro.Sent>}, n: Nn.Right(Me.notes(rev), R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), v), tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)), hs: Asks(ask, R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), W.asked(R.Fix.t(f)))) -> Right(f, L.Said.end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), y), a, b, ask, Gs.left(l)):
  match y h:
    case L.Rest{+m, +on} Tuple{+k, Tuple{+al, +gd}}:
      +st = {looks.stays(l, m, k) : Stays(l, m)}
      +em = {Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), ask, ask.eq(l, m, st), ea) : {L.Link.ask(m) == ask : Maybe<&2, L.Body>}}
      %Me.said.eta(L.Puts.tell(rev, L.Said{Nil{}, Nil{}})) : Right(f, L.Said.end(_, L.Rest{m, on}), a, b, ask, Gs.left(l))
      %Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), ask, em) : Sigma<Maybe<&2, L.Us()>, z => Sigma<Ro.Talk, u => Right.at(f, Ro.Tell{Me.entries(rev), Me.notes(rev), L.Last.of(_, on)}, L.Link.ask_said(m), a, b, ask, Gs.left(l), z, u)>>
      Tuple{on, Tuple{v, Tuple{ki, Tuple{N => nx => told.at(f, Me.entries(rev), Me.notes(rev), L.Last.of(ask, on), v, e, n, N, last.right(ask, on, R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), v, asks.kin(R.Fix.t(f), v, ki, ask, R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), hs), gd, N, nx)),
        Tuple{Ln.tokens.calls(R.Fix.r(f), l, L.Link.ask_said(m), R.Fix.d(f), Equal.trans(L.Dict(L.Call), L.Link.calls(L.Link.ask_said(m)), L.Link.calls(m), L.Link.calls(l), said.calls(m), Lt.calls.look(l, m, k)), tok),
          Tuple{after.at(f, l, m, a, b, v, fr, on, ask, Equal.trans(L.Us(), I.asked(m), I.asked(l), Nil{}, asked.eq(l, m, st), hn), k, al, hb), Equal.trans(Gs.Left, Gs.left(L.Link.ask_said(m)), said.left(Gs.left(m)), said.left(Gs.left(l)), left.said(m), Equal.cong(Gs.Left, Gs.Left, z => said.left(z), Gs.left(m), Gs.left(l), st))}}}}}}

def holds.parts(+f: R.Fix, +l: L.Link, k: Ed0.Holds(Ot.outside(f), l, False{})) -> K.P2(Ta.Others(R.Fix.d(f), R.Fix.l0(f), l, L.Who.out{}), R.Quiet(R.Fix.l0(f), l, L.Who.out{})):
  match k:
    case Tuple{_, Tuple{o, Tuple{_, q}}}:
      Tuple{o, q}

# LAW: what stands in the message, and the last word
def out(+f: R.Fix, x: L.Line, +is_last: Bool, +a: Ro.Talk, +b: Ro.Talk, +ask: Maybe<&2, L.Body>, +ha: Sk.Rl(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), +hb: Sk.Rl(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b), +ea: {L.Link.ask(L.Line.link(x)) == ask : Maybe<&2, L.Body>}, +hn: {I.asked(L.Line.link(x)) == Nil{} : L.Us()}, h: Mz.Sent(f, x, False{}), hs: Asks(ask, R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), W.asked(R.Fix.t(f)))) -> Right(f, L.Line.out(x, is_last), a, b, ask, Gs.left(L.Line.link(x))):
  match x h:
    case L.Line{+l, +rev, _, _} Tuple{_, Tuple{+v, Tuple{e, Tuple{Tuple{+ki, n}, Tuple{tok, Tuple{+k, Tuple{+ht, _}}}}}}}:
      +fl = {Ed0.holds.fine(Ot.outside(f), l, False{}, k) : St.Fine(l, Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n)}
      +sp = {Fr.fine.spots(l, Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n, fl) : W.Spots(y => I.Local(l, R.Fix.d(f), R.Fix.g(f), I.X.none(), y))}
      +o = {K.p2.fst(Ta.Others(R.Fix.d(f), R.Fix.l0(f), l, L.Who.out{}), R.Quiet(R.Fix.l0(f), l, L.Who.out{}), holds.parts(f, l, k)) : Ta.Others(R.Fix.d(f), R.Fix.l0(f), l, L.Who.out{})}
      +q = {K.p2.snd(Ta.Others(R.Fix.d(f), R.Fix.l0(f), l, L.Who.out{}), R.Quiet(R.Fix.l0(f), l, L.Who.out{}), holds.parts(f, l, k)) : R.Quiet(R.Fix.l0(f), l, L.Who.out{})}
      +al = {Tuple{fl, Tuple{ht, Tuple{{==}, Tuple{Rk.role(R.Fix.l0(f), l, R.Fix.d(f), R.Fix.g(f), L.Who.out{}, L.Who.one{}, a, Unit{}, {==}, q, o, sp, ha), Rk.role(R.Fix.l0(f), l, R.Fix.d(f), R.Fix.g(f), L.Who.out{}, L.Who.two{}, b, Unit{}, {==}, q, o, sp, hb)}}}} : Lt.Al(l, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, a, b, v, Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))))}
      out.at(L.Rest.all(L.Link.rest(L.Link.main(l), l, is_last), Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{}))))), f, l, rev, a, b, v, Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))), ask, ea, hn, Mz.holds.blocks(f, l, False{}, k), ki, ends.all(L.Link.rest(L.Link.main(l), l, is_last), Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))), l, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, a, b, v, Lt.rest(L.Link.main(l), l, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, a, b, v, Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))), is_last, al)), e, Tuple{ki, n}, tok, hs)

# All of it
# ---------

def Hush.ask(h: Rn.Hush) -> Maybe<&2, L.Body>:
  match h:
    case Rn.Hush{_, _, _, _, _, _, _, _, _, a, _}:
      a

def Hush.asked(h: Rn.Hush) -> L.Us():
  match h:
    case Rn.Hush{_, _, _, _, _, _, _, _, _, _, a}:
      a

def veil.ask(l: L.Link) -> {Hush.ask(Ec.veil(Rn.hush(l), L.Who.out{})) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def veil.asked(l: L.Link) -> {Hush.asked(Ec.veil(Rn.hush(l), L.Who.out{})) == I.asked(l) : L.Us()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ask.veil(+l: L.Link, +m: L.Link, e: Rg.Veiled(l, m, L.Who.out{})) -> {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  %veil.ask(m) : {_ == L.Link.ask(l) : Maybe<&2, L.Body>}
  %veil.ask(l) : {Hush.ask(Ec.veil(Rn.hush(m), L.Who.out{})) == _ : Maybe<&2, L.Body>}
  Equal.cong(Rn.Hush, Maybe<&2, L.Body>, z => Hush.ask(z), Ec.veil(Rn.hush(m), L.Who.out{}), Ec.veil(Rn.hush(l), L.Who.out{}), e)

def asked.veil(+l: L.Link, +m: L.Link, e: Rg.Veiled(l, m, L.Who.out{})) -> {I.asked(m) == I.asked(l) : L.Us()}:
  %veil.asked(m) : {_ == I.asked(l) : L.Us()}
  %veil.asked(l) : {Hush.asked(Ec.veil(Rn.hush(m), L.Who.out{})) == _ : L.Us()}
  Equal.cong(Rn.Hush, L.Us(), z => Hush.asked(z), Ec.veil(Rn.hush(m), L.Who.out{}), Ec.veil(Rn.hush(l), L.Who.out{}), e)

def evict.link(+l: L.Link) -> {L.Line.link(L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})) == Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}) : L.Link}:
  Equal.cong(L.Line, L.Link, z => L.Line.link(z), L.Evicted.line(Ec.turned(l, L.Who.out{}), L.Who.out{}, Nil{}, L.Link.cap(l), True{}), L.Line{Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Puts.evict(Ec.given(Ec.turned(l, L.Who.out{})), Nil{}), L.Link.cap(l), True{}}, Ec.line.is(Ec.turned(l, L.Who.out{}), L.Who.out{}, Nil{}, L.Link.cap(l), True{}))

def gave.veil(-l: L.Link, -m: L.Link, -ks: L.Us(), g: Ec.Gave(l, m, L.Who.out{}, ks)) -> Rg.Veiled(l, m, L.Who.out{}):
  match g:
    case Tuple{v, _}:
      v

def second(-A: Data, -B: Data, h: K.P2(A, B)) -> B:
  match h:
    case Tuple{_, b}:
      b

# no body goes after the keys that nobody needs
def stays(+l: L.Link, +v: Rg.Veiled(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Who.out{}), +us: {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}) -> Stays(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})))):
  %evict.link(l) : Stays(_, L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}))))
  line.stays(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}), (%Equal.sym(L.Link, L.Line.link(L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})), Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), evict.link(l)) : {L.Side.user(L.Link.side(_, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}; Equal.trans(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Who.out{})), L.Side.user(L.Link.side(l, L.Who.out{})), None{}, Rg.user.eq(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Who.out{}, v), us)))

# LAW: the message to the outside is right
def message(+f: R.Fix, +l: L.Link, +is_last: Bool, +a: Ro.Talk, +b: Ro.Talk, +e0: {R.Fix.l0(f) == l : L.Link}, +fl: St.Fine(l, Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n), hb: Bl.Blocks(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), R.mean(f)), +aw: R.Awake(l, L.Who.out{}), +ht: Me.Talks(l, R.Fix.d(f), R.Fix.t(f)), +hm: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f)),
  +ra: Sk.Rl(l, R.Fix.d(f), L.Who.one{}, a), +rb: Sk.Rl(l, R.Fix.d(f), L.Who.two{}, b), +hn: {I.asked(l) == Nil{} : L.Us()}, tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)), hs: Asks(L.Link.ask(l), R.Fix.r(f), R.Fix.main(f), R.Fix.b(f), W.asked(R.Fix.t(f)))) -> Right(f, L.Link.out_of(l, is_last), a, b, L.Link.ask(l), Gs.left(L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}))))):
  +us = {Rw.heard.main(l, L.Who.out{}, R.Fix.d(f), R.Fix.g(f), I.X.none(), Fr.fine.spots(l, Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n, fl)) : {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}}
  +v = {gave.veil(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), Ec.given(Ec.turned(l, L.Who.out{})), second(St.Fine(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n), Ec.Gave(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Who.out{}, Ec.given(Ec.turned(l, L.Who.out{}))), Ec.evict(l, L.Who.out{}, Wa.plain(R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}), Nil{}, 0n, 0n, fl))) : Rg.Veiled(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Who.out{})}
  +st = {stays(l, v, us) : Stays(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}))))}
  out(f, L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})), is_last, a, b, L.Link.ask(l), (%Equal.sym(L.Link, R.Fix.l0(f), l, e0) : Sk.Rl(_, R.Fix.d(f), L.Who.one{}, a); ra), (%Equal.sym(L.Link, R.Fix.l0(f), l, e0) : Sk.Rl(_, R.Fix.d(f), L.Who.two{}, b); rb),
    Equal.trans(Maybe<&2, L.Body>, L.Link.ask(L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})))), L.Link.ask(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{})), L.Link.ask(l), ask.eq(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}))), st), ask.veil(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), v)), Equal.trans(L.Us(), I.asked(L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})))), I.asked(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{})), Nil{}, asked.eq(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), L.Line.link(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}))), st), Equal.trans(L.Us(), I.asked(Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{})), I.asked(l), Nil{}, asked.veil(l, Ec.after(Ec.turned(l, L.Who.out{}), L.Who.out{}), v), hn)),
    Mz.message(f, l, e0, fl, hb, aw, ht, hm, hz, tok), hs)
