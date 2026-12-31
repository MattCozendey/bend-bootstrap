# What the pair does after its message
# ====================================
#
# It asks the user, or waits for its own offers, or goes on. The look at the roles changes only what they look at next.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./rest.bend as Re
import ./stops.bend as St
import ./free.bend as Fr
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt
import ./line.bend as Ln
import ./row_end.bend as Ed0
import ./message_make.bend as Me
import ./message_end.bend as Mz
import ./wake.bend as Wa
import ./near.bend as Nr
import ./out_waits.bend as Oq
import ./stuck.bend as Sk

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What the look keeps
# -------------------

# all that a role shows, but for the calls to look at
type Shown is Data:
  Shown{seen: Ts.Seen, wait: L.Wait, news: L.News, first: L.Us(), user: Maybe<&2, Ro.Say<L.Body>>, runs: Bool, is_dead: Bool}

def shown(s: L.Side) -> Shown:
  match s:
    case L.Side{view, keys, open, _, _, wait, _, _, _, user, first, news, runs, is_dead}:
      Shown{Ts.Seen{view, keys, open}, Nr.blur.wait(wait), news, first, user, runs, is_dead}

def shown.blur(s: L.Side) -> {shown(Nr.blur.side(s)) == shown(s) : Shown}:
  match s:
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, _, _}:
      {==}

def side.blur(l: L.Link, w: L.Who) -> {shown(L.Link.side(Nr.blur(l), w)) == shown(L.Link.side(l, w)) : Shown}:
  match l w:
    case L.Link{_, _, _, _, _, _, +one, _, _, _, _, _, _, _} L.Who.one{}:
      shown.blur(one)
    case L.Link{_, _, _, _, _, _, _, +two, _, _, _, _, _, _} L.Who.two{}:
      shown.blur(two)
    case L.Link{_, _, _, _, _, _, _, _, +out, _, _, _, _, _} L.Who.out{}:
      shown.blur(out)

def calls.blur(l: L.Link) -> {L.Link.calls(Nr.blur(l)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def calls.look(+l: L.Link, +m: L.Link, e: Nr.Looks(l, m)) -> {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}:
  %calls.blur(m) : {_ == L.Link.calls(l) : L.Dict(L.Call)}
  %calls.blur(l) : {L.Link.calls(Nr.blur(m)) == _ : L.Dict(L.Call)}
  Equal.cong(L.Link, L.Dict(L.Call), z => L.Link.calls(z), Nr.blur(m), Nr.blur(l), e)

def shown.look(+l: L.Link, +m: L.Link, +w: L.Who, e: Nr.Looks(l, m)) -> {shown(L.Link.side(m, w)) == shown(L.Link.side(l, w)) : Shown}:
  %side.blur(m, w) : {_ == shown(L.Link.side(l, w)) : Shown}
  %side.blur(l, w) : {shown(L.Link.side(Nr.blur(m), w)) == _ : Shown}
  Equal.cong(L.Link, Shown, z => shown(L.Link.side(z, w)), Nr.blur(m), Nr.blur(l), e)

# m shows what l shows
def Same(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, W.Sides(w => {shown(L.Link.side(m, w)) == shown(L.Link.side(l, w)) : Shown}))

def same.look(+l: L.Link, +m: L.Link, +e: Nr.Looks(l, m)) -> Same(l, m):
  Tuple{calls.look(l, m, e), W.Three{shown.look(l, m, L.Who.one{}, e), shown.look(l, m, L.Who.two{}, e), shown.look(l, m, L.Who.out{}, e)}}

def calls.eq(+l: L.Link, +m: L.Link, e: Same(l, m)) -> {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}:
  match e:
    case Tuple{a, _}:
      a

def shown.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {shown(L.Link.side(m, w)) == shown(L.Link.side(l, w)) : Shown}:
  match e:
    case Tuple{_, b}:
      Ge.side(v => {shown(L.Link.side(m, v)) == shown(L.Link.side(l, v)) : Shown}, b, w)

def Shown.seen(x: Shown) -> Ts.Seen:
  match x:
    case Shown{a, _, _, _, _, _, _}:
      a

def Shown.wait(x: Shown) -> L.Wait:
  match x:
    case Shown{_, a, _, _, _, _, _}:
      a

def Shown.news(x: Shown) -> L.News:
  match x:
    case Shown{_, _, a, _, _, _, _}:
      a

def Shown.runs(x: Shown) -> Bool:
  match x:
    case Shown{_, _, _, _, _, a, _}:
      a

def Shown.dead(x: Shown) -> Bool:
  match x:
    case Shown{_, _, _, _, _, _, a}:
      a

def heard(w: L.Wait, n: L.News, f: L.Us(), u: Maybe<&2, Ro.Say<L.Body>>) -> Bool:
  match w:
    case L.Wait.none{}:
      L.News.is_some(n)
    case L.Wait.user{}:
      Maybe.is_some(&2, Ro.Say<L.Body>, u)
    case L.Wait.named{_, _}:
      L.Us.are(f) || L.News.can_end(n, False{})
    case L.Wait.any{}:
      L.News.can_end(n, True{})

def idle(r: Bool, d: Bool) -> Bool:
  match r d:
    case False{} False{}:
      True{}
    case _ _:
      False{}

def Shown.stuck(x: Shown) -> Bool:
  match x:
    case Shown{_, w, n, f, u, r, d}:
      idle(r, d) && Bool.not(heard(w, n, f, u))

def see.seen(s: L.Side) -> {Shown.seen(shown(s)) == Ts.seen(s) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.wait(s: L.Side) -> {Shown.wait(shown(s)) == Nr.blur.wait(L.Side.wait(s)) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.news(s: L.Side) -> {Shown.news(shown(s)) == L.Side.news(s) : L.News}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.runs(s: L.Side) -> {Shown.runs(shown(s)) == L.Side.runs(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.dead(s: L.Side) -> {Shown.dead(shown(s)) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.stuck(s: L.Side) -> {Shown.stuck(shown(s)) == L.Side.is_idle(s) && Bool.not(L.Side.hears(s)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, True{}, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, True{}, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, True{}, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, True{}, _}:
      {==}

# The roles after the look
# ------------------------

def on.blur(x: L.Wait) -> {L.Wait.on(Nr.blur.wait(x)) == L.Wait.on(x) : Maybe<&2, L.Us()>}:
  match x:
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}
    case L.Wait.any{}:
      {==}
    case L.Wait.named{_, _}:
      {==}

def waiting.blur(r: Bool, x: L.Wait, y: Ro.Wait, -os: Ro.Table(Ro.Open), -l: L.Link) -> {I.is.waiting(r, Nr.blur.wait(x), y, os, l) == I.is.waiting(r, x, y, os, l) : Bool}:
  match r x y:
    case True{} L.Wait.none{} Ro.Wait.none{}:
      {==}
    case True{} L.Wait.none{} Ro.Wait.begin{}:
      {==}
    case True{} L.Wait.none{} Ro.Wait.response{}:
      {==}
    case True{} L.Wait.none{} Ro.Wait.any{_}:
      {==}
    case True{} L.Wait.user{} Ro.Wait.none{}:
      {==}
    case True{} L.Wait.user{} Ro.Wait.begin{}:
      {==}
    case True{} L.Wait.user{} Ro.Wait.response{}:
      {==}
    case True{} L.Wait.user{} Ro.Wait.any{_}:
      {==}
    case True{} L.Wait.any{} Ro.Wait.none{}:
      {==}
    case True{} L.Wait.any{} Ro.Wait.begin{}:
      {==}
    case True{} L.Wait.any{} Ro.Wait.response{}:
      {==}
    case True{} L.Wait.any{} Ro.Wait.any{_}:
      {==}
    case True{} L.Wait.named{_, _} Ro.Wait.none{}:
      {==}
    case True{} L.Wait.named{_, _} Ro.Wait.begin{}:
      {==}
    case True{} L.Wait.named{_, _} Ro.Wait.response{}:
      {==}
    case True{} L.Wait.named{_, _} Ro.Wait.any{_}:
      {==}
    case False{} L.Wait.none{} Ro.Wait.none{}:
      {==}
    case False{} L.Wait.none{} Ro.Wait.begin{}:
      {==}
    case False{} L.Wait.none{} Ro.Wait.response{}:
      {==}
    case False{} L.Wait.none{} Ro.Wait.any{_}:
      {==}
    case False{} L.Wait.user{} Ro.Wait.none{}:
      {==}
    case False{} L.Wait.user{} Ro.Wait.begin{}:
      {==}
    case False{} L.Wait.user{} Ro.Wait.response{}:
      {==}
    case False{} L.Wait.user{} Ro.Wait.any{_}:
      {==}
    case False{} L.Wait.any{} Ro.Wait.none{}:
      {==}
    case False{} L.Wait.any{} Ro.Wait.begin{}:
      {==}
    case False{} L.Wait.any{} Ro.Wait.response{}:
      {==}
    case False{} L.Wait.any{} Ro.Wait.any{_}:
      {==}
    case False{} L.Wait.named{_, _} Ro.Wait.none{}:
      {==}
    case False{} L.Wait.named{_, _} Ro.Wait.begin{}:
      {==}
    case False{} L.Wait.named{_, _} Ro.Wait.response{}:
      {==}
    case False{} L.Wait.named{_, _} Ro.Wait.any{_}:
      {==}

def runs.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {I.s.runs(m, w) == I.s.runs(l, w) : Bool}:
  %see.runs(L.Link.side(m, w)) : {_ == I.s.runs(l, w) : Bool}
  %see.runs(L.Link.side(l, w)) : {Shown.runs(shown(L.Link.side(m, w))) == _ : Bool}
  Equal.cong(Shown, Bool, z => Shown.runs(z), shown(L.Link.side(m, w)), shown(L.Link.side(l, w)), shown.eq(l, m, w, e))

def dead.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {I.s.dead(m, w) == I.s.dead(l, w) : Bool}:
  %see.dead(L.Link.side(m, w)) : {_ == I.s.dead(l, w) : Bool}
  %see.dead(L.Link.side(l, w)) : {Shown.dead(shown(L.Link.side(m, w))) == _ : Bool}
  Equal.cong(Shown, Bool, z => Shown.dead(z), shown(L.Link.side(m, w)), shown(L.Link.side(l, w)), shown.eq(l, m, w, e))

def stuck.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {Nr.Stuck(m, w) == Nr.Stuck(l, w) : Bool}:
  %see.stuck(L.Link.side(m, w)) : {_ == Nr.Stuck(l, w) : Bool}
  %see.stuck(L.Link.side(l, w)) : {Shown.stuck(shown(L.Link.side(m, w))) == _ : Bool}
  Equal.cong(Shown, Bool, z => Shown.stuck(z), shown(L.Link.side(m, w)), shown(L.Link.side(l, w)), shown.eq(l, m, w, e))

def news.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {L.Side.news(L.Link.side(m, w)) == L.Side.news(L.Link.side(l, w)) : L.News}:
  %see.news(L.Link.side(m, w)) : {_ == L.Side.news(L.Link.side(l, w)) : L.News}
  %see.news(L.Link.side(l, w)) : {Shown.news(shown(L.Link.side(m, w))) == _ : L.News}
  Equal.cong(Shown, L.News, z => Shown.news(z), shown(L.Link.side(m, w)), shown(L.Link.side(l, w)), shown.eq(l, m, w, e))

def seen.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {Ts.seen(L.Link.side(m, w)) == Ts.seen(L.Link.side(l, w)) : Ts.Seen}:
  %see.seen(L.Link.side(m, w)) : {_ == Ts.seen(L.Link.side(l, w)) : Ts.Seen}
  %see.seen(L.Link.side(l, w)) : {Shown.seen(shown(L.Link.side(m, w))) == _ : Ts.Seen}
  Equal.cong(Shown, Ts.Seen, z => Shown.seen(z), shown(L.Link.side(m, w)), shown(L.Link.side(l, w)), shown.eq(l, m, w, e))

def wait.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {Nr.blur.wait(L.Side.wait(L.Link.side(m, w))) == Nr.blur.wait(L.Side.wait(L.Link.side(l, w))) : L.Wait}:
  %see.wait(L.Link.side(m, w)) : {_ == Nr.blur.wait(L.Side.wait(L.Link.side(l, w))) : L.Wait}
  %see.wait(L.Link.side(l, w)) : {Shown.wait(shown(L.Link.side(m, w))) == _ : L.Wait}
  Equal.cong(Shown, L.Wait, z => Shown.wait(z), shown(L.Link.side(m, w)), shown(L.Link.side(l, w)), shown.eq(l, m, w, e))

def on.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {L.Wait.on(L.Side.wait(L.Link.side(m, w))) == L.Wait.on(L.Side.wait(L.Link.side(l, w))) : Maybe<&2, L.Us()>}:
  %on.blur(L.Side.wait(L.Link.side(m, w))) : {_ == L.Wait.on(L.Side.wait(L.Link.side(l, w))) : Maybe<&2, L.Us()>}
  %on.blur(L.Side.wait(L.Link.side(l, w))) : {L.Wait.on(Nr.blur.wait(L.Side.wait(L.Link.side(m, w)))) == _ : Maybe<&2, L.Us()>}
  Equal.cong(L.Wait, Maybe<&2, L.Us()>, z => L.Wait.on(z), Nr.blur.wait(L.Side.wait(L.Link.side(m, w))), Nr.blur.wait(L.Side.wait(L.Link.side(l, w))), wait.eq(l, m, w, e))

def waiting.eq(+l: L.Link, +m: L.Link, +w: L.Who, +u: Ro.Talk, +e: Same(l, m), h: So(I.is.waiting(I.s.runs(l, w), L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l))) -> So(I.is.waiting(I.s.runs(m, w), L.Side.wait(L.Link.side(m, w)), W.wait(u), W.open(u), m)):
  %Equal.sym(Bool, I.s.runs(m, w), I.s.runs(l, w), runs.eq(l, m, w, e)) : So(I.is.waiting(_, L.Side.wait(L.Link.side(m, w)), W.wait(u), W.open(u), m))
  Wt.waiting.calls(I.s.runs(l, w), L.Side.wait(L.Link.side(m, w)), W.wait(u), W.open(u), l, m, calls.eq(l, m, e),
    (%waiting.blur(I.s.runs(l, w), L.Side.wait(L.Link.side(m, w)), W.wait(u), W.open(u), l) : So(_); %Equal.sym(L.Wait, Nr.blur.wait(L.Side.wait(L.Link.side(m, w))), Nr.blur.wait(L.Side.wait(L.Link.side(l, w))), wait.eq(l, m, w, e)) : So(I.is.waiting(I.s.runs(l, w), _, W.wait(u), W.open(u), l));
      %Equal.sym(Bool, I.is.waiting(I.s.runs(l, w), Nr.blur.wait(L.Side.wait(L.Link.side(l, w))), W.wait(u), W.open(u), l), I.is.waiting(I.s.runs(l, w), L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l), waiting.blur(I.s.runs(l, w), L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l)) : So(_); h))

def unless.map(b: Bool, -G: Data, -H: Data, f: G -> H, h: W.Unless(b, G)) -> W.Unless(b, H):
  match b:
    case True{}:
      Unit{}
    case False{}:
      f(h)

def rl.map(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +e: Same(l, m), h: K.P2(Ta.Talks(l, d, w, u), So(I.is.waiting(I.s.runs(l, w), L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l)))) -> K.P2(Ta.Talks(m, d, w, u), So(I.is.waiting(I.s.runs(m, w), L.Side.wait(L.Link.side(m, w)), W.wait(u), W.open(u), m))):
  match h:
    case Tuple{a, b}:
      Tuple{Ln.talks.same(l, m, d, w, u, u, a, Ev.in(~Ed0.Tk4, ~Ed0.same.know, ~Ed0.same.goal, ~Ed0.same.each, Ed0.Tk4{u}, Unit{}), x => x, calls.eq(l, m, e), seen.eq(l, m, w, e)), waiting.eq(l, m, w, u, e, b)}

def rl.looks(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +e: Same(l, m), h: Sk.Rl(l, d, w, u)) -> Sk.Rl(m, d, w, u):
  %Equal.sym(Bool, I.s.dead(m, w), I.s.dead(l, w), dead.eq(l, m, w, e)) : W.Unless(_, K.P2(Ta.Talks(m, d, w, u), {I.is.waiting(I.s.runs(m, w), L.Side.wait(L.Link.side(m, w)), W.wait(u), W.open(u), m) == True{} : Bool}))
  unless.map(I.s.dead(l, w), K.P2(Ta.Talks(l, d, w, u), So(I.is.waiting(I.s.runs(l, w), L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l))), K.P2(Ta.Talks(m, d, w, u), So(I.is.waiting(I.s.runs(m, w), L.Side.wait(L.Link.side(m, w)), W.wait(u), W.open(u), m))), x => rl.map(l, m, d, w, u, e, x), h)

# All that is known
# -----------------

# fr: whether the outside heard all
def Al(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool) -> Data:
  K.P2(St.Fine(l, Wa.plain(d, g, sz), Nil{}, 0n, 0n), K.P2(Me.Talks(l, d, v), K.P2({Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))) == fr : Bool}, K.P2(Sk.Rl(l, d, L.Who.one{}, a), Sk.Rl(l, d, L.Who.two{}, b)))))

def al.looks(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, +e: Same(l, m), +fm: St.Fine(m, Wa.plain(d, g, sz), Nil{}, 0n, 0n), h: Al(l, d, g, sz, a, b, v, fr)) -> Al(m, d, g, sz, a, b, v, fr):
  match h:
    case Tuple{_, Tuple{+t, Tuple{n, Tuple{x, y}}}}:
      Tuple{fm, Tuple{Mz.talks.same(d, l, m, v, t, Tuple{calls.eq(l, m, e), seen.eq(l, m, L.Who.out{}, e)}),
        Tuple{(%Equal.sym(L.News, L.Side.news(L.Link.side(m, L.Who.out{})), L.Side.news(L.Link.side(l, L.Who.out{})), news.eq(l, m, L.Who.out{}, e)) : {Bool.not(L.News.is_some(_)) == fr : Bool}; n), Tuple{rl.looks(l, m, d, L.Who.one{}, a, e, x), rl.looks(l, m, d, L.Who.two{}, b, e, y)}}}}

# what the pair waits for is open, and there is something
def Good(on: Maybe<&2, L.Us()>, +v: Ro.Talk) -> Data:
  match on:
    case None{}:
      Unit
    case Some{+cs}:
      K.P2(So(Ro.Opens.have_all(cs, W.open(v))), So(Ro.List.has_one(Ro.Waits.of(cs, W.open(v)))))

def If(b: Bool, G: Data) -> Data:
  match b:
    case True{}:
      G
    case False{}:
      Unit

def Ends(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, y: L.Rest) -> Data:
  match y:
    case L.Rest{+m, +on}:
      K.P2(Nr.Looks(l, m), K.P2(Al(m, d, g, sz, a, b, v, fr), If(fr, Good(on, v))))

def of.one(cs: L.Us(), +os: Ro.Table(Ro.Open), h: So(Ro.List.has_one(Ro.Opens.names(os)))) -> So(Ro.List.has_one(Ro.Waits.of(cs, os))):
  match cs:
    case Nil{}:
      h
    case Con{_, _}:
      {==}

def good.on(x: L.Wait, +v: Ro.Talk, h: Sk.On(x, v)) -> Good(L.Wait.on(x), v):
  match x h:
    case L.Wait.none{} _:
      Unit{}
    case L.Wait.user{} _:
      Unit{}
    case L.Wait.any{} o:
      Tuple{{==}, o}
    case L.Wait.named{+cs, _} Tuple{a, o}:
      Tuple{a, of.one(cs, W.open(v), o)}

def one.names(cs: L.Us(), +os: Ro.Table(Ro.Open), a: So(Ro.Opens.have_all(cs, os)), h: So(Ro.List.has_one(Ro.Waits.of(cs, os)))) -> So(Ro.List.has_one(Ro.Opens.names(os))):
  match cs:
    case Nil{}:
      h
    case Con{+c, +r}:
      Oq.some.name(os, c, Wt.and.l(Ro.Opens.have(os, c), Ro.Opens.have_all(r, os), a))

# or any offer
def good.any(fr: Bool, +cs: L.Us(), +v: Ro.Talk, h: If(fr, Good(Some{cs}, v))) -> If(fr, Good(Some{Nil{}}, v)):
  match fr h:
    case False{} _:
      Unit{}
    case True{} Tuple{+a, b}:
      Tuple{{==}, one.names(cs, W.open(v), a, b)}

def if.of(fr: Bool, -G: Data, f: {fr == True{} : Bool} -> G) -> If(fr, G):
  match fr:
    case True{}:
      f({==})
    case False{}:
      Unit{}

def if.none(fr: Bool, +v: Ro.Talk) -> If(fr, Good(None{}, v)):
  match fr:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

# The look at one role
# --------------------

def stuck.good(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, +w: L.Who, +u: Ro.Talk, +al: Al(l, d, g, sz, a, b, v, fr), +hu: Sk.Rl(l, d, w, u), +hs: So(Nr.Stuck(l, w)), +hf: Nr.Far(l, w, L.Side.wait(L.Link.side(l, w)))) -> If(fr, Good(L.Wait.on(L.Side.wait(L.Link.side(l, w))), v)):
  match al:
    case Tuple{+fl, Tuple{+t, Tuple{+n, _}}}:
      if.of(fr, Good(L.Wait.on(L.Side.wait(L.Link.side(l, w))), v), e => good.on(L.Side.wait(L.Link.side(l, w)), v, Sk.stuck(l, d, g, w, u, v, Fr.fine.spots(l, Wa.plain(d, g, sz), Nil{}, 0n, 0n, fl), hs, hf, t, Equal.trans(Bool, Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))), fr, True{}, n, e), hu)))

def al.fine(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, al: Al(l, d, g, sz, a, b, v, fr)) -> St.Fine(l, Wa.plain(d, g, sz), Nil{}, 0n, 0n):
  match al:
    case Tuple{f, _}:
      f

def ends.pick(+z: Bool, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, +w: L.Who, +e: {Nr.Stuck(m, w) == z : Bool}, +lk: Nr.Looks(l, m), +al: Al(m, d, g, sz, a, b, v, fr), h: If(fr, Good(Bool.pick(Maybe<&2, L.Us()>, z, L.Wait.on(L.Side.wait(L.Link.side(m, w))), None{}), v))) -> Ends(l, d, g, sz, a, b, v, fr, L.Woken.rest(L.Woken{m, None{}}, w)):
  Tuple{lk, Tuple{al, (%Equal.sym(Bool, Nr.Stuck(m, w), z, e) : If(fr, Good(Bool.pick(Maybe<&2, L.Us()>, _, L.Wait.on(L.Side.wait(L.Link.side(m, w))), None{}), v)); h)}}

def woken.at(z: Bool, x: L.Woken, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, +w: L.Who, +u: Ro.Talk, +al: Al(l, d, g, sz, a, b, v, fr), +hu: Sk.Rl(l, d, w, u), +e: {Nr.Stuck(l, w) == z : Bool}, h: Nr.Then(l, d, g, sz, w, z, x)) -> Ends(l, d, g, sz, a, b, v, fr, L.Woken.rest(x, w)):
  match z x h:
    case False{} L.Woken{+m, None{}} +h1:
      %Equal.sym(L.Link, m, l, h1) : Ends(l, d, g, sz, a, b, v, fr, L.Woken.rest(L.Woken{_, None{}}, w))
      ends.pick(False{}, l, l, d, g, sz, a, b, v, fr, w, e, {==}, al, if.none(fr, v))
    case False{} L.Woken{+m, Some{+c}} +h1:
      %Equal.sym(L.Link, m, l, h1) : Ends(l, d, g, sz, a, b, v, fr, L.Woken.rest(L.Woken{_, Some{c}}, w))
      Tuple{{==}, Tuple{al, if.none(fr, v)}}
    case True{} L.Woken{+m, Some{+c}} Tuple{+k, Tuple{+fm, _}}:
      Tuple{k, Tuple{al.looks(l, m, d, g, sz, a, b, v, fr, same.look(l, m, k), fm, al), if.none(fr, v)}}
    case True{} L.Woken{+m, None{}} Tuple{+k, Tuple{+fm, +hf}}:
      ends.pick(True{}, l, m, d, g, sz, a, b, v, fr, w, Equal.trans(Bool, Nr.Stuck(m, w), Nr.Stuck(l, w), True{}, stuck.eq(l, m, w, same.look(l, m, k)), e), k, al.looks(l, m, d, g, sz, a, b, v, fr, same.look(l, m, k), fm, al),
        (%Equal.sym(Maybe<&2, L.Us()>, L.Wait.on(L.Side.wait(L.Link.side(m, w))), L.Wait.on(L.Side.wait(L.Link.side(l, w))), on.eq(l, m, w, same.look(l, m, k))) : If(fr, Good(_, v)); stuck.good(l, d, g, sz, a, b, v, fr, w, u, al, hu, e, hf)))

# LAW: the look at the role w
def woken(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, +w: L.Who, +u: Ro.Talk, +hw: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), +al: Al(l, d, g, sz, a, b, v, fr), +hu: Sk.Rl(l, d, w, u)) -> Ends(l, d, g, sz, a, b, v, fr, L.Woken.rest(L.Link.near(l, w), w)):
  woken.at(Nr.Stuck(l, w), L.Link.near(l, w), l, d, g, sz, a, b, v, fr, w, u, al, hu, {==}, Nr.near(l, d, g, sz, w, hw, al.fine(l, d, g, sz, a, b, v, fr, al)))

# The look at the pair
# --------------------

def al.one(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, al: Al(l, d, g, sz, a, b, v, fr)) -> Sk.Rl(l, d, L.Who.one{}, a):
  match al:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}:
      x

def al.two(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, al: Al(l, d, g, sz, a, b, v, fr)) -> Sk.Rl(l, d, L.Who.two{}, b):
  match al:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}:
      x

def all.ends(y: L.Rest, c: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, h: Ends(l, d, g, sz, a, b, v, fr, y)) -> Ends(l, d, g, sz, a, b, v, fr, L.Rest.all(y, c)):
  match y c h:
    case L.Rest{+m, +on} True{} k:
      k
    case L.Rest{+m, +on} False{} Tuple{k, Tuple{x, _}}:
      Tuple{k, Tuple{x, if.none(fr, v)}}

def ends.from(y: L.Rest, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, +k: Nr.Looks(l, m), h: Ends(m, d, g, sz, a, b, v, fr, y)) -> Ends(l, d, g, sz, a, b, v, fr, y):
  match y h:
    case L.Rest{+n, +on} Tuple{k2, r}:
      Tuple{Equal.trans(L.Link, Nr.blur(n), Nr.blur(m), Nr.blur(l), k2, k), r}

def or.ends(y: L.Rest, -f: L.Link -> L.Rest, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, h: Ends(l, d, g, sz, a, b, v, fr, y), nx: @+m: L.Link -> @+k: Nr.Looks(l, m) -> @+x: Al(m, d, g, sz, a, b, v, fr) -> Ends(l, d, g, sz, a, b, v, fr, f(m))) -> Ends(l, d, g, sz, a, b, v, fr, L.Rest.or(y, f)):
  match y h:
    case L.Rest{+m, Some{+cs}} Tuple{k, Tuple{x, o}}:
      Tuple{k, Tuple{x, good.any(fr, cs, v, o)}}
    case L.Rest{+m, None{}} Tuple{+k, Tuple{+x, _}}:
      nx(m)(k)(x)

def none.ends(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, +x: Al(l, d, g, sz, a, b, v, fr)) -> Ends(l, d, g, sz, a, b, v, fr, L.Rest{l, None{}}):
  Tuple{{==}, Tuple{x, if.none(fr, v)}}

# LAW: what the pair waits for
def rest(main: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +sz: Re.Held, +a: Ro.Talk, +b: Ro.Talk, +v: Ro.Talk, +fr: Bool, +is_last: Bool, +al: Al(l, d, g, sz, a, b, v, fr)) -> Ends(l, d, g, sz, a, b, v, fr, L.Link.rest(main, l, is_last)):
  match main:
    case True{}:
      all.ends(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), is_last || Bool.not(L.Link.runs(l)), l, d, g, sz, a, b, v, fr, woken(l, d, g, sz, a, b, v, fr, L.Who.one{}, a, {==}, al, al.one(l, d, g, sz, a, b, v, fr, al)))
    case False{}:
      all.ends(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})), Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{}))), l, d, g, sz, a, b, v, fr,
        or.ends(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), l, d, g, sz, a, b, v, fr, woken(l, d, g, sz, a, b, v, fr, L.Who.one{}, a, {==}, al, al.one(l, d, g, sz, a, b, v, fr, al)),
          +m => +k => +x => ends.from(L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), l, m, d, g, sz, a, b, v, fr, k, or.ends(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}, m, d, g, sz, a, b, v, fr, woken(m, d, g, sz, a, b, v, fr, L.Who.two{}, b, {==}, x, al.two(m, d, g, sz, a, b, v, fr, x)), +n => +k2 => +z => ends.from(L.Rest{n, None{}}, m, n, d, g, sz, a, b, v, fr, k2, none.ends(n, d, g, sz, a, b, v, fr, z))))))
