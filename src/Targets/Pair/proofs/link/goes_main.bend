# The start of main
# =================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./goes.bend as G
import ./goes_row.bend as R
import ./goes_start.bend as S

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# A row that ends the wait starts main
# ------------------------------------

def runs.of(s: L.Side) -> So(L.Side.runs(L.Side.with_runs(s, True{}))):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def one.set(l: L.Link, -s: L.Side) -> {G.one(L.Link.set(l, L.Who.one{}, s)) == s : L.Side}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def start.runs(y: L.Line) -> So(L.Side.runs(G.one(G.Launch.link(L.Line.start.if(True{}, y, L.Who.one{}))))):
  match y:
    case L.Line{+l, _, _, _}:
      %Equal.sym(L.Side, G.one(L.Link.set(l, L.Who.one{}, L.Side.with_runs(G.one(l), True{}))), L.Side.with_runs(G.one(l), True{}), one.set(l, L.Side.with_runs(G.one(l), True{}))) : So(L.Side.runs(_))
      runs.of(G.one(l))

def over.runs(+y: L.Line, h: So(L.Line.is_over(y))) -> So(L.Side.runs(G.one(G.Launch.link(L.Line.start(y, L.Who.one{}))))):
  %Equal.sym(Bool, L.Line.is_over(y), True{}, h) : So(L.Side.runs(G.one(G.Launch.link(L.Line.start.if(_, L.Line.last(_, y, L.Who.one{}), L.Who.one{})))))
  start.runs(L.Line.last(True{}, y, L.Who.one{}))

# A row that does not leaves nothing that could
# ---------------------------------------------

def left(s: L.Side, n: L.News) -> L.Side:
  L.Side.with_news(L.Side.unheard(s), L.News.join(n, L.News.none()))

def left.idle(s: L.Side, -n: L.News, h: So(L.Side.is_idle(s))) -> So(L.Side.is_idle(left(s, n))):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +b1, +b2, +b3, True{}, +d}:
      K.ff(So(L.Side.is_idle(left(L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, True{}, d}, n))), h)
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +b1, +b2, +b3, False{}, True{}}:
      K.ff(So(L.Side.is_idle(left(L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, False{}, True{}}, n))), h)

def left.wait(s: L.Side, -n: L.News) -> {L.Side.wait(s) == L.Side.wait(left(s, n)) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rest(q: L.Queue, h: So(Bool.not(L.Queue.is_some(q)))) -> So(Bool.not((True{} && L.Queue.is_some(L.Queue.join(q, L.Queue.none()))) || False{})):
  match q:
    case L.Queue{Nil{}, Nil{}}:
      {==}
    case L.Queue{Nil{}, Con{+c, +r}}:
      K.ff(So(Bool.not((True{} && L.Queue.is_some(L.Queue.join(L.Queue{Nil{}, Con{c, r}}, L.Queue.none()))) || False{})), h)
    case L.Queue{Con{+c, +r}, +t}:
      K.ff(So(Bool.not((True{} && L.Queue.is_some(L.Queue.join(L.Queue{Con{c, r}, t}, L.Queue.none()))) || False{})), h)

def left.hears(s: L.Side, +a: L.Queue, +c: L.Queue, g: So(Bool.not(L.Wait.is_none(L.Side.wait(s)))), h: So(Tt.so(L.Wait.is_any(L.Side.wait(s)), Bool.not(L.Queue.is_some(a))))) -> So(Bool.not(L.Side.hears(left(s, L.News{a, S.none(), c})))):
  match s:
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, _, _}:
      rest(a, h)
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.none{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(Bool.not(L.Side.hears(left(L.Side{a1, a2, a3, a4, a5, L.Wait.none{}, a7, a8, a9, b1, b2, b3, b4, b5}, L.News{a, S.none(), c})))), g)

def stuck.of(+l: L.Link, -s: L.Side, e: {G.one(l) == s : L.Side}, h: K.P2(So(L.Side.is_idle(s)), K.P2(So(Bool.not(L.Side.hears(s))), So(Bool.not(L.Wait.is_none(L.Side.wait(s))))))) -> G.Stuck(l):
  %Equal.sym(L.Side, G.one(l), s, e) : K.P2(So(L.Side.is_idle(_)), K.P2(So(Bool.not(L.Side.hears(_))), So(Bool.not(L.Wait.is_none(L.Side.wait(_))))))
  h

def quieted(+l: L.Link) -> L.Link:
  L.Link.set(l, L.Who.one{}, L.Side.unheard(G.one(l)))

def one.quieted(l: L.Link, -n: L.News, -cap: Nat, -b: Bool) -> {G.one(L.Line.link(L.Line.keep(L.Line{quieted(l), Nil{}, cap, b}, L.Who.one{}, n))) == left(G.one(l), n) : L.Side}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}

def kept.link(x: L.Line, -w: L.Who, -n: L.News, h: No(L.Line.is_over(x))) -> {L.Line.link(L.Line.keep(x, w, n)) == G.Launch.link(L.Line.start(L.Line.keep(x, w, n), L.Who.one{})) : L.Link}:
  match x:
    case L.Line{_, _, _, False{}}:
      {==}
    case L.Line{+l, +r, +m, True{}}:
      K.ft({L.Line.link(L.Line.keep(L.Line{l, r, m, True{}}, w, n)) == G.Launch.link(L.Line.start(L.Line.keep(L.Line{l, r, m, True{}}, w, n), L.Who.one{})) : L.Link}, h)

# Both ways
# ---------

def Goes(-m: L.Link) -> Data:
  G.Alt<So(L.Side.runs(G.one(m))), G.Stuck(m)>

def from.row(+l: L.Link, +cap: Nat, +c: L.Queue, +y: L.Line, +hi: So(L.Side.is_idle(G.one(l))), +hn: So(Bool.not(L.Wait.is_none(L.Side.wait(G.one(l))))), a: S.Ended(L.Line{quieted(l), Nil{}, cap, False{}}, L.Who.one{}, L.Wait.is_any(L.Side.wait(G.one(l))), c, y)) ->
  Goes(G.Launch.link(L.Line.start(y, L.Who.one{}))):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{over.runs(y, h)}
    case G.Alt.r{Tuple{+a, Tuple{e, +h}}}:
      +x = {L.Line{quieted(l), Nil{}, cap, False{}} : L.Line}
      +n = {L.News{a, S.none(), c} : L.News}
      +s = {left(G.one(l), n) : L.Side}
      %Equal.sym(L.Line, y, L.Line.keep(x, L.Who.one{}, n), e) : Goes(G.Launch.link(L.Line.start(_, L.Who.one{})))
      %kept.link(x, L.Who.one{}, n, {==}) : Goes(_)
      G.Alt.r{stuck.of(L.Line.link(L.Line.keep(x, L.Who.one{}, n)), s, one.quieted(l, n, cap, False{}),
        Tuple{left.idle(G.one(l), n, hi), Tuple{left.hears(G.one(l), a, c, hn, h), (%left.wait(G.one(l), n) : So(Bool.not(L.Wait.is_none(_))); hn)}})}

# What main waits for
# -------------------

type Two is Data:
  Two{c: U32, r: L.Us(), s: L.Side}

# each number in r is awaited
def Each(+r: L.Us(), -s: L.Side) -> Data:
  Ev.Every(k => So(Tt.so(I.has(r, k), L.Dict.has(~Unit, L.Side.awaits(s), k))))

def tail.know(q: Two) -> Data:
  match q:
    case Two{+c, +r, s}:
      Each(Con{c, r}, s)

def tail.goal(q: Two, +k: U32) -> Data:
  match q:
    case Two{_, +r, s}:
      So(Tt.so(I.has(r, k), L.Dict.has(~Unit, L.Side.awaits(s), k)))

def tail.so(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a || b, c))) -> So(Tt.so(b, c)):
  match a b:
    case True{} True{}:
      h
    case False{} True{}:
      h
    case True{} False{}:
      {==}
    case False{} False{}:
      {==}

def tail.each(+q: Two, +h: tail.know(q), +k: U32) -> tail.goal(q, k):
  match q:
    case Two{+c, +r, +s}:
      tail.so(U32.is_eq(c, k), I.has(r, k), L.Dict.has(~Unit, L.Side.awaits(s), k), Ev.out(j => So(Tt.so(I.has(Con{c, r}, j), L.Dict.has(~Unit, L.Side.awaits(s), j))), h, k))

def or.true(b: Bool, -c: Bool, h: So(Tt.so(True{} || b, c))) -> So(c):
  match b:
    case True{}:
      h
    case False{}:
      h

def head.so(a: Bool, b: Bool, -c: Bool, e: So(a), h: So(Tt.so(a || b, c))) -> So(c):
  match a:
    case True{}:
      or.true(b, c, h)
    case False{}:
      K.ff(So(c), e)

def awaited(s: L.Side, -k: U32) -> {L.Dict.has(~Unit, L.Side.awaits(s), k) == L.Dict.has(~Unit, L.Side.awaits(L.Side.unheard(s)), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ends(cs: L.Us(), +s: L.Side, +h: Each(cs, s)) -> S.Ends(cs, L.Side.unheard(s)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+c, +r}:
      Tuple{S.ends.awaits(L.Side.unheard(s), c, (%awaited(s, c) : So(_); head.so(U32.is_eq(c, c), I.has(r, c), L.Dict.has(~Unit, L.Side.awaits(s), c), At.eq.refl(c), Ev.out(j => So(Tt.so(I.has(Con{c, r}, j), L.Dict.has(~Unit, L.Side.awaits(s), j))), h, c)))),
        ends(r, s, Ev.in(~Two, ~tail.know, ~tail.goal, ~tail.each, Two{c, r, s}, h))}

# The row of main
# ---------------

def quiet.any(s: L.Side) -> {L.Wait.is_any(L.Side.wait(L.Side.unheard(s))) == L.Wait.is_any(L.Side.wait(s)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

type Ln is Data:
  Ln{l: L.Link}

def new.know(q: Ln) -> Data:
  match q:
    case Ln{l}:
      S.NoNew(l, L.Who.one{})

def new.goal(q: Ln, +c: U32) -> Data:
  match q:
    case Ln{+l}:
      So(Bool.not(I.c.new(quieted(l), c, L.Who.one{})))

def new.each(+q: Ln, +h: new.know(q), +c: U32) -> new.goal(q, c):
  match q:
    case Ln{+l}:
      %At.of.eq(l, quieted(l), c, x => L.Runs.is_new(L.Call.runs(x), L.Who.one{}), At.set.calls(l, L.Who.one{}, L.Side.unheard(G.one(l)))) : So(Bool.not(_))
      Ev.out(j => So(Bool.not(I.c.new(l, j, L.Who.one{}))), h, c)

def quiet.new(+l: L.Link, +h: S.NoNew(l, L.Who.one{})) -> S.NoNew(quieted(l), L.Who.one{}):
  Ev.in(~Ln, ~new.know, ~new.goal, ~new.each, Ln{l}, h)

# u: the word of the user, b: main does not wait
def rowed(u: Maybe<&2, Ro.Say<L.Body>>, b: Bool, +l: L.Link, +cap: Nat, +fs: L.Us(), n: L.News, +hi: So(L.Side.is_idle(G.one(l))), +hb: {L.Wait.is_none(L.Side.wait(G.one(l))) == b : Bool}, +hf: Each(fs, G.one(l)), +hn: S.NoNew(l, L.Who.one{})) ->
  Goes(G.Launch.link(L.Line.start(L.Went.first(L.Line.go(fs, L.What.answer{}, L.Who.one{}, L.Line.user(L.Line{quieted(l), Nil{}, cap, b}, u)), L.Who.one{}, n), L.Who.one{}))):
  match u b n:
    case Some{+s} _ L.News{+a, +q, +c}:
      +x = {L.Line{L.Link.gone_too(quieted(l), L.Say.body(s)), [L.Put.say{s}], cap, True{}} : L.Line}
      +g = {L.Line.go(fs, L.What.answer{}, L.Who.one{}, x) : L.Went}
      G.Alt.l{over.runs(L.Went.first(g, L.Who.one{}, L.News{a, q, c}), R.first.over(g, L.Who.one{}, L.News{a, q, c}, R.go.over(fs, L.What.answer{}, L.Who.one{}, x, {==})))}
    case None{} True{} L.News{+a, +q, +c}:
      +x = {L.Line{quieted(l), Nil{}, cap, True{}} : L.Line}
      +g = {L.Line.go(fs, L.What.answer{}, L.Who.one{}, x) : L.Went}
      G.Alt.l{over.runs(L.Went.first(g, L.Who.one{}, L.News{a, q, c}), R.first.over(g, L.Who.one{}, L.News{a, q, c}, R.go.over(fs, L.What.answer{}, L.Who.one{}, x, {==})))}
    case None{} False{} L.News{+a, +q, +c}:
      +x = {L.Line{quieted(l), Nil{}, cap, False{}} : L.Line}
      +g = {L.Line.go(fs, L.What.answer{}, L.Who.one{}, x) : L.Went}
      +y = {L.Went.first(g, L.Who.one{}, L.News{a, q, c}) : L.Line}
      from.row(l, cap, c, y, hi, (%Equal.sym(Bool, L.Wait.is_none(L.Side.wait(G.one(l))), False{}, hb) : So(Bool.not(_)); {==}),
        (%quiet.any(G.one(l)) : S.Ended(x, L.Who.one{}, _, c, y);
          %one.set(l, L.Side.unheard(G.one(l))) : S.Ended(x, L.Who.one{}, L.Wait.is_any(L.Side.wait(_)), c, y);
          S.row(g, x, L.Who.one{}, a, q, c, {==}, {==}, quiet.new(l, hn), S.go.answers(fs, L.Who.one{}, x, {==}, (%Equal.sym(L.Side, G.one(quieted(l)), L.Side.unheard(G.one(l)), one.set(l, L.Side.unheard(G.one(l)))) : S.Ends(fs, _); ends(fs, G.one(l), hf))))))

# Whether it starts
# -----------------

def not.ready(i: Bool, h: Bool, n: Bool, m: Bool, -k: Bool, hi: So(i), hm: So(m), e: No(i && (h || (n && ((m && True{}) || k))))) -> K.P2(So(Bool.not(h)), So(Bool.not(n))):
  match i h n m:
    case True{} False{} False{} _:
      Tuple{{==}, {==}}
    case True{} True{} True{} _:
      K.ft(K.P2(So(False{}), So(False{})), e)
    case True{} True{} False{} _:
      K.ft(K.P2(So(False{}), So(True{})), e)
    case True{} False{} True{} True{}:
      K.ft(K.P2(So(True{}), So(False{})), e)
    case True{} False{} True{} False{}:
      K.ff(K.P2(So(True{}), So(False{})), hm)
    case False{} True{} True{} _:
      K.ff(K.P2(So(False{}), So(False{})), hi)
    case False{} True{} False{} _:
      K.ff(K.P2(So(False{}), So(True{})), hi)
    case False{} False{} True{} _:
      K.ff(K.P2(So(True{}), So(False{})), hi)
    case False{} False{} False{} _:
      K.ff(K.P2(So(True{}), So(True{})), hi)

def starts(b: Bool, +l: L.Link, +hm: {L.Link.main(l) == True{} : Bool}, +hf: Each(L.Side.first(G.one(l)), G.one(l)), +hn: S.NoNew(l, L.Who.one{}), +hi: So(L.Side.is_idle(G.one(l))), e: {L.Link.is_ready(l, L.Who.one{}) == b : Bool}) ->
  Goes(G.Launch.link(L.Link.launch.if(b, l, L.Who.one{}))):
  match b:
    case True{}:
      rowed(L.Side.user(G.one(l)), L.Wait.is_none(L.Side.wait(G.one(l))), l, L.Link.cap(l), L.Side.first(G.one(l)), L.Side.news(G.one(l)), hi, {==}, hf, hn)
    case False{}:
      G.Alt.r{Tuple{hi, not.ready(L.Side.is_idle(G.one(l)), L.Side.hears(G.one(l)), L.Wait.is_none(L.Side.wait(G.one(l))), L.Link.main(l), Nat.is_lt(0n, L.Side.count(G.one(l))), hi, hm, e)}}

def mine(+l: L.Link, h: G.Mine(l), +hi: So(L.Side.is_idle(G.one(l)))) -> Goes(G.Launch.link(L.Link.launch(l, L.Who.one{}))):
  match h:
    case Tuple{+a, Tuple{+b, +c}}:
      starts(L.Link.is_ready(l, L.Who.one{}), l, a, b, c, hi, {==})

# LAW
def start(+l: L.Link) -> G.Start.law(l):
  h => i => mine(l, h, i)
