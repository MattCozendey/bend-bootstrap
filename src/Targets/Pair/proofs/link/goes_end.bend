# After a message of the last steps main and the outside do not wait for each other
# =================================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./sizes.bend as Sz
import ./turns.bend as Tu
import ./lessens.bend as Le0
import ./tally_evict.bend as Te
import ./goes.bend as G
import ./goes_row.bend as R
import ./goes_out.bend as O
import ./goes_main.bend as M
import ./atoms.bend as At

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What the message does not change
# --------------------------------

type Own is Data:
  Own{calls: Tu.Calls(), main: Bool, ask: Maybe<&2, L.Body>, one: L.Side, user: Maybe<&2, Ro.Say<L.Body>>}

def own(+l: L.Link) -> Own:
  Own{L.Link.calls(l), L.Link.main(l), L.Link.ask(l), G.one(l), L.Side.user(L.Link.side(l, L.Who.out{}))}

def Same(-l: L.Link, -m: L.Link) -> Data:
  {own(m) == own(l) : Own}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: Same(l, m), b: Same(m, n)) -> Same(l, n):
  Equal.trans(Own, own(n), own(m), own(l), b, a)

def set(l: L.Link, -s: L.Side, e: {L.Side.user(s) == L.Side.user(L.Link.side(l, L.Who.out{})) : Maybe<&2, Ro.Say<L.Body>>}) -> Same(l, L.Link.set(l, L.Who.out{}, s)):
  match l:
    case L.Link{+main, _, _, _, _, +calls, +one, _, +out, _, +ask, _, _, _}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, Own, u => Own{calls, main, ask, one, u}, L.Side.user(s), L.Side.user(out), e)

def view.user(s: L.Side, -v: L.View) -> {L.Side.user(L.Side.with_view(s, v)) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def drops.user(s: L.Side, -v: L.Us()) -> {L.Side.user(L.Side.with_drops(s, v)) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# The cells that the outside gives up
# -----------------------------------

def bury(x: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> Same(l, L.Link.bury(x, l, n)):
  match x l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def settle.if(b: Bool, +l: L.Link, +n: U32) -> Same(l, L.Link.settle.if(b, l, n)):
  match b:
    case True{}:
      {==}
    case False{}:
      bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)

def unheld.if(b: Bool, +l: L.Link, +n: U32) -> Same(l, L.Link.unheld.if(b, l, n)):
  match b:
    case True{}:
      {==}
    case False{}:
      settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), l, n)

def Given(-l: L.Link, x: L.Evicted) -> Data:
  match x:
    case L.Evicted{m, _, _, _, _}:
      Same(l, m)

def add(c: Maybe<&2, U32>, b: Bool, x: L.Evicted, +n: U32, -l: L.Link, a: Given(l, x)) -> Given(l, L.Evicted.add(c, b, x, L.Who.out{}, n)):
  match c b x:
    case None{} _ L.Evicted{_, _, _, _, _}:
      a
    case Some{_} False{} L.Evicted{_, _, _, _, _}:
      a
    case Some{+k} True{} L.Evicted{+m, +view, _, _, _}:
      +v = {L.View.drop(view, True{}, n, k) : L.View}
      +s = {L.Side.with_view(L.Link.side(m, L.Who.out{}), v) : L.Side}
      +m2 = {L.Link.set(m, L.Who.out{}, s) : L.Link}
      then(l, m2, L.Link.unheld(m2, n), then(l, m, m2, a, set(m, s, view.user(L.Link.side(m, L.Who.out{}), v))), unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(m2), n)), m2, n))

def all(ns: L.Us(), +x: L.Evicted, -l: L.Link, a: Given(l, x)) -> Given(l, L.Evicted.all(ns, L.Who.out{}, x)):
  match ns:
    case Nil{}:
      a
    case Con{+n, +rest}:
      +b = {Nat.is_le(5n, L.Evicted.room(x)) : Bool}
      +c = {L.View.of(L.Evicted.view(x), n) : Maybe<&2, U32>}
      all(rest, L.Evicted.add(c, b, x, L.Who.out{}, n), l, add(c, b, x, n, l, a))

def lined(x: L.Evicted, -rev: List<&2, L.Put>, -room: Nat, -o: Bool, -l: L.Link, a: Given(l, x)) -> K.P2(Same(l, L.Line.link(L.Evicted.line(x, L.Who.out{}, rev, room, o))), {L.Line.is_over(L.Evicted.line(x, L.Who.out{}, rev, room, o)) == o : Bool}):
  match x:
    case L.Evicted{+m, _, _, _, +left}:
      +s = {L.Side.with_drops(L.Link.side(m, L.Who.out{}), left) : L.Side}
      Tuple{then(l, m, L.Link.set(m, L.Who.out{}, s), a, set(m, s, drops.user(L.Link.side(m, L.Who.out{}), left))), {==}}

def evict(+l: L.Link, -rev: List<&2, L.Put>, +room: Nat, -o: Bool) -> K.P2(Same(l, L.Line.link(L.Line.evict(L.Line{l, rev, room, o}, L.Who.out{}))), {L.Line.is_over(L.Line.evict(L.Line{l, rev, room, o}, L.Who.out{})) == o : Bool}):
  +s = {L.Link.side(l, L.Who.out{}) : L.Side}
  +t = {L.Side.with_drops(s, Nil{}) : L.Side}
  +x = {L.Evicted{L.Link.set(l, L.Who.out{}, t), L.Side.view(s), Nil{}, L.Link.cap(l), Nil{}} : L.Evicted}
  lined(L.Evicted.all(L.Side.drops(s), L.Who.out{}, x), rev, room, o, l, all(L.Side.drops(s), x, l, set(l, t, drops.user(s, Nil{}))))

# The words of the message
# ------------------------

def some(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def Said.some(x: L.Said) -> Bool:
  match x:
    case L.Said{es, ns}:
      some(Ro.Entry, es) || some(Ro.Note, ns)

def note(es: Bool, h: So(True{})) -> So(es || True{}):
  R.or.r(es, True{}, h)

# a command keeps what was said, and one that says something adds to it
def tell.one(p: L.Put, x: L.Said, h: So(O.Put.says(p) || Said.some(x))) -> So(Said.some(L.Put.tell(p, x))):
  match p x:
    case L.Put.call{_, _, _, +ss} L.Said{+es, _}:
      note(some(Ro.Entry, L.Slices.entries(ss, es)), {==})
    case L.Put.stop{_} L.Said{+es, _}:
      note(some(Ro.Entry, es), {==})
    case L.Put.value{_, _, +ss} L.Said{+es, _}:
      note(some(Ro.Entry, L.Slices.entries(ss, es)), {==})
    case L.Put.local{_} L.Said{+es, _}:
      note(some(Ro.Entry, es), {==})
    case L.Put.evict{Nil{}} L.Said{+es, +ns}:
      O.only(some(Ro.Entry, es) || some(Ro.Note, ns), h)
    case L.Put.evict{Con{_, _}} L.Said{_, +ns}:
      R.or.l(True{}, some(Ro.Note, ns), {==})
    case L.Put.say{_} L.Said{+es, +ns}:
      O.only(some(Ro.Entry, es) || some(Ro.Note, ns), h)

def step(p: Bool, r: Bool, s: Bool, +q: Bool, h: So((p || r) || s), f: So(p || s) -> So(q)) -> So(r || q):
  match p r s:
    case True{} True{} _:
      R.or.l(True{}, q, {==})
    case False{} True{} _:
      R.or.l(True{}, q, {==})
    case True{} False{} +s0:
      R.or.r(False{}, q, f(R.or.l(True{}, s0, {==})))
    case False{} False{} True{}:
      R.or.r(False{}, q, f({==}))
    case False{} False{} False{}:
      K.ff(So(False{} || q), h)

# LAW: a row that says something is a message that does
def tell(ps: List<&2, L.Put>, +x: L.Said, h: So(O.says(ps) || Said.some(x))) -> So(Said.some(L.Puts.tell(ps, x))):
  match ps:
    case Nil{}:
      O.only(Said.some(x), h)
    case Con{+p, +rest}:
      tell(rest, L.Put.tell(p, x), step(O.Put.says(p), O.says(rest), Said.some(x), Said.some(L.Put.tell(p, x)), h, g => tell.one(p, x, g)))

def tell.of(x: L.Said, last: Ro.Last) -> Ro.Tell:
  match x:
    case L.Said{es, ns}:
      Ro.Tell{es, ns, last}

def says(x: L.Said, -last: Ro.Last, h: So(Said.some(x))) -> So(G.Tell.says(tell.of(x, last))):
  match x:
    case L.Said{Nil{}, Con{_, _}}:
      {==}
    case L.Said{Con{_, _}, _}:
      {==}
    case L.Said{Nil{}, Nil{}}:
      K.ff(So(G.Tell.says(Ro.Tell{Nil{}, Nil{}, last})), h)

# The next take wakes an offer
# ----------------------------

def me() -> L.Who:
  L.Who.one{}

def waiting(+s: L.Side) -> Bool:
  L.Side.is_idle(s) && Bool.not(L.Side.hears(s))

def Woken.c(x: L.Woken) -> Maybe<&2, U32>:
  match x:
    case L.Woken{_, c}:
      c

def idle.rests(s: L.Side, h: So(L.Side.is_idle(s))) -> {L.Side.runs(s) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, _}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      K.ff({True{} == False{} : Bool}, h)

def woken.act(x: L.Woken, -other: L.Link -> L.Acting, -c: U32, h: {Woken.c(x) == Some{c} : Maybe<&2, U32>}) -> So(G.Act.wakes(L.Woken.act(x, other))):
  match x:
    case L.Woken{_, Some{_}}:
      {==}
    case L.Woken{+l, None{}}:
      K.none.some(U32, So(G.Act.wakes(L.Woken.act(L.Woken{l, None{}}, other))), c, h)

def wakes(+l: L.Link, +h: So(waiting(G.one(l))), -c: U32, g: {Woken.c(L.Wait.near(L.Side.wait(G.one(l)), l, me())) == Some{c} : Maybe<&2, U32>}) -> So(G.Act.wakes(L.Link.act(l, me()))):
  %Equal.sym(Bool, L.Side.runs(G.one(l)), False{}, idle.rests(G.one(l), K.and.l(L.Side.is_idle(G.one(l)), Bool.not(L.Side.hears(G.one(l))), h))) :
    So(G.Act.wakes(L.Runs.act(_, l, me(), m => L.Link.act_of(m, L.Who.other(me()), k => L.Acting{k, L.Act.idle{}}))))
  %Equal.sym(Bool, waiting(G.one(l)), True{}, h) : So(G.Act.wakes(L.Woken.act(L.Woken.if(_, l, me()), m => L.Link.act_of(m, L.Who.other(me()), k => L.Acting{k, L.Act.idle{}}))))
  woken.act(L.Wait.near(L.Side.wait(G.one(l)), l, me()), m => L.Link.act_of(m, L.Who.other(me()), k => L.Acting{k, L.Act.idle{}}), c, g)

# the link when the request is said
def said(l: L.Link) -> K.P2({L.Link.calls(L.Link.ask_said(l)) == L.Link.calls(l) : Tu.Calls()}, {G.one(L.Link.ask_said(l)) == G.one(l) : L.Side}):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}

def said.one(+l: L.Link) -> {G.one(L.Link.ask_said(l)) == G.one(l) : L.Side}:
  K.p2.snd({L.Link.calls(L.Link.ask_said(l)) == L.Link.calls(l) : Tu.Calls()}, {G.one(L.Link.ask_said(l)) == G.one(l) : L.Side}, said(l))

def said.calls(+l: L.Link) -> {L.Link.calls(L.Link.ask_said(l)) == L.Link.calls(l) : Tu.Calls()}:
  K.p2.fst({L.Link.calls(L.Link.ask_said(l)) == L.Link.calls(l) : Tu.Calls()}, {G.one(L.Link.ask_said(l)) == G.one(l) : L.Side}, said(l))

# The offers that main waits for
# ------------------------------

# the test of Calls.near
def is_near(+cs: Tu.Calls(), +c: U32) -> Bool:
  +x = {Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, cs, c), L.Call.none()) : L.Call}
  L.Call.is_open(x) && L.Who.is_same(L.Call.from(x), me()) && L.Answer.is_none(L.Call.answer(x)) && L.Runs.is_near(L.Call.runs(x))

def from.on(b: Bool, +c: U32, +rest: L.Us(), more: Unit -> L.Us(), -d: U32, -r: L.Us(), h: {L.Us.from(b, c, rest, more) == Con{d, r} : L.Us()}) -> G.Alt<K.P2(So(b), {Con{c, rest} == Con{d, r} : L.Us()}), {more(Unit{}) == Con{d, r} : L.Us()}>:
  match b:
    case True{}:
      G.Alt.l{Tuple{{==}, h}}
    case False{}:
      G.Alt.r{h}

def Us.first(cs: L.Us(), d: U32) -> U32:
  match cs:
    case Nil{}:
      d
    case Con{c, _}:
      c

def Us.some(cs: L.Us()) -> Bool:
  L.Us.are(cs)

def no.con(-Z: Type, -d: U32, -r: L.Us(), h: {Nil{} == Con{d, r} : L.Us()}) -> Z:
  K.ff(Z, Equal.cong(L.Us(), Bool, z => Us.some(z), Nil{}, Con{d, r}, h))

def nears.pick(+l: L.Link, +c: U32, +rest: L.Us(), +d: U32, -r: L.Us(), a: G.Alt<K.P2(So(is_near(L.Link.calls(l), c)), {Con{c, rest} == Con{d, r} : L.Us()}), {L.Calls.near(rest, l, me()) == Con{d, r} : L.Us()}>, ih: {L.Calls.near(rest, l, me()) == Con{d, r} : L.Us()} -> So(is_near(L.Link.calls(l), d))) -> So(is_near(L.Link.calls(l), d)):
  match a:
    case G.Alt.l{Tuple{h, e}}:
      %Equal.cong(L.Us(), U32, z => Us.first(z, 0), Con{c, rest}, Con{d, r}, e) : So(is_near(L.Link.calls(l), _))
      h
    case G.Alt.r{e}:
      ih(e)

def nears(cs: L.Us(), +l: L.Link, +d: U32, -r: L.Us(), h: {L.Calls.near(cs, l, me()) == Con{d, r} : L.Us()}) -> So(is_near(L.Link.calls(l), d)):
  match cs:
    case Nil{}:
      no.con(So(is_near(L.Link.calls(l), d)), d, r, h)
    case Con{+c, +rest}:
      nears.pick(l, c, rest, d, r, from.on(is_near(L.Link.calls(l), c), c, rest, z => L.Calls.near(rest, l, me()), d, r, h), e => nears(rest, l, d, r, e))

# the first one is found again
def again(+m: L.Link, +d: U32, +r: L.Us(), h: So(is_near(L.Link.calls(m), d))) -> {L.Us.head(L.Calls.near(Con{d, r}, m, me())) == Some{d} : Maybe<&2, U32>}:
  %Equal.sym(Bool, is_near(L.Link.calls(m), d), True{}, h) : {L.Us.head(L.Us.from(_, d, r, z => L.Calls.near(r, m, me()))) == Some{d} : Maybe<&2, U32>}
  {==}

# An empty message
# ----------------

def Fin(+t: Nat, r: L.Rest) -> Data:
  So(G.Out.moves(L.Said.end(L.Said{Nil{}, Nil{}}, r), t))

def last.on(q: Maybe<&2, L.Body>, -cs: L.Us()) -> So(G.Last.waits(L.Last.of(q, Some{cs}))):
  match q:
    case Some{L.Body{_, _}}:
      {==}
    case None{}:
      {==}

def last.ask(q: Maybe<&2, L.Body>, on: Maybe<&2, L.Us()>, h: So(Maybe.is_some(&2, L.Body, q))) -> So(G.Last.waits(L.Last.of(q, on))):
  match q on:
    case Some{L.Body{_, _}} _:
      {==}
    case None{} +o:
      K.ff(So(G.Last.waits(L.Last.of(None{}, o))), h)

def lasts(+t: Nat, +l: L.Link, +on: Maybe<&2, L.Us()>, h: So(G.Last.waits(L.Last.of(L.Link.ask(l), on)))) -> Fin(t, L.Rest{l, on}):
  +p = {L.Link.ask_said(l) : L.Link}
  R.or.l(G.Last.waits(L.Last.of(L.Link.ask(l), on)), G.Act.wakes(L.Link.act(p, me())) || Nat.is_lt(Sz.turns(p), t), h)

# main waits for the outside only
def fin.none(+t: Nat, +l: L.Link, +h: So(waiting(G.one(l))), +cs: L.Us(), e: {L.Wait.on(L.Side.wait(G.one(l))) == Some{cs} : Maybe<&2, L.Us()>}) -> Fin(t, L.Woken.rest(L.Woken{l, None{}}, me())):
  %Equal.sym(Bool, waiting(G.one(l)), True{}, h) : Fin(t, L.Rest{l, Bool.pick(Maybe<&2, L.Us()>, _, L.Wait.on(L.Side.wait(G.one(l))), None{})})
  %Equal.sym(Maybe<&2, L.Us()>, L.Wait.on(L.Side.wait(G.one(l))), Some{cs}, e) : Fin(t, L.Rest{l, _})
  lasts(t, l, Some{cs}, last.on(L.Link.ask(l), cs))

# the other role has an offer of main
def fin.some(+t: Nat, +l: L.Link, +c: U32, h: So(waiting(G.one(l))), g: {Woken.c(L.Wait.near(L.Side.wait(G.one(L.Link.ask_said(l))), L.Link.ask_said(l), me())) == Some{c} : Maybe<&2, U32>}) -> Fin(t, L.Woken.rest(L.Woken{l, Some{c}}, me())):
  +p = {L.Link.ask_said(l) : L.Link}
  R.or.r(G.Last.waits(L.Last.of(L.Link.ask(l), None{})), G.Act.wakes(L.Link.act(p, me())) || Nat.is_lt(Sz.turns(p), t),
    R.or.l(G.Act.wakes(L.Link.act(p, me())), Nat.is_lt(Sz.turns(p), t), wakes(p, (%Equal.sym(L.Side, G.one(p), G.one(l), said.one(l)) : So(waiting(_)); h), c, g)))

# main waits for any offer
def fin.any(m: Maybe<&2, U32>, +t: Nat, +l: L.Link, +h: So(waiting(G.one(l))), +e: {L.Side.wait(G.one(l)) == L.Wait.any{} : L.Wait}, +f: {Tr.Tree.first(~Unit, L.Side.near(G.one(l))) == m : Maybe<&2, U32>}) -> Fin(t, L.Woken.rest(L.Woken{l, m}, me())):
  match m:
    case Some{+c}:
      +p = {L.Link.ask_said(l) : L.Link}
      fin.some(t, l, c, h, (%Equal.sym(L.Side, G.one(p), G.one(l), said.one(l)) : {Woken.c(L.Wait.near(L.Side.wait(_), p, me())) == Some{c} : Maybe<&2, U32>};
        %Equal.sym(L.Wait, L.Side.wait(G.one(l)), L.Wait.any{}, e) : {Woken.c(L.Wait.near(_, p, me())) == Some{c} : Maybe<&2, U32>};
        %Equal.sym(L.Side, G.one(p), G.one(l), said.one(l)) : {Tr.Tree.first(~Unit, L.Side.near(_)) == Some{c} : Maybe<&2, U32>}; f))
    case None{}:
      fin.none(t, l, h, Nil{}, (%Equal.sym(L.Wait, L.Side.wait(G.one(l)), L.Wait.any{}, e) : {L.Wait.on(_) == Some{Nil{}} : Maybe<&2, L.Us()>}; {==}))

# main waits for these ones
def shorter.is(s: L.Side, -x: L.Wait) -> {L.Side.wait(L.Side.with_wait(s, x)) == x : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wait.is_named(x: L.Wait) -> Bool:
  match x:
    case L.Wait.named{_, _}:
      True{}
    case _:
      False{}

def shorter.waits(s: L.Side, -cs: L.Us(), -more: L.Us(), h: So(wait.is_named(L.Side.wait(s)))) -> {waiting(L.Side.with_wait(s, L.Wait.named{cs, more})) == waiting(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, True{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, True{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.none{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff({waiting(L.Side.with_wait(L.Side{a1, a2, a3, a4, a5, L.Wait.none{}, a7, a8, a9, b1, b2, b3, b4, b5}, L.Wait.named{cs, more})) == waiting(L.Side{a1, a2, a3, a4, a5, L.Wait.none{}, a7, a8, a9, b1, b2, b3, b4, b5}) : Bool}, h)
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.user{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff({waiting(L.Side.with_wait(L.Side{a1, a2, a3, a4, a5, L.Wait.user{}, a7, a8, a9, b1, b2, b3, b4, b5}, L.Wait.named{cs, more})) == waiting(L.Side{a1, a2, a3, a4, a5, L.Wait.user{}, a7, a8, a9, b1, b2, b3, b4, b5}) : Bool}, h)
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.any{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff({waiting(L.Side.with_wait(L.Side{a1, a2, a3, a4, a5, L.Wait.any{}, a7, a8, a9, b1, b2, b3, b4, b5}, L.Wait.named{cs, more})) == waiting(L.Side{a1, a2, a3, a4, a5, L.Wait.any{}, a7, a8, a9, b1, b2, b3, b4, b5}) : Bool}, h)

def named.at(+t: Nat, +k: L.Link, +cs: L.Us(), more: L.Us(), +h: So(waiting(G.one(k))), +e: {L.Side.wait(G.one(k)) == L.Wait.named{cs, more} : L.Wait}, g: @+c: U32 -> @+r: L.Us() -> {more == Con{c, r} : L.Us()} -> So(is_near(L.Link.calls(k), c))) -> Fin(t, L.Woken.rest(L.Woken{k, L.Us.head(more)}, me())):
  match more:
    case Con{+c, +r}:
      +p = {L.Link.ask_said(k) : L.Link}
      fin.some(t, k, c, h, (%Equal.sym(L.Side, G.one(p), G.one(k), said.one(k)) : {Woken.c(L.Wait.near(L.Side.wait(_), p, me())) == Some{c} : Maybe<&2, U32>};
        %Equal.sym(L.Wait, L.Side.wait(G.one(k)), L.Wait.named{cs, Con{c, r}}, e) : {Woken.c(L.Wait.near(_, p, me())) == Some{c} : Maybe<&2, U32>};
        again(p, c, r, (%Equal.sym(Tu.Calls(), L.Link.calls(p), L.Link.calls(k), said.calls(k)) : So(is_near(_, c)); g(c)(r)({==})))))
    case Nil{}:
      fin.none(t, k, h, cs, (%Equal.sym(L.Wait, L.Side.wait(G.one(k)), L.Wait.named{cs, Nil{}}, e) : {L.Wait.on(_) == Some{cs} : Maybe<&2, L.Us()>}; {==}))

# main waits, by what it said
def waits(x: L.Wait, +t: Nat, +n: L.Link, +h: So(waiting(G.one(n))), +e: {L.Side.wait(G.one(n)) == x : L.Wait}, u: So(Tt.so(I.is_user(x), Maybe.is_some(&2, L.Body, L.Link.ask(n)))), z: So(Bool.not(L.Wait.is_none(x)))) -> Fin(t, L.Woken.rest(L.Wait.near(x, n, me()), me())):
  match x:
    case L.Wait.none{}:
      K.ff(Fin(t, L.Woken.rest(L.Wait.near(L.Wait.none{}, n, me()), me())), z)
    case L.Wait.user{}:
      lasts(t, n, L.Side.stuck(G.one(n), None{}), last.ask(L.Link.ask(n), L.Side.stuck(G.one(n), None{}), u))
    case L.Wait.any{}:
      fin.any(Tr.Tree.first(~Unit, L.Side.near(G.one(n))), t, n, h, e, {==})
    case L.Wait.named{+cs, +wake}:
      +more = {L.Calls.near(wake, n, me()) : L.Us()}
      +s = {L.Side.with_wait(G.one(n), L.Wait.named{cs, more}) : L.Side}
      +k = {L.Link.set(n, me(), s) : L.Link}
      +q = {M.one.set(n, s) : {G.one(k) == s : L.Side}}
      named.at(t, k, cs, more,
        (%Equal.sym(L.Side, G.one(k), s, q) : So(waiting(_)); %Equal.sym(Bool, waiting(s), waiting(G.one(n)), shorter.waits(G.one(n), cs, more, (%Equal.sym(L.Wait, L.Side.wait(G.one(n)), L.Wait.named{cs, wake}, e) : So(wait.is_named(_)); {==}))) : So(_); h),
        (%Equal.sym(L.Side, G.one(k), s, q) : {L.Side.wait(_) == L.Wait.named{cs, more} : L.Wait}; shorter.is(G.one(n), L.Wait.named{cs, more})),
        +c => +r => f => (%Equal.sym(Tu.Calls(), L.Link.calls(k), L.Link.calls(n), At.set.calls(n, me(), s)) : So(is_near(_, c)); nears(wake, n, c, r, f)))

def rest.all(r: L.Rest) -> {r == L.Rest.all(r, True{}) : L.Rest}:
  match r:
    case L.Rest{_, _}:
      {==}

def true.or(b: Bool) -> {True{} == (True{} || b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a message without a word says that the pair waits, or main is woken next
def quiet(+t: Nat, +n: L.Link, +room: Nat, +o: Bool, +hm: {L.Link.main(n) == True{} : Bool}, +hn: {L.Side.news(L.Link.side(n, L.Who.out{})) == L.News.none() : L.News}, +h: So(waiting(G.one(n))), u: So(Tt.so(I.is_user(L.Side.wait(G.one(n))), Maybe.is_some(&2, L.Body, L.Link.ask(n)))), z: So(Bool.not(L.Wait.is_none(L.Side.wait(G.one(n)))))) ->
  So(G.Out.moves(L.Line.out(L.Line{n, Nil{}, room, o}, True{}), t)):
  +b = {Bool.not(L.Link.runs(n)) : Bool}
  +r = {L.Woken.rest(L.Link.near(n, me()), me()) : L.Rest}
  %Equal.sym(L.News, L.Side.news(L.Link.side(n, L.Who.out{})), L.News.none(), hn) : Fin(t, L.Rest.all(L.Link.rest(L.Link.main(n), n, True{}), Bool.not(L.News.is_some(_))))
  %Equal.sym(Bool, L.Link.main(n), True{}, hm) : Fin(t, L.Rest.all(L.Link.rest(_, n, True{}), True{}))
  %rest.all(L.Rest.all(r, True{} || b)) : Fin(t, _)
  %true.or(b) : Fin(t, L.Rest.all(r, _))
  %rest.all(r) : Fin(t, _)
  %Equal.sym(Bool, waiting(G.one(n)), True{}, h) : Fin(t, L.Woken.rest(L.Woken.if(_, n, me()), me()))
  waits(L.Side.wait(G.one(n)), t, n, h, {==}, u, z)

# A message that did something
# ----------------------------

def Rest.link(r: L.Rest) -> L.Link:
  match r:
    case L.Rest{l, _}:
      l

def near.calls(x: L.Wait, +n: L.Link, +w: L.Who) -> {L.Link.calls(G.Woken.link(L.Wait.near(x, n, w))) == L.Link.calls(n) : Tu.Calls()}:
  match x:
    case L.Wait.named{+cs, +wake}:
      At.set.calls(n, w, L.Side.with_wait(L.Link.side(n, w), L.Wait.named{cs, L.Calls.near(wake, n, w)}))
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}
    case L.Wait.any{}:
      {==}

def near.if(b: Bool, +n: L.Link, +w: L.Who) -> {L.Link.calls(G.Woken.link(L.Woken.if(b, n, w))) == L.Link.calls(n) : Tu.Calls()}:
  match b:
    case True{}:
      near.calls(L.Side.wait(L.Link.side(n, w)), n, w)
    case False{}:
      {==}

def rest.woken(x: L.Woken, -w: L.Who) -> {Rest.link(L.Woken.rest(x, w)) == G.Woken.link(x) : L.Link}:
  match x:
    case L.Woken{_, _}:
      {==}

def all.link(r: L.Rest, b: Bool) -> {Rest.link(L.Rest.all(r, b)) == Rest.link(r) : L.Link}:
  match r b:
    case L.Rest{_, _} True{}:
      {==}
    case L.Rest{_, _} False{}:
      {==}

def or.calls(r: L.Rest, -more: L.Link -> L.Rest, -cs: Tu.Calls(), e: {L.Link.calls(Rest.link(r)) == cs : Tu.Calls()}, ih: @+m: L.Link -> {L.Link.calls(m) == cs : Tu.Calls()} -> {L.Link.calls(Rest.link(more(m))) == cs : Tu.Calls()}) -> {L.Link.calls(Rest.link(L.Rest.or(r, more))) == cs : Tu.Calls()}:
  match r:
    case L.Rest{_, Some{_}}:
      e
    case L.Rest{+m, None{}}:
      ih(m)(e)

def rested(+n: L.Link, +w: L.Who, -cs: Tu.Calls(), e: {L.Link.calls(n) == cs : Tu.Calls()}) -> {L.Link.calls(Rest.link(L.Woken.rest(L.Link.near(n, w), w))) == cs : Tu.Calls()}:
  %Equal.sym(L.Link, Rest.link(L.Woken.rest(L.Link.near(n, w), w)), G.Woken.link(L.Link.near(n, w)), rest.woken(L.Link.near(n, w), w)) : {L.Link.calls(_) == cs : Tu.Calls()}
  Equal.trans(Tu.Calls(), L.Link.calls(G.Woken.link(L.Link.near(n, w))), L.Link.calls(n), cs, near.if(L.Side.is_idle(L.Link.side(n, w)) && Bool.not(L.Side.hears(L.Link.side(n, w))), n, w), e)

def rest.calls(b: Bool, +n: L.Link, +i: Bool) -> {L.Link.calls(Rest.link(L.Link.rest(b, n, i))) == L.Link.calls(n) : Tu.Calls()}:
  match b:
    case True{}:
      +r = {L.Woken.rest(L.Link.near(n, me()), me()) : L.Rest}
      %Equal.sym(L.Link, Rest.link(L.Rest.all(r, i || Bool.not(L.Link.runs(n)))), Rest.link(r), all.link(r, i || Bool.not(L.Link.runs(n)))) : {L.Link.calls(_) == L.Link.calls(n) : Tu.Calls()}
      rested(n, me(), L.Link.calls(n), {==})
    case False{}:
      +r = {L.Rest.or(L.Woken.rest(L.Link.near(n, me()), me()), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})) : L.Rest}
      +f = {Bool.not(L.Link.runs(n)) && Nat.is_lt(0n, L.Side.count(L.Link.side(n, L.Who.out{}))) : Bool}
      %Equal.sym(L.Link, Rest.link(L.Rest.all(r, f)), Rest.link(r), all.link(r, f)) : {L.Link.calls(_) == L.Link.calls(n) : Tu.Calls()}
      or.calls(L.Woken.rest(L.Link.near(n, me()), me()), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), L.Link.calls(n), rested(n, me(), L.Link.calls(n), {==}),
        +m => +e => or.calls(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}, L.Link.calls(n), rested(m, L.Who.two{}, L.Link.calls(n), e), +k => f => f))

def did(b: Bool, x: L.Said, r: L.Rest, +t: Nat, +cs: Tu.Calls(), e: {L.Link.calls(Rest.link(r)) == cs : Tu.Calls()}, h: So(b || Nat.is_lt(Tu.total(cs), t)), g: So(b) -> So(Said.some(x))) -> So(G.Out.moves(L.Said.end(x, r), t)):
  match b x r:
    case True{} L.Said{+es, +ns} L.Rest{+l, +on}:
      +p = {L.Link.ask_said(l) : L.Link}
      +y = {L.Last.of(L.Link.ask(l), on) : Ro.Last}
      R.or.l(G.Tell.says(Ro.Tell{es, ns, y}), G.Act.wakes(L.Link.act(p, me())) || Nat.is_lt(Sz.turns(p), t), says(L.Said{es, ns}, y, g({==})))
    case False{} L.Said{+es, +ns} L.Rest{+l, +on}:
      +p = {L.Link.ask_said(l) : L.Link}
      +y = {L.Last.of(L.Link.ask(l), on) : Ro.Last}
      R.or.r(G.Tell.says(Ro.Tell{es, ns, y}), G.Act.wakes(L.Link.act(p, me())) || Nat.is_lt(Sz.turns(p), t), R.or.r(G.Act.wakes(L.Link.act(p, me())), Nat.is_lt(Sz.turns(p), t),
        (%Equal.sym(Tu.Calls(), L.Link.calls(p), L.Link.calls(l), said.calls(l)) : So(Nat.is_lt(Tu.total(_), t)); %Equal.sym(Tu.Calls(), L.Link.calls(l), cs, e) : So(Nat.is_lt(Tu.total(_), t)); O.only(Nat.is_lt(Tu.total(cs), t), h))))

# LAW: a row that did something
def moved(+t: Nat, y: L.Line, +i: Bool, h: So(O.moved(t, y))) -> So(G.Out.moves(L.Line.out(y, i), t)):
  match y:
    case L.Line{+n, +rev, _, _}:
      +f = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(n, L.Who.out{})))) : Bool}
      +r = {L.Link.rest(L.Link.main(n), n, i) : L.Rest}
      +z = {L.Said{Nil{}, Nil{}} : L.Said}
      did(O.says(rev), L.Puts.tell(rev, z), L.Rest.all(r, f), t, L.Link.calls(n), (%Equal.sym(L.Link, Rest.link(L.Rest.all(r, f)), Rest.link(r), all.link(r, f)) : {L.Link.calls(_) == L.Link.calls(n) : Tu.Calls()}; rest.calls(L.Link.main(n), n, i)), h,
        g => tell(rev, z, R.or.l(O.says(rev), Said.some(z), g)))

# The whole message
# -----------------

def unheard(+m: L.Link) -> L.Link:
  L.Link.set(m, L.Who.out{}, L.Side.unheard(L.Link.side(m, L.Who.out{})))

def empty(+m: L.Link, +room: Nat, +o: Bool) -> L.Line:
  L.Line{unheard(m), Nil{}, room, o}

type Facts is Data:
  Facts{main: Bool, ask: Maybe<&2, L.Body>, one: L.Side}

def facts(+l: L.Link) -> Facts:
  Facts{L.Link.main(l), L.Link.ask(l), G.one(l)}

def Facts.main(f: Facts) -> Bool:
  match f:
    case Facts{x, _, _}:
      x

def Facts.ask(f: Facts) -> Maybe<&2, L.Body>:
  match f:
    case Facts{_, x, _}:
      x

def Facts.one(f: Facts) -> L.Side:
  match f:
    case Facts{_, _, x}:
      x

def Own.facts(o: Own) -> Facts:
  match o:
    case Own{_, m, q, s, _}:
      Facts{m, q, s}

def Own.user(o: Own) -> Maybe<&2, Ro.Say<L.Body>>:
  match o:
    case Own{_, _, _, _, u}:
      u

def Own.calls(o: Own) -> Tu.Calls():
  match o:
    case Own{cs, _, _, _, _}:
      cs

def kept(+m: L.Link, +room: Nat, +o: Bool) -> L.Link:
  L.Line.link(L.Line.keep(empty(m, room, o), L.Who.out{}, L.News.none()))

def kept.line(+m: L.Link, +room: Nat, +o: Bool) -> {L.Line{kept(m, room, o), Nil{}, room, o} == L.Line.keep(empty(m, room, o), L.Who.out{}, L.News.none()) : L.Line}:
  {==}

def kept.facts(m: L.Link, -room: Nat, -o: Bool) -> K.P2({facts(kept(m, room, o)) == facts(m) : Facts}, {L.Side.news(L.Link.side(kept(m, room, o), L.Who.out{})) == L.News.none() : L.News}):
  match m:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      Tuple{{==}, {==}}

# n has the facts of l
def quiet.of(+t: Nat, +l: L.Link, +n: L.Link, +room: Nat, +o: Bool, +f: {facts(n) == facts(l) : Facts}, hn: {L.Side.news(L.Link.side(n, L.Who.out{})) == L.News.none() : L.News}, hm: {L.Link.main(l) == True{} : Bool}, st: G.Stuck(l), u: So(Tt.so(I.is_user(L.Side.wait(G.one(l))), Maybe.is_some(&2, L.Body, L.Link.ask(l))))) ->
  So(G.Out.moves(L.Line.out(L.Line{n, Nil{}, room, o}, True{}), t)):
  match st:
    case Tuple{s1, Tuple{s2, s3}}:
      +e1 = {Equal.cong(Facts, L.Side, z => Facts.one(z), facts(n), facts(l), f) : {G.one(n) == G.one(l) : L.Side}}
      +e2 = {Equal.cong(Facts, Maybe<&2, L.Body>, z => Facts.ask(z), facts(n), facts(l), f) : {L.Link.ask(n) == L.Link.ask(l) : Maybe<&2, L.Body>}}
      quiet(t, n, room, o, Equal.trans(Bool, L.Link.main(n), L.Link.main(l), True{}, Equal.cong(Facts, Bool, z => Facts.main(z), facts(n), facts(l), f), hm), hn,
        (%Equal.sym(L.Side, G.one(n), G.one(l), e1) : So(waiting(_)); K.and.i(L.Side.is_idle(G.one(l)), Bool.not(L.Side.hears(G.one(l))), s1, s2)),
        (%Equal.sym(L.Side, G.one(n), G.one(l), e1) : So(Tt.so(I.is_user(L.Side.wait(_)), Maybe.is_some(&2, L.Body, L.Link.ask(n)))); %Equal.sym(Maybe<&2, L.Body>, L.Link.ask(n), L.Link.ask(l), e2) : So(Tt.so(I.is_user(L.Side.wait(G.one(l))), Maybe.is_some(&2, L.Body, _))); u),
        (%Equal.sym(L.Side, G.one(n), G.one(l), e1) : So(Bool.not(L.Wait.is_none(L.Side.wait(_)))); s3))

def from.row(+t: Nat, +l: L.Link, +m: L.Link, +room: Nat, +o: Bool, +y: L.Line, a: O.Row(t, empty(m, room, o), L.Who.out{}, y), +e: Same(l, m), hm: {L.Link.main(l) == True{} : Bool}, st: G.Stuck(l), u: So(Tt.so(I.is_user(L.Side.wait(G.one(l))), Maybe.is_some(&2, L.Body, L.Link.ask(l))))) ->
  So(G.Out.moves(L.Line.out(y, True{}), t)):
  match a:
    case G.Alt.l{h}:
      moved(t, y, True{}, h)
    case G.Alt.r{q}:
      +n = {kept(m, room, o) : L.Link}
      +k = {kept.facts(m, room, o) : K.P2({facts(n) == facts(m) : Facts}, {L.Side.news(L.Link.side(n, L.Who.out{})) == L.News.none() : L.News})}
      %Equal.sym(L.Line, y, L.Line.keep(empty(m, room, o), L.Who.out{}, L.News.none()), q) : So(G.Out.moves(L.Line.out(_, True{}), t))
      %kept.line(m, room, o) : So(G.Out.moves(L.Line.out(_, True{}), t))
      quiet.of(t, l, n, room, o, Equal.trans(Facts, facts(n), facts(m), facts(l), K.p2.fst({facts(n) == facts(m) : Facts}, {L.Side.news(L.Link.side(n, L.Who.out{})) == L.News.none() : L.News}, k), Equal.cong(Own, Facts, z => Own.facts(z), own(m), own(l), e)),
        K.p2.snd({facts(n) == facts(m) : Facts}, {L.Side.news(L.Link.side(n, L.Who.out{})) == L.News.none() : L.News}, k), hm, st, u)

def turns.same(+l: L.Link, +m: L.Link, e: Same(l, m)) -> Tu.Le(Sz.turns(unheard(m)), Sz.turns(l)):
  %Le0.set.calls(m, L.Who.out{}, L.Side.unheard(L.Link.side(m, L.Who.out{}))) : Tu.Le(Tu.total(_), Sz.turns(l))
  %Equal.sym(Tu.Calls(), L.Link.calls(m), L.Link.calls(l), Equal.cong(Own, Tu.Calls(), z => Own.calls(z), own(m), own(l), e)) : Tu.Le(Tu.total(_), Sz.turns(l))
  K.le.refl(Sz.turns(l))

def heard(ks: L.Us(), +l: L.Link, +m: L.Link, +room: Nat, +o: Bool, +e: Same(l, m), +ho: So(o), hm: {L.Link.main(l) == True{} : Bool}, st: G.Stuck(l), u: So(Tt.so(I.is_user(L.Side.wait(G.one(l))), Maybe.is_some(&2, L.Body, L.Link.ask(l))))) ->
  So(G.Out.moves(L.Line.out(L.Went.first(L.Line.go(L.Side.first(L.Link.side(m, L.Who.out{})), L.What.answer{}, L.Who.out{}, L.Line{unheard(m), L.Puts.evict(ks, Nil{}), room, o}), L.Who.out{}, L.Side.news(L.Link.side(m, L.Who.out{}))), True{}), Sz.turns(l))):
  match ks:
    case Con{+k, +r}:
      +s = {L.Link.side(m, L.Who.out{}) : L.Side}
      +x = {L.Line{unheard(m), [L.Put.evict{Con{k, r}}], room, o} : L.Line}
      +g = {L.Line.go(L.Side.first(s), L.What.answer{}, L.Who.out{}, x) : L.Went}
      moved(Sz.turns(l), L.Went.first(g, L.Who.out{}, L.Side.news(s)), True{}, O.stay.first(Sz.turns(l), g, L.Who.out{}, L.Side.news(s), O.stay.go(L.Side.first(s), Sz.turns(l), L.What.answer{}, L.Who.out{}, x, R.or.l(True{}, Nat.is_lt(Sz.turns(unheard(m)), Sz.turns(l)), {==}))))
    case Nil{}:
      +s = {L.Link.side(m, L.Who.out{}) : L.Side}
      +x = {empty(m, room, o) : L.Line}
      from.row(Sz.turns(l), l, m, room, o, L.Went.first(L.Line.go(L.Side.first(s), L.What.answer{}, L.Who.out{}, x), L.Who.out{}, L.Side.news(s)),
        O.row(Sz.turns(l), L.Side.first(s), L.Who.out{}, L.Side.news(s), x, {==}, ho, turns.same(l, m, e)), e, hm, st, u)

def ended(x: L.Line, +l: L.Link, a: K.P2(Same(l, L.Line.link(x)), {L.Line.is_over(x) == True{} : Bool}), b: Te.Evicts(l, Nil{}, L.Link.cap(l), x), +hu: {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, hm: {L.Link.main(l) == True{} : Bool}, st: G.Stuck(l), u: So(Tt.so(I.is_user(L.Side.wait(G.one(l))), Maybe.is_some(&2, L.Body, L.Link.ask(l))))) ->
  So(G.Out.moves(L.Line.out(L.Link.line(L.Who.out{}, x), True{}), Sz.turns(l))):
  match x a b:
    case L.Line{+m, +rev, +room, +o} Tuple{+e, +ho} Tuple{_, Tuple{_, Tuple{+ks, Tuple{+f, _}}}}:
      +s = {L.Link.side(m, L.Who.out{}) : L.Side}
      %Equal.sym(List<&2, L.Put>, rev, L.Puts.evict(ks, Nil{}), f) : So(G.Out.moves(L.Line.out(L.Link.line(L.Who.out{}, L.Line{m, _, room, o}), True{}), Sz.turns(l)))
      %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(s), None{}, Equal.trans(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(s), L.Side.user(L.Link.side(l, L.Who.out{})), None{}, Equal.cong(Own, Maybe<&2, Ro.Say<L.Body>>, z => Own.user(z), own(m), own(l), e), hu)) :
        So(G.Out.moves(L.Line.out(L.Went.first(L.Line.go(L.Side.first(s), L.What.answer{}, L.Who.out{}, L.Line.user(L.Line{unheard(m), L.Puts.evict(ks, Nil{}), room, o}, _)), L.Who.out{}, L.Side.news(s)), True{}), Sz.turns(l)))
      heard(ks, l, m, room, o, e, ho, hm, st, u)

def end.of(+l: L.Link, hm: {L.Link.main(l) == True{} : Bool}, st: G.Stuck(l), a: G.Asks(l)) -> So(G.Out.moves(L.Link.out_of(l, True{}), Sz.turns(l))):
  match a:
    case Tuple{u, +hu}:
      ended(L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}), l, evict(l, Nil{}, L.Link.cap(l), True{}), Te.evict(l, Nil{}, L.Link.cap(l), True{}, L.Who.out{}), hu, hm, st, u)

# LAW
def end(+l: L.Link) -> G.End.law(l):
  h => st => a => end.of(l, h, st, a)
