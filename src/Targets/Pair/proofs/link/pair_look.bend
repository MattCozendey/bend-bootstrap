# What the message to the outside leaves as it is
# ================================================
#
# Who runs and who is dead, the words of the user, and which role waits for the user. The part from Woken.link to rest is out of flags_more.bend.

import Base
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./traces.bend as Tc
import ./rows.bend as R
import ./roles.bend as Rk9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

type Px is Data:
  Px{runs: Bool, is_dead: Bool, user: Maybe<&2, Ro.Say<L.Body>>, asks: L.Wait}

# a wait without the calls that can end it now
def bare(x: L.Wait) -> L.Wait:
  match x:
    case L.Wait.named{cs, _}:
      L.Wait.named{cs, Nil{}}
    case L.Wait.any{}:
      L.Wait.any{}
    case L.Wait.none{}:
      L.Wait.none{}
    case L.Wait.user{}:
      L.Wait.user{}

def px(s: L.Side) -> Px:
  match s:
    case L.Side{_, _, _, _, _, wait, _, _, _, user, _, _, runs, is_dead}:
      Px{runs, is_dead, user, bare(wait)}

def with.asks(x: Px, b: L.Wait) -> Px:
  match x:
    case Px{r, d, u, _}:
      Px{r, d, u, b}

type Pk is Data:
  Pk{one: Px, two: Px, out: Px, idle: Bool}

def pk(l: L.Link) -> Pk:
  match l:
    case L.Link{_, _, _, _, _, _, one, two, +out, _, _, _, _, _}:
      Pk{px(one), px(two), px(out), L.Side.is_idle(out)}

def On(-l: L.Link, -m: L.Link) -> Data:
  {pk(m) == pk(l) : Pk}

def self(-l: L.Link) -> On(l, l):
  {==}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: On(l, m), b: On(m, n)) -> On(l, n):
  Equal.trans(Pk, pk(n), pk(m), pk(l), b, a)

def set(l: L.Link, w: L.Who, -s: L.Side, e: {px(s) == px(L.Link.side(l, w)) : Px}, i: {L.Side.is_idle(s) == L.Side.is_idle(L.Link.side(l, w)) : Bool}) -> On(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{_, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.one{}:
      Equal.cong(Px, Pk, z => Pk{z, px(two), px(out), L.Side.is_idle(out)}, px(s), px(one), e)
    case L.Link{_, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.two{}:
      Equal.cong(Px, Pk, z => Pk{px(one), z, px(out), L.Side.is_idle(out)}, px(s), px(two), e)
    case L.Link{_, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.out{}:
      Equal.trans(Pk, Pk{px(one), px(two), px(s), L.Side.is_idle(s)}, Pk{px(one), px(two), px(out), L.Side.is_idle(s)}, Pk{px(one), px(two), px(out), L.Side.is_idle(out)}, Equal.cong(Px, Pk, z => Pk{px(one), px(two), z, L.Side.is_idle(s)}, px(s), px(out), e),
        Equal.cong(Bool, Pk, z => Pk{px(one), px(two), px(out), z}, L.Side.is_idle(s), L.Side.is_idle(out), i))

def px.wait(s: L.Side, -y: L.Wait) -> {px(L.Side.with_wait(s, y)) == with.asks(px(s), bare(y)) : Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def px.asks(s: L.Side) -> {with.asks(px(s), bare(L.Side.wait(s))) == px(s) : Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def idle.wait(s: L.Side, -y: L.Wait) -> {L.Side.is_idle(L.Side.with_wait(s, y)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}

def Woken.link(x: L.Woken) -> L.Link:
  match x:
    case L.Woken{l, _}:
      l

def wait.near(x: L.Wait, +l: L.Link, +w: L.Who, +e: {L.Side.wait(L.Link.side(l, w)) == x : L.Wait}) -> On(l, Woken.link(L.Wait.near(x, l, w))):
  match x e:
    case L.Wait.named{+cs, +wake} +e:
      +s = {L.Link.side(l, w) : L.Side}
      +y = {L.Wait.named{cs, L.Calls.near(wake, l, w)} : L.Wait}
      set(l, w, L.Side.with_wait(s, y), Equal.trans(Px, px(L.Side.with_wait(s, y)), with.asks(px(s), L.Wait.named{cs, Nil{}}), px(s), px.wait(s, y), (%e : {with.asks(px(s), bare(_)) == px(s) : Px}; px.asks(s))), idle.wait(s, y))
    case L.Wait.any{} _:
      self(l)
    case L.Wait.none{} _:
      self(l)
    case L.Wait.user{} _:
      self(l)

def near.if(b: Bool, +l: L.Link, +w: L.Who) -> On(l, Woken.link(L.Woken.if(b, l, w))):
  match b:
    case True{}:
      wait.near(L.Side.wait(L.Link.side(l, w)), l, w, {==})
    case False{}:
      self(l)

# LAW: a look at what the other role has
def near(+l: L.Link, +w: L.Who) -> On(l, Woken.link(L.Link.near(l, w))):
  near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), l, w)

def Rest.link(x: L.Rest) -> L.Link:
  match x:
    case L.Rest{l, _}:
      l

def woken.rest(x: L.Woken, -w: L.Who, -l: L.Link, h: On(l, Woken.link(x))) -> On(l, Rest.link(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}:
      h

def rest.all(x: L.Rest, b: Bool, -l: L.Link, h: On(l, Rest.link(x))) -> On(l, Rest.link(L.Rest.all(x, b))):
  match x b:
    case L.Rest{_, _} True{}:
      h
    case L.Rest{_, _} False{}:
      h

def rest.or(x: L.Rest, more: L.Link -> L.Rest, +l: L.Link, h: On(l, Rest.link(x)), ih: @+k: L.Link -> On(k, Rest.link(more(k)))) -> On(l, Rest.link(L.Rest.or(x, more))):
  match x:
    case L.Rest{_, Some{_}}:
      h
    case L.Rest{+k, None{}}:
      then(l, k, Rest.link(more(k)), h, ih(k))

def rest(b: Bool, +l: L.Link, +o: Bool) -> On(l, Rest.link(L.Link.rest(b, l, o))):
  match b:
    case True{}:
      rest.all(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), o || Bool.not(L.Link.runs(l)), l, woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}, l, near(l, L.Who.one{})))
    case False{}:
      rest.all(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})), Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{}))), l,
        rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), l, woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}, l, near(l, L.Who.one{})),
          +m => rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}, m, woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}, m, near(m, L.Who.two{})), +k => self(k))))

def ask_said.is(l: L.Link) -> On(l, L.Link.ask_said(l)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def gone.is(l: L.Link, -ns: L.Us()) -> On(l, L.Link.with_gone(l, ns)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def Out.link(x: L.Out) -> L.Link:
  match x:
    case L.Out{l, _}:
      l

def said.end(x: L.Said, y: L.Rest, +l: L.Link, h: On(l, Rest.link(y))) -> On(l, Out.link(L.Said.end(x, y))):
  match x y:
    case L.Said{_, _} L.Rest{+k, _}:
      then(l, k, L.Link.ask_said(k), h, ask_said.is(k))

# LAW: from the row to the message
def out(x: L.Line, +b: Bool) -> On(L.Line.link(x), Out.link(L.Line.out(x, b))):
  match x:
    case L.Line{+l, +rev, _, _}:
      +o = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))) : Bool}
      said.end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), L.Rest.all(L.Link.rest(L.Link.main(l), l, b), o), l, rest.all(L.Link.rest(L.Link.main(l), l, b), o, l, rest(L.Link.main(l), l, b)))

# A row is quiet for the roles
# ----------------------------

def pc(c: Tc.CalmSide) -> Px:
  match c:
    case Tc.CalmSide{_, _, wait, _, _, user, runs, is_dead}:
      Px{runs, is_dead, user, bare(wait)}

def of.calm(c: Tc.Calm, w: L.Who) -> Px:
  match c w:
    case Tc.Calm{_, _, _, _, one, _, _, _, _, _, _} L.Who.one{}:
      pc(one)
    case Tc.Calm{_, _, _, _, _, two, _, _, _, _, _} L.Who.two{}:
      pc(two)
    case Tc.Calm{_, _, _, _, _, _, out, _, _, _, _} L.Who.out{}:
      pc(out)

def less.is(s: L.Side) -> {pc(R.less(Tc.calm.side(s))) == px(s) : Px}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def calm.is(l: L.Link, w: L.Who, r: Rk9.is.role(w)) -> {of.calm(R.aside(Tc.calm(l), L.Who.out{}), w) == px(L.Link.side(l, w)) : Px}:
  match l w:
    case L.Link{_, _, _, _, _, _, one, _, _, _, _, _, _, _} L.Who.one{}:
      less.is(one)
    case L.Link{_, _, _, _, _, _, _, two, _, _, _, _, _, _} L.Who.two{}:
      less.is(two)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Empty.absurd({of.calm(R.aside(Tc.calm(l), L.Who.out{}), L.Who.out{}) == px(L.Link.side(l, L.Who.out{})) : Px}, r)

def Same(-l: L.Link, -m: L.Link, -w: L.Who) -> Data:
  {px(L.Link.side(m, w)) == px(L.Link.side(l, w)) : Px}

# LAW: what a row to the outside leaves
def quiet(+l: L.Link, +m: L.Link, +w: L.Who, +r: Rk9.is.role(w), e: {R.aside(Tc.calm(m), L.Who.out{}) == R.aside(Tc.calm(l), L.Who.out{}) : Tc.Calm}) -> Same(l, m, w):
  %calm.is(m, w, r) : {_ == px(L.Link.side(l, w)) : Px}
  %calm.is(l, w, r) : {of.calm(R.aside(Tc.calm(m), L.Who.out{}), w) == _ : Px}
  Equal.cong(Tc.Calm, Px, z => of.calm(z, w), R.aside(Tc.calm(m), L.Who.out{}), R.aside(Tc.calm(l), L.Who.out{}), e)

def pk.at(x: Pk, w: L.Who) -> Px:
  match x w:
    case Pk{a, _, _, _} L.Who.one{}:
      a
    case Pk{_, b, _, _} L.Who.two{}:
      b
    case Pk{_, _, c, _} L.Who.out{}:
      c

def pk.idle(x: Pk) -> Bool:
  match x:
    case Pk{_, _, _, b}:
      b

def pk.is(l: L.Link, w: L.Who) -> {pk.at(pk(l), w) == px(L.Link.side(l, w)) : Px}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def idle.is(l: L.Link) -> {pk.idle(pk(l)) == L.Side.is_idle(L.Link.side(l, L.Who.out{})) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def same.on(+l: L.Link, +m: L.Link, +w: L.Who, e: On(l, m)) -> Same(l, m, w):
  %pk.is(m, w) : {_ == px(L.Link.side(l, w)) : Px}
  %pk.is(l, w) : {pk.at(pk(m), w) == _ : Px}
  Equal.cong(Pk, Px, z => pk.at(z, w), pk(m), pk(l), e)

def awake.on(+l: L.Link, +m: L.Link, e: On(l, m), h: R.Awake(l, L.Who.out{})) -> R.Awake(m, L.Who.out{}):
  Equal.trans(Bool, L.Side.is_idle(L.Link.side(m, L.Who.out{})), L.Side.is_idle(L.Link.side(l, L.Who.out{})), True{}, (%idle.is(m) : {_ == L.Side.is_idle(L.Link.side(l, L.Who.out{})) : Bool}; (%idle.is(l) : {pk.idle(pk(m)) == _ : Bool}; Equal.cong(Pk, Bool, z => pk.idle(z), pk(m), pk(l), e))), h)

def same.then(-l: L.Link, -m: L.Link, -n: L.Link, -w: L.Who, a: Same(l, m, w), b: Same(m, n, w)) -> Same(l, n, w):
  Equal.trans(Px, px(L.Link.side(n, w)), px(L.Link.side(m, w)), px(L.Link.side(l, w)), b, a)

# What it says
# ------------

def Px.runs(x: Px) -> Bool:
  match x:
    case Px{r, _, _, _}:
      r

def Px.dead(x: Px) -> Bool:
  match x:
    case Px{_, d, _, _}:
      d

def Px.user(x: Px) -> Maybe<&2, Ro.Say<L.Body>>:
  match x:
    case Px{_, _, u, _}:
      u

def Px.asks(x: Px) -> Bool:
  match x:
    case Px{_, _, _, a}:
      I.is_user(a)

def Px.names(x: Px) -> L.Us():
  match x:
    case Px{_, _, _, a}:
      I.Wait.names(a)

def runs.is(s: L.Side) -> {Px.runs(px(s)) == L.Side.runs(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dead.is(s: L.Side) -> {Px.dead(px(s)) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user.is(s: L.Side) -> {Px.user(px(s)) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def asks.is(s: L.Side) -> {Px.asks(px(s)) == I.is_user(L.Side.wait(s)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}:
      {==}

def names.is(s: L.Side) -> {Px.names(px(s)) == I.Wait.names(L.Side.wait(s)) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}:
      {==}

def runs.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m, w)) -> {I.s.runs(m, w) == I.s.runs(l, w) : Bool}:
  %runs.is(L.Link.side(m, w)) : {_ == I.s.runs(l, w) : Bool}
  %runs.is(L.Link.side(l, w)) : {Px.runs(px(L.Link.side(m, w))) == _ : Bool}
  Equal.cong(Px, Bool, z => Px.runs(z), px(L.Link.side(m, w)), px(L.Link.side(l, w)), e)

def dead.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m, w)) -> {I.s.dead(m, w) == I.s.dead(l, w) : Bool}:
  %dead.is(L.Link.side(m, w)) : {_ == I.s.dead(l, w) : Bool}
  %dead.is(L.Link.side(l, w)) : {Px.dead(px(L.Link.side(m, w))) == _ : Bool}
  Equal.cong(Px, Bool, z => Px.dead(z), px(L.Link.side(m, w)), px(L.Link.side(l, w)), e)

def user.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m, w)) -> {L.Side.user(L.Link.side(m, w)) == L.Side.user(L.Link.side(l, w)) : Maybe<&2, Ro.Say<L.Body>>}:
  %user.is(L.Link.side(m, w)) : {_ == L.Side.user(L.Link.side(l, w)) : Maybe<&2, Ro.Say<L.Body>>}
  %user.is(L.Link.side(l, w)) : {Px.user(px(L.Link.side(m, w))) == _ : Maybe<&2, Ro.Say<L.Body>>}
  Equal.cong(Px, Maybe<&2, Ro.Say<L.Body>>, z => Px.user(z), px(L.Link.side(m, w)), px(L.Link.side(l, w)), e)

def asks.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m, w)) -> {I.is_user(L.Side.wait(L.Link.side(m, w))) == I.is_user(L.Side.wait(L.Link.side(l, w))) : Bool}:
  %asks.is(L.Link.side(m, w)) : {_ == I.is_user(L.Side.wait(L.Link.side(l, w))) : Bool}
  %asks.is(L.Link.side(l, w)) : {Px.asks(px(L.Link.side(m, w))) == _ : Bool}
  Equal.cong(Px, Bool, z => Px.asks(z), px(L.Link.side(m, w)), px(L.Link.side(l, w)), e)

def names.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m, w)) -> {I.Wait.names(L.Side.wait(L.Link.side(m, w))) == I.Wait.names(L.Side.wait(L.Link.side(l, w))) : L.Us()}:
  %names.is(L.Link.side(m, w)) : {_ == I.Wait.names(L.Side.wait(L.Link.side(l, w))) : L.Us()}
  %names.is(L.Link.side(l, w)) : {Px.names(px(L.Link.side(m, w))) == _ : L.Us()}
  Equal.cong(Px, L.Us(), z => Px.names(z), px(L.Link.side(m, w)), px(L.Link.side(l, w)), e)
