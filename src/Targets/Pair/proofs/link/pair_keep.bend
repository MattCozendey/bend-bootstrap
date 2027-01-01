# A step that no talk sees
# ========================
#
# The link goes from l to m, and no side says or hears a thing. So the state of the pair stays right for the same talks.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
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
import ./release_run.bend as Rn
import ./rows.bend as R
import ./line.bend as Ln
import ./row_start.bend as Rw
import ./row_cancel.bend as Rl
import ./supply.bend as Su
import ./near.bend as Nr
import ./roles.bend as Rk
import ./pair_awake.bend as Bo
import ./says_law.bend as Sl
import ./pair_state.bend as Ps

# f with another link
def to(+f: R.Fix, +m: L.Link) -> R.Fix:
  R.Fix{R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), m, R.Fix.w(f), R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f)}

# what the side w does not see. The blocks can lose users
def Aside(-d: I.Items(), -l: L.Link, -m: L.Link, +w: L.Who) -> Data:
  K.P2(Ta.Others(d, l, m, w), R.Quiet(l, m, w))

# no side sees a thing: a step of the outside, and as well one of role one
def Keep(-d: I.Items(), -l: L.Link, -m: L.Link) -> Data:
  K.P2(Aside(d, l, m, L.Who.out{}), K.P2(Aside(d, l, m, L.Who.one{}), Rn.Fewer(l, m)))

# What all sides share
# --------------------

def Calm.ask(c: Tc.Calm) -> Maybe<&2, L.Body>:
  match c:
    case Tc.Calm{_, _, _, _, _, _, _, _, x, _, _}:
      x

def Calm.asked(c: Tc.Calm) -> L.Us():
  match c:
    case Tc.Calm{_, _, _, _, _, _, _, _, _, x, _}:
      x

def see.ask(l: L.Link, w: L.Who) -> {Calm.ask(R.aside(Tc.calm(l), w)) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def see.asked(l: L.Link, w: L.Who) -> {Calm.asked(R.aside(Tc.calm(l), w)) == I.asked(l) : L.Us()}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def quiet.calm(+l: L.Link, +m: L.Link, +w: L.Who, q: R.Quiet(l, m, w)) -> {R.aside(Tc.calm(m), w) == R.aside(Tc.calm(l), w) : Tc.Calm}:
  match q:
    case Tuple{a, _}:
      a

def ask.eq(+l: L.Link, +m: L.Link, +w: L.Who, q: R.Quiet(l, m, w)) -> {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  %see.ask(m, w) : {_ == L.Link.ask(l) : Maybe<&2, L.Body>}
  %see.ask(l, w) : {Calm.ask(R.aside(Tc.calm(m), w)) == _ : Maybe<&2, L.Body>}
  Equal.cong(Tc.Calm, Maybe<&2, L.Body>, z => Calm.ask(z), R.aside(Tc.calm(m), w), R.aside(Tc.calm(l), w), quiet.calm(l, m, w, q))

def asked.eq(+l: L.Link, +m: L.Link, +w: L.Who, q: R.Quiet(l, m, w)) -> {I.asked(m) == I.asked(l) : L.Us()}:
  %see.asked(m, w) : {_ == I.asked(l) : L.Us()}
  %see.asked(l, w) : {Calm.asked(R.aside(Tc.calm(m), w)) == _ : L.Us()}
  Equal.cong(Tc.Calm, L.Us(), z => Calm.asked(z), R.aside(Tc.calm(m), w), R.aside(Tc.calm(l), w), quiet.calm(l, m, w, q))

def main.eq(+l: L.Link, +m: L.Link, +w: L.Who, q: R.Quiet(l, m, w)) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  %Rl.aside.main(m, w) : {_ == L.Link.main(l) : Bool}
  %Rl.aside.main(l, w) : {Rl.Calm.main(R.aside(Tc.calm(m), w)) == _ : Bool}
  Equal.cong(Tc.Calm, Bool, z => Rl.Calm.main(z), R.aside(Tc.calm(m), w), R.aside(Tc.calm(l), w), quiet.calm(l, m, w, q))

def user.eq(+l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, +h: R.Quiet(l, m, w)) -> {L.Side.user(L.Link.side(m, v)) == L.Side.user(L.Link.side(l, v)) : Maybe<&2, Ro.Say<L.Body>>}:
  %Rk.see.user(L.Link.side(m, v)) : {_ == L.Side.user(L.Link.side(l, v)) : Maybe<&2, Ro.Say<L.Body>>}
  %Rk.see.user(L.Link.side(l, v)) : {Rk.Side.user(R.less(Tc.calm.side(L.Link.side(m, v)))) == _ : Maybe<&2, Ro.Say<L.Body>>}
  Equal.cong(Tc.CalmSide, Maybe<&2, Ro.Say<L.Body>>, z => Rk.Side.user(z), R.less(Tc.calm.side(L.Link.side(m, v))), R.less(Tc.calm.side(L.Link.side(l, v))), Rk.side.eq(l, m, w, v, e, h))

# What role one waits for
# -----------------------

type Wants is Data:
  Wants{wait: L.Wait, runs: Bool, user: Maybe<&2, Ro.Say<L.Body>>}

# all that the word of the user and the request look at. The calls that a wait still looks at do not matter
def wants(s: L.Side) -> Wants:
  match s:
    case L.Side{_, _, _, _, _, wait, _, _, _, user, _, _, runs, _}:
      Wants{Nr.blur.wait(wait), runs, user}

def Wants.of(s: Tc.CalmSide) -> Wants:
  match s:
    case Tc.CalmSide{_, _, wait, _, _, user, runs, _}:
      Wants{Nr.blur.wait(wait), runs, user}

def see.wants(s: L.Side) -> {Wants.of(R.less(Tc.calm.side(s))) == wants(s) : Wants}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def One(-l: L.Link, -m: L.Link) -> Data:
  {wants(L.Link.side(m, L.Who.one{})) == wants(L.Link.side(l, L.Who.one{})) : Wants}

def one.eq(+l: L.Link, +m: L.Link, +w: L.Who, +e: {L.Who.is_same(w, L.Who.one{}) == False{} : Bool}, +q: R.Quiet(l, m, w)) -> One(l, m):
  %see.wants(L.Link.side(m, L.Who.one{})) : {_ == wants(L.Link.side(l, L.Who.one{})) : Wants}
  %see.wants(L.Link.side(l, L.Who.one{})) : {Wants.of(R.less(Tc.calm.side(L.Link.side(m, L.Who.one{})))) == _ : Wants}
  Equal.cong(Tc.CalmSide, Wants, z => Wants.of(z), R.less(Tc.calm.side(L.Link.side(m, L.Who.one{}))), R.less(Tc.calm.side(L.Link.side(l, L.Who.one{}))), Rk.side.eq(l, m, w, L.Who.one{}, e, q))

def Wants.wait(x: Wants) -> L.Wait:
  match x:
    case Wants{a, _, _}:
      a

def Wants.runs(x: Wants) -> Bool:
  match x:
    case Wants{_, a, _}:
      a

def Wants.word(x: Wants) -> Bool:
  match x:
    case Wants{_, _, a}:
      Maybe.is_some(&2, Ro.Say<L.Body>, a)

def wants.wait(s: L.Side) -> {Wants.wait(wants(s)) == Nr.blur.wait(L.Side.wait(s)) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wants.runs(s: L.Side) -> {Wants.runs(wants(s)) == L.Side.runs(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wants.word(s: L.Side) -> {Wants.word(wants(s)) == Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(s)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def one.wait(+l: L.Link, +m: L.Link, e: One(l, m)) -> {Nr.blur.wait(L.Side.wait(L.Link.side(m, L.Who.one{}))) == Nr.blur.wait(L.Side.wait(L.Link.side(l, L.Who.one{}))) : L.Wait}:
  %wants.wait(L.Link.side(m, L.Who.one{})) : {_ == Nr.blur.wait(L.Side.wait(L.Link.side(l, L.Who.one{}))) : L.Wait}
  %wants.wait(L.Link.side(l, L.Who.one{})) : {Wants.wait(wants(L.Link.side(m, L.Who.one{}))) == _ : L.Wait}
  Equal.cong(Wants, L.Wait, z => Wants.wait(z), wants(L.Link.side(m, L.Who.one{})), wants(L.Link.side(l, L.Who.one{})), e)

def user.blur(x: L.Wait) -> {I.is_user(Nr.blur.wait(x)) == I.is_user(x) : Bool}:
  match x:
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}
    case L.Wait.named{_, _}:
      {==}
    case L.Wait.any{}:
      {==}

def is.user(x: L.Wait, h: {I.is_user(x) == True{} : Bool}) -> {x == L.Wait.user{} : L.Wait}:
  match x:
    case L.Wait.none{}:
      K.ff({L.Wait.none{} == L.Wait.user{} : L.Wait}, h)
    case L.Wait.user{}:
      {==}
    case L.Wait.named{+a, +b}:
      K.ff({L.Wait.named{a, b} == L.Wait.user{} : L.Wait}, h)
    case L.Wait.any{}:
      K.ff({L.Wait.any{} == L.Wait.user{} : L.Wait}, h)

def one.user(+l: L.Link, +m: L.Link, e: One(l, m)) -> {I.is_user(L.Side.wait(L.Link.side(m, L.Who.one{}))) == I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) : Bool}:
  %user.blur(L.Side.wait(L.Link.side(m, L.Who.one{}))) : {_ == I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) : Bool}
  %user.blur(L.Side.wait(L.Link.side(l, L.Who.one{}))) : {I.is_user(Nr.blur.wait(L.Side.wait(L.Link.side(m, L.Who.one{})))) == _ : Bool}
  Equal.cong(L.Wait, Bool, z => I.is_user(z), Nr.blur.wait(L.Side.wait(L.Link.side(m, L.Who.one{}))), Nr.blur.wait(L.Side.wait(L.Link.side(l, L.Who.one{}))), one.wait(l, m, e))

def one.runs(+l: L.Link, +m: L.Link, e: One(l, m)) -> {I.s.runs(m, L.Who.one{}) == I.s.runs(l, L.Who.one{}) : Bool}:
  %wants.runs(L.Link.side(m, L.Who.one{})) : {_ == I.s.runs(l, L.Who.one{}) : Bool}
  %wants.runs(L.Link.side(l, L.Who.one{})) : {Wants.runs(wants(L.Link.side(m, L.Who.one{}))) == _ : Bool}
  Equal.cong(Wants, Bool, z => Wants.runs(z), wants(L.Link.side(m, L.Who.one{})), wants(L.Link.side(l, L.Who.one{})), e)

def one.word(+l: L.Link, +m: L.Link, e: One(l, m)) -> {I.s.word(m, L.Who.one{}) == I.s.word(l, L.Who.one{}) : Bool}:
  %wants.word(L.Link.side(m, L.Who.one{})) : {_ == I.s.word(l, L.Who.one{}) : Bool}
  %wants.word(L.Link.side(l, L.Who.one{})) : {Wants.word(wants(L.Link.side(m, L.Who.one{}))) == _ : Bool}
  Equal.cong(Wants, Bool, z => Wants.word(z), wants(L.Link.side(m, L.Who.one{})), wants(L.Link.side(l, L.Who.one{})), e)

def is.asked(+l: L.Link, +m: L.Link, +aw: Ro.Wait, +tw: Ro.Wait, +e: One(l, m), h: {I.is.asked(l, aw, tw) == True{} : Bool}) -> {I.is.asked(m, aw, tw) == True{} : Bool}:
  %Equal.sym(Bool, I.is_user(L.Side.wait(L.Link.side(m, L.Who.one{}))), I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), one.user(l, m, e)) :
    {Tt.same(_ && Bool.not(I.s.runs(m, L.Who.one{})) && Bool.not(I.s.word(m, L.Who.one{})), I.Wait.is_asking(tw)) && Tt.so(I.Wait.is_asking(tw), Tt.same(I.Wait.is_begin(aw), I.Wait.is_begin(tw))) == True{} : Bool}
  %Equal.sym(Bool, I.s.runs(m, L.Who.one{}), I.s.runs(l, L.Who.one{}), one.runs(l, m, e)) :
    {Tt.same(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(_) && Bool.not(I.s.word(m, L.Who.one{})), I.Wait.is_asking(tw)) && Tt.so(I.Wait.is_asking(tw), Tt.same(I.Wait.is_begin(aw), I.Wait.is_begin(tw))) == True{} : Bool}
  %Equal.sym(Bool, I.s.word(m, L.Who.one{}), I.s.word(l, L.Who.one{}), one.word(l, m, e)) :
    {Tt.same(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(I.s.runs(l, L.Who.one{})) && Bool.not(_), I.Wait.is_asking(tw)) && Tt.so(I.Wait.is_asking(tw), Tt.same(I.Wait.is_begin(aw), I.Wait.is_begin(tw))) == True{} : Bool}
  h

def asked(+l: L.Link, +m: L.Link, +a: Ro.Talk, +t: Ro.Talk, +e: One(l, m), +ek: {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}, h: W.Asked(l, a, t)) -> W.Asked(m, a, t):
  match h:
    case Tuple{x, Tuple{y, Tuple{z, r}}}:
      Tuple{is.asked(l, m, W.wait(a), W.wait(t), e, x), Tuple{y, Tuple{Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), None{}, ek, z), (%Equal.sym(Bool, I.s.word(m, L.Who.one{}), I.s.word(l, L.Who.one{}), one.word(l, m, e)) : W.Rests(_ && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t)); r)}}}

def asks(+f: R.Fix, +m: L.Link, +a: Ro.Talk, +n: U32, +size: Nat, +e: One(R.Fix.l0(f), m), h: Ps.Asks(f, a, n, size)) -> Ps.Asks(to(f, m), a, n, size):
  match h:
    case Tuple{q, Tuple{ns, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{x6, Tuple{x7, Tuple{x8, x9}}}}}}}}}}:
      Tuple{q, Tuple{ns, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{x6, Tuple{is.user(L.Side.wait(L.Link.side(m, L.Who.one{})), Equal.trans(Bool, I.is_user(L.Side.wait(L.Link.side(m, L.Who.one{}))), I.is_user(L.Side.wait(L.Link.side(R.Fix.l0(f), L.Who.one{}))), True{}, one.user(R.Fix.l0(f), m, e), Equal.cong(L.Wait, Bool, z => I.is_user(z), L.Side.wait(L.Link.side(R.Fix.l0(f), L.Who.one{})), L.Wait.user{}, x7))),
        Tuple{Equal.trans(Bool, I.s.runs(m, L.Who.one{}), I.s.runs(R.Fix.l0(f), L.Who.one{}), False{}, one.runs(R.Fix.l0(f), m, e), x8), Equal.trans(Bool, I.s.word(m, L.Who.one{}), I.s.word(R.Fix.l0(f), L.Who.one{}), False{}, one.word(R.Fix.l0(f), m, e), x9)}}}}}}}}}}

def owes(k: Maybe<&2, L.Body>, +f: R.Fix, +m: L.Link, +a: Ro.Talk, +e: One(R.Fix.l0(f), m), +ek: {L.Link.ask(m) == L.Link.ask(R.Fix.l0(f)) : Maybe<&2, L.Body>}, h: Ps.Owes(f, a, k)) -> Ps.Owes(to(f, m), a, k):
  match k:
    case None{}:
      asked(R.Fix.l0(f), m, a, R.Fix.t(f), e, ek, h)
    case Some{L.Body{+n, +size}}:
      asks(f, m, a, n, size, e, h)

# the words of the user do not speak of the link
def speaks(k: Maybe<&2, Ro.Say<L.Body>>, +f: R.Fix, +m: L.Link, +a: Ro.Talk, h: Ln.Speaks(Sl.first(f, a), k)) -> Ln.Speaks(Sl.first(to(f, m), a), k):
  match k:
    case None{}:
      Unit{}
    case Some{Ro.Say.begin{_}}:
      h
    case Some{Ro.Say.response{_}}:
      h
    case Some{Ro.Say.submit{_, _}}:
      h
    case Some{Ro.Say.value{_, _}}:
      h
    case Some{Ro.Say.cancel{_}}:
      h
    case Some{Ro.Say.local{_}}:
      h
    case Some{Ro.Say.evict{_}}:
      h
    case Some{Ro.Say.welcome{_}}:
      h

# The state
# ---------

def Stood(+f: R.Fix, +m: L.Link) -> Data:
  St.Fine(m, Rw.base(f), Nil{}, 0n, 0n)

def stood.spots(+f: R.Fix, +m: L.Link, h: Stood(f, m)) -> W.Spots(y => I.Local(m, R.Fix.d(f), R.Fix.g(f), I.X.none(), y)):
  Fr.fine.spots(m, Rw.base(f), Nil{}, 0n, 0n, h)

def seat(+f: R.Fix, +m: L.Link, +v: L.Who, +u: Ro.Talk, +r: Rk.is.role(v), +e: {L.Who.is_same(L.Who.out{}, v) == False{} : Bool}, +fm: Stood(f, m), k: Aside(R.Fix.d(f), R.Fix.l0(f), m, L.Who.out{}), h: Ps.Seat(R.Fix.l0(f), R.Fix.d(f), v, u)) -> Ps.Seat(m, R.Fix.d(f), v, u):
  match k:
    case Tuple{+o, +q}:
      Rk.role(R.Fix.l0(f), m, R.Fix.d(f), R.Fix.g(f), L.Who.out{}, v, u, r, e, q, o, stood.spots(f, m, fm), h)

def dead.main(+l: L.Link, +m: L.Link, +b: Bool, +q: R.Quiet(l, m, L.Who.out{}), h: Su.Fa(b && I.s.dead(l, L.Who.one{}))) -> Su.Fa(b && I.s.dead(m, L.Who.one{})):
  %Equal.sym(Bool, I.s.dead(m, L.Who.one{}), I.s.dead(l, L.Who.one{}), Rk.dead.eq(l, m, L.Who.out{}, L.Who.one{}, {==}, q)) : Su.Fa(b && _)
  h

# LAW: no talk sees the step, so all holds after it
def holds(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: L.Link, +fm: Stood(f, m), k: Keep(R.Fix.d(f), R.Fix.l0(f), m), tm: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) -> Tk.Tokens(R.Fix.r(f), m, R.Fix.d(f)), h: Ps.Holds(f, a, b)) -> Ps.Holds(to(f, m), a, b):
  match k h:
    case Tuple{Tuple{+o, +q}, Tuple{Tuple{+o1, +q1}, w}} Tuple{tk0, Tuple{Tuple{_, Tuple{bl, Tuple{hp, Tuple{+tk, aw}}}}, Tuple{e, Tuple{nd, Tuple{sa, sb}}}}}:
      Tuple{tm(tk0), Tuple{Tuple{fm, Tuple{Bl.fewer(R.Fix.l0(f), m, R.mean(f), w, bl), Tuple{hp, Tuple{Rk.out(R.Fix.l0(f), m, R.Fix.d(f), L.Who.one{}, R.Fix.t(f), {==}, o1, tk),
        Bo.awake.eq(R.Fix.l0(f), m, L.Who.out{}, Rk.runs.eq(R.Fix.l0(f), m, L.Who.one{}, L.Who.out{}, {==}, q1), Rk.dead.eq(R.Fix.l0(f), m, L.Who.one{}, L.Who.out{}, {==}, q1), aw)}}}},
        Tuple{Equal.trans(Bool, R.Fix.main(f), L.Link.main(R.Fix.l0(f)), L.Link.main(m), e, Equal.sym(Bool, L.Link.main(m), L.Link.main(R.Fix.l0(f)), main.eq(R.Fix.l0(f), m, L.Who.out{}, q))),
          Tuple{dead.main(R.Fix.l0(f), m, R.Fix.main(f), q, nd), Tuple{seat(f, m, L.Who.one{}, a, Unit{}, {==}, fm, Tuple{o, q}, sa), seat(f, m, L.Who.two{}, b, Unit{}, {==}, fm, Tuple{o, q}, sb)}}}}}

def keep.quiet(-d: I.Items(), -l: L.Link, -m: L.Link, k: Keep(d, l, m)) -> R.Quiet(l, m, L.Who.out{}):
  match k:
    case Tuple{Tuple{_, q}, _}:
      q

# In a step
# ---------

# what the word and the request look at stays
def Asking(-l: L.Link, -m: L.Link) -> Data:
  K.P2(One(l, m), K.P2({L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}, {I.asked(m) == I.asked(l) : L.Us()}))

def Wants.user(x: Wants) -> Maybe<&2, Ro.Say<L.Body>>:
  match x:
    case Wants{_, _, a}:
      a

def wants.user(s: L.Side) -> {Wants.user(wants(s)) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def one.said(+l: L.Link, +m: L.Link, e: One(l, m)) -> {L.Side.user(L.Link.side(m, L.Who.one{})) == L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Ro.Say<L.Body>>}:
  %wants.user(L.Link.side(m, L.Who.one{})) : {_ == L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Ro.Say<L.Body>>}
  %wants.user(L.Link.side(l, L.Who.one{})) : {Wants.user(wants(L.Link.side(m, L.Who.one{}))) == _ : Maybe<&2, Ro.Say<L.Body>>}
  Equal.cong(Wants, Maybe<&2, Ro.Say<L.Body>>, z => Wants.user(z), wants(L.Link.side(m, L.Who.one{})), wants(L.Link.side(l, L.Who.one{})), e)

# what Mid has beside Holds
def Between(+f: R.Fix, +a: Ro.Talk) -> Type:
  K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, K.P2({I.asked(R.Fix.l0(f)) == Nil{} : L.Us()}, Ln.Speaks(Sl.first(f, a), L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{}))))) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))

# LAW: what is asked stays so when all else holds
def between(+f: R.Fix, +a: Ro.Talk, +m: L.Link, k: Asking(R.Fix.l0(f), m), h: Between(f, a)) -> Between(to(f, m), a):
  match k h:
    case Tuple{+e, Tuple{+ea, +es}} Tuple{Tuple{tw, Tuple{ek, sp}}, ow}:
      Tuple{Tuple{tw, Tuple{Equal.trans(L.Us(), I.asked(m), I.asked(R.Fix.l0(f)), Nil{}, es, ek),
        (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, L.Who.one{})), L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})), one.said(R.Fix.l0(f), m, e)) : Ln.Speaks(Sl.first(to(f, m), a), _); speaks(L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})), f, m, a, sp))}},
        (%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(R.Fix.l0(f)), ea) : Ps.Owes(to(f, m), a, _); owes(L.Link.ask(R.Fix.l0(f)), f, m, a, e, ea, ow))}

def asking.quiet(+l: L.Link, +m: L.Link, +w: L.Who, +e: {L.Who.is_same(w, L.Who.one{}) == False{} : Bool}, +q: R.Quiet(l, m, w)) -> Asking(l, m):
  Tuple{one.eq(l, m, w, e, q), Tuple{ask.eq(l, m, w, q), asked.eq(l, m, w, q)}}

# LAW: also in a step
def mid(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: L.Link, +fm: Stood(f, m), +k: Keep(R.Fix.d(f), R.Fix.l0(f), m), tm: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) -> Tk.Tokens(R.Fix.r(f), m, R.Fix.d(f)), h: Ps.Mid(f, a, b)) -> Ps.Mid(to(f, m), a, b):
  match h:
    case Tuple{x, y}:
      Tuple{holds(f, a, b, m, fm, k, tm, x), between(f, a, m, asking.quiet(R.Fix.l0(f), m, L.Who.out{}, {==}, keep.quiet(R.Fix.d(f), R.Fix.l0(f), m, k)), y)}
