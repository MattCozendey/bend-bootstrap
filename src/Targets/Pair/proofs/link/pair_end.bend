# The end of main
# ===============
#
# A main pair has a number that falls with each step (pair_main.bend). Here: that number, and what the start of a step says of main.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./rows.bend as R
import ./says_law.bend as Sl
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp
import ./pair_last.bend as La
import ./pair_talk.bend as Pt

# The word of the user
# --------------------

# main does not wait for the user
def Quiet(-t: Ro.Talk) -> Data:
  {I.Wait.is_asking(W.wait(t)) == False{} : Bool}

def Quiets(h: Maybe<&2, Ro.Heard>) -> Data:
  match h:
    case Some{Ro.Heard{u, _}}:
      Quiet(u)
    case None{}:
      Unit

def quiet.open(m: Maybe<&2, Ro.Open>, -f: Ro.Open -> Ro.Heard, h: @o: Ro.Open -> Quiets(Some{f(o)})) -> Quiets(Maybe.map(&2, Ro.Open, Ro.Heard, f, m)):
  match m:
    case Some{o}:
      h(o)
    case None{}:
      Unit{}

def quiet.bind(m: Maybe<&2, Ro.Open>, -f: Ro.Open -> Maybe<&2, Ro.Heard>, h: @o: Ro.Open -> Quiets(f(o))) -> Quiets(Maybe.bind(&2, Ro.Open, Ro.Heard, m, f)):
  match m:
    case Some{o}:
      h(o)
    case None{}:
      Unit{}

def quiet.map(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Ro.Heard, h: @o: Fl.Val -> Quiets(Some{f(o)})) -> Quiets(Maybe.map(&2, Fl.Val, Ro.Heard, f, m)):
  match m:
    case Some{o}:
      h(o)
    case None{}:
      Unit{}

def quiet.value(l: Maybe<&2, Ro.Landed>, +wait: Ro.Wait, +rest: List<&2, T.Bytes()>, +q: {I.Wait.is_asking(wait) == False{} : Bool}, +k: U32, -got0: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +asked: List<&2, T.Bytes()>) -> Quiets(Ro.Talk.value(Ro.Talk{got0, sent, lent, wait, open, work, rest, asked}, k, l)):
  match l:
    case Some{Ro.Landed{+got, +x}}:
      quiet.bind(Ro.Table.get(~Ro.Open, open, k), o => Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, Ro.Item.value(x)),
        (+o) => quiet.map(Ro.Item.value(x), v => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, _ => q))
    case None{}:
      Unit{}

# a say that such a main hears is not the word of the user, and it stays such a main
def quiet.say(s: Ro.Say<T.Bytes()>, +ns: Bo.Names, t: Ro.Talk, +h: Quiet(t)) -> Quiets(Ro.Say.hear(s, True{}, ns, t)):
  match s t h:
    case Ro.Say.begin{_} Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, _, _} _:
      Unit{}
    case Ro.Say.begin{_} Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, _, _} _:
      {==}
    case Ro.Say.begin{_} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, _, _} _:
      Unit{}
    case Ro.Say.begin{_} Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, _, _} _:
      Unit{}
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, Nil{}, _} _:
      Unit{}
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, Con{_, _}, _} _:
      Unit{}
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, Nil{}, _} _:
      Unit{}
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, Con{_, _}, _} _:
      Unit{}
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, Nil{}, _} _:
      Unit{}
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, Con{_, _}, _} _:
      {==}
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, Nil{}, _} _:
      Unit{}
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, Con{_, _}, _} _:
      Unit{}
    case Ro.Say.submit{_, _} Ro.Talk{_, _, _, _, _, _, _, _} _:
      Unit{}
    case Ro.Say.cancel{_} Ro.Talk{_, _, _, _, _, _, _, _} _:
      Unit{}
    case Ro.Say.evict{_} Ro.Talk{_, _, _, _, _, _, _, _} q:
      q
    case Ro.Say.welcome{_} Ro.Talk{_, _, _, _, _, _, _, _} q:
      q
    case Ro.Say.local{+k} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +q:
      quiet.open(Ro.Table.get(~Ro.Open, open, k), _ => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, Nil{}}, _ => q)
    case Ro.Say.value{+k, +hd} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +q:
      quiet.value(Ro.Handle.read(ns, got, hd), wait, rest, q, k, got, sent, lent, open, work, asked)

def quiet.user(s: Ro.Say<T.Bytes()>, +ns: Bo.Names, t: Ro.Talk, -m: Ro.Talk -> Maybe<&2, Ro.Heard>, -u: Ro.Heard, h: Quiet(t), he: {Ro.Heard.next(Ro.Say.hear(s, True{}, ns, t), m) == Some{u} : Maybe<&2, Ro.Heard>}) -> {Ne.Say.is_user(T.Bytes(), s) == False{} : Bool}:
  match s t h he:
    case Ro.Say.begin{_} Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, _, _} _ he1:
      K.none.some(Ro.Heard, {True{} == False{} : Bool}, u, he1)
    case Ro.Say.begin{_} Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, _, _} no _:
      K.ft({True{} == False{} : Bool}, no)
    case Ro.Say.begin{_} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, _, _} _ he1:
      K.none.some(Ro.Heard, {True{} == False{} : Bool}, u, he1)
    case Ro.Say.begin{_} Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, _, _} _ he1:
      K.none.some(Ro.Heard, {True{} == False{} : Bool}, u, he1)
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, Nil{}, _} _ he1:
      K.none.some(Ro.Heard, {True{} == False{} : Bool}, u, he1)
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, Con{_, _}, _} _ he1:
      K.none.some(Ro.Heard, {True{} == False{} : Bool}, u, he1)
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, Nil{}, _} _ he1:
      K.none.some(Ro.Heard, {True{} == False{} : Bool}, u, he1)
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, Con{_, _}, _} _ he1:
      K.none.some(Ro.Heard, {True{} == False{} : Bool}, u, he1)
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, Nil{}, _} _ he1:
      K.none.some(Ro.Heard, {True{} == False{} : Bool}, u, he1)
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, Con{_, _}, _} no _:
      K.ft({True{} == False{} : Bool}, no)
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, Nil{}, _} _ he1:
      K.none.some(Ro.Heard, {True{} == False{} : Bool}, u, he1)
    case Ro.Say.response{_} Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, Con{_, _}, _} _ he1:
      K.none.some(Ro.Heard, {True{} == False{} : Bool}, u, he1)
    case Ro.Say.submit{_, _} Ro.Talk{_, _, _, _, _, _, _, _} _ _:
      {==}
    case Ro.Say.cancel{_} Ro.Talk{_, _, _, _, _, _, _, _} _ _:
      {==}
    case Ro.Say.evict{_} Ro.Talk{_, _, _, _, _, _, _, _} _ _:
      {==}
    case Ro.Say.welcome{_} Ro.Talk{_, _, _, _, _, _, _, _} _ _:
      {==}
    case Ro.Say.local{_} Ro.Talk{_, _, _, _, _, _, _, _} _ _:
      {==}
    case Ro.Say.value{_, _} Ro.Talk{_, _, _, _, _, _, _, _} _ _:
      {==}

def also.some(m: Maybe<&2, Ro.Heard>, -cs: List<&2, Ro.Claim>, -u: Ro.Heard, h: {Ro.Heard.also(cs, m) == Some{u} : Maybe<&2, Ro.Heard>}) -> Sigma<&2, &2, Ro.Heard, v => {m == Some{v} : Maybe<&2, Ro.Heard>}>:
  match m:
    case Some{+v}:
      Tuple{v, {==}}
    case None{}:
      K.none.some(Ro.Heard, Sigma<&2, &2, Ro.Heard, v => {None{} == Some{v} : Maybe<&2, Ro.Heard>}>, u, h)

# what comes after the first say
def next.some(h: Maybe<&2, Ro.Heard>, m: Ro.Talk -> Maybe<&2, Ro.Heard>, -u: Ro.Heard, q: Quiets(h), he: {Ro.Heard.next(h, m) == Some{u} : Maybe<&2, Ro.Heard>}, -G: Type, k: @+v: Ro.Talk -> Quiet(v) -> (Sigma<&2, &2, Ro.Heard, w => {m(v) == Some{w} : Maybe<&2, Ro.Heard>}>) -> G) -> G:
  match h:
    case Some{Ro.Heard{+v, +cs}}:
      k(v)(q)(also.some(m(v), cs, u, he))
    case None{}:
      K.none.some(Ro.Heard, G, u, he)

def or.no(a: Bool, -b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{}:
      g

def user.rest(-M: Maybe<&2, Ro.Heard>, -G: Type, e: Sigma<&2, &2, Ro.Heard, w => {M == Some{w} : Maybe<&2, Ro.Heard>}>, ih: @+w: Ro.Heard -> {M == Some{w} : Maybe<&2, Ro.Heard>} -> G) -> G:
  match e:
    case Tuple{+w, +e1}:
      ih(w)(e1)

# LAW: a main that does not wait for the user hears no word of it
def user.none(ss: List<&2, Ro.Say<T.Bytes()>>, +ns: Bo.Names, +t: Ro.Talk, +u: Ro.Heard, +h: Quiet(t), +he: {Ro.Says.hear(ss, True{}, ns, t) == Some{u} : Maybe<&2, Ro.Heard>}) -> {Ne.Says.has_user(T.Bytes(), ss) == False{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      or.no(Ne.Say.is_user(T.Bytes(), s), Ne.Says.has_user(T.Bytes(), rest), quiet.user(s, ns, t, v => Ro.Says.hear(rest, True{}, ns, v), u, h, he),
        next.some(Ro.Say.hear(s, True{}, ns, t), v => Ro.Says.hear(rest, True{}, ns, v), u, quiet.say(s, ns, t, h), he, {Ne.Says.has_user(T.Bytes(), rest) == False{} : Bool}, +v => +q => e => user.rest(Ro.Says.hear(rest, True{}, ns, v), {Ne.Says.has_user(T.Bytes(), rest) == False{} : Bool}, e, +w => +e1 => user.none(rest, ns, v, w, q, e1))))

# The link at the start
# ---------------------

def not.asking(x: Bool, r: Bool, w: Bool, tw: Bool, -z: Bool, hr: {r == True{} : Bool}, h: {Tt.same(x && Bool.not(r) && Bool.not(w), tw) && z == True{} : Bool}) -> {tw == False{} : Bool}:
  match x r w tw:
    case _ False{} _ +tw1:
      K.ff({tw1 == False{} : Bool}, hr)
    case _ True{} _ False{}:
      {==}
    case True{} True{} _ True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{} _ True{}:
      K.ff({True{} == False{} : Bool}, h)

# main runs, so the outside does not wait for the user
def runs.quiet(+l: L.Link, +a: Ro.Talk, +t: Ro.Talk, h: W.Asked(l, a, t), hr: {I.s.runs(l, L.Who.one{}) == True{} : Bool}) -> Quiet(t):
  match h:
    case Tuple{+x, _}:
      not.asking(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), I.s.runs(l, L.Who.one{}), I.s.word(l, L.Who.one{}), I.Wait.is_asking(W.wait(t)), Tt.so(I.Wait.is_asking(W.wait(t)), Tt.same(I.Wait.is_begin(W.wait(a)), I.Wait.is_begin(W.wait(t)))), hr, x)

# main waits for a response and does not run. Then its side waits for the user
def waits.user(r: Bool, x: L.Wait, -o: Ro.Table(Ro.Open), -l: L.Link, h: {I.is.waiting(r, x, Ro.Wait.response{}, o, l) == True{} : Bool}) -> K.P2({r == False{} : Bool}, {I.is_user(x) == True{} : Bool}):
  match r x:
    case False{} L.Wait.user{}:
      Tuple{{==}, {==}}
    case True{} +y:
      K.ff(K.P2({True{} == False{} : Bool}, {I.is_user(y) == True{} : Bool}), h)
    case False{} L.Wait.none{}:
      K.ff(K.P2({False{} == False{} : Bool}, {False{} == True{} : Bool}), h)
    case False{} L.Wait.named{_, _}:
      K.ff(K.P2({False{} == False{} : Bool}, {False{} == True{} : Bool}), h)
    case False{} L.Wait.any{}:
      K.ff(K.P2({False{} == False{} : Bool}, {False{} == True{} : Bool}), h)

def over.wait(t: Ro.Wait, h: {Tt.same(True{}, I.Wait.is_asking(t)) && Tt.so(I.Wait.is_asking(t), Tt.same(False{}, I.Wait.is_begin(t))) == True{} : Bool}) -> {t == Ro.Wait.response{} : Ro.Wait}:
  match t:
    case Ro.Wait.response{}:
      {==}
    case Ro.Wait.none{}:
      K.ff({Ro.Wait.none{} == Ro.Wait.response{} : Ro.Wait}, h)
    case Ro.Wait.begin{}:
      K.ff({Ro.Wait.begin{} == Ro.Wait.response{} : Ro.Wait}, h)
    case Ro.Wait.any{+ts}:
      K.ff({Ro.Wait.any{ts} == Ro.Wait.response{} : Ro.Wait}, h)

def over.is(t: Ro.Talk, h: {W.wait(t) == Ro.Wait.response{} : Ro.Wait}, g: {Nil{} == W.rest(t) : List<&2, T.Bytes()>}) -> Pt.Over(t):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      %Equal.sym(Ro.Wait, wait, Ro.Wait.response{}, h) : {Ro.Talk.is_over(Ro.Talk{got, sent, lent, _, open, work, rest, asked}) == True{} : Bool}
      %g : {Ro.Talk.is_over(Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, _, asked}) == True{} : Bool}
      {==}

def over.at(x: Bool, r: Bool, w: Bool, -tw: Ro.Wait, ex: {x == True{} : Bool}, er: {r == False{} : Bool}, ew: {w == False{} : Bool}, h: {Tt.same(x && Bool.not(r) && Bool.not(w), I.Wait.is_asking(tw)) && Tt.so(I.Wait.is_asking(tw), Tt.same(False{}, I.Wait.is_begin(tw))) == True{} : Bool}) ->
  {Tt.same(True{}, I.Wait.is_asking(tw)) && Tt.so(I.Wait.is_asking(tw), Tt.same(False{}, I.Wait.is_begin(tw))) == True{} : Bool}:
  %ex : {Tt.same(_ && True{} && True{}, I.Wait.is_asking(tw)) && Tt.so(I.Wait.is_asking(tw), Tt.same(False{}, I.Wait.is_begin(tw))) == True{} : Bool}
  %er : {Tt.same(x && Bool.not(_) && True{}, I.Wait.is_asking(tw)) && Tt.so(I.Wait.is_asking(tw), Tt.same(False{}, I.Wait.is_begin(tw))) == True{} : Bool}
  %ew : {Tt.same(x && Bool.not(r) && Bool.not(_), I.Wait.is_asking(tw)) && Tt.so(I.Wait.is_asking(tw), Tt.same(False{}, I.Wait.is_begin(tw))) == True{} : Bool}
  h

def over.go(+l: L.Link, -open: Ro.Table(Ro.Open), +t: Ro.Talk, x: {I.is.asked(l, Ro.Wait.response{}, W.wait(t)) == True{} : Bool}, r: W.Rests(I.s.word(l, L.Who.one{}) && True{}, Nil{}, W.rest(t)), +hu: {I.s.word(l, L.Who.one{}) == False{} : Bool}, c: K.P2({I.s.runs(l, L.Who.one{}) == False{} : Bool}, {I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) == True{} : Bool})) -> Pt.Over(t):
  match c:
    case Tuple{er, ex}:
      over.is(t, over.wait(W.wait(t), over.at(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), I.s.runs(l, L.Who.one{}), I.s.word(l, L.Who.one{}), W.wait(t), ex, er, hu, x)), (%hu : W.Rests(_ && True{}, Nil{}, W.rest(t)); r))

# main has no more to do. Then the outside waits for a user that says nothing more
def over.up(+l: L.Link, a: Ro.Talk, +t: Ro.Talk, h: W.Asked(l, a, t), ho: Pt.Over(a), hu: {L.Side.user(L.Link.side(l, L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, hw: {I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(a), W.open(a), l) == True{} : Bool}) -> Pt.Over(t):
  match a h ho:
    case Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, Nil{}, _} _ no:
      K.ff(Pt.Over(t), no)
    case Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, Con{_, _}, _} _ no:
      K.ff(Pt.Over(t), no)
    case Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, Nil{}, _} _ no:
      K.ff(Pt.Over(t), no)
    case Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, Con{_, _}, _} _ no:
      K.ff(Pt.Over(t), no)
    case Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, Nil{}, _} _ no:
      K.ff(Pt.Over(t), no)
    case Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, Con{_, _}, _} _ no:
      K.ff(Pt.Over(t), no)
    case Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, Con{_, _}, _} _ no:
      K.ff(Pt.Over(t), no)
    case Ro.Talk{_, _, _, Ro.Wait.response{}, +open, _, Nil{}, _} Tuple{x, Tuple{_, Tuple{_, r}}} _:
      over.go(l, open, t, x, r, Equal.cong(Maybe<&2, Ro.Say<L.Body>>, Bool, m => Maybe.is_some(&2, Ro.Say<L.Body>, m), L.Side.user(L.Link.side(l, L.Who.one{})), None{}, hu), waits.user(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), open, l, hw))

# The next act
# ------------

def is.one(k: L.Acting) -> Bool:
  match k:
    case L.Acting{_, L.Act.take{L.Who.one{}}}:
      True{}
    case _:
      False{}

def takes.one(r: Bool, +l: L.Link, -o: L.Link -> L.Acting, h: {r == True{} : Bool}) -> {is.one(L.Runs.act(r, l, L.Who.one{}, o)) == True{} : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      K.ff({is.one(L.Runs.act(False{}, l, L.Who.one{}, o)) == True{} : Bool}, h)

def not.true(b: Bool, h: {b == True{} : Bool} -> {True{} == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      h({==})
    case False{}:
      {==}

# LAW: when main runs, it is taken first
def act.runs(+l: L.Link, +h: {is.one(L.Link.act(l, L.Who.one{})) == False{} : Bool}) -> {I.s.runs(l, L.Who.one{}) == False{} : Bool}:
  not.true(I.s.runs(l, L.Who.one{}), e => Equal.trans(Bool, True{}, is.one(L.Link.act(l, L.Who.one{})), False{}, Equal.sym(Bool, is.one(L.Link.act(l, L.Who.one{})), True{}, takes.one(I.s.runs(l, L.Who.one{}), l, m => L.Link.act_of(m, L.Who.two{}, k => L.Acting{k, L.Act.idle{}}), e)), h))

# The number
# ----------

def times(a: Nat, +k: Nat) -> Nat:
  match a:
    case 0n:
      0n
    case 1n+p:
      Nat.add(k, times(p, k))

def mark(runs: Bool, r: Nat) -> Nat:
  match runs:
    case True{}:
      1n
    case False{}:
      2n+r

# a: the choices and the steps of main that are left, p: what the link is worth, k: the most that a rank can be
def left(+k: Nat, a: Nat, p: Nat) -> Nat:
  Nat.add(p, times(a, 3n+k))

def mark.most(runs: Bool, +r: Nat, +k: Nat, h: Ps.Le(r, k)) -> Ps.Le(mark(runs, r), 2n+k):
  match runs:
    case True{}:
      K.le.of_zero(1n+k)
    case False{}:
      h

def mark.pos(runs: Bool, r: Nat, x: Nat) -> Ps.Le(1n, Nat.add(mark(runs, r), x)):
  match runs:
    case True{}:
      K.le.of_zero(x)
    case False{}:
      K.le.of_zero(1n+Nat.add(r, x))

def add.left(+a: Nat, +b: Nat, +x: Nat, h: Ps.Le(a, b)) -> Ps.Le(Nat.add(a, x), Nat.add(b, x)):
  %K.add.comm(x, a) : Ps.Le(_, Nat.add(b, x))
  %K.add.comm(x, b) : Ps.Le(Nat.add(x, a), _)
  K.le.mono(x, a, b, h)

def times.mono(a: Nat, b: Nat, +k: Nat, h: Ps.Le(a, b)) -> Ps.Le(times(a, k), times(b, k)):
  match a b:
    case 0n +b1:
      K.le.of_zero(times(b1, k))
    case 1n+(+a1) 0n:
      K.ff(Ps.Le(times(1n+a1, k), 0n), h)
    case 1n+(+a1) 1n+(+b1):
      K.le.mono(k, times(a1, k), times(b1, k), times.mono(a1, b1, k, h))

# LAW: one choice or one step of main less is worth more than the link can be
def left.less(+k: Nat, +a: Nat, +b: Nat, +p: Nat, +q: Nat, h: Ps.Le(1n+a, b), g: Ps.Le(p, 2n+k)) -> Ps.Le(1n+left(k, a, p), left(k, b, q)):
  K.le.trans(1n+left(k, a, p), times(1n+a, 3n+k), left(k, b, q), add.left(1n+p, 3n+k, times(a, 3n+k), g),
    K.le.trans(times(1n+a, 3n+k), times(b, 3n+k), left(k, b, q), times.mono(1n+a, b, 3n+k, h), K.le.right(q, times(b, 3n+k))))

def left.link(+k: Nat, +a: Nat, +p: Nat, +q: Nat, h: Ps.Le(1n+p, q)) -> Ps.Le(1n+left(k, a, p), left(k, a, q)):
  add.left(1n+p, q, times(a, 3n+k), h)

def mark.falls(r: Bool, +x: Nat, +y: Nat, h: {r || Nat.is_lt(x, y) == True{} : Bool}) -> Ps.Le(1n+mark(r, x), 2n+y):
  match r:
    case True{}:
      K.le.of_zero(y)
    case False{}:
      K.lt.le(x, y, h)

# What a state says, as data
# --------------------------

def split(-A: Type, -B: Data, -G: Type, p: A & B, k: A -> @+b: B -> G) -> G:
  match p:
    case Tuple{a, +b}:
      k(a)(b)

def starts.of(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, s: Ps.Start(f, a, b)) -> Ps.Start(f, a, b) & La.Starts(f, a, b):
  match s:
    case Tuple{Tuple{k, +q}, +p}:
      Tuple{Tuple{Tuple{k, q}, p}, Tuple{q, p}}

def owes.of(+f: R.Fix, +a: Ro.Talk, ask: Maybe<&2, L.Body>, s: Ps.Owes(f, a, ask)) -> Ps.Owes(f, a, ask) & La.Owed(f, a, ask):
  match ask s:
    case None{} +o:
      Tuple{o, o}
    case Some{L.Body{_, _}} o:
      Tuple{o, Unit{}}

def mids.of(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, s: Ps.Mid(f, a, b)) -> Ps.Mid(f, a, b) & La.Mids(f, a, b):
  match s:
    case Tuple{Tuple{k, +q}, Tuple{Tuple{+w, Tuple{+x, +y}}, o}}:
      split(Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), La.Owed(f, a, L.Link.ask(R.Fix.l0(f))), Ps.Mid(f, a, b) & La.Mids(f, a, b), owes.of(f, a, L.Link.ask(R.Fix.l0(f)), o),
        o1 => +o2 => Tuple{Tuple{Tuple{k, q}, Tuple{Tuple{w, Tuple{x, y}}, o1}}, Tuple{q, Tuple{w, Tuple{x, Tuple{y, o2}}}}})

# in a step
def Between(+e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap()) -> Data:
  Sigma<&2, &2, I.Items(), d => Sigma<&2, &2, I.Ranks(), g => Sigma<&2, &2, I.Ranks(), z => Sigma<&2, &2, I.Ranks(), o => Sigma<&2, &2, Ro.Talk, a => Sigma<&2, &2, Ro.Talk, b => La.Mids(Pp.fix(e, t, l, h, d, g, z, o), a, b)>>>>>>

def good.of(+e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, s: Pp.Good(e, t, l, h, a, b)) -> Pp.Good(e, t, l, h, a, b) & Between(e, t, l, h):
  match s:
    case Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{s0, +sm}}}}}:
      +f = {Pp.fix(e, t, l, h, d, g, z, o) : R.Fix}
      split(Ps.Mid(f, a, b), La.Mids(f, a, b), Pp.Good(e, t, l, h, a, b) & Between(e, t, l, h), mids.of(f, a, b, s0),
        s1 => +q => Tuple{Tuple{d, Tuple{g, Tuple{z, Tuple{o, Tuple{s1, sm}}}}}, Tuple{d, Tuple{g, Tuple{z, Tuple{o, Tuple{a, Tuple{b, q}}}}}}})

# LAW: a role that runs is not started again
def launch.runs(-G: Type, s: L.Side, -x: Bool, h: {L.Side.is_idle(s) && x == True{} : Bool}, r: {L.Side.runs(s) == True{} : Bool}) -> G:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      K.ff(G, h)
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, _}:
      K.ff(G, r)

def launch.keeps(b: Bool, +l: L.Link, +eb: {L.Link.is_ready(l, L.Who.one{}) == b : Bool}, +r: {I.s.runs(l, L.Who.one{}) == True{} : Bool}) -> {I.s.runs(Pp.Launch.link(L.Link.launch.if(b, l, L.Who.one{})), L.Who.one{}) == True{} : Bool}:
  match b:
    case False{}:
      r
    case True{}:
      +s = {L.Link.side(l, L.Who.one{}) : L.Side}
      launch.runs({I.s.runs(Pp.Launch.link(L.Link.launch.if(True{}, l, L.Who.one{})), L.Who.one{}) == True{} : Bool}, s, L.Side.hears(s) || (L.Wait.is_none(L.Side.wait(s)) && ((L.Link.main(l) && L.Who.is_same(L.Who.one{}, L.Who.one{})) || Nat.is_lt(0n, L.Side.count(s)))), eb, r)

# LAW: main did not run at the end, so it did not run before its start
def launch.no(+l: L.Link, h: {I.s.runs(Pp.Launch.link(L.Link.launch(l, L.Who.one{})), L.Who.one{}) == False{} : Bool}) -> {I.s.runs(l, L.Who.one{}) == False{} : Bool}:
  not.true(I.s.runs(l, L.Who.one{}), +r => Equal.trans(Bool, True{}, I.s.runs(Pp.Launch.link(L.Link.launch(l, L.Who.one{})), L.Who.one{}), False{}, Equal.sym(Bool, I.s.runs(Pp.Launch.link(L.Link.launch(l, L.Who.one{})), L.Who.one{}), True{}, launch.keeps(L.Link.is_ready(l, L.Who.one{}), l, {==}, r)), h))
