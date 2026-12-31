# After a message of a pair that only the user watches, main goes on
# ==================================================================
#
# Told.goes_on and Act.goes_on of proofs/top_facts.bend, said of the link alone: no note, never a wait. When the message is no request, main runs, or a call wakes it,
# and it runs when the pair started its roles after that.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./whole.bend as W
import ./keys.bend as Ks
import ./marks.bend as Ma
import ./marks_row.bend as Mr
import ./looks.bend as Lk
import ./looks_row.bend as Lr
import ./hits.bend as Hi
import ./due.bend as D
import ./goes.bend as G
import ./goes_on.bend as On
import ./goes_main.bend as M
import ./goes_end.bend as En
import ./solo.bend as So0

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Statement
# ---------

# main runs after the pair started its roles
def Starts(+l: L.Link) -> Data:
  So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(G.Launch.link(L.Link.launch(L.Link.clean(l), L.Who.two{})), L.Who.one{})))))

def Goes.act(a: L.Acting) -> Data:
  match a:
    case L.Acting{_, L.Act.take{L.Who.one{}}}:
      Unit
    case L.Acting{+l, L.Act.wake{+c}}:
      Starts(L.Link.wake(l, c))
    case L.Acting{_, L.Act.take{L.Who.two{}}}:
      Empty
    case L.Acting{_, L.Act.take{L.Who.out{}}}:
      Empty
    case L.Acting{_, L.Act.idle{}}:
      Empty

def Goes(x: L.Out) -> Data:
  match x:
    case L.Out{_, Ro.Tell{_, Nil{}, Ro.Last.ask{_}}}:
      Unit
    case L.Out{+l, Ro.Tell{_, Nil{}, Ro.Last.go{}}}:
      Goes.act(L.Link.act(L.Link.with_gone(l, Nil{}), L.Who.one{}))
    case L.Out{_, Ro.Tell{_, Nil{}, Ro.Last.wait{_}}}:
      Empty
    case L.Out{_, Ro.Tell{_, Con{_, _}, _}}:
      Empty

# an offer of main is a part of no call, and no ticket of role two names it
def Owns(+cs: Ma.Calls(), +o: L.Dict(U32), +c: U32) -> Data:
  W.Unless(Bool.not(I.there(L.Call, Tr.Tree.get(~L.Call, cs, c), x => L.Who.is_same(L.Call.from(x), L.Who.one{}))), K.P2(D.Tab(c, cs), D.Opens(c, o)))

# main waits, and what it waits for is there: its request, or an offer that role two has (rests, below)
def Waits(-l: L.Link) -> Data:
  K.P2(So(En.waiting(G.one(l))), G.Alt<So(Maybe.is_some(&2, L.Body, L.Link.ask(l))), So(Maybe.is_some(&2, U32, En.Woken.c(L.Link.near(l, L.Who.one{}))))>)

# what main needs for a wake
def Rest(+l: L.Link) -> Data:
  K.P2(G.Mine(l), K.P2(So(L.Side.is_idle(G.one(l))), Ev.Every(c => Owns(L.Link.calls(l), D.open2(l), c))))

def Ready(+l: L.Link) -> Data:
  K.P2(Waits(l), K.P2(Rest(l), K.P2(Ma.Marks(L.Who.one{}, l), Lk.Looks(L.Who.one{}, l))))

# LAW: l: the link after the pair started its roles
def Told.law(+l: L.Link, +is_last: Bool) -> Type:
  So0.Solo(l) -> So(L.Link.main(l)) -> G.Alt<So(L.Side.runs(G.one(l))), Ready(l)> -> Goes(L.Link.out_of(l, is_last))

# The parts that main sees
# ------------------------

type See is Data:
  See{main: Bool, calls: Ma.Calls(), one: L.Side, open: L.Dict(U32)}

def see(+l: L.Link) -> See:
  See{L.Link.main(l), L.Link.calls(l), G.one(l), D.open2(l)}

def Mine.of(s: See) -> Data:
  match s:
    case See{+main, +cs, +x, _}:
      K.P2({main == True{} : Bool}, K.P2(Ev.Every(c => So(Tt.so(I.has(L.Side.first(x), c), L.Dict.has(~Unit, L.Side.awaits(x), c)))),
        Ev.Every(c => So(Bool.not(I.there(L.Call, Tr.Tree.get(~L.Call, cs, c), y => L.Runs.is_new(L.Call.runs(y), L.Who.one{})))))))

def Rest.of(s: See) -> Data:
  match s:
    case See{+main, +cs, +x, +o}:
      K.P2(Mine.of(See{main, cs, x, o}), K.P2(So(L.Side.is_idle(x)), Ev.Every(c => Owns(cs, o, c))))

def rest.to(-l: L.Link, h: Rest(l)) -> Rest.of(see(l)):
  h

def rest.back(-l: L.Link, h: Rest.of(see(l))) -> Rest(l):
  h

def rest.move(+l: L.Link, +m: L.Link, e: {see(m) == see(l) : See}, h: Rest(l)) -> Rest(m):
  rest.back(m, (%Equal.sym(See, see(m), see(l), e) : Rest.of(_); rest.to(l, h)))

def heard.see(l: L.Link) -> {see(So0.heard(l)) == see(l) : See}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def heard.ask(l: L.Link) -> {L.Link.ask(So0.heard(l)) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

# the link of the next step
def next(l: L.Link) -> L.Link:
  L.Link.with_gone(L.Link.ask_said(l), Nil{})

def next.see(l: L.Link) -> {see(next(l)) == see(l) : See}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.one(s: See) -> L.Side:
  match s:
    case See{_, _, x, _}:
      x

def see.main(s: See) -> Bool:
  match s:
    case See{x, _, _, _}:
      x

def see.calls(s: See) -> Ma.Calls():
  match s:
    case See{_, x, _, _}:
      x

# The marks and the looks go with the same parts
def marks.of(s: See) -> Data:
  match s:
    case See{_, +cs, +x, _}:
      K.P2(Ma.Table(L.Who.one{}, cs, L.Side.near(x)), Ks.Fit(Unit, L.Side.near(x)))

def marks.move(+l: L.Link, +m: L.Link, e: {see(m) == see(l) : See}, h: Ma.Marks(L.Who.one{}, l)) -> Ma.Marks(L.Who.one{}, m):
  {(%Equal.sym(See, see(m), see(l), e) : marks.of(_); h) : marks.of(see(m))}

def looks.of(s: See) -> Data:
  match s:
    case See{_, _, +x, _}:
      Lk.Sees(Lk.see(x))

def looks.move(+l: L.Link, +m: L.Link, e: {see(m) == see(l) : See}, h: Lk.Looks(L.Who.one{}, l)) -> Lk.Looks(L.Who.one{}, m):
  {(%Equal.sym(See, see(m), see(l), e) : looks.of(_); h) : looks.of(see(m))}

# The look at an offer keeps them
# -------------------------------

def Quiet(-s: L.Side, -t: L.Side) -> Data:
  K.P2({L.Side.first(t) == L.Side.first(s) : L.Us()}, K.P2({L.Side.awaits(t) == L.Side.awaits(s) : L.Marks()}, {L.Side.is_idle(t) == L.Side.is_idle(s) : Bool}))

def wait.quiet(s: L.Side, -x: L.Wait) -> Quiet(s, L.Side.with_wait(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      Tuple{{==}, Tuple{{==}, {==}}}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      Tuple{{==}, Tuple{{==}, {==}}}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      Tuple{{==}, Tuple{{==}, {==}}}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      Tuple{{==}, Tuple{{==}, {==}}}

def rest.quiet(+main: Bool, +cs: Ma.Calls(), +s: L.Side, +t: L.Side, +o: L.Dict(U32), h: Rest.of(See{main, cs, s, o}), q: Quiet(s, t)) -> Rest.of(See{main, cs, t, o}):
  match h q:
    case Tuple{Tuple{a, Tuple{b, c}}, Tuple{d, e}} Tuple{q1, Tuple{q2, q3}}:
      Tuple{Tuple{a, Tuple{(%Equal.sym(L.Us(), L.Side.first(t), L.Side.first(s), q1) : Ev.Every(k => So(Tt.so(I.has(_, k), L.Dict.has(~Unit, L.Side.awaits(t), k)))); %Equal.sym(L.Marks(), L.Side.awaits(t), L.Side.awaits(s), q2) : Ev.Every(k => So(Tt.so(I.has(L.Side.first(s), k), L.Dict.has(~Unit, _, k)))); b), c}},
        Tuple{(%Equal.sym(Bool, L.Side.is_idle(t), L.Side.is_idle(s), q3) : So(_); d), e}}

def set.see(l: L.Link, -s: L.Side) -> {see(L.Link.set(l, L.Who.one{}, s)) == See{L.Link.main(l), L.Link.calls(l), s, D.open2(l)} : See}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def near.rest(x: L.Wait, +l: L.Link, h: Rest(l)) -> Rest(G.Woken.link(L.Wait.near(x, l, L.Who.one{}))):
  match x:
    case L.Wait.named{+cs, +wake}:
      +s = {G.one(l) : L.Side}
      +y = {L.Wait.named{cs, L.Calls.near(wake, l, L.Who.one{})} : L.Wait}
      +t = {L.Side.with_wait(s, y) : L.Side}
      +m = {L.Link.set(l, L.Who.one{}, t) : L.Link}
      rest.back(m, (%Equal.sym(See, see(m), See{L.Link.main(l), L.Link.calls(l), t, D.open2(l)}, set.see(l, t)) : Rest.of(_); rest.quiet(L.Link.main(l), L.Link.calls(l), s, t, D.open2(l), rest.to(l, h), wait.quiet(s, y))))
    case L.Wait.any{}:
      h
    case L.Wait.none{}:
      h
    case L.Wait.user{}:
      h

def looked.if(b: Bool, +l: L.Link, h: Rest(l)) -> Rest(G.Woken.link(L.Woken.if(b, l, L.Who.one{}))):
  match b:
    case True{}:
      near.rest(L.Side.wait(G.one(l)), l, h)
    case False{}:
      h

def looked(+l: L.Link, h: Rest(l)) -> Rest(G.Woken.link(L.Link.near(l, L.Who.one{}))):
  looked.if(L.Side.is_idle(G.one(l)) && Bool.not(L.Side.hears(G.one(l))), l, h)

def set.ask(l: L.Link, -s: L.Side) -> {L.Link.ask(L.Link.set(l, L.Who.one{}, s)) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def near.ask(x: L.Wait, +l: L.Link) -> {L.Link.ask(G.Woken.link(L.Wait.near(x, l, L.Who.one{}))) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match x:
    case L.Wait.named{+cs, +wake}:
      set.ask(l, L.Side.with_wait(G.one(l), L.Wait.named{cs, L.Calls.near(wake, l, L.Who.one{})}))
    case L.Wait.any{}:
      {==}
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}

def ask.if(b: Bool, +l: L.Link) -> {L.Link.ask(G.Woken.link(L.Woken.if(b, l, L.Who.one{}))) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match b:
    case True{}:
      near.ask(L.Side.wait(G.one(l)), l)
    case False{}:
      {==}

# The offer is found again in the next step
# -----------------------------------------

def Some.c(m: Maybe<&2, U32>) -> Data:
  So(Maybe.is_some(&2, U32, m))

def named.again(more: L.Us(), +k: L.Link, +y: L.Link, +cs: L.Us(), ey: {see(y) == see(k) : See}, e: {L.Side.wait(G.one(k)) == L.Wait.named{cs, more} : L.Wait}, g: @+c: U32 -> @+r: L.Us() -> {more == Con{c, r} : L.Us()} -> So(En.is_near(L.Link.calls(k), c)), h: Some.c(L.Us.head(more))) ->
  Some.c(En.Woken.c(L.Wait.near(L.Side.wait(G.one(y)), y, L.Who.one{}))):
  match more:
    case Nil{}:
      K.ff(Some.c(En.Woken.c(L.Wait.near(L.Side.wait(G.one(y)), y, L.Who.one{}))), h)
    case Con{+c, +r}:
      +q = {ey : {see(y) == see(k) : See}}
      %Equal.sym(L.Side, G.one(y), G.one(k), Equal.cong(See, L.Side, z => see.one(z), see(y), see(k), q)) : Some.c(En.Woken.c(L.Wait.near(L.Side.wait(_), y, L.Who.one{})))
      %Equal.sym(L.Wait, L.Side.wait(G.one(k)), L.Wait.named{cs, Con{c, r}}, e) : Some.c(En.Woken.c(L.Wait.near(_, y, L.Who.one{})))
      %Equal.sym(Maybe<&2, U32>, L.Us.head(L.Calls.near(Con{c, r}, y, L.Who.one{})), Some{c}, En.again(y, c, r, (%Equal.sym(Ma.Calls(), L.Link.calls(y), L.Link.calls(k), Equal.cong(See, Ma.Calls(), z => see.calls(z), see(y), see(k), q)) : So(En.is_near(_, c)); g(c)(r)({==})))) : Some.c(_)
      {==}

# y: the link of the next step, that looks for main as k does
def again(x: L.Wait, +n: L.Link, +e: {L.Side.wait(G.one(n)) == x : L.Wait}, +h: Some.c(En.Woken.c(L.Wait.near(x, n, L.Who.one{})))) -> Some.c(En.Woken.c(L.Wait.near(L.Side.wait(G.one(next(G.Woken.link(L.Wait.near(x, n, L.Who.one{}))))), next(G.Woken.link(L.Wait.near(x, n, L.Who.one{}))), L.Who.one{}))):
  match x:
    case L.Wait.none{}:
      K.ff(Some.c(En.Woken.c(L.Wait.near(L.Side.wait(G.one(next(n))), next(n), L.Who.one{}))), h)
    case L.Wait.user{}:
      K.ff(Some.c(En.Woken.c(L.Wait.near(L.Side.wait(G.one(next(n))), next(n), L.Who.one{}))), h)
    case L.Wait.any{}:
      +y = {next(n) : L.Link}
      +q = {Equal.cong(See, L.Side, z => see.one(z), see(y), see(n), next.see(n)) : {G.one(y) == G.one(n) : L.Side}}
      %Equal.sym(L.Side, G.one(y), G.one(n), q) : Some.c(En.Woken.c(L.Wait.near(L.Side.wait(_), y, L.Who.one{})))
      %Equal.sym(L.Wait, L.Side.wait(G.one(n)), L.Wait.any{}, e) : Some.c(En.Woken.c(L.Wait.near(_, y, L.Who.one{})))
      %Equal.sym(L.Side, G.one(y), G.one(n), q) : Some.c(Tr.Tree.first(~Unit, L.Side.near(_)))
      h
    case L.Wait.named{+cs, +wake}:
      +more = {L.Calls.near(wake, n, L.Who.one{}) : L.Us()}
      +s = {L.Side.with_wait(G.one(n), L.Wait.named{cs, more}) : L.Side}
      +k = {L.Link.set(n, L.Who.one{}, s) : L.Link}
      named.again(more, k, next(k), cs, next.see(k), (%Equal.sym(L.Side, G.one(k), s, M.one.set(n, s)) : {L.Side.wait(_) == L.Wait.named{cs, more} : L.Wait}; En.shorter.is(G.one(n), L.Wait.named{cs, more})),
        +c => +r => f => (%Equal.sym(Ma.Calls(), L.Link.calls(k), L.Link.calls(n), At.set.calls(n, L.Who.one{}, s)) : So(En.is_near(_, c)); En.nears(wake, n, c, r, f)), h)

def waiting.near(x: L.Wait, +n: L.Link, +e: {L.Side.wait(G.one(n)) == x : L.Wait}, +h: So(En.waiting(G.one(n)))) -> So(En.waiting(G.one(G.Woken.link(L.Wait.near(x, n, L.Who.one{}))))):
  match x:
    case L.Wait.none{}:
      h
    case L.Wait.user{}:
      h
    case L.Wait.any{}:
      h
    case L.Wait.named{+cs, +wake}:
      +more = {L.Calls.near(wake, n, L.Who.one{}) : L.Us()}
      +s = {L.Side.with_wait(G.one(n), L.Wait.named{cs, more}) : L.Side}
      %Equal.sym(L.Side, G.one(L.Link.set(n, L.Who.one{}, s)), s, M.one.set(n, s)) : So(En.waiting(_))
      %Equal.sym(Bool, En.waiting(s), En.waiting(G.one(n)), En.shorter.waits(G.one(n), cs, more, (%Equal.sym(L.Wait, L.Side.wait(G.one(n)), L.Wait.named{cs, wake}, e) : So(En.wait.is_named(_)); {==}))) : So(_)
      h

# The next take
# -------------

def owned(b: Bool, -P: Data, h: So(b), g: W.Unless(Bool.not(b), P)) -> P:
  match b:
    case True{}:
      g
    case False{}:
      K.ff(P, h)

def from.of(+l: L.Link, +c: U32, h: G.Awaited(l, c)) -> So(I.c.from(l, c, L.Who.one{})):
  match h:
    case Tuple{a, _}:
      K.and.l(I.c.from(l, c, L.Who.one{}), I.c.silent(l, c), K.and.r(I.c.open(l, c), I.c.from(l, c, L.Who.one{}) && I.c.silent(l, c), a))

def starts.of(+l: L.Link, +c: U32, a: G.Mine(l), b: So(L.Side.is_idle(G.one(l))), w: G.Awaited(l, c), o: K.P2(D.Tab(c, L.Link.calls(l)), D.Opens(c, D.open2(l)))) -> Starts(L.Link.wake(l, c)):
  match o:
    case Tuple{t, p}:
      On.on(l, c, Nil{}, Nil{})(a)(b)(w)(t)(p)(Unit{})

def starts(+l: L.Link, +c: U32, h: Rest(l), +w: G.Awaited(l, c)) -> Starts(L.Link.wake(l, c)):
  match h:
    case Tuple{a, Tuple{b, g}}:
      starts.of(l, c, a, b, w, owned(I.c.from(l, c, L.Who.one{}), K.P2(D.Tab(c, L.Link.calls(l)), D.Opens(c, D.open2(l))), from.of(l, c, w), Ev.out(k => Owns(L.Link.calls(l), D.open2(l), k), g, c)))

def woken(x: L.Woken, -other: L.Link -> L.Acting, h: Some.c(En.Woken.c(x)), r: Rest(G.Woken.link(x)), i: Hi.Hit(x, L.Who.one{})) -> Goes.act(L.Woken.act(x, other)):
  match x:
    case L.Woken{+l, Some{+c}}:
      starts(l, c, r, i)
    case L.Woken{+l, None{}}:
      K.ff(Goes.act(other(l)), h)

def acts(+y: L.Link, +r: Rest(y), +a: Ma.Marks(L.Who.one{}, y), +b: Lk.Looks(L.Who.one{}, y), +h: So(En.waiting(G.one(y))), g: Some.c(En.Woken.c(L.Wait.near(L.Side.wait(G.one(y)), y, L.Who.one{})))) -> Goes.act(L.Link.act(y, L.Who.one{})):
  %Equal.sym(Bool, L.Side.runs(G.one(y)), False{}, En.idle.rests(G.one(y), K.and.l(L.Side.is_idle(G.one(y)), Bool.not(L.Side.hears(G.one(y))), h))) :
    Goes.act(L.Runs.act(_, y, L.Who.one{}, m => L.Link.act_of(m, L.Who.two{}, k => L.Acting{k, L.Act.idle{}})))
  woken(L.Link.near(y, L.Who.one{}), m => L.Link.act_of(m, L.Who.two{}, k => L.Acting{k, L.Act.idle{}}), (%Equal.sym(Bool, En.waiting(G.one(y)), True{}, h) : Some.c(En.Woken.c(L.Woken.if(_, y, L.Who.one{}))); g), looked(y, r), Hi.hit(L.Who.one{}, y)(a)(b))

# The word at the end of the message
# ----------------------------------

def end(r: L.Rest) -> L.Out:
  L.Said.end(L.Said{Nil{}, Nil{}}, r)

def asked.of(q: Maybe<&2, L.Body>, on: Maybe<&2, L.Us()>, -l: L.Link, h: So(Maybe.is_some(&2, L.Body, q))) -> Goes(L.Out{l, Ro.Tell{Nil{}, Nil{}, L.Last.of(q, on)}}):
  match q on:
    case Some{L.Body{_, _}} Some{_}:
      Unit{}
    case Some{L.Body{_, _}} None{}:
      Unit{}
    case None{} +o:
      K.ff(Goes(L.Out{l, Ro.Tell{Nil{}, Nil{}, L.Last.of(None{}, o)}}), h)

def free.of(q: Maybe<&2, L.Body>, -l: L.Link, h: Goes.act(L.Link.act(L.Link.with_gone(l, Nil{}), L.Who.one{}))) -> Goes(L.Out{l, Ro.Tell{Nil{}, Nil{}, L.Last.of(q, None{})}}):
  match q:
    case Some{L.Body{_, _}}:
      Unit{}
    case None{}:
      h

def asked(r: L.Rest, h: So(Maybe.is_some(&2, L.Body, L.Link.ask(En.Rest.link(r))))) -> Goes(end(r)):
  match r:
    case L.Rest{+l, +on}:
      asked.of(L.Link.ask(l), on, L.Link.ask_said(l), h)

def free(+k: L.Link, h: Goes.act(L.Link.act(next(k), L.Who.one{}))) -> Goes(end(L.Rest{k, None{}})):
  free.of(L.Link.ask(k), L.Link.ask_said(k), h)

def all(+k: L.Link, b: Bool, c: Bool, h: Goes(end(L.Rest{k, None{}}))) -> Goes(end(L.Rest.all(L.Rest.all(L.Rest{k, None{}}, b), c))):
  match b c:
    case True{} True{}:
      h
    case True{} False{}:
      h
    case False{} True{}:
      h
    case False{} False{}:
      h

def some(x: L.Woken, +b: Bool, +c: Bool, h: Some.c(En.Woken.c(x)), g: Goes.act(L.Link.act(next(G.Woken.link(x)), L.Who.one{}))) -> Goes(end(L.Rest.all(L.Rest.all(L.Woken.rest(x, L.Who.one{}), b), c))):
  match x:
    case L.Woken{+k, Some{_}}:
      all(k, b, c, free(k, g))
    case L.Woken{+k, None{}}:
      K.ff(Goes(end(L.Rest.all(L.Rest.all(L.Woken.rest(L.Woken{k, None{}}, L.Who.one{}), b), c))), h)

# the message with the look for main in it
def Final(+e: L.Link, +b: Bool, +c: Bool) -> Data:
  Goes(end(L.Rest.all(L.Rest.all(L.Woken.rest(L.Link.near(e, L.Who.one{}), L.Who.one{}), b), c)))

def running.idle(s: L.Side, h: So(L.Side.runs(s))) -> {L.Side.is_idle(s) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +b1, +b2, +b3, False{}, False{}}:
      K.ff({L.Side.is_idle(L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, False{}, False{}}) == False{} : Bool}, h)

def running(+e: L.Link, +b: Bool, +c: Bool, +h: So(L.Side.runs(G.one(e)))) -> Final(e, b, c):
  +s = {G.one(e) : L.Side}
  +i = {running.idle(s, h) : {L.Side.is_idle(s) == False{} : Bool}}
  +n = {Bool.not(L.Side.hears(s)) : Bool}
  %Equal.sym(Bool, L.Side.is_idle(s), False{}, i) : Goes(end(L.Rest.all(L.Rest.all(L.Woken.rest(L.Woken.if(_ && n, e, L.Who.one{}), L.Who.one{}), b), c)))
  %Equal.sym(Bool, L.Side.is_idle(s), False{}, i) : Goes(end(L.Rest.all(L.Rest.all(L.Rest{e, Bool.pick(Maybe<&2, L.Us()>, _ && n, L.Wait.on(L.Side.wait(s)), None{})}, b), c)))
  +y = {next(e) : L.Link}
  all(e, b, c, free(e, (%Equal.sym(Bool, L.Side.runs(G.one(y)), True{}, (%Equal.sym(L.Side, G.one(y), s, Equal.cong(See, L.Side, z => see.one(z), see(y), see(e), next.see(e))) : So(L.Side.runs(_)); h)) : Goes.act(L.Runs.act(_, y, L.Who.one{}, m => L.Link.act_of(m, L.Who.two{}, k => L.Acting{k, L.Act.idle{}}))); Unit{})))

def ask.final(+e: L.Link, +b: Bool, +c: Bool, h: So(Maybe.is_some(&2, L.Body, L.Link.ask(e)))) -> Final(e, b, c):
  +w = {L.Link.near(e, L.Who.one{}) : L.Woken}
  +r = {L.Woken.rest(w, L.Who.one{}) : L.Rest}
  asked(L.Rest.all(L.Rest.all(r, b), c), (%Equal.sym(L.Link, En.Rest.link(L.Rest.all(L.Rest.all(r, b), c)), En.Rest.link(L.Rest.all(r, b)), En.all.link(L.Rest.all(r, b), c)) : So(Maybe.is_some(&2, L.Body, L.Link.ask(_)));
    %Equal.sym(L.Link, En.Rest.link(L.Rest.all(r, b)), En.Rest.link(r), En.all.link(r, b)) : So(Maybe.is_some(&2, L.Body, L.Link.ask(_)));
    %Equal.sym(L.Link, En.Rest.link(r), G.Woken.link(w), En.rest.woken(w, L.Who.one{})) : So(Maybe.is_some(&2, L.Body, L.Link.ask(_)));
    %Equal.sym(Maybe<&2, L.Body>, L.Link.ask(G.Woken.link(w)), L.Link.ask(e), ask.if(L.Side.is_idle(G.one(e)) && Bool.not(L.Side.hears(G.one(e))), e)) : So(Maybe.is_some(&2, L.Body, _)); h))

def near.is(b: Bool, +e: L.Link, w: So(b)) -> {L.Woken.if(b, e, L.Who.one{}) == L.Wait.near(L.Side.wait(G.one(e)), e, L.Who.one{}) : L.Woken}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({L.Woken{e, None{}} == L.Wait.near(L.Side.wait(G.one(e)), e, L.Who.one{}) : L.Woken}, w)

def near.final(+e: L.Link, +b: Bool, +c: Bool, +w: So(En.waiting(G.one(e))), +h: Some.c(En.Woken.c(L.Link.near(e, L.Who.one{}))), +r: Rest(e), +ma: Ma.Marks(L.Who.one{}, e), +lo: Lk.Looks(L.Who.one{}, e)) -> Final(e, b, c):
  +x = {L.Side.wait(G.one(e)) : L.Wait}
  +v = {L.Wait.near(x, e, L.Who.one{}) : L.Woken}
  +k = {G.Woken.link(v) : L.Link}
  +y = {next(k) : L.Link}
  +q = {next.see(k) : {see(y) == see(k) : See}}
  +j = {near.is(En.waiting(G.one(e)), e, w) : {L.Link.near(e, L.Who.one{}) == v : L.Woken}}
  +hv = {(%j : Some.c(En.Woken.c(_)); h) : Some.c(En.Woken.c(v))}
  %Equal.sym(L.Woken, L.Link.near(e, L.Who.one{}), v, j) : Goes(end(L.Rest.all(L.Rest.all(L.Woken.rest(_, L.Who.one{}), b), c)))
  some(v, b, c, hv, acts(y, rest.move(k, y, q, near.rest(x, e, r)), marks.move(k, y, q, (%j : Ma.Marks(L.Who.one{}, G.Woken.link(_)); Mr.looked(L.Who.one{}, e, L.Who.one{}, ma))), looks.move(k, y, q, (%j : Lk.Looks(L.Who.one{}, G.Woken.link(_)); Lr.looked(L.Who.one{}, e, L.Who.one{}, lo))),
    (%Equal.sym(L.Side, G.one(y), G.one(k), Equal.cong(See, L.Side, z => see.one(z), see(y), see(k), q)) : So(En.waiting(_)); waiting.near(x, e, {==}, w)), again(x, e, {==}, hv)))

def calls.near(cs: L.Us(), +l: L.Link, +m: L.Link, +e: {L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}) -> {L.Calls.near(cs, m, L.Who.one{}) == L.Calls.near(cs, l, L.Who.one{}) : L.Us()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Equal.sym(L.Us(), L.Calls.near(rest, m, L.Who.one{}), L.Calls.near(rest, l, L.Who.one{}), calls.near(rest, l, m, e)) : {L.Us.from(En.is_near(L.Link.calls(m), c), c, rest, _u => _) == L.Calls.near(Con{c, rest}, l, L.Who.one{}) : L.Us()}
      %Equal.sym(Ma.Calls(), L.Link.calls(m), L.Link.calls(l), e) : {L.Us.from(En.is_near(_, c), c, rest, _u => L.Calls.near(rest, l, L.Who.one{})) == L.Calls.near(Con{c, rest}, l, L.Who.one{}) : L.Us()}
      {==}

def near.c(x: L.Wait, +l: L.Link, +m: L.Link, +e: {L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}, +f: {G.one(m) == G.one(l) : L.Side}) -> {En.Woken.c(L.Wait.near(x, m, L.Who.one{})) == En.Woken.c(L.Wait.near(x, l, L.Who.one{})) : Maybe<&2, U32>}:
  match x:
    case L.Wait.named{_, +wake}:
      Equal.cong(L.Us(), Maybe<&2, U32>, z => L.Us.head(z), L.Calls.near(wake, m, L.Who.one{}), L.Calls.near(wake, l, L.Who.one{}), calls.near(wake, l, m, e))
    case L.Wait.any{}:
      Equal.cong(L.Side, Maybe<&2, U32>, z => Tr.Tree.first(~Unit, L.Side.near(z)), G.one(m), G.one(l), f)
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}

def heard.near(+l: L.Link, w: So(En.waiting(G.one(l))), h: Some.c(En.Woken.c(L.Link.near(l, L.Who.one{})))) -> Some.c(En.Woken.c(L.Link.near(So0.heard(l), L.Who.one{}))):
  +e = {So0.heard(l) : L.Link}
  +q = {heard.see(l) : {see(e) == see(l) : See}}
  +f = {Equal.cong(See, L.Side, z => see.one(z), see(e), see(l), q) : {G.one(e) == G.one(l) : L.Side}}
  +v = {w : So(En.waiting(G.one(l)))}
  +u = {(%Equal.sym(L.Side, G.one(e), G.one(l), f) : So(En.waiting(_)); v) : So(En.waiting(G.one(e)))}
  %Equal.sym(L.Woken, L.Link.near(e, L.Who.one{}), L.Wait.near(L.Side.wait(G.one(e)), e, L.Who.one{}), near.is(En.waiting(G.one(e)), e, u)) : Some.c(En.Woken.c(_))
  %Equal.sym(L.Side, G.one(e), G.one(l), f) : Some.c(En.Woken.c(L.Wait.near(L.Side.wait(_), e, L.Who.one{})))
  +x = {L.Side.wait(G.one(l)) : L.Wait}
  %Equal.sym(Maybe<&2, U32>, En.Woken.c(L.Wait.near(x, e, L.Who.one{})), En.Woken.c(L.Wait.near(x, l, L.Who.one{})), near.c(x, l, e, Equal.cong(See, Ma.Calls(), z => see.calls(z), see(e), see(l), q), f)) : Some.c(_)
  %near.is(En.waiting(G.one(l)), l, v) : Some.c(En.Woken.c(_))
  h

def message(+l: L.Link, +i: Bool, +s: So0.Solo(l), f: Final(So0.heard(l), i || Bool.not(L.Link.runs(So0.heard(l))), Bool.not(L.News.is_some(L.Side.news(L.Link.side(So0.heard(l), L.Who.out{}))))), m: So(L.Link.main(l))) -> Goes(L.Link.out_of(l, i)):
  +e = {So0.heard(l) : L.Link}
  +c = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(e, L.Who.out{})))) : Bool}
  %Equal.sym(L.Out, L.Link.out_of(l, i), L.Line.out(L.Line{e, Nil{}, L.Link.cap(l), True{}}, i), So0.message(l, i, s)) : Goes(_)
  %Equal.sym(Bool, L.Link.main(e), True{}, Equal.trans(Bool, L.Link.main(e), L.Link.main(l), True{}, Equal.cong(See, Bool, z => see.main(z), see(e), see(l), heard.see(l)), m)) : Goes(end(L.Rest.all(L.Link.rest(_, e, i), c)))
  f

def final(+l: L.Link, +b: Bool, +c: Bool, a: G.Alt<So(L.Side.runs(G.one(l))), Ready(l)>) -> Final(So0.heard(l), b, c):
  match a:
    case G.Alt.l{h}:
      +e = {So0.heard(l) : L.Link}
      running(e, b, c, (%Equal.sym(L.Side, G.one(e), G.one(l), Equal.cong(See, L.Side, z => see.one(z), see(e), see(l), heard.see(l))) : So(L.Side.runs(_)); h))
    case G.Alt.r{Tuple{Tuple{+w, G.Alt.l{h}}, _}}:
      +e = {So0.heard(l) : L.Link}
      ask.final(e, b, c, (%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(e), L.Link.ask(l), heard.ask(l)) : So(Maybe.is_some(&2, L.Body, _)); h))
    case G.Alt.r{Tuple{Tuple{+w, G.Alt.r{h}}, Tuple{r, Tuple{ma, lo}}}}:
      +e = {So0.heard(l) : L.Link}
      +q = {heard.see(l) : {see(e) == see(l) : See}}
      near.final(e, b, c, (%Equal.sym(L.Side, G.one(e), G.one(l), Equal.cong(See, L.Side, z => see.one(z), see(e), see(l), q)) : So(En.waiting(_)); w), heard.near(l, w, h), rest.move(l, e, q, r), marks.move(l, e, q, ma), looks.move(l, e, q, lo))

# LAW
def told(+l: L.Link, +i: Bool) -> Told.law(l, i):
  s => m => a =>
    +e = {So0.heard(l) : L.Link}
    message(l, i, s, final(l, i || Bool.not(L.Link.runs(e)), Bool.not(L.News.is_some(L.Side.news(L.Link.side(e, L.Who.out{})))), a), m)
