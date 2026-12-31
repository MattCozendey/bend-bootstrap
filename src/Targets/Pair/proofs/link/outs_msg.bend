# What a message of a pair that rests leaves at the outside
# =========================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./goes.bend as G
import ./goes_end.bend as Ge
import ./finds.bend as Fi
import ./outs.bend as Tu
import ./outs_less.bend as Le0
import ./outs_row.bend as O
import ./outs_last.bend as La
import ./held.bend as H

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Out.link(x: L.Out) -> L.Link:
  match x:
    case L.Out{l, _}:
      l

# LAW: main has started or not. When it waits, and has asked what it waits for, the message leaves one of these
def Last.law(+l: L.Link) -> Type:
  {L.Link.main(l) == True{} : Bool} -> G.Stuck(l) -> G.Asks(l) ->
    G.Alt<Tu.Le(1n+Tu.of(Out.link(L.Link.out_of(l, True{}))), Tu.of(l)), K.P2(Tu.Le(Tu.of(Out.link(L.Link.out_of(l, True{}))), Tu.of(l)),
      G.Alt<Tu.Le(1n+H.of(Out.link(L.Link.out_of(l, True{}))), H.of(l)), K.P2(Tu.Le(H.of(Out.link(L.Link.out_of(l, True{}))), H.of(l)), So(Fi.Rests(L.Link.out_of(l, True{}))))>)>

# The end of a message
# --------------------

def role.has(l: L.Link, w: L.Who, -s: L.Side, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> {H.has(L.Link.set(l, w, s)) == H.has(l) : L.Dict(U32)}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case +l0 L.Who.out{}:
      K.ff({H.has(L.Link.set(l0, L.Who.out{}, s)) == H.has(l0) : L.Dict(U32)}, g)

def near.has(x: L.Wait, +n: L.Link, +w: L.Who, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> {H.has(G.Woken.link(L.Wait.near(x, n, w))) == H.has(n) : L.Dict(U32)}:
  match x:
    case L.Wait.named{+cs, +wake}:
      role.has(n, w, L.Side.with_wait(L.Link.side(n, w), L.Wait.named{cs, L.Calls.near(wake, n, w)}), g)
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}
    case L.Wait.any{}:
      {==}

def near.if(b: Bool, +n: L.Link, +w: L.Who, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> {H.has(G.Woken.link(L.Woken.if(b, n, w))) == H.has(n) : L.Dict(U32)}:
  match b:
    case True{}:
      near.has(L.Side.wait(L.Link.side(n, w)), n, w, g)
    case False{}:
      {==}

def or.has(r: L.Rest, -more: L.Link -> L.Rest, -cs: L.Dict(U32), e: {H.has(Ge.Rest.link(r)) == cs : L.Dict(U32)}, ih: @+m: L.Link -> {H.has(m) == cs : L.Dict(U32)} -> {H.has(Ge.Rest.link(more(m))) == cs : L.Dict(U32)}) -> {H.has(Ge.Rest.link(L.Rest.or(r, more))) == cs : L.Dict(U32)}:
  match r:
    case L.Rest{_, Some{_}}:
      e
    case L.Rest{+m, None{}}:
      ih(m)(e)

def rested(+n: L.Link, +w: L.Who, -cs: L.Dict(U32), g: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), e: {H.has(n) == cs : L.Dict(U32)}) -> {H.has(Ge.Rest.link(L.Woken.rest(L.Link.near(n, w), w))) == cs : L.Dict(U32)}:
  %Equal.sym(L.Link, Ge.Rest.link(L.Woken.rest(L.Link.near(n, w), w)), G.Woken.link(L.Link.near(n, w)), Ge.rest.woken(L.Link.near(n, w), w)) : {H.has(_) == cs : L.Dict(U32)}
  Equal.trans(L.Dict(U32), H.has(G.Woken.link(L.Link.near(n, w))), H.has(n), cs, near.if(L.Side.is_idle(L.Link.side(n, w)) && Bool.not(L.Side.hears(L.Link.side(n, w))), n, w, g), e)

def rest.has(b: Bool, +n: L.Link, +i: Bool) -> {H.has(Ge.Rest.link(L.Link.rest(b, n, i))) == H.has(n) : L.Dict(U32)}:
  match b:
    case True{}:
      +r = {L.Woken.rest(L.Link.near(n, L.Who.one{}), L.Who.one{}) : L.Rest}
      %Equal.sym(L.Link, Ge.Rest.link(L.Rest.all(r, i || Bool.not(L.Link.runs(n)))), Ge.Rest.link(r), Ge.all.link(r, i || Bool.not(L.Link.runs(n)))) : {H.has(_) == H.has(n) : L.Dict(U32)}
      rested(n, L.Who.one{}, H.has(n), {==}, {==})
    case False{}:
      +r = {L.Rest.or(L.Woken.rest(L.Link.near(n, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})) : L.Rest}
      +f = {Bool.not(L.Link.runs(n)) && Nat.is_lt(0n, L.Side.count(L.Link.side(n, L.Who.out{}))) : Bool}
      %Equal.sym(L.Link, Ge.Rest.link(L.Rest.all(r, f)), Ge.Rest.link(r), Ge.all.link(r, f)) : {H.has(_) == H.has(n) : L.Dict(U32)}
      or.has(L.Woken.rest(L.Link.near(n, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), H.has(n), rested(n, L.Who.one{}, H.has(n), {==}, {==}),
        +m => +e => or.has(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}, H.has(n), rested(m, L.Who.two{}, H.has(n), {==}, e), +k => f => f))

def said.has(l: L.Link) -> {H.has(L.Link.ask_said(l)) == H.has(l) : L.Dict(U32)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def end.link(x: L.Said, r: L.Rest) -> {Out.link(L.Said.end(x, r)) == L.Link.ask_said(Ge.Rest.link(r)) : L.Link}:
  match x r:
    case L.Said{_, _} L.Rest{_, _}:
      {==}

# the calls and the blocks after the last look
def closed(y: L.Line, +i: Bool) -> K.P2({L.Link.calls(Out.link(L.Line.out(y, i))) == L.Link.calls(L.Line.link(y)) : Tu.Calls()}, {H.has(Out.link(L.Line.out(y, i))) == H.has(L.Line.link(y)) : L.Dict(U32)}):
  match y:
    case L.Line{+n, +rev, _, _}:
      +f = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(n, L.Who.out{})))) : Bool}
      +r = {L.Link.rest(L.Link.main(n), n, i) : L.Rest}
      +p = {Ge.Rest.link(r) : L.Link}
      +z = {L.Puts.tell(rev, L.Said{Nil{}, Nil{}}) : L.Said}
      %Equal.sym(L.Link, Out.link(L.Said.end(z, L.Rest.all(r, f))), L.Link.ask_said(Ge.Rest.link(L.Rest.all(r, f))), end.link(z, L.Rest.all(r, f))) : K.P2({L.Link.calls(_) == L.Link.calls(n) : Tu.Calls()}, {H.has(_) == H.has(n) : L.Dict(U32)})
      %Equal.sym(L.Link, Ge.Rest.link(L.Rest.all(r, f)), p, Ge.all.link(r, f)) : K.P2({L.Link.calls(L.Link.ask_said(_)) == L.Link.calls(n) : Tu.Calls()}, {H.has(L.Link.ask_said(_)) == H.has(n) : L.Dict(U32)})
      Tuple{Equal.trans(Tu.Calls(), L.Link.calls(L.Link.ask_said(p)), L.Link.calls(p), L.Link.calls(n), Ge.said.calls(p), Ge.rest.calls(L.Link.main(n), n, i)),
        Equal.trans(L.Dict(U32), H.has(L.Link.ask_said(p)), H.has(p), H.has(n), said.has(p), rest.has(L.Link.main(n), n, i))}

# The whole message
# -----------------

# w, b: the calls and the blocks before
def Left(-w: Nat, -b: Nat, +x: L.Out) -> Data:
  G.Alt<Tu.Le(1n+Tu.of(Out.link(x)), w), K.P2(Tu.Le(Tu.of(Out.link(x)), w), G.Alt<Tu.Le(1n+H.of(Out.link(x)), b), K.P2(Tu.Le(H.of(Out.link(x)), b), So(Fi.Rests(x)))>)>

def calls.of(-m: L.Link, -n: L.Link, e: {L.Link.calls(m) == L.Link.calls(n) : Tu.Calls()}) -> {Tu.of(m) == Tu.of(n) : Nat}:
  Equal.cong(Tu.Calls(), Nat, z => Tu.total(z), L.Link.calls(m), L.Link.calls(n), e)

def has.of(-m: L.Link, -n: L.Link, e: {H.has(m) == H.has(n) : L.Dict(U32)}) -> {H.of(m) == H.of(n) : Nat}:
  Equal.cong(L.Dict(U32), Nat, z => H.num(H.top(), z), H.has(m), H.has(n), e)

def went(+w: Nat, +b: Nat, y: L.Line, h: So(O.moved(w, y))) -> Left(w, b, L.Line.out(y, True{})):
  match y:
    case L.Line{+n, +rev, +room, +o}:
      +y0 = {L.Line{n, rev, room, o} : L.Line}
      G.Alt.l{(%Equal.sym(Nat, Tu.of(Out.link(L.Line.out(y0, True{}))), Tu.of(n), calls.of(Out.link(L.Line.out(y0, True{})), n, K.p2.fst({L.Link.calls(Out.link(L.Line.out(y0, True{}))) == L.Link.calls(n) : Tu.Calls()}, {H.has(Out.link(L.Line.out(y0, True{}))) == H.has(n) : L.Dict(U32)}, closed(y0, True{})))) : Tu.Le(1n+_, w); K.lt.le(Tu.of(n), w, h))}

def block(+y: L.Line) -> {H.of(Out.link(L.Line.out(y, True{}))) == H.of(L.Line.link(y)) : Nat}:
  has.of(Out.link(L.Line.out(y, True{})), L.Line.link(y), K.p2.snd({L.Link.calls(Out.link(L.Line.out(y, True{}))) == L.Link.calls(L.Line.link(y)) : Tu.Calls()}, {H.has(Out.link(L.Line.out(y, True{}))) == H.has(L.Line.link(y)) : L.Dict(U32)}, closed(y, True{})))

def eq.le(+a: Nat, +b: Nat, e: {a == b : Nat}) -> Tu.Le(a, b):
  %Equal.sym(Nat, a, b, e) : Tu.Le(_, b)
  K.le.refl(b)

def same(+w: Nat, +y: L.Line, e: {Tu.of(L.Line.link(y)) == w : Nat}) -> Tu.Le(Tu.of(Out.link(L.Line.out(y, True{}))), w):
  eq.le(Tu.of(Out.link(L.Line.out(y, True{}))), w, Equal.trans(Nat, Tu.of(Out.link(L.Line.out(y, True{}))), Tu.of(L.Line.link(y)), w,
    calls.of(Out.link(L.Line.out(y, True{})), L.Line.link(y), K.p2.fst({L.Link.calls(Out.link(L.Line.out(y, True{}))) == L.Link.calls(L.Line.link(y)) : Tu.Calls()}, {H.has(Out.link(L.Line.out(y, True{}))) == H.has(L.Line.link(y)) : L.Dict(U32)}, closed(y, True{}))), e))

def stayed(+w: Nat, +b: Nat, +y: L.Line, +e: {Tu.of(L.Line.link(y)) == w : Nat}, h: G.Alt<Tu.Le(1n+H.of(L.Line.link(y)), b), K.P2({H.of(L.Line.link(y)) == b : Nat}, So(Fi.Rests(L.Line.out(y, True{}))))>) -> Left(w, b, L.Line.out(y, True{})):
  match h:
    case G.Alt.l{i}:
      G.Alt.r{Tuple{same(w, y, e), G.Alt.l{(%Equal.sym(Nat, H.of(Out.link(L.Line.out(y, True{}))), H.of(L.Line.link(y)), block(y)) : Tu.Le(1n+_, b); i)}}}
    case G.Alt.r{Tuple{i, j}}:
      G.Alt.r{Tuple{same(w, y, e), G.Alt.r{Tuple{(%Equal.sym(Nat, H.of(Out.link(L.Line.out(y, True{}))), b, Equal.trans(Nat, H.of(Out.link(L.Line.out(y, True{}))), H.of(L.Line.link(y)), b, block(y), i)) : Tu.Le(_, b); K.le.refl(b)), j}}}}

def unheard.calls(+m: L.Link) -> {L.Link.calls(Ge.unheard(m)) == L.Link.calls(m) : Tu.Calls()}:
  Equal.sym(Tu.Calls(), L.Link.calls(m), L.Link.calls(Ge.unheard(m)), Le0.set.calls(m, L.Who.out{}, L.Side.unheard(L.Link.side(m, L.Who.out{}))))

def unheard.has(+m: L.Link) -> {H.has(Ge.unheard(m)) == H.has(m) : L.Dict(U32)}:
  Equal.trans(L.Dict(U32), H.has(Ge.unheard(m)), L.View.has(L.Side.view(L.Side.unheard(L.Link.side(m, L.Who.out{})))), H.has(m), La.set.has(m, L.Side.unheard(L.Link.side(m, L.Who.out{}))), La.unheard.has(L.Link.side(m, L.Who.out{})))

# the row after cells that went
def dropped(+w: Nat, +b: Nat, +x: L.Line, +y: L.Line, +e: {Tu.of(L.Line.link(x)) == w : Nat}, i: Tu.Le(1n+H.of(L.Line.link(x)), b), a: La.Row(w, x, y)) -> Left(w, b, L.Line.out(y, True{})):
  match a:
    case G.Alt.l{h}:
      went(w, b, y, h)
    case G.Alt.r{Tuple{+p, q}}:
      stayed(w, b, y, Equal.trans(Nat, Tu.of(L.Line.link(y)), Tu.of(L.Line.link(x)), w, calls.of(L.Line.link(y), L.Line.link(x), p), e), G.Alt.l{(%Equal.sym(Nat, H.of(L.Line.link(y)), H.of(L.Line.link(x)), has.of(L.Line.link(y), L.Line.link(x), q)) : Tu.Le(1n+_, b); i)})

def keep.calls(l: L.Link, -n: L.News) -> {L.Link.calls(L.Line.link(L.Line.keep(L.Line{l, Nil{}, 0n, True{}}, L.Who.out{}, n))) == L.Link.calls(l) : Tu.Calls()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def kept.calls(+m: L.Link, -room: Nat, -o: Bool) -> {L.Link.calls(Ge.kept(m, room, o)) == L.Link.calls(Ge.unheard(m)) : Tu.Calls()}:
  keep.calls(Ge.unheard(m), L.News.none())

def keep.has(l: L.Link, -n: L.News) -> {H.has(L.Line.link(L.Line.keep(L.Line{l, Nil{}, 0n, True{}}, L.Who.out{}, n))) == H.has(l) : L.Dict(U32)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def kept.has(+m: L.Link, -room: Nat, -o: Bool) -> {H.has(Ge.kept(m, room, o)) == H.has(Ge.unheard(m)) : L.Dict(U32)}:
  keep.has(Ge.unheard(m), L.News.none())

# the row without cells
# In the lemmas below a line is changed for the same one by another name while its link is a variable, or the kernel counts what the outside holds
def link.is(+n: L.Link, +rev: List<&2, L.Put>, +room: Nat, +o: Bool) -> {n == L.Line.link(L.Line{n, rev, room, o}) : L.Link}:
  {==}

def stays(+w: Nat, +b: Nat, +n: L.Link, +room: Nat, +o: Bool, e: {Tu.of(n) == w : Nat}, h: G.Alt<Tu.Le(1n+H.of(n), b), K.P2({H.of(n) == b : Nat}, So(Fi.Rests(L.Line.out(L.Line{n, Nil{}, room, o}, True{}))))>) -> Left(w, b, L.Line.out(L.Line{n, Nil{}, room, o}, True{})):
  stayed(w, b, L.Line{n, Nil{}, room, o}, (%link.is(n, Nil{}, room, o) : {Tu.of(_) == w : Nat}; e),
    (%link.is(n, Nil{}, room, o) : G.Alt<Tu.Le(1n+H.of(_), b), K.P2({H.of(_) == b : Nat}, So(Fi.Rests(L.Line.out(L.Line{n, Nil{}, room, o}, True{}))))>; h))

def empty(+l: L.Link, +m: L.Link, +room: Nat, +o: Bool, +y: L.Line, +ek: {Tu.of(Ge.unheard(m)) == Tu.of(l) : Nat}, +eb: {H.of(Ge.unheard(m)) == H.of(l) : Nat}, a: O.Row(Tu.of(l), Ge.empty(m, room, o), y), +e: Ge.Same(l, m), hm: {L.Link.main(l) == True{} : Bool}, st: G.Stuck(l), u: So(Tt.so(I.is_user(L.Side.wait(G.one(l))), Maybe.is_some(&2, L.Body, L.Link.ask(l))))) ->
  Left(Tu.of(l), H.of(l), L.Line.out(y, True{})):
  match a:
    case G.Alt.l{h}:
      went(Tu.of(l), H.of(l), y, h)
    case G.Alt.r{q}:
      +n = {Ge.kept(m, room, o) : L.Link}
      +k = {Ge.kept.facts(m, room, o) : K.P2({Ge.facts(n) == Ge.facts(m) : Ge.Facts}, {L.Side.news(L.Link.side(n, L.Who.out{})) == L.News.none() : L.News})}
      %Equal.sym(L.Line, y, L.Line.keep(Ge.empty(m, room, o), L.Who.out{}, L.News.none()), q) : Left(Tu.of(l), H.of(l), L.Line.out(_, True{}))
      %Ge.kept.line(m, room, o) : Left(Tu.of(l), H.of(l), L.Line.out(_, True{}))
      stays(Tu.of(l), H.of(l), n, room, o, Equal.trans(Nat, Tu.of(n), Tu.of(Ge.unheard(m)), Tu.of(l), calls.of(n, Ge.unheard(m), kept.calls(m, room, o)), ek),
        G.Alt.r{Tuple{Equal.trans(Nat, H.of(n), H.of(Ge.unheard(m)), H.of(l), has.of(n, Ge.unheard(m), kept.has(m, room, o)), eb),
          Fi.quiet.of(l, n, room, o, Equal.trans(Ge.Facts, Ge.facts(n), Ge.facts(m), Ge.facts(l), K.p2.fst({Ge.facts(n) == Ge.facts(m) : Ge.Facts}, {L.Side.news(L.Link.side(n, L.Who.out{})) == L.News.none() : L.News}, k), Equal.cong(Ge.Own, Ge.Facts, z => Ge.Own.facts(z), Ge.own(m), Ge.own(l), e)),
            K.p2.snd({Ge.facts(n) == Ge.facts(m) : Ge.Facts}, {L.Side.news(L.Link.side(n, L.Who.out{})) == L.News.none() : L.News}, k), hm, st, u)}})

def same.calls(+l: L.Link, +m: L.Link, e: Ge.Same(l, m)) -> {Tu.of(Ge.unheard(m)) == Tu.of(l) : Nat}:
  calls.of(Ge.unheard(m), l, Equal.trans(Tu.Calls(), L.Link.calls(Ge.unheard(m)), L.Link.calls(m), L.Link.calls(l), unheard.calls(m), Equal.cong(Ge.Own, Tu.Calls(), z => Ge.Own.calls(z), Ge.own(m), Ge.own(l), e)))

def empty.is(+m: L.Link, +room: Nat, +o: Bool) -> {Ge.empty(m, room, o) == L.Line{Ge.unheard(m), Nil{}, room, o} : L.Line}:
  {==}

def user.none(+n: L.Link, +rev: List<&2, L.Put>, +room: Nat, +o: Bool) -> {L.Line{n, rev, room, o} == L.Line.user(L.Line{n, rev, room, o}, None{}) : L.Line}:
  {==}

def line.is(+m: L.Link, +rev: List<&2, L.Put>, +room: Nat, +o: Bool) ->
  {L.Went.first(L.Line.go(L.Side.first(L.Link.side(m, L.Who.out{})), L.What.answer{}, L.Who.out{}, L.Line.user(L.Line{Ge.unheard(m), rev, room, o}, L.Side.user(L.Link.side(m, L.Who.out{})))), L.Who.out{}, L.Side.news(L.Link.side(m, L.Who.out{}))) == L.Link.line(L.Who.out{}, L.Line{m, rev, room, o}) : L.Line}:
  {==}

def evict.is(+l: L.Link) -> {L.Line.out(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})), True{}) == L.Link.out_of(l, True{}) : L.Out}:
  {==}

def heard(+l: L.Link, +m: L.Link, +rev: List<&2, L.Put>, +room: Nat, +o: Bool, +e: Ge.Same(l, m), +ho: So(o), f: La.Fewer(l, L.Line{m, rev, room, o}), hm: {L.Link.main(l) == True{} : Bool}, st: G.Stuck(l), u: So(Tt.so(I.is_user(L.Side.wait(G.one(l))), Maybe.is_some(&2, L.Body, L.Link.ask(l))))) ->
  Left(Tu.of(l), H.of(l), L.Line.out(L.Went.first(L.Line.go(L.Side.first(L.Link.side(m, L.Who.out{})), L.What.answer{}, L.Who.out{}, L.Line{Ge.unheard(m), rev, room, o}), L.Who.out{}, L.Side.news(L.Link.side(m, L.Who.out{}))), True{})):
  match f:
    case G.Alt.l{Tuple{q, j}}:
      +s = {L.Link.side(m, L.Who.out{}) : L.Side}
      %Equal.sym(List<&2, L.Put>, rev, Nil{}, q) : Left(Tu.of(l), H.of(l), L.Line.out(L.Went.first(L.Line.go(L.Side.first(s), L.What.answer{}, L.Who.out{}, L.Line{Ge.unheard(m), _, room, o}), L.Who.out{}, L.Side.news(s)), True{}))
      +x = {Ge.empty(m, room, o) : L.Line}
      +i = {same.calls(l, m, e) : {Tu.of(Ge.unheard(m)) == Tu.of(l) : Nat}}
      %empty.is(m, room, o) : Left(Tu.of(l), H.of(l), L.Line.out(L.Went.first(L.Line.go(L.Side.first(s), L.What.answer{}, L.Who.out{}, _), L.Who.out{}, L.Side.news(s)), True{}))
      empty(l, m, room, o, L.Went.first(L.Line.go(L.Side.first(s), L.What.answer{}, L.Who.out{}, x), L.Who.out{}, L.Side.news(s)), i,
        has.of(Ge.unheard(m), l, Equal.trans(L.Dict(U32), H.has(Ge.unheard(m)), H.has(m), H.has(l), unheard.has(m), j)),
        O.row(Tu.of(l), L.Side.first(s), L.Side.news(s), x, {==}, ho, eq.le(Tu.of(Ge.unheard(m)), Tu.of(l), i)), e, hm, st, u)
    case G.Alt.r{j}:
      +s = {L.Link.side(m, L.Who.out{}) : L.Side}
      +i = {same.calls(l, m, e) : {Tu.of(Ge.unheard(m)) == Tu.of(l) : Nat}}
      dropped(Tu.of(l), H.of(l), L.Line{Ge.unheard(m), rev, room, o}, L.Went.first(L.Line.go(L.Side.first(s), L.What.answer{}, L.Who.out{}, L.Line{Ge.unheard(m), rev, room, o}), L.Who.out{}, L.Side.news(s)), (%link.is(Ge.unheard(m), rev, room, o) : {Tu.of(_) == Tu.of(l) : Nat}; i),
        (%link.is(Ge.unheard(m), rev, room, o) : Tu.Le(1n+H.of(_), H.of(l)); %Equal.sym(Nat, H.of(Ge.unheard(m)), H.of(m), has.of(Ge.unheard(m), m, unheard.has(m))) : Tu.Le(1n+_, H.of(l)); j), La.row(Tu.of(l), L.Side.first(s), L.Side.news(s), L.Line{Ge.unheard(m), rev, room, o}, (%link.is(Ge.unheard(m), rev, room, o) : Tu.Le(Tu.of(_), Tu.of(l)); eq.le(Tu.of(Ge.unheard(m)), Tu.of(l), i))))

def ended(x: L.Line, +l: L.Link, a: K.P2(Ge.Same(l, L.Line.link(x)), {L.Line.is_over(x) == True{} : Bool}), b: La.Fewer(l, x), +hu: {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, hm: {L.Link.main(l) == True{} : Bool}, st: G.Stuck(l), u: So(Tt.so(I.is_user(L.Side.wait(G.one(l))), Maybe.is_some(&2, L.Body, L.Link.ask(l))))) ->
  Left(Tu.of(l), H.of(l), L.Line.out(L.Link.line(L.Who.out{}, x), True{})):
  match x a b:
    case L.Line{+m, +rev, +room, +o} Tuple{+e, +ho} +f:
      +s = {L.Link.side(m, L.Who.out{}) : L.Side}
      %line.is(m, rev, room, o) : Left(Tu.of(l), H.of(l), L.Line.out(_, True{}))
      %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(s), None{}, Equal.trans(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(s), L.Side.user(L.Link.side(l, L.Who.out{})), None{}, Equal.cong(Ge.Own, Maybe<&2, Ro.Say<L.Body>>, z => Ge.Own.user(z), Ge.own(m), Ge.own(l), e), hu)) :
        Left(Tu.of(l), H.of(l), L.Line.out(L.Went.first(L.Line.go(L.Side.first(s), L.What.answer{}, L.Who.out{}, L.Line.user(L.Line{Ge.unheard(m), rev, room, o}, _)), L.Who.out{}, L.Side.news(s)), True{}))
      %user.none(Ge.unheard(m), rev, room, o) : Left(Tu.of(l), H.of(l), L.Line.out(L.Went.first(L.Line.go(L.Side.first(s), L.What.answer{}, L.Who.out{}, _), L.Who.out{}, L.Side.news(s)), True{}))
      heard(l, m, rev, room, o, e, ho, f, hm, st, u)

def last.of(+l: L.Link, hm: {L.Link.main(l) == True{} : Bool}, st: G.Stuck(l), a: G.Asks(l)) -> Left(Tu.of(l), H.of(l), L.Link.out_of(l, True{})):
  match a:
    case Tuple{u, +hu}:
      %evict.is(l) : Left(Tu.of(l), H.of(l), _)
      ended(L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{}), l, Ge.evict(l, Nil{}, L.Link.cap(l), True{}), La.evict(l, L.Link.cap(l), True{}), hu, hm, st, u)

# LAW
def last(+l: L.Link) -> Last.law(l):
  h => st => a => last.of(l, h, st, a)
