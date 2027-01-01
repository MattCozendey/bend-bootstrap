# The outside speaks, and main is not taken
# =========================================
#
# When the outside answers a call it has less. Else it gave only cells back, and then the pair did not wait, and main sees nothing.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../partner.bend as Pa
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./talks.bend as Ta
import ./says_law.bend as Sl
import ./says_row.bend as Sr
import ./goes.bend as G
import ./outs.bend as Tu
import ./outs_less.bend as Le0
import ./outs_keep.bend as O
import ./held.bend as H

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# whether the pair waits after a message with the talk t
def waits(+t: Ro.Talk) -> Bool:
  Bool.not(Ro.Wait.is_over(W.wait(t), W.open(t)))

# What a word that ends no call leaves
# ------------------------------------

type Eye is Data:
  Eye{calls: Tu.Calls(), one: L.Side, has: L.Dict(U32), places: List<&2, L.Who>}

def eye(l: L.Link) -> Eye:
  match l:
    case L.Link{_, _, _, _, _, calls, one, _, L.Side{view, _, _, _, _, _, _, _, _, _, _, _, _, _}, places, _, _, _, _}:
      Eye{calls, one, L.View.has(view), places}

def Same(-l: L.Link, -m: L.Link) -> Data:
  {eye(m) == eye(l) : Eye}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: Same(l, m), b: Same(m, n)) -> Same(l, n):
  Equal.trans(Eye, eye(n), eye(m), eye(l), b, a)

def keyed(l: L.Link, -x: L.Dict(U32)) -> Same(l, L.Link.set(l, L.Who.out{}, L.Side.with_keys(L.Link.side(l, L.Who.out{}), x))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def shapes(l: L.Link, -x: L.Dict(L.Shape), -y: L.Dict(U32)) -> Same(l, L.Link.set(L.Link.with_shapes(l, x), L.Who.out{}, L.Side.with_keys(L.Link.side(l, L.Who.out{}), y))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def lose(l: L.Link, -n: U32) -> Same(l, L.Link.lose(l, n)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def lose_maybe(m: Maybe<&2, U32>, +l: L.Link) -> Same(l, L.Link.lose_maybe(l, m)):
  match m:
    case Some{+n}:
      lose(l, n)
    case None{}:
      {==}

def use.of(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> Same(l, L.Link.use.of(m, l, n)):
  match m l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def use(+l: L.Link, +n: U32) -> Same(l, L.Link.use(l, n)):
  use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)

def use_all(ns: L.Us(), +l: L.Link) -> Same(l, L.Link.use_all(ns, l)):
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      then(l, L.Link.use(l, n), L.Link.use_all(rest, L.Link.use(l, n)), use(l, n), use_all(rest, L.Link.use(l, n)))

def block(+l: L.Link, s: Ro.Slice<L.Body>) -> Same(l, L.Link.block(l, L.Who.out{}, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +t = {L.Link.side(l, L.Who.out{}) : L.Side}
      +ns = {L.Us.map(kids, L.Side.keys(t)) : L.Us()}
      +sh = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}) : L.Dict(L.Shape)}
      +ks = {Tr.Tree.add(~U32, L.Side.keys(t), k, n) : L.Dict(U32)}
      +q = {L.Link.set(L.Link.with_shapes(l, sh), L.Who.out{}, L.Side.with_keys(t, ks)) : L.Link}
      +r = {L.Link.use_all(ns, q) : L.Link}
      +m = {L.Link.use(r, n) : L.Link}
      then(l, m, L.Link.lose_maybe(m, Tr.Tree.get(~U32, L.Side.keys(t), k)), then(l, r, m, then(l, q, r, shapes(l, sh, ks), use_all(ns, q)), use(r, n)), lose_maybe(Tr.Tree.get(~U32, L.Side.keys(t), k), m))

def blocks(ss: List<&2, Ro.Slice<L.Body>>, +l: L.Link) -> Same(l, L.Link.blocks(ss, L.Who.out{}, l)):
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      +m = {L.Link.block(l, L.Who.out{}, s) : L.Link}
      then(l, m, L.Link.blocks(rest, L.Who.out{}, m), block(l, s), blocks(rest, m))

def unkeys(ks: L.Us(), +l: L.Link) -> Same(l, L.Link.unkeys(ks, L.Who.out{}, l)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +s = {L.Link.side(l, L.Who.out{}) : L.Side}
      +q = {L.Link.set(l, L.Who.out{}, L.Side.unkey(s, k)) : L.Link}
      +n = {Tr.Tree.get(~U32, L.Side.keys(s), k) : Maybe<&2, U32>}
      +m = {L.Link.lose_maybe(q, n) : L.Link}
      then(l, m, L.Link.unkeys(rest, L.Who.out{}, m), then(l, q, m, keyed(l, Tr.Tree.del(~U32, L.Side.keys(s), k)), lose_maybe(n, q)), unkeys(rest, m))

def Eye.calls(e: Eye) -> Tu.Calls():
  match e:
    case Eye{x, _, _, _}:
      x

def Eye.one(e: Eye) -> L.Side:
  match e:
    case Eye{_, x, _, _}:
      x

def Eye.has(e: Eye) -> L.Dict(U32):
  match e:
    case Eye{_, _, x, _}:
      x

def Eye.places(e: Eye) -> List<&2, L.Who>:
  match e:
    case Eye{_, _, _, x}:
      x

def eye.is(l: L.Link) -> {eye(l) == Eye{L.Link.calls(l), G.one(l), H.has(l), O.places(l)} : Eye}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def same.calls(+l: L.Link, +m: L.Link, e: Same(l, m)) -> {L.Link.calls(m) == L.Link.calls(l) : Tu.Calls()}:
  Equal.cong(Eye, Tu.Calls(), z => Eye.calls(z), Eye{L.Link.calls(m), G.one(m), H.has(m), O.places(m)}, Eye{L.Link.calls(l), G.one(l), H.has(l), O.places(l)}, (%eye.is(m) : {_ == Eye{L.Link.calls(l), G.one(l), H.has(l), O.places(l)} : Eye}; %eye.is(l) : {eye(m) == _ : Eye}; e))

def same.one(+l: L.Link, +m: L.Link, e: Same(l, m)) -> {G.one(m) == G.one(l) : L.Side}:
  Equal.cong(Eye, L.Side, z => Eye.one(z), Eye{L.Link.calls(m), G.one(m), H.has(m), O.places(m)}, Eye{L.Link.calls(l), G.one(l), H.has(l), O.places(l)}, (%eye.is(m) : {_ == Eye{L.Link.calls(l), G.one(l), H.has(l), O.places(l)} : Eye}; %eye.is(l) : {eye(m) == _ : Eye}; e))

def same.has(+l: L.Link, +m: L.Link, e: Same(l, m)) -> {H.has(m) == H.has(l) : L.Dict(U32)}:
  Equal.cong(Eye, L.Dict(U32), z => Eye.has(z), Eye{L.Link.calls(m), G.one(m), H.has(m), O.places(m)}, Eye{L.Link.calls(l), G.one(l), H.has(l), O.places(l)}, (%eye.is(m) : {_ == Eye{L.Link.calls(l), G.one(l), H.has(l), O.places(l)} : Eye}; %eye.is(l) : {eye(m) == _ : Eye}; e))

def same.places(+l: L.Link, +m: L.Link, e: Same(l, m)) -> {O.places(m) == O.places(l) : List<&2, L.Who>}:
  Equal.cong(Eye, List<&2, L.Who>, z => Eye.places(z), Eye{L.Link.calls(m), G.one(m), H.has(m), O.places(m)}, Eye{L.Link.calls(l), G.one(l), H.has(l), O.places(l)}, (%eye.is(m) : {_ == Eye{L.Link.calls(l), G.one(l), H.has(l), O.places(l)} : Eye}; %eye.is(l) : {eye(m) == _ : Eye}; e))

# A call that the outside answers
# -------------------------------

def no.of(b: O.Base, l: L.Link, h: O.Same.out(b, O.out(l))) -> O.NoOut(O.places(l)):
  match b l h:
    case O.Base{_, _} L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} Tuple{_, g}:
      g

def no.out(+b: O.Base, +l: L.Link, h: O.Home(b, L.Who.one{}, l)) -> O.NoOut(O.places(l)):
  no.of(b, l, O.none(b, L.Who.one{}, l, h))

def begin(+l: L.Link, g: O.NoOut(O.places(l))) -> O.Home(O.was(l), L.Who.one{}, l):
  O.start(L.Who.one{}, l, {==}, g)

# what the outside has in m is not more than in l
def fewer(+l: L.Link, +m: L.Link, h: O.Home(O.was(l), L.Who.one{}, m)) -> Tu.Le(Tu.of(m), Tu.of(l)):
  (%Equal.sym(Tu.Calls(), L.Link.calls(l), O.Base.calls(O.was(l)), O.start.calls(l)) : Tu.Le(Tu.of(m), Tu.total(_)); O.says.calls(O.was(l), L.Who.one{}, m, h))

def answered(+l: L.Link, +c: U32, +a: L.Answer, +g: O.NoOut(O.places(l)), h: Le0.Has(L.Link.call(l, c))) -> K.P2(Tu.Le(1n+Tu.of(L.Link.ended(l, c, a)), Tu.of(l)), O.NoOut(O.places(L.Link.ended(l, c, a)))):
  +m = {L.Link.over(l, c) : L.Link}
  +n = {L.Link.ended(l, c, a) : L.Link}
  +p = {no.out(O.was(l), m, O.over(O.was(l), L.Who.one{}, l, c, begin(l, g))) : O.NoOut(O.places(m))}
  +q = {O.tidy(O.was(m), L.Who.one{}, L.Link.answer(m, c, a), c, O.answer(O.was(m), L.Who.one{}, m, c, a, begin(m, p))) : O.Home(O.was(m), L.Who.one{}, n)}
  Tuple{K.le.trans(1n+Tu.of(n), 1n+Tu.of(m), Tu.of(l), fewer(m, n, q), K.p2.snd({Le0.still(m) == Le0.still(l) : Le0.Still}, Tu.Le(1n+Tu.of(m), Tu.of(l)), Le0.over.spent(l, c, h))), no.out(O.was(m), n, q)}

# The tickets of the outside
# --------------------------

def with.has(r: L.Runs, h: So(I.is_with(r, L.Who.out{}))) -> Tu.Le(1n, Tu.Runs.out(r)):
  match r:
    case L.Runs.at{L.Who.out{}}:
      {==}
    case L.Runs.stop{L.Who.out{}}:
      {==}
    case L.Runs.at{L.Who.one{}}:
      h
    case L.Runs.at{L.Who.two{}}:
      h
    case L.Runs.stop{L.Who.one{}}:
      h
    case L.Runs.stop{L.Who.two{}}:
      h
    case L.Runs.none{}:
      h
    case L.Runs.new{+w}:
      K.ff(Tu.Le(1n, Tu.Runs.out(L.Runs.new{w})), h)

def picked(b: Bool, m: Maybe<&2, Ro.Open>, h: So(Maybe.is_some(&2, Ro.Open, Bool.pick(Maybe<&2, Ro.Open>, b, m, None{})))) -> So(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def open.has(m: Maybe<&2, L.Call>, +d: I.Items(), +l: L.Link, h: So(Maybe.is_some(&2, Ro.Open, I.by(L.Call, Ro.Open, m, (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(x)), I.offer(d, x)), None{}))))) ->
  Le0.Has(Maybe.default(&2, L.Call, m, L.Call.none())):
  match m:
    case Some{+x}:
      with.has(L.Call.runs(x), picked(I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(x)), I.offer(d, x)), h))
    case None{}:
      h

def Four.open(x: Ta.Four) -> Maybe<&2, Ro.Open>:
  match x:
    case Ta.Four{_, _, o, _}:
      o

# LAW: an open ticket is a call that the outside has
def open.at(+l: L.Link, +d: I.Items(), +t: Ro.Talk, +tk: Sl.Talks(l, d, t), +k: U32, h: So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(t), k)))) -> Le0.Has(L.Link.call(l, k)):
  open.has(I.call(l, k), d, l, (%Equal.cong(Ta.Four, Maybe<&2, Ro.Open>, z => Four.open(z), Ta.talk4(t, k), Ta.out4(d, l, k), Ev.out(j => {Ta.talk4(t, j) == Ta.out4(d, l, j) : Ta.Four}, K.p2.fst(Ev.Every(j => {Ta.talk4(t, j) == Ta.out4(d, l, j) : Ta.Four}), W.Once(t), tk), k)) : So(Maybe.is_some(&2, Ro.Open, _)); h))

# All that it says
# ----------------

def Less(-l0: L.Link, -l: L.Link) -> Data:
  Tu.Le(1n+Tu.of(l), Tu.of(l0))

def State(-l0: L.Link, -t0: Ro.Talk, -l: L.Link, -t: Ro.Talk) -> Data:
  K.P2(O.NoOut(O.places(l)), G.Alt<Less(l0, l), K.P2(Same(l0, l), K.P2({W.wait(t) == W.wait(t0) : Ro.Wait}, {W.open(t) == W.open(t0) : Ro.Table(Ro.Open)}))>)

def Done(-l0: L.Link, -t0: Ro.Talk, -l: L.Link) -> Data:
  K.P2(O.NoOut(O.places(l)), G.Alt<Less(l0, l), K.P2(Same(l0, l), {waits(t0) == False{} : Bool})>)

def also(cs: List<&2, Ro.Claim>, m: Maybe<&2, Ro.Heard>, h: So(Maybe.is_some(&2, Ro.Heard, Ro.Heard.also(cs, m)))) -> So(Maybe.is_some(&2, Ro.Heard, m)):
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

def quiet(-l0: L.Link, -t0: Ro.Talk, -l: L.Link, -m: L.Link, -t: Ro.Talk, -u: Ro.Talk, h: State(l0, t0, l, t), e: Same(l, m), p: {O.places(m) == O.places(l) : List<&2, L.Who>}, c: {L.Link.calls(m) == L.Link.calls(l) : Tu.Calls()}, a: {W.wait(u) == W.wait(t) : Ro.Wait}, b: {W.open(u) == W.open(t) : Ro.Table(Ro.Open)}) -> State(l0, t0, m, u):
  match h:
    case Tuple{g, G.Alt.l{i}}:
      Tuple{(%Equal.sym(List<&2, L.Who>, O.places(m), O.places(l), p) : O.NoOut(_); g), G.Alt.l{(%Equal.sym(Tu.Calls(), L.Link.calls(m), L.Link.calls(l), c) : Tu.Le(1n+Tu.total(_), Tu.of(l0)); i)}}
    case Tuple{g, G.Alt.r{Tuple{i, Tuple{x, y}}}}:
      Tuple{(%Equal.sym(List<&2, L.Who>, O.places(m), O.places(l), p) : O.NoOut(_); g), G.Alt.r{Tuple{then(l0, l, m, i, e), Tuple{Equal.trans(Ro.Wait, W.wait(u), W.wait(t), W.wait(t0), a, x), Equal.trans(Ro.Table(Ro.Open), W.open(u), W.open(t), W.open(t0), b, y)}}}}

def fell(-l0: L.Link, -t0: Ro.Talk, -l: L.Link, -t: Ro.Talk, h: K.P2(Tu.Le(1n+Tu.of(l), Tu.of(l0)), O.NoOut(O.places(l)))) -> State(l0, t0, l, t):
  match h:
    case Tuple{a, b}:
      Tuple{b, G.Alt.l{a}}

# the call c of l has its answer. l1: l with the blocks of the answer
def closes(+l0: L.Link, +t0: Ro.Talk, +l: L.Link, +l1: L.Link, +t: Ro.Talk, -u: Ro.Talk, +c: U32, +a: L.Answer, +d: I.Items(), +tk: Sl.Talks(l0, d, t0), h: State(l0, t0, l, t), +e: Same(l, l1), o: So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(t), c)))) -> State(l0, t0, L.Link.ended(l1, c, a), u):
  match h:
    case Tuple{+g, G.Alt.l{i}}:
      +n = {L.Link.ended(l1, c, a) : L.Link}
      +p = {(%Equal.sym(List<&2, L.Who>, O.places(l1), O.places(l), same.places(l, l1, e)) : O.NoOut(_); g) : O.NoOut(O.places(l1))}
      +q = {O.ended(O.was(l1), L.Who.one{}, l1, c, a, begin(l1, p)) : O.Home(O.was(l1), L.Who.one{}, n)}
      Tuple{no.out(O.was(l1), n, q), G.Alt.l{K.le.trans(1n+Tu.of(n), 1n+Tu.of(l1), Tu.of(l0), fewer(l1, n, q), (%Equal.sym(Tu.Calls(), L.Link.calls(l1), L.Link.calls(l), same.calls(l, l1, e)) : Tu.Le(1n+Tu.total(_), Tu.of(l0)); i))}}
    case Tuple{+g, G.Alt.r{Tuple{+i, Tuple{_, y}}}}:
      +n = {L.Link.ended(l1, c, a) : L.Link}
      +p = {(%Equal.sym(List<&2, L.Who>, O.places(l1), O.places(l), same.places(l, l1, e)) : O.NoOut(_); g) : O.NoOut(O.places(l1))}
      +s = {same.calls(l0, l1, then(l0, l, l1, i, e)) : {L.Link.calls(l1) == L.Link.calls(l0) : Tu.Calls()}}
      +k = {open.at(l0, d, t0, tk, c, (%y : So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, _, c))); o)) : Le0.Has(L.Link.call(l0, c))}
      fell(l0, t0, n, u, (%s : K.P2(Tu.Le(1n+Tu.of(n), Tu.total(_)), O.NoOut(O.places(n))); answered(l1, c, a, p, (%Equal.sym(Tu.Calls(), L.Link.calls(l1), L.Link.calls(l0), s) : Le0.Has(Maybe.default(&2, L.Call, Tu.get(_, c), L.Call.none())); k))))

def ready(got: Ro.Blocks(), sent: Ro.Blocks(), lent: List<&2, Ro.Spot>, +w: Ro.Wait, +os: Ro.Table(Ro.Open), work: Ro.Table(Pa.Offer), rest: List<&2, T.Bytes()>, asked: List<&2, T.Bytes()>, b: Bool, e: {Ro.Wait.is_over(w, os) == b : Bool}, h: So(Maybe.is_some(&2, Ro.Heard, Bool.pick(Maybe<&2, Ro.Heard>, b, Some{Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, os, work, rest, asked}, Nil{}}}, None{})))) -> {Ro.Wait.is_over(w, os) == True{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      K.ff({Ro.Wait.is_over(w, os) == True{} : Bool}, h)

def over(t: Ro.Talk, h: So(Maybe.is_some(&2, Ro.Heard, Ro.Talk.ready(t)))) -> {Ro.Wait.is_over(W.wait(t), W.open(t)) == True{} : Bool}:
  match t:
    case Ro.Talk{+got, +sent, +lent, +w, +os, +work, +rest, +asked}:
      ready(got, sent, lent, w, os, work, rest, asked, Ro.Wait.is_over(w, os), {==}, h)

def finish(-l0: L.Link, -t0: Ro.Talk, -l: L.Link, -t: Ro.Talk, h: State(l0, t0, l, t), o: {Ro.Wait.is_over(W.wait(t), W.open(t)) == True{} : Bool}) -> Done(l0, t0, l):
  match h:
    case Tuple{g, G.Alt.l{i}}:
      Tuple{g, G.Alt.l{i}}
    case Tuple{g, G.Alt.r{Tuple{i, Tuple{x, y}}}}:
      Tuple{g, G.Alt.r{Tuple{i, (%x : {Bool.not(Ro.Wait.is_over(_, W.open(t0))) == False{} : Bool}; %y : {Bool.not(Ro.Wait.is_over(W.wait(t), _)) == False{} : Bool}; %Equal.sym(Bool, Ro.Wait.is_over(W.wait(t), W.open(t)), True{}, o) : {Bool.not(_) == False{} : Bool}; {==})}}}

# A word of the row
# -----------------

def Some.is(-m: Maybe<&2, Ro.Heard>) -> Data:
  {Maybe.is_some(&2, Ro.Heard, m) == True{} : Bool}

def local.step(m: Maybe<&2, Ro.Open>, +u: Ro.Talk, more: Ro.Talk -> Maybe<&2, Ro.Heard>, h: Some.is(Ro.Heard.next(Maybe.map(&2, Ro.Open, Ro.Heard, _ => Ro.Heard{u, Nil{}}, m), more))) -> K.P2(So(Maybe.is_some(&2, Ro.Open, m)), Some.is(more(u))):
  match m:
    case Some{_}:
      Tuple{{==}, also(Nil{}, more(u), h)}
    case None{}:
      K.ff(K.P2(So(False{}), Some.is(more(u))), h)

def value.item(m: Maybe<&2, Fl.Val>, c: Fl.Val -> Ro.Claim, +u: Ro.Talk, more: Ro.Talk -> Maybe<&2, Ro.Heard>, h: Some.is(Ro.Heard.next(Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{u, [c(v)]}, m), more))) -> Some.is(more(u)):
  match m:
    case Some{+v}:
      also([c(v)], more(u), h)
    case None{}:
      K.ff(Some.is(more(u)), h)

def value.open(m: Maybe<&2, Ro.Open>, i: Maybe<&2, Fl.Val>, +u: Ro.Talk, more: Ro.Talk -> Maybe<&2, Ro.Heard>, h: Some.is(Ro.Heard.next(Maybe.bind(&2, Ro.Open, Ro.Heard, m, o => Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{u, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, i)), more))) -> K.P2(So(Maybe.is_some(&2, Ro.Open, m)), Some.is(more(u))):
  match m:
    case Some{+o}:
      Tuple{{==}, value.item(i, v => Ro.Claim.gives{Ro.Open.offer(o), v}, u, more, h)}
    case None{}:
      K.ff(K.P2(So(False{}), Some.is(more(u))), h)

def value.step(l: Maybe<&2, Ro.Landed>, got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +k: U32, more: Ro.Talk -> Maybe<&2, Ro.Heard>, -Z: Data,
  ih: @+u: Ro.Talk -> K.P2(So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, open, k))), Some.is(more(u))) -> Z, h: Some.is(Ro.Heard.next(Ro.Talk.value(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, k, l), more))) -> Z:
  match l:
    case Some{Ro.Landed{+g2, +x}}:
      +u = {Ro.Talk{g2, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked} : Ro.Talk}
      ih(u)(value.open(Ro.Table.get(~Ro.Open, open, k), Ro.Item.value(x), u, more, h))
    case None{}:
      K.ff(Z, h)

def named(ss: List<&2, Ro.Say<T.Bytes()>>, x: Ne.Says<T.Bytes()>) -> Ne.Says<T.Bytes()>:
  Ne.Says.name(~T.Bytes(), ~Ro.size, ss, x)

def quiet.cells(got: Ro.Blocks(), +cells: L.Us()) -> Ro.Blocks():
  Ro.Table.cut(~Bo.Item, cells, got)

def valued(x: Ne.Slices<T.Bytes()>, +rest: List<&2, Ro.Say<T.Bytes()>>, +k: U32, +root: U32, +rev: List<&2, Ro.Say<L.Body>>, +l0: L.Link, +d: I.Items(), +t0: Ro.Talk, +tk: Sl.Talks(l0, d, t0), +ns: Bo.Names, +l: L.Link, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +w: Ro.Wait, +os: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rs: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>,
  +hs: State(l0, t0, l, Ro.Talk{got, sent, lent, w, os, work, rs, asked}), +f: Sr.So.far(rev, l0, l), y: Maybe<&2, Ro.Landed>, h: Some.is(Ro.Heard.next(Ro.Talk.value(Ro.Talk{got, sent, lent, w, os, work, rs, asked}, k, y), z => Ro.Says.hear(rest, True{}, ns, z))),
  ih: @+h2: Sl.Heap() -> @+rev2: List<&2, Ro.Say<L.Body>> -> @+m: L.Link -> @+u: Ro.Talk -> State(l0, t0, m, u) -> Sr.So.far(rev2, l0, m) -> Some.is(Ro.Says.hear(rest, True{}, ns, u)) -> Done(l0, t0, Sl.said(named(rest, Ne.Says{h2, rev2}), l0))) ->
  Done(l0, t0, Sl.said(named(rest, Ne.Says.by(T.Bytes(), x, rev, xs => Ro.Say.value{k, Ro.Handle{root, xs}})), l0)):
  match x:
    case Ne.Slices{+h2, +xs}:
      +t = {Ro.Talk{got, sent, lent, w, os, work, rs, asked} : Ro.Talk}
      +s = {Ro.Say.value{k, Ro.Handle{root, xs}} : Ro.Say<L.Body>}
      +l1 = {L.Link.blocks(xs, L.Who.out{}, l) : L.Link}
      +a = {L.Answer.value{L.Link.node(l1, L.Who.out{}, root)} : L.Answer}
      value.step(y, got, sent, lent, w, os, work, rs, asked, k, z => Ro.Says.hear(rest, True{}, ns, z), Done(l0, t0, Sl.said(named(rest, Ne.Says{h2, Con{s, rev}}), l0)),
        +u => +j => ih(h2)(Con{s, rev})(L.Link.ended(l1, k, a))(u)(closes(l0, t0, l, l1, t, u, k, a, d, tk, hs, blocks(xs, l), K.p2.fst(So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, os, k))), Some.is(Ro.Says.hear(rest, True{}, ns, u)), j)))(Sr.far.next(rev, s, l0, l, f))(K.p2.snd(So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, os, k))), Some.is(Ro.Says.hear(rest, True{}, ns, u)), j)), h)

# rev: the words so far, l: the link after them
def all(ss: List<&2, Ro.Say<T.Bytes()>>, t: Ro.Talk, +hp: Sl.Heap(), +rev: List<&2, Ro.Say<L.Body>>, +l0: L.Link, +d: I.Items(), +t0: Ro.Talk, +tk: Sl.Talks(l0, d, t0), +ns: Bo.Names, +l: L.Link, +hs: State(l0, t0, l, t), +f: Sr.So.far(rev, l0, l), hu: {Ne.Says.has_user(T.Bytes(), ss) == False{} : Bool}, h: Some.is(Ro.Says.hear(ss, True{}, ns, t))) ->
  Done(l0, t0, Sl.said(named(ss, Ne.Says{hp, rev}), l0)):
  match ss t:
    case Nil{} +t:
      %Equal.sym(L.Link, L.Link.says(List.reverse(&2, Ro.Say<L.Body>, rev), l0), l, f) : Done(l0, t0, _)
      finish(l0, t0, l, t, hs, over(t, h))
    case Con{Ro.Say.begin{+i}, +rest} +t:
      K.ft(Done(l0, t0, Sl.said(named(Con{Ro.Say.begin{i}, rest}, Ne.Says{hp, rev}), l0)), hu)
    case Con{Ro.Say.response{+i}, +rest} +t:
      K.ft(Done(l0, t0, Sl.said(named(Con{Ro.Say.response{i}, rest}, Ne.Says{hp, rev}), l0)), hu)
    case Con{Ro.Say.submit{+k, +y}, +rest} Ro.Talk{_, _, _, _, _, _, _, _}:
      K.ff(Done(l0, t0, Sl.said(named(Con{Ro.Say.submit{k, y}, rest}, Ne.Says{hp, rev}), l0)), h)
    case Con{Ro.Say.cancel{+k}, +rest} Ro.Talk{_, _, _, _, _, _, _, _}:
      K.ff(Done(l0, t0, Sl.said(named(Con{Ro.Say.cancel{k}, rest}, Ne.Says{hp, rev}), l0)), h)
    case Con{Ro.Say.welcome{+y}, +rest} +t:
      all(rest, t, hp, Con{Ro.Say.welcome{y}, rev}, l0, d, t0, tk, ns, l, hs, Sr.far.next(rev, Ro.Say.welcome{y}, l0, l, f), hu, also(Nil{}, Ro.Says.hear(rest, True{}, ns, t), h))
    case Con{Ro.Say.evict{+ks}, +rest} Ro.Talk{+got, +sent, +lent, +w, +os, +work, +rs, +asked}:
      +t = {Ro.Talk{got, sent, lent, w, os, work, rs, asked} : Ro.Talk}
      +u = {Ro.Talk{quiet.cells(got, ks), sent, lent, w, os, work, rs, asked} : Ro.Talk}
      +m = {L.Link.unkeys(ks, L.Who.out{}, l) : L.Link}
      +e = {unkeys(ks, l) : Same(l, m)}
      all(rest, u, hp, Con{Ro.Say.evict{ks}, rev}, l0, d, t0, tk, ns, m, quiet(l0, t0, l, m, t, u, hs, e, same.places(l, m, e), same.calls(l, m, e), {==}, {==}), Sr.far.next(rev, Ro.Say.evict{ks}, l0, l, f), hu, also(Nil{}, Ro.Says.hear(rest, True{}, ns, u), h))
    case Con{Ro.Say.local{+k}, +rest} Ro.Talk{+got, +sent, +lent, +w, +os, +work, +rs, +asked}:
      +t = {Ro.Talk{got, sent, lent, w, os, work, rs, asked} : Ro.Talk}
      +u = {Ro.Talk{got, sent, lent, w, Ro.Table.del(~Ro.Open, os, k), work, rs, asked} : Ro.Talk}
      +m = {L.Link.ended(l, k, L.Answer.local{}) : L.Link}
      +j = {local.step(Ro.Table.get(~Ro.Open, os, k), u, z => Ro.Says.hear(rest, True{}, ns, z), h) : K.P2(So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, os, k))), Some.is(Ro.Says.hear(rest, True{}, ns, u)))}
      all(rest, u, hp, Con{Ro.Say.local{k}, rev}, l0, d, t0, tk, ns, m, closes(l0, t0, l, l, t, u, k, L.Answer.local{}, d, tk, hs, {==}, K.p2.fst(So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, os, k))), Some.is(Ro.Says.hear(rest, True{}, ns, u)), j)),
        Sr.far.next(rev, Ro.Say.local{k}, l0, l, f), hu, K.p2.snd(So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, os, k))), Some.is(Ro.Says.hear(rest, True{}, ns, u)), j))
    case Con{Ro.Say.value{+k, Ro.Handle{+root, +ys}}, +rest} Ro.Talk{+got, +sent, +lent, +w, +os, +work, +rs, +asked}:
      valued(Ne.Slices.name(~T.Bytes(), ~Ro.size, ys, Ne.Slices{hp, Nil{}}), rest, k, root, rev, l0, d, t0, tk, ns, l, got, sent, lent, w, os, work, rs, asked, hs, f, Ro.Handle.read(ns, got, Ro.Handle{root, ys}), h,
        +h2 => +rev2 => +m => +u => i => g => j => all(rest, u, h2, rev2, l0, d, t0, tk, ns, m, i, g, hu, j))
