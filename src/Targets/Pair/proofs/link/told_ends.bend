# Each last word, by the rules of the talk
# ========================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./sees.bend as Se
import ./notes.bend as Nn
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cancel.bend as Rc
import ./line.bend as Ln
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_word.bend as Wo
import ./told_heap.bend as Hp
import ./told_side.bend as Sd
import ./told_waits.bend as Tw
import ./told_ask.bend as As
import ./told_last.bend as La
import ./told_run.bend as Ru

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What the rules say
# ------------------

def ask.rule(r: Ro.Run, -main: Bool, u: Ro.Talk, -bs: Tl.Body(), -next: Nn.Talks(), h: Ro.Told.ask(r, main, u, bs, next)) ->
  {main == True{} : Bool} & Sigma<T.Bytes(), q => Sigma<List<&2, Nat>, ns => {bs == Some{q} : Tl.Body()} & Tl.Gives(r, W.asked(u), q, ns) & next(La.waited(u, Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(u), [q])))>>:
  match r u:
    case Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def wait.rule(+ts: List<&2, U32>, u: Ro.Talk, -next: Nn.Talks(), h: Ro.Told.wait(ts, u, next)) -> {Ro.List.has_one(Ro.Waits.of(ts, W.open(u))) && Ro.Opens.have_all(ts, W.open(u)) == True{} : Bool} & next(La.waited(u, Ro.Wait.any{Ro.Waits.of(ts, W.open(u))}, W.asked(u))):
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

# the last word is right, with the bytes q
def Ends(x: Ro.Last, +r: Ro.Run, main: Bool, q: Tl.Body(), t: Ro.Talk, next: Nn.Talks()) -> Type:
  match x:
    case Ro.Last.go{}:
      next(t)
    case Ro.Last.ask{_}:
      Ro.Told.ask(r, main, t, q, next)
    case Ro.Last.wait{ts}:
      Ro.Told.wait(ts, t, next)

def go.same(u: Ro.Talk, h: {W.wait(u) == Ro.Wait.none{} : Ro.Wait}) -> {La.waited(u, Ro.Wait.none{}, W.asked(u)) == u : Ro.Talk}:
  match u:
    case Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      %h : {Ro.Talk{got, sent, lent, _, open, work, rest, asked} == Ro.Talk{got, sent, lent, wait, open, work, rest, asked} : Ro.Talk}
      {==}

def Sent.lent(s: Ro.Sent) -> List<&2, Ro.Spot>:
  match s:
    case Ro.Sent{_, x}:
      x

def sent.lent(u: Ro.Talk) -> {Sent.lent(Ro.Talk.sent(u)) == Ro.Talk.lent(u) : List<&2, Ro.Spot>}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def lent.under(u: Ro.Talk, s: Ro.Sent) -> {Ro.Talk.lent(Nn.under(u, s)) == Sent.lent(s) : List<&2, Ro.Spot>}:
  match u s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      {==}

def with.lent(m: Maybe<&2, Ro.Blocks()>, +rest: List<&2, Tl.Piece>, +ns: Bo.Names, +xs: List<&2, Ro.Spot>, +s: Ro.Sent, h: Ru.Sum(rest, ns, Ro.Sent.with(xs, m), s), f: @+b: Ro.Blocks() -> Ru.Sum(rest, ns, Some{Ro.Sent{b, xs}}, s) -> {Sent.lent(s) == Tl.lends(rest, xs) : List<&2, Ro.Spot>}) -> {Sent.lent(s) == Tl.lends(rest, xs) : List<&2, Ro.Spot>}:
  match m:
    case Some{+b}:
      f(b)(h)
    case None{}:
      Ru.absurd(rest, ns, s, {Sent.lent(s) == Tl.lends(rest, xs) : List<&2, Ro.Spot>}, h)

# the blocks of a message are lent to the pair
def reads.lent(ps: List<&2, Tl.Piece>, +ns: Bo.Names, s0: Ro.Sent, +s: Ro.Sent, +xs: List<&2, Ro.Spot>, +e: {Sent.lent(s0) == xs : List<&2, Ro.Spot>}, h: Ru.Sum(ps, ns, Some{s0}, s)) -> {Sent.lent(s) == Tl.lends(ps, xs) : List<&2, Ro.Spot>}:
  match ps s0 e h:
    case Nil{} +s1 +e1 h1:
      %K.some.inj(Ro.Sent, s1, s, h1) : {Sent.lent(_) == xs : List<&2, Ro.Spot>}
      e1
    case Con{Tl.Piece{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +bs}, +rest} Ro.Sent{+sent, +ys} +e1 h1:
      %e1 : {Sent.lent(s) == Tl.lends(rest, Con{Ro.Spot{a, n}, _}) : List<&2, Ro.Spot>}
      with.lent(Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(bs, n)), rest, ns, Con{Ro.Spot{a, n}, ys}, s, h1, (+b) => g => reads.lent(rest, ns, Ro.Sent{b, Con{Ro.Spot{a, n}, ys}}, s, Con{Ro.Spot{a, n}, ys}, {==}, g))
    case Con{Tl.Piece{Ro.Entry.retire{+k}, _}, +rest} Ro.Sent{+sent, +ys} +e1 h1:
      reads.lent(rest, ns, Ro.Sent{Ro.Table.del(~Bo.Item, sent, k), ys}, s, xs, e1, h1)

# It waits for no call by its name
# --------------------------------

type Eq is Data:
  Eq{l: L.Link, w: L.Who, wt: L.Wait}

def eq.know(q: Eq) -> Data:
  match q:
    case Eq{_, _, wt}:
      {I.Wait.names(wt) == Nil{} : L.Us()}

def g1.goal(q: Eq, +j: U32) -> Data:
  match q:
    case Eq{+l, +w, +wt}:
      So(Tt.so(I.has(I.Wait.names(wt), j), L.Dict.has(~Unit, Tr.Tree.none{}, j) && (I.c.open(l, j) && (I.c.from(l, j, w) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), I.has(I.Wait.wakes(wt), j))))))

def g1.each(+q: Eq, +h: eq.know(q), +j: U32) -> g1.goal(q, j):
  match q:
    case Eq{+l, +w, +wt}:
      %Equal.sym(L.Us(), I.Wait.names(wt), Nil{}, h) : So(Tt.so(I.has(_, j), L.Dict.has(~Unit, Tr.Tree.none{}, j) && (I.c.open(l, j) && (I.c.from(l, j, w) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), I.has(I.Wait.wakes(wt), j))))))
      {==}

def g2.goal(q: Eq, +j: U32) -> Data:
  match q:
    case Eq{+l, +w, +wt}:
      So(Tt.so(L.Dict.has(~Unit, Tr.Tree.none{}, j), I.has(I.Wait.names(wt), j)))

def g2.each(+q: Eq, +h: eq.know(q), +j: U32) -> g2.goal(q, j):
  match q:
    case Eq{+l, +w, +wt}:
      {==}

def g3.goal(q: Eq, +j: U32) -> Data:
  match q:
    case Eq{+l, +w, +wt}:
      So(Tt.so(I.has(Nil{}, j), L.Dict.has(~Unit, Tr.Tree.none{}, j)))

def g3.each(+q: Eq, +h: eq.know(q), +j: U32) -> g3.goal(q, j):
  match q:
    case Eq{+l, +w, +wt}:
      {==}

def g4.goal(q: Eq, +j: U32) -> Data:
  match q:
    case Eq{+l, +w, +wt}:
      So(Tt.so(L.Dict.has(~Unit, Tr.Tree.none{}, j) && Bool.not(I.c.silent(l, j)), I.has(Nil{}, j)))

def g4.each(+q: Eq, +h: eq.know(q), +j: U32) -> g4.goal(q, j):
  match q:
    case Eq{+l, +w, +wt}:
      {==}

def nameless(+l: L.Link, +w: L.Who, +wt: L.Wait, +e: {I.Wait.names(wt) == Nil{} : L.Us()}, hu: So(Tt.so(I.is_user(wt), L.Link.main(l) && L.Who.is_same(w, L.Who.one{})))) -> La.Fits(l, w, La.Say{wt, Tr.Tree.none{}, Nil{}}):
  Tuple{Ev.in(~Eq, ~eq.know, ~g1.goal, ~g1.each, Eq{l, w, wt}, e), Tuple{Ev.in(~Eq, ~eq.know, ~g2.goal, ~g2.each, Eq{l, w, wt}, e), Tuple{Ev.in(~Eq, ~eq.know, ~g3.goal, ~g3.each, Eq{l, w, wt}, e), Tuple{Ev.in(~Eq, ~eq.know, ~g4.goal, ~g4.each, Eq{l, w, wt}, e), hu}}}}

def say(x: L.Waits) -> La.Say:
  match x:
    case L.Waits{+cs, aw, fi}:
      La.Say{L.Wait.named{cs, cs}, aw, fi}

# or for these
def by_name(+l: L.Link, +w: L.Who, x: L.Waits, n: Tw.All(l, w, x)) -> La.Fits(l, w, say(x)):
  match x:
    case L.Waits{+cs, +aw, +fi}:
      +h = {n : Ev.Every(j => Tw.Named(l, w, cs, aw, fi, j))}
      Tuple{Tw.names(l, w, cs, aw, fi, h), Tuple{Tw.marks(l, w, cs, aw, fi, h), Tuple{Tw.firsts(l, w, cs, aw, fi, h), Tuple{Tw.ready(l, w, cs, aw, fi, h), {==}}}}}

def side.say(+l: L.Link, +w: L.Who, x: L.Waits) -> {L.Side.waits(L.Link.side(l, w), x) == La.side(l, w, say(x)) : L.Side}:
  match x:
    case L.Waits{_, _, _}:
      {==}

def waits.say(x: L.Waits, +m: L.Link, +ts: L.Us(), -os: Ro.Table(Ro.Open), ha: So(L.Us.are(Tw.Waits.cs(x))), hb: So(I.Us.are_one(I.tickets(Tw.Waits.cs(x), m, Nil{}), ts))) -> La.Waiting(m, La.Say.wt(say(x)), Ro.Wait.any{ts}, os):
  match x:
    case L.Waits{+cs, _, _}:
      K.and.i(L.Us.are(cs), I.Us.are_one(I.tickets(cs, m, Nil{}), ts), ha, hb)

# After it
# --------

def Reads(q: Tl.Body(), -got: Tl.Body()) -> Data:
  match q:
    case Some{b}:
      {got == Some{b} : Tl.Body()}
    case None{}:
      Unit

# the state before the last word. q: the bytes of the request. e: its place in the heap
def Pending(x: Ro.Last, q: Tl.Body(), e: Maybe<&2, L.Body>, +y: R.Fix) -> Data:
  match x e:
    case Ro.Last.ask{_} Some{L.Body{+n0, +sz}}:
      K.P2({L.Link.ask(R.Fix.l0(y)) == None{} : Maybe<&2, L.Body>}, Reads(q, Ro.Bytes.exact(Tr.Tree.get(~T.Bytes(), R.Fix.b(y), n0), sz)))
    case Ro.Last.ask{_} None{}:
      Empty
    case _ None{}:
      Unit
    case _ Some{_}:
      Empty

def Before(+y: R.Fix, x: Ro.Last, q: Tl.Body(), +e: Maybe<&2, L.Body>) -> Type:
  Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)) & K.P2(S.Now(y), K.P2(Hp.Heaps(y, e), K.P2(Pending(x, q, e, y), K.P2(Rc.Mains(y), K.P2(So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), K.P2({L.Side.user(L.Link.side(R.Fix.l0(y), R.Fix.w(y))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, {W.wait(R.Fix.t(y)) == Ro.Wait.none{} : Ro.Wait}))))))

def Done(+y: R.Fix, +x: Ro.Last, +m: L.Link, next: Nn.Talks()) -> Type:
  Sigma<Ru.Cur, z => K.P2({Ru.Cur.l(z) == m : L.Link}, {Ru.heap(z) == Ne.Heap{R.Fix.names(y), R.Fix.b(y)} : Ru.Heap()}) & next(Ru.Cur.t(z)) & La.Ended(y, Ru.at(y, z)) & Tl.Closed(x, y, Ru.at(y, z)) & {W.rest(Ru.Cur.t(z)) == W.rest(R.Fix.t(y)) : List<&2, I.Bs()>} & {Ro.Talk.lent(Ru.Cur.t(z)) == Ro.Talk.lent(R.Fix.t(y)) : List<&2, Ro.Spot>}>

# no request
def Closes(x: Ro.Last) -> Data:
  match x:
    case Ro.Last.ask{_}:
      Empty
    case _:
      Unit

def closed(x: Ro.Last, +y: R.Fix, +m: L.Link, +v: Ro.Talk, h: Closes(x), e: {L.Link.ask(m) == L.Link.ask(R.Fix.l0(y)) : Maybe<&2, L.Body>}, ea: {W.asked(v) == W.asked(R.Fix.t(y)) : List<&2, T.Bytes()>}, eb: {I.Wait.is_asking(W.wait(v)) == False{} : Bool}) -> Tl.Closed(x, y, Wo.with(y, m, v)):
  match x h:
    case Ro.Last.ask{s} h1:
      Empty.absurd(Tl.Closed(Ro.Last.ask{s}, y, Wo.with(y, m, v)), h1)
    case Ro.Last.go{} _:
      Tuple{e, Tuple{ea, eb}}
    case Ro.Last.wait{_} _:
      Tuple{e, Tuple{ea, eb}}

def quiet.of(+y: R.Fix, +x: Ro.Last, +m: L.Link, +v: Ro.Talk, -next: Nn.Talks(), hc: Closes(x), ea: {W.asked(v) == W.asked(R.Fix.t(y)) : List<&2, T.Bytes()>}, eb: {I.Wait.is_asking(W.wait(v)) == False{} : Bool}, er: {W.rest(v) == W.rest(R.Fix.t(y)) : List<&2, I.Bs()>}, el: {Ro.Talk.lent(v) == Ro.Talk.lent(R.Fix.t(y)) : List<&2, Ro.Spot>}, hn: next(v), h: La.Ended(y, Wo.with(y, m, v)) & S.Keep(R.Fix.l0(y), m, R.Fix.w(y))) -> Done(y, x, m, next):
  match h:
    case Tuple{h1, +kp}:
      +e = {Equal.cong(S.Own, Maybe<&2, L.Body>, q => S.Own.ask(q), S.own(m, R.Fix.w(y)), S.own(R.Fix.l0(y), R.Fix.w(y)), S.keep.own(R.Fix.l0(y), m, R.Fix.w(y), kp)) : {L.Link.ask(m) == L.Link.ask(R.Fix.l0(y)) : Maybe<&2, L.Body>}}
      Tuple{Ru.Cur{v, m, R.Fix.d(y), R.Fix.g(y), R.Fix.h(y), R.Fix.a(y), R.Fix.names(y), R.Fix.b(y)}, Tuple{Tuple{{==}, {==}}, Tuple{hn, Tuple{h1, Tuple{closed(x, y, m, v, hc, e, ea, eb), Tuple{er, el}}}}}}

# LAW: the role can go on
def go(+y: R.Fix, -q: Tl.Body(), -next: Nn.Talks(), b: Before(y, Ro.Last.go{}, q, None{}), hn: next(R.Fix.t(y))) -> Done(y, Ro.Last.go{}, L.Link.last(Ro.Last.go{}, R.Fix.w(y), R.Fix.l0(y), None{}), next):
  match b:
    case Tuple{tk, Tuple{+n, Tuple{+he, Tuple{_, Tuple{+hm, Tuple{+hw, Tuple{+hd, +hq}}}}}}}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +u = {R.Fix.t(y) : Ro.Talk}
      +s = {La.Say{L.Wait.none{}, Tr.Tree.none{}, Nil{}} : La.Say}
      +as = {W.asked(u) : List<&2, T.Bytes()>}
      +v = {La.waited(u, Ro.Wait.none{}, as) : Ro.Talk}
      +m = {Sd.put(y, La.side(l, w, s)) : L.Link}
      quiet.of(y, Ro.Last.go{}, m, v, next, Unit{}, La.waited.asked(u, Ro.Wait.none{}, as), (%Equal.sym(Ro.Wait, W.wait(v), Ro.Wait.none{}, La.waited.wait(u, Ro.Wait.none{}, as)) : {I.Wait.is_asking(_) == False{} : Bool}; {==}), La.waited.rest(u, Ro.Wait.none{}, as), La.waited.lent(u, Ro.Wait.none{}, as),
        (%Equal.sym(Ro.Talk, v, u, go.same(u, hq)) : next(_); hn),
        La.still(y, m, v, hd, he, La.waiting(l, w, s, m, u, Ro.Wait.none{}, as, Rw.side.set(l, w, La.side(l, w, s)), {==}), La.settle(y, s, Ro.Wait.none{}, as, nameless(l, w, L.Wait.none{}, {==}, {==}), hw, hd, n, tk)))

def are.one(ts: L.Us(), h: So(Ro.List.has_one(ts))) -> So(L.Us.are(ts)):
  match ts:
    case Nil{}:
      h
    case Con{_, _}:
      {==}

# the talk and the link wait for the same
def waits.of(+y: R.Fix, +ts: List<&2, U32>, +m: L.Link, +s: La.Say, +ws: List<&2, U32>, -q: Tl.Body(), -next: Nn.Talks(), +es: {La.side(R.Fix.l0(y), R.Fix.w(y), s) == L.Link.side(m, R.Fix.w(y)) : L.Side}, +em: {Sd.put(y, La.side(R.Fix.l0(y), R.Fix.w(y), s)) == m : L.Link}, hf: La.Fits(R.Fix.l0(y), R.Fix.w(y), s), hs: La.Waiting(m, La.Say.wt(s), Ro.Wait.any{ws}, W.open(R.Fix.t(y))), b: Before(y, Ro.Last.wait{ts}, q, None{}),
  hn: next(La.waited(R.Fix.t(y), Ro.Wait.any{ws}, W.asked(R.Fix.t(y))))) -> Done(y, Ro.Last.wait{ts}, m, next):
  match b:
    case Tuple{tk, Tuple{+n, Tuple{+he, Tuple{_, Tuple{_, Tuple{+hw, Tuple{+hd, _}}}}}}}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +u = {R.Fix.t(y) : Ro.Talk}
      +as = {W.asked(u) : List<&2, T.Bytes()>}
      +x = {Ro.Wait.any{ws} : Ro.Wait}
      +v = {La.waited(u, x, as) : Ro.Talk}
      quiet.of(y, Ro.Last.wait{ts}, m, v, next, Unit{}, La.waited.asked(u, x, as), (%Equal.sym(Ro.Wait, W.wait(v), x, La.waited.wait(u, x, as)) : {I.Wait.is_asking(_) == False{} : Bool}; {==}), La.waited.rest(u, x, as), La.waited.lent(u, x, as), hn,
        La.still(y, m, v, hd, he, La.waiting(l, w, s, m, u, x, as, Equal.sym(L.Side, La.side(l, w, s), L.Link.side(m, w), es), hs), (%em : La.Rested(y, _, v); La.settle(y, s, x, as, hf, hw, hd, n, tk))))

def wait.any(+y: R.Fix, -q: Tl.Body(), -next: Nn.Talks(), b: Before(y, Ro.Last.wait{Nil{}}, q, None{}), h: {Ro.List.has_one(Ro.Waits.of(Nil{}, W.open(R.Fix.t(y)))) && Ro.Opens.have_all(Nil{}, W.open(R.Fix.t(y))) == True{} : Bool} & next(La.waited(R.Fix.t(y), Ro.Wait.any{Ro.Waits.of(Nil{}, W.open(R.Fix.t(y)))}, W.asked(R.Fix.t(y))))) -> Done(y, Ro.Last.wait{Nil{}}, L.Link.last(Ro.Last.wait{Nil{}}, R.Fix.w(y), R.Fix.l0(y), None{}), next):
  match h:
    case Tuple{+a, hn}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +os = {W.open(R.Fix.t(y)) : Ro.Table(Ro.Open)}
      +s = {La.Say{L.Wait.any{}, Tr.Tree.none{}, Nil{}} : La.Say}
      +ws = {Ro.Opens.names(os) : List<&2, U32>}
      +m = {Sd.put(y, La.side(l, w, s)) : L.Link}
      waits.of(y, Nil{}, m, s, ws, q, next, Equal.sym(L.Side, L.Link.side(m, w), La.side(l, w, s), Rw.side.set(l, w, La.side(l, w, s))), {==}, nameless(l, w, L.Wait.any{}, {==}, {==}),
        K.and.i(L.Us.are(ws), I.Us.are_one(ws, ws), are.one(ws, K.and.l(Ro.List.has_one(ws), Ro.Opens.have_all(Nil{}, os), a)), Tw.one.self(ws)), b, hn)

def side.named(+l: L.Link, +w: L.Who, +x: L.Waits) -> {L.Link.set(l, w, L.Side.waits(L.Link.side(l, w), x)) == L.Link.set(l, w, La.side(l, w, say(x))) : L.Link}:
  Equal.cong(L.Side, L.Link, z => L.Link.set(l, w, z), L.Side.waits(L.Link.side(l, w), x), La.side(l, w, say(x)), side.say(l, w, x))

def none() -> L.Waits:
  L.Waits{Nil{}, Tr.Tree.none{}, Nil{}}

def of.con(+t: U32, +ts: L.Us(), +l: L.Link, +w: L.Who) -> {L.Waits.of(ts, l, w, L.Waits.add(none(), Maybe.default(&2, U32, L.Link.by_ticket(l, w, t), 0), Bool.not(L.Answer.is_none(L.Call.answer(L.Link.call(l, Maybe.default(&2, U32, L.Link.by_ticket(l, w, t), 0))))))) == L.Waits.of(Con{t, ts}, l, w, none()) : L.Waits}:
  {==}

def found.is(+t: U32, +l: L.Link, +w: L.Who) -> {Tw.found(l, w, t) == Maybe.default(&2, U32, L.Link.by_ticket(l, w, t), 0) : U32}:
  {==}

def named.are(+t: U32, +ts: L.Us(), +l: L.Link, +w: L.Who) -> So(L.Us.are(Tw.Waits.cs(L.Waits.of(Con{t, ts}, l, w, none())))):
  %of.con(t, ts, l, w) : So(L.Us.are(Tw.Waits.cs(_)))
  %found.is(t, l, w) : So(L.Us.are(Tw.Waits.cs(L.Waits.of(ts, l, w, L.Waits.add(none(), _, Bool.not(L.Answer.is_none(L.Call.answer(L.Link.call(l, _)))))))))
  Tw.some(ts, l, w, L.Waits.add(none(), Tw.found(l, w, t), Bool.not(L.Answer.is_none(L.Call.answer(L.Link.call(l, Tw.found(l, w, t)))))), {==})

def wait.named(+y: R.Fix, +t: U32, +ts: L.Us(), -q: Tl.Body(), -next: Nn.Talks(), +b: K.P2(S.Now(y), Unit), b0: Before(y, Ro.Last.wait{Con{t, ts}}, q, None{}), h: {Ro.List.has_one(Ro.Waits.of(Con{t, ts}, W.open(R.Fix.t(y)))) && Ro.Opens.have_all(Con{t, ts}, W.open(R.Fix.t(y))) == True{} : Bool} & next(La.waited(R.Fix.t(y), Ro.Wait.any{Ro.Waits.of(Con{t, ts}, W.open(R.Fix.t(y)))}, W.asked(R.Fix.t(y))))) -> Done(y, Ro.Last.wait{Con{t, ts}}, L.Link.last(Ro.Last.wait{Con{t, ts}}, R.Fix.w(y), R.Fix.l0(y), None{}), next):
  match h:
    case Tuple{+a, hn}:
      +n = {K.p2.fst(S.Now(y), Unit, b) : S.Now(y)}
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +d = {R.Fix.d(y) : I.Items()}
      +g = {R.Fix.g(y) : I.Ranks()}
      +u = {R.Fix.t(y) : Ro.Talk}
      +ws = {Con{t, ts} : L.Us()}
      +x = {L.Waits.of(ws, l, w, none()) : L.Waits}
      +s = {say(x) : La.Say}
      +m = {Sd.put(y, La.side(l, w, s)) : L.Link}
      +ha = {K.and.r(Ro.List.has_one(ws), Ro.Opens.have_all(ws, W.open(u)), a) : So(Ro.Opens.have_all(ws, W.open(u)))}
      +ht = {Wo.now.talks(y, n) : Ta.Talks(l, d, w, u)}
      +old = {Wo.now.spots(y, n) : Se.Fine(l, d, g, Wo.X0(y))}
      +cs = {Tw.Waits.cs(x) : L.Us()}
      +e1 = {Equal.trans(L.Us(), I.tickets(cs, m, Nil{}), I.tickets(cs, l, Nil{}), ws, Tw.tickets.calls(cs, l, m, Nil{}, At.set.calls(l, w, La.side(l, w, s))),
          Equal.trans(L.Us(), I.tickets(cs, l, Nil{}), List.append(&2, U32, ws, Nil{}), ws, Tw.named(ws, l, d, g, Wo.X0(y), old, w, u, ht, none(), ha), Tw.append.nil(ws))) : {I.tickets(cs, m, Nil{}) == ws : L.Us()}}
      %Equal.sym(L.Link, L.Link.set(l, w, L.Side.waits(L.Link.side(l, w), x)), m, side.named(l, w, x)) : Done(y, Ro.Last.wait{Con{t, ts}}, _, next)
      waits.of(y, ws, m, s, ws, q, next, Equal.sym(L.Side, L.Link.side(m, w), La.side(l, w, s), Rw.side.set(l, w, La.side(l, w, s))), {==}, by_name(l, w, x, Tw.all(ws, l, d, g, Wo.X0(y), old, w, u, ht, none(), Tw.empty(l, w), ha)),
        waits.say(x, m, ws, W.open(u), named.are(t, ts, l, w), (%Equal.sym(L.Us(), I.tickets(cs, m, Nil{}), ws, e1) : So(I.Us.are_one(_, ws)); Tw.one.self(ws))), b0, hn)

def before.now(+y: R.Fix, -x: Ro.Last, -q: Tl.Body(), -e: Maybe<&2, L.Body>, b: Before(y, x, q, e)) -> K.P2(S.Now(y), Unit) & Before(y, x, q, e):
  match b:
    case Tuple{tk, Tuple{+n, r}}:
      Tuple{Tuple{n, Unit{}}, Tuple{tk, Tuple{n, r}}}

def wait.to(+y: R.Fix, +t: U32, +ts: L.Us(), -q: Tl.Body(), -next: Nn.Talks(), b: K.P2(S.Now(y), Unit) & Before(y, Ro.Last.wait{Con{t, ts}}, q, None{}), h: Ro.Told.wait(Con{t, ts}, R.Fix.t(y), next)) -> Done(y, Ro.Last.wait{Con{t, ts}}, L.Link.last(Ro.Last.wait{Con{t, ts}}, R.Fix.w(y), R.Fix.l0(y), None{}), next):
  match b:
    case Tuple{+b1, b2}:
      wait.named(y, t, ts, q, next, b1, b2, wait.rule(Con{t, ts}, R.Fix.t(y), next, h))

# LAW: the role waits
def wait(ts: List<&2, U32>, +y: R.Fix, -q: Tl.Body(), -next: Nn.Talks(), b: Before(y, Ro.Last.wait{ts}, q, None{}), h: Ro.Told.wait(ts, R.Fix.t(y), next)) -> Done(y, Ro.Last.wait{ts}, L.Link.last(Ro.Last.wait{ts}, R.Fix.w(y), R.Fix.l0(y), None{}), next):
  match ts:
    case Nil{}:
      wait.any(y, q, next, b, wait.rule(Nil{}, R.Fix.t(y), next, h))
    case Con{+t, +rest}:
      wait.to(y, t, rest, q, next, before.now(y, Ro.Last.wait{Con{t, rest}}, q, None{}, b), h)

# main asks
# ---------

def yes(a: Bool, -b: Bool, h: {a == b : Bool}, g: {a == True{} : Bool}) -> So(Tt.so(True{}, b)):
  %h : So(Tt.so(True{}, _))
  g

def asks.at(+y: R.Fix, +s: Ro.Spot, +n0: U32, +sz: Nat, +q: T.Bytes(), +ns: List<&2, Nat>, -next: Nn.Talks(), +ha: {R.Fix.main(y) == True{} : Bool}, +hg: Tl.Gives(R.Fix.r(y), W.asked(R.Fix.t(y)), q, ns), b: Before(y, Ro.Last.ask{s}, Some{q}, Some{L.Body{n0, sz}}), hn: next(La.waited(R.Fix.t(y), Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(R.Fix.t(y)), [q])))) ->
  Done(y, Ro.Last.ask{s}, L.Link.last(Ro.Last.ask{s}, R.Fix.w(y), R.Fix.l0(y), Some{L.Body{n0, sz}}), next):
  match b:
    case Tuple{tk, Tuple{+n, Tuple{+he, Tuple{Tuple{+e0, +er}, Tuple{+hm, Tuple{+hw, Tuple{+hd, _}}}}}}}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +u = {R.Fix.t(y) : Ro.Talk}
      +as = {List.append(&2, T.Bytes(), W.asked(u), [q]) : List<&2, T.Bytes()>}
      +x = {Ro.Wait.response{} : Ro.Wait}
      +v = {La.waited(u, x, as) : Ro.Talk}
      +o = {La.Say{L.Wait.user{}, Tr.Tree.none{}, Nil{}} : La.Say}
      +m = {Sd.put(y, La.side(l, w, o)) : L.Link}
      +z = {As.with(m, n0, sz) : L.Link}
      Tuple{Ru.Cur{v, z, R.Fix.d(y), R.Fix.g(y), Tr.Tree.add(~Nat, R.Fix.h(y), n0, sz), R.Fix.a(y), R.Fix.names(y), R.Fix.b(y)}, Tuple{Tuple{{==}, {==}}, Tuple{hn, Tuple{
        La.asks(y, m, v, n0, sz, e0, hd, he, La.waiting(l, w, o, z, u, x, as, Equal.trans(L.Side, L.Link.side(z, w), L.Link.side(m, w), La.side(l, w, o), As.side.is(m, n0, sz, w), Rw.side.set(l, w, La.side(l, w, o))), {==}),
          La.settle(y, o, x, as, nameless(l, w, L.Wait.user{}, {==}, yes(R.Fix.main(y), L.Link.main(l) && L.Who.is_same(w, L.Who.one{}), hm, ha)), hw, hd, n, tk)),
        Tuple{Tuple{n0, Tuple{sz, Tuple{q, Tuple{ns, Tuple{As.ask.is(m, n0, sz), Tuple{er, Tuple{hg, Tuple{La.waited.asked(u, x, as), Tuple{ha, La.waited.wait(u, x, as)}}}}}}}}}, Tuple{La.waited.rest(u, x, as), La.waited.lent(u, x, as)}}}}}}

def no.body(+y: R.Fix, +s: Ro.Spot, -q: Tl.Body(), -G: Type, b: Before(y, Ro.Last.ask{s}, q, None{})) -> G:
  match b:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{h, _}}}}:
      Empty.absurd(G, h)

def ask.with(+y: R.Fix, +s: Ro.Spot, +q: Tl.Body(), e: Maybe<&2, L.Body>, +q1: T.Bytes(), +ns: List<&2, Nat>, -next: Nn.Talks(), +ha: {R.Fix.main(y) == True{} : Bool}, +eq: {q == Some{q1} : Tl.Body()}, hg: Tl.Gives(R.Fix.r(y), W.asked(R.Fix.t(y)), q1, ns), b: Before(y, Ro.Last.ask{s}, q, e), hn: next(La.waited(R.Fix.t(y), Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(R.Fix.t(y)), [q1])))) ->
  Done(y, Ro.Last.ask{s}, L.Link.last(Ro.Last.ask{s}, R.Fix.w(y), R.Fix.l0(y), e), next):
  match e:
    case Some{L.Body{+n0, +sz}}:
      asks.at(y, s, n0, sz, q1, ns, next, ha, hg, (%eq : Before(y, Ro.Last.ask{s}, _, Some{L.Body{n0, sz}}); b), hn)
    case None{}:
      no.body(y, s, q, Done(y, Ro.Last.ask{s}, L.Link.last(Ro.Last.ask{s}, R.Fix.w(y), R.Fix.l0(y), None{}), next), b)

# LAW: main asks the user
def ask.of(+y: R.Fix, +s: Ro.Spot, +q: Tl.Body(), +e: Maybe<&2, L.Body>, -next: Nn.Talks(), b: Before(y, Ro.Last.ask{s}, q, e), h: {R.Fix.main(y) == True{} : Bool} & Sigma<T.Bytes(), k => Sigma<List<&2, Nat>, ns => {q == Some{k} : Tl.Body()} & Tl.Gives(R.Fix.r(y), W.asked(R.Fix.t(y)), k, ns) & next(La.waited(R.Fix.t(y), Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(R.Fix.t(y)), [k])))>>) -> Done(y, Ro.Last.ask{s}, L.Link.last(Ro.Last.ask{s}, R.Fix.w(y), R.Fix.l0(y), e), next):
  match h:
    case Tuple{+ha, Tuple{+q1, Tuple{+ns, Tuple{+eq, Tuple{+hg, hn}}}}}:
      ask.with(y, s, q, e, q1, ns, next, ha, eq, hg, b, hn)

# no other word has a request
def no.more(+y: R.Fix, x: Ro.Last, -q: Tl.Body(), e: L.Body, -G: Type, b: Before(y, x, q, Some{e}), h: Closes(x)) -> G:
  match x e b:
    case Ro.Last.ask{_} _ _:
      Empty.absurd(G, h)
    case Ro.Last.go{} L.Body{_, _} Tuple{_, Tuple{_, Tuple{_, Tuple{g, _}}}}:
      Empty.absurd(G, g)
    case Ro.Last.wait{_} L.Body{_, _} Tuple{_, Tuple{_, Tuple{_, Tuple{g, _}}}}:
      Empty.absurd(G, g)

# LAW: any last word
def ends(x: Ro.Last, +y: R.Fix, +q: Tl.Body(), e: Maybe<&2, L.Body>, -next: Nn.Talks(), b: Before(y, x, q, e), h: Ends(x, R.Fix.r(y), R.Fix.main(y), q, R.Fix.t(y), next)) -> Done(y, x, L.Link.last(x, R.Fix.w(y), R.Fix.l0(y), e), next):
  match x e:
    case Ro.Last.ask{+s} +e1:
      ask.of(y, s, q, e1, next, b, ask.rule(R.Fix.r(y), R.Fix.main(y), R.Fix.t(y), q, next, h))
    case Ro.Last.go{} None{}:
      go(y, q, next, b, h)
    case Ro.Last.wait{+ts} None{}:
      wait(ts, y, q, next, b, h)
    case Ro.Last.go{} Some{+e1}:
      no.more(y, Ro.Last.go{}, q, e1, Done(y, Ro.Last.go{}, L.Link.last(Ro.Last.go{}, R.Fix.w(y), R.Fix.l0(y), Some{e1}), next), b, Unit{})
    case Ro.Last.wait{+ts} Some{+e1}:
      no.more(y, Ro.Last.wait{ts}, q, e1, Done(y, Ro.Last.wait{ts}, L.Link.last(Ro.Last.wait{ts}, R.Fix.w(y), R.Fix.l0(y), Some{e1}), next), b, Unit{})
