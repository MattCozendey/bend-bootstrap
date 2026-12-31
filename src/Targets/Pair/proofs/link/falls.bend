# The turns of the calls never grow, but by a new call
# ====================================================
#
# The bound of sizes.bend counts turns: 4 for a new call. Falls(v, l): each call of l is in v, and has no more turns there. v: the calls at some time before.
# So between two new calls the number of the turns only falls (less, at the end of falls_step.bend).

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./atoms.bend as At
import ./marks.bend as Ma
import ./turns.bend as Tu
import ./lessens.bend as Le0
import ./looks_new.bend as Ln
import ./marks_call.bend as Mc

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Falls(+v: Ma.Calls(), l: L.Link) -> Data:
  Tu.Under(L.Link.calls(l), v)

def Kept(+v: Ma.Calls(), -l: L.Link, m: L.Link) -> Data:
  Falls(v, m)

def right(-v: Ma.Calls(), -l: L.Link, -m: L.Link, a: Falls(v, m)) -> Falls(v, m):
  a

def down(+v: Ma.Calls(), +l: L.Link, +m: L.Link, h: Falls(v, l), d: Le0.Down(l, m)) -> Falls(v, m):
  match d:
    case Tuple{_, g}:
      Tu.under.then(L.Link.calls(m), L.Link.calls(l), v, g, h)

def same(+v: Ma.Calls(), +l: L.Link, +m: L.Link, h: Falls(v, l), e: {L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}) -> Falls(v, m):
  %Equal.sym(Ma.Calls(), L.Link.calls(m), L.Link.calls(l), e) : Tu.Under(_, v)
  h

def by(+v: Ma.Calls(), +l: L.Link, +m: L.Link, h: Falls(v, l), a: Ln.Alike(l, m, L.Who.one{})) -> Falls(v, m):
  match a:
    case Tuple{e, _}:
      same(v, l, m, h, e)

def set(+v: Ma.Calls(), +l: L.Link, +w: L.Who, +s: L.Side, h: Falls(v, l)) -> Falls(v, L.Link.set(l, w, s)):
  same(v, l, L.Link.set(l, w, s), h, At.set.calls(l, w, s))

# Calls that end
# --------------

def use(+v: Ma.Calls(), +l: L.Link, +n: U32, h: Falls(v, l)) -> Falls(v, L.Link.use(l, n)):
  same(v, l, L.Link.use(l, n), h, Mc.use.calls(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))

def used(a: L.Answer, +v: Ma.Calls(), +l: L.Link, h: Falls(v, l)) -> Falls(v, L.Answer.use(a, l)):
  match a:
    case L.Answer.value{+n}:
      use(v, l, n, h)
    case L.Answer.none{}:
      h
    case L.Answer.local{}:
      h

def answer.if(b: Bool, +v: Ma.Calls(), +l: L.Link, +c: U32, +x: L.Call, +a: L.Answer, h: Falls(v, l), e: {x == L.Link.call(l, c) : L.Call}) -> Falls(v, L.Link.answer.if(b, l, c, x, a)):
  match b:
    case False{}:
      h
    case True{}:
      +y = {L.Call.with_answer(x, a) : L.Call}
      +k = {L.Link.put(l, c, y) : L.Link}
      +p = {L.Answer.use(a, k) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      +f = {L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c) : Bool}
      +h1 = {down(v, l, k, h, Le0.put(l, l, c, y, Le0.self(l), (%e : Le0.Some.less(y, _); Le0.answer.less(x, a)))) : Falls(v, k)}
      same(v, m, L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c), same(v, p, m, used(a, v, k, h1), At.set.calls(p, L.Call.from(x), L.Side.with_near(L.Link.side(p, L.Call.from(x)), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(p, L.Call.from(x))), c)))), At.push.calls(m, L.Call.from(x), f, L.What.answer{}, c))

def answer(+v: Ma.Calls(), +l: L.Link, +c: U32, +a: L.Answer, h: Falls(v, l)) -> Falls(v, L.Link.answer(l, c, a)):
  +x = L.Link.call(l, c)
  answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), v, l, c, x, a, h, {==})

def tidy(+v: Ma.Calls(), +l: L.Link, +c: U32, h: Falls(v, l)) -> Falls(v, L.Link.tidy(l, c)):
  down(v, l, L.Link.tidy(l, c), h, Le0.tidy(l, c))

def free(+v: Ma.Calls(), +l: L.Link, +c: U32, h: Falls(v, l)) -> Falls(v, L.Link.free(l, c)):
  down(v, l, L.Link.free(l, c), h, Le0.free(l, c))

def close(+v: Ma.Calls(), +l: L.Link, +c: U32, h: Falls(v, l)) -> Falls(v, L.Link.close(l, c)):
  down(v, l, L.Link.close(l, c), h, Le0.close(l, c))

def close_all(cs: L.Us(), +v: Ma.Calls(), +l: L.Link, h: Falls(v, l)) -> Falls(v, L.Link.close_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      close_all(rest, v, L.Link.close(l, c), close(v, l, c, h))

def stop_all(+v: Ma.Calls(), +l: L.Link, +cs: L.Us(), h: Falls(v, l)) -> Falls(v, L.Link.stop_all(l, cs)):
  down(v, l, L.Link.stop_all(l, cs), h, Le0.stop_all(l, cs))

def over(+v: Ma.Calls(), +l: L.Link, +c: U32, h: Falls(v, l)) -> Falls(v, L.Link.over(l, c)):
  +x = L.Link.call(l, c)
  +m = {L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +ks = {Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}
  free(v, L.Link.close_all(ks, m), c, close_all(ks, v, m, down(v, l, m, h, Le0.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, L.Call.with_parts(x, Tr.Tree.none{}), Le0.parts.less(x, Tr.Tree.none{})))))

def ended(+v: Ma.Calls(), +l: L.Link, +c: U32, +a: L.Answer, h: Falls(v, l)) -> Falls(v, L.Link.ended(l, c, a)):
  +m = {L.Link.over(l, c) : L.Link}
  tidy(v, L.Link.answer(m, c, a), c, answer(v, m, c, a, over(v, l, c, h)))

# What comes
# ----------

def use_all(ns: L.Us(), +v: Ma.Calls(), +l: L.Link, h: Falls(v, l)) -> Falls(v, L.Link.use_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      use_all(rest, v, L.Link.use(l, n), use(v, l, n, h))

def lose(+v: Ma.Calls(), +l: L.Link, +n: U32, h: Falls(v, l)) -> Falls(v, L.Link.lose(l, n)):
  down(v, l, L.Link.lose(l, n), h, Le0.lose(l, n))

def lose_all(ns: L.Us(), +v: Ma.Calls(), +l: L.Link, h: Falls(v, l)) -> Falls(v, L.Link.lose_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      lose_all(rest, v, L.Link.lose(l, n), lose(v, l, n, h))

def lose_maybe(n: Maybe<&2, U32>, +v: Ma.Calls(), +l: L.Link, h: Falls(v, l)) -> Falls(v, L.Link.lose_maybe(l, n)):
  match n:
    case Some{+k}:
      lose(v, l, k, h)
    case None{}:
      h

def block(+v: Ma.Calls(), +l: L.Link, +w: L.Who, s: Ro.Slice<L.Body>, h: Falls(v, l)) -> Falls(v, L.Link.block(l, w, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +t = {L.Link.side(l, w) : L.Side}
      +ns = {L.Us.map(kids, L.Side.keys(t)) : L.Us()}
      +sh = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}) : L.Dict(L.Shape)}
      +p = {L.Link.with_shapes(l, sh) : L.Link}
      +q = {L.Link.set(p, w, L.Side.key(t, k, n)) : L.Link}
      +r = {L.Link.use_all(ns, q) : L.Link}
      lose_maybe(Tr.Tree.get(~U32, L.Side.keys(t), k), v, L.Link.use(r, n), use(v, r, n, use_all(ns, v, q,
        set(v, p, w, L.Side.key(t, k, n), by(v, l, p, h, Ln.shapes.same(l, sh, L.Who.one{}))))))

def blocks(ss: List<&2, Ro.Slice<L.Body>>, +v: Ma.Calls(), +w: L.Who, +l: L.Link, h: Falls(v, l)) -> Falls(v, L.Link.blocks(ss, w, l)):
  match ss:
    case Nil{}:
      h
    case Con{+s, +rest}:
      blocks(rest, v, w, L.Link.block(l, w, s), block(v, l, w, s, h))

def unkeys(ks: L.Us(), +v: Ma.Calls(), +w: L.Who, +l: L.Link, h: Falls(v, l)) -> Falls(v, L.Link.unkeys(ks, w, l)):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +s = {L.Link.side(l, w) : L.Side}
      +t = {L.Side.unkey(s, k) : L.Side}
      +m = {L.Link.set(l, w, t) : L.Link}
      +n = {Tr.Tree.get(~U32, L.Side.keys(s), k) : Maybe<&2, U32>}
      unkeys(rest, v, w, L.Link.lose_maybe(m, n), lose_maybe(n, v, m, set(v, l, w, t, h)))

def parts(ps: List<&2, L.Part>, +v: Ma.Calls(), +w: L.Who, +l: L.Link, h: Falls(v, l)) -> Falls(v, L.Link.parts(ps, w, l)):
  match ps:
    case Nil{}:
      h
    case Con{L.Part.block{+s}, +rest}:
      parts(rest, v, w, L.Link.block(l, w, s), block(v, l, w, s, h))
    case Con{L.Part.retire{+k}, +rest}:
      parts(rest, v, w, L.Link.unkeys([k], w, l), unkeys([k], v, w, l, h))

def user(+v: Ma.Calls(), +l: L.Link, +s: Ro.Say<L.Body>, h: Falls(v, l)) -> Falls(v, L.Link.user(l, s)):
  set(v, l, L.Who.one{}, L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s}), h)

def taken(+v: Ma.Calls(), +l: L.Link, +w: L.Who, h: Falls(v, l)) -> Falls(v, L.Link.taken(l, w)):
  set(v, l, w, L.Side.with_runs(L.Link.side(l, w), False{}), h)

def next(+v: Ma.Calls(), +l: L.Link, +ws: List<&2, L.Who>, h: Falls(v, l)) -> Falls(v, L.Link.next(l, ws)):
  by(v, l, L.Link.next(l, ws), h, Ln.next.same(l, ws, L.Who.one{}))

def drop(c: Maybe<&2, U32>, +v: Ma.Calls(), +l: L.Link, h: Falls(v, l)) -> Falls(v, L.Link.drop(l, c)):
  match c:
    case Some{+k}:
      close(v, l, k, h)
    case None{}:
      h
def last(x: Ro.Last, +v: Ma.Calls(), +w: L.Who, +l: L.Link, +q: Maybe<&2, L.Body>, h: Falls(v, l)) -> Falls(v, L.Link.last(x, w, l, q)):
  match x:
    case Ro.Last.go{}:
      set(v, l, w, L.Side.rests(L.Link.side(l, w), L.Wait.none{}, Tr.Tree.none{}, Nil{}), h)
    case Ro.Last.ask{_}:
      +m = {L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})) : L.Link}
      by(v, m, L.Link.with_ask(m, q), set(v, l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{}), h), Ln.ask.same(m, q, L.Who.one{}))
    case Ro.Last.wait{Nil{}}:
      set(v, l, w, L.Side.rests(L.Link.side(l, w), L.Wait.any{}, Tr.Tree.none{}, Nil{}), h)
    case Ro.Last.wait{Con{+t, +ts}}:
      set(v, l, w, L.Side.waits(L.Link.side(l, w), L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})), h)

# LAW: a note that offers no call
def NoFork(n: Ro.Note) -> Bool:
  match n:
    case Ro.Note.fork{_, _, _}:
      False{}
    case Ro.Note.ready{_, _}:
      True{}
    case Ro.Note.none{_}:
      True{}
    case Ro.Note.drop{_}:
      True{}

def note(n: Ro.Note, +v: Ma.Calls(), +w: L.Who, +l: L.Link, h: Falls(v, l), f: So(NoFork(n))) -> Falls(v, L.Link.note(n, w, l)):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      K.ff(Falls(v, L.Link.note(Ro.Note.fork{p, t, at}, w, l)), f)
    case Ro.Note.ready{+c, +at}:
      ended(v, l, c, L.Answer.value{L.Link.node(l, w, at)}, h)
    case Ro.Note.none{+c}:
      ended(v, l, c, L.Answer.local{}, h)
    case Ro.Note.drop{+t}:
      drop(L.Link.by_ticket(l, w, t), v, l, h)

def NoForks(ns: List<&2, Ro.Note>) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{+n, rest}:
      K.P2(So(NoFork(n)), NoForks(rest))

def notes(ns: List<&2, Ro.Note>, +v: Ma.Calls(), +w: L.Who, +l: L.Link, h: Falls(v, l), f: NoForks(ns)) -> Falls(v, L.Link.notes(ns, w, l)):
  match ns f:
    case Nil{} _:
      h
    case Con{+n, +rest} Tuple{a, b}:
      notes(rest, v, w, L.Link.note(n, w, l), note(n, v, w, l, h, a), b)

# LAW: a message of a role without an offer
def told(+v: Ma.Calls(), +l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>, h: Falls(v, l), f: NoForks(ns)) -> Falls(v, L.Link.told(l, w, ps, ns, x, q)):
  +m = {L.Link.parts(ps, w, l) : L.Link}
  last(x, v, w, L.Link.notes(ns, w, m), q, notes(ns, v, w, m, parts(ps, v, w, l, h), f))

def NoSubmit(s: Ro.Say<L.Body>) -> Bool:
  match s:
    case Ro.Say.submit{_, _}:
      False{}
    case _:
      True{}

def say(s: Ro.Say<L.Body>, +v: Ma.Calls(), +l: L.Link, h: Falls(v, l), f: So(NoSubmit(s))) -> Falls(v, L.Link.say(s, l)):
  match s:
    case Ro.Say.begin{+i}:
      user(v, l, Ro.Say.begin{i}, h)
    case Ro.Say.response{+r}:
      user(v, l, Ro.Say.response{r}, h)
    case Ro.Say.submit{+t, +y}:
      K.ff(Falls(v, L.Link.say(Ro.Say.submit{t, y}, l)), f)
    case Ro.Say.cancel{+t}:
      drop(L.Link.by_ticket(l, L.Who.out{}, t), v, l, h)
    case Ro.Say.local{+c}:
      ended(v, l, c, L.Answer.local{}, h)
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      +m = {L.Link.blocks(ss, L.Who.out{}, l) : L.Link}
      ended(v, m, c, L.Answer.value{L.Link.node(m, L.Who.out{}, root)}, blocks(ss, v, L.Who.out{}, l, h))
    case Ro.Say.evict{+cells}:
      unkeys(cells, v, L.Who.out{}, l, h)
    case Ro.Say.welcome{_}:
      h

def NoSubmits(ss: List<&2, Ro.Say<L.Body>>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{+s, rest}:
      K.P2(So(NoSubmit(s)), NoSubmits(rest))

# LAW: a row of the outside without a call
def says(ss: List<&2, Ro.Say<L.Body>>, +v: Ma.Calls(), +l: L.Link, h: Falls(v, l), f: NoSubmits(ss)) -> Falls(v, L.Link.says(ss, l)):
  match ss f:
    case Nil{} _:
      h
    case Con{+s, +rest} Tuple{a, b}:
      says(rest, v, L.Link.say(s, l), say(s, v, l, h, a), b)
