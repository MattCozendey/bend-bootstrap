# What a side looks at while something comes
# ======================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../read.bend as Rd
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./supply.bend as Su
import ./marks.bend as Ma
import ./marks_ops.bend as M0
import ./looks.bend as Lk
import ./looks_ops.bend as Mo
import ./looks_end.bend as Me

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What says nothing of calls and marks
# ------------------------------------

def Alike(-l: L.Link, -m: L.Link, -v: L.Who) -> Data:
  K.P2({L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}, {Lk.seen(m, v) == Lk.seen(l, v) : Lk.Seen})

def by(+v: L.Who, +l: L.Link, +m: L.Link, h: Lk.Looks(v, l), a: Alike(l, m, v)) -> Lk.Looks(v, m):
  Mo.right(v, l, m, Me.by(v, l, m, h, a))

def set(+v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, h: Lk.Looks(v, l), e: {Lk.see(s) == Lk.see(L.Link.side(l, w)) : Lk.Seen}) -> Lk.Looks(v, L.Link.set(l, w, s)):
  Mo.right(v, l, L.Link.set(l, w, s), Mo.set(v, l, w, s, h, e))

def shapes.same(l: L.Link, -x: L.Dict(L.Shape), v: L.Who) -> Alike(l, L.Link.with_shapes(l, x), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def ask.same(l: L.Link, -x: Maybe<&2, L.Body>, v: L.Who) -> Alike(l, L.Link.with_ask(l, x), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def next.same(l: L.Link, -x: List<&2, L.Who>, v: L.Who) -> Alike(l, L.Link.next(l, x), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def said.same(l: L.Link, v: L.Who) -> Alike(l, L.Link.ask_said(l), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def gone.same(l: L.Link, -x: L.Us(), v: L.Who) -> Alike(l, L.Link.with_gone(l, x), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def gone_too.same(l: L.Link, -x: L.Us(), v: L.Who) -> Alike(l, L.Link.gone_too(l, x), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}

def bury(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32, v: L.Who) -> Alike(l, L.Link.bury(m, l, n), v):
  match m l v:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, {==}}
    case None{} _ _:
      Tuple{{==}, {==}}

def use(+v: L.Who, +l: L.Link, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.use(l, n)):
  by(v, l, L.Link.use(l, n), h, Me.use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n, v))

def use_all(ns: L.Us(), +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.use_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      use_all(rest, v, L.Link.use(l, n), use(v, l, n, h))

def lose(+v: L.Who, +l: L.Link, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.lose(l, n)):
  by(v, l, L.Link.lose(l, n), h, Me.lose(l, n, v))

def lose_all(ns: L.Us(), +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.lose_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      lose_all(rest, v, L.Link.lose(l, n), lose(v, l, n, h))

def lose_maybe(n: Maybe<&2, U32>, +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.lose_maybe(l, n)):
  match n:
    case Some{+k}:
      lose(v, l, k, h)
    case None{}:
      h

def shapes.side(l: L.Link, -x: L.Dict(L.Shape), w: L.Who) -> {L.Link.side(L.Link.with_shapes(l, x), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# Blocks and keys
# ---------------

# LAW
def block(+v: L.Who, +l: L.Link, +w: L.Who, s: Ro.Slice<L.Body>, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.block(l, w, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +t = {L.Link.side(l, w) : L.Side}
      +ns = {L.Us.map(kids, L.Side.keys(t)) : L.Us()}
      +sh = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}) : L.Dict(L.Shape)}
      +p = {L.Link.with_shapes(l, sh) : L.Link}
      +q = {L.Link.set(p, w, L.Side.key(t, k, n)) : L.Link}
      +r = {L.Link.use_all(ns, q) : L.Link}
      lose_maybe(Tr.Tree.get(~U32, L.Side.keys(t), k), v, L.Link.use(r, n), use(v, r, n, use_all(ns, v, q,
        set(v, p, w, L.Side.key(t, k, n), by(v, l, p, h, shapes.same(l, sh, v)), (%Equal.sym(L.Side, L.Link.side(p, w), t, shapes.side(l, sh, w)) : {Lk.see(L.Side.key(t, k, n)) == Lk.see(_) : Lk.Seen}; Mo.keys.near(t, Tr.Tree.add(~U32, L.Side.keys(t), k, n)))))))

def blocks(ss: List<&2, Ro.Slice<L.Body>>, +v: L.Who, +w: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.blocks(ss, w, l)):
  match ss:
    case Nil{}:
      h
    case Con{+s, +rest}:
      blocks(rest, v, w, L.Link.block(l, w, s), block(v, l, w, s, h))

# LAW
def unkeys(ks: L.Us(), +v: L.Who, +w: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.unkeys(ks, w, l)):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +s = {L.Link.side(l, w) : L.Side}
      +t = {L.Side.unkey(s, k) : L.Side}
      +m = {L.Link.set(l, w, t) : L.Link}
      +n = {Tr.Tree.get(~U32, L.Side.keys(s), k) : Maybe<&2, U32>}
      unkeys(rest, v, w, L.Link.lose_maybe(m, n), lose_maybe(n, v, m, set(v, l, w, t, h, Mo.keys.near(s, Tr.Tree.del(~U32, L.Side.keys(s), k)))))

# LAW: all blocks and keys of a message
def parts(ps: List<&2, L.Part>, +v: L.Who, +w: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.parts(ps, w, l)):
  match ps:
    case Nil{}:
      h
    case Con{L.Part.block{+s}, +rest}:
      parts(rest, v, w, L.Link.block(l, w, s), block(v, l, w, s, h))
    case Con{L.Part.retire{+k}, +rest}:
      parts(rest, v, w, L.Link.unkeys([k], w, l), unkeys([k], v, w, l, h))

# Words and small steps
# ---------------------

def user(+v: L.Who, +l: L.Link, +s: Ro.Say<L.Body>, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.user(l, s)):
  set(v, l, L.Who.one{}, L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s}), h, Mo.user.near(L.Link.side(l, L.Who.one{}), Some{s}))

def taken(+v: L.Who, +l: L.Link, +w: L.Who, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.taken(l, w)):
  set(v, l, w, L.Side.with_runs(L.Link.side(l, w), False{}), h, Mo.runs.near(L.Link.side(l, w), False{}))

def next(+v: L.Who, +l: L.Link, +ws: List<&2, L.Who>, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.next(l, ws)):
  by(v, l, L.Link.next(l, ws), h, next.same(l, ws, v))

def named.or(b: Bool, w: Bool, a: Bool, h: So(Tt.so(w, w && a))) -> So(Tt.so(b || w, (b || w) && (b || a))):
  match b w a:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      h
    case False{} False{} _:
      {==}

# a wait at its start: all of cs is still to be looked at
def Whole(w: L.Waits) -> Data:
  match w:
    case L.Waits{+cs, +a, _}:
      Lk.Sees(Lk.Seen{L.Wait.named{cs, cs}, a})

type Add is Data:
  Add{cs: L.Us(), a: L.Marks(), c: U32}

def add.know(q: Add) -> Data:
  match q:
    case Add{+cs, +a, _}:
      Lk.Sees(Lk.Seen{L.Wait.named{cs, cs}, a})

def add.goal(q: Add, +k: U32) -> Data:
  match q:
    case Add{+cs, +a, +c}:
      Lk.At(Lk.Seen{L.Wait.named{Con{c, cs}, Con{c, cs}}, L.Marks.add(a, c)}, k)

def add.each(+q: Add, +h: add.know(q), +k: U32) -> add.goal(q, k):
  match q:
    case Add{+cs, +a, +c}:
      %Equal.sym(Bool, L.Dict.has(~Unit, Tr.Tree.add(~Unit, a, c, Unit{}), k), U32.is_eq(c, k) || L.Dict.has(~Unit, a, k), Su.has.add(~Unit, a, c, Unit{}, k)) : So(Tt.so(U32.is_eq(c, k) || I.has(cs, k), (U32.is_eq(c, k) || I.has(cs, k)) && _))
      named.or(U32.is_eq(c, k), I.has(cs, k), L.Dict.has(~Unit, a, k), Ev.out(j => Lk.At(Lk.Seen{L.Wait.named{cs, cs}, a}, j), h, k))

def add(w: L.Waits, +c: U32, -b: Bool, h: Whole(w)) -> Whole(L.Waits.add(w, c, b)):
  match w:
    case L.Waits{+cs, +a, _}:
      Ev.in(~Add, ~add.know, ~add.goal, ~add.each, Add{cs, a, c}, h)

def waits.of(ts: L.Us(), +l: L.Link, +w: L.Who, +x: L.Waits, h: Whole(x)) -> Whole(L.Waits.of(ts, l, w, x)):
  match ts:
    case Nil{}:
      h
    case Con{+t, +rest}:
      +c = {Maybe.default(&2, U32, L.Link.by_ticket(l, w, t), 0) : U32}
      +b = {Bool.not(L.Answer.is_none(L.Call.answer(L.Link.call(l, c)))) : Bool}
      waits.of(rest, l, w, L.Waits.add(x, c, b), add(x, c, b, h))

def quiet.know(x: L.Wait) -> Data:
  So(Bool.not(L.Us.are(I.Wait.wakes(x))))

def quiet.goal(+x: L.Wait, +k: U32) -> Data:
  Lk.At(Lk.Seen{x, Tr.Tree.none{}}, k)

def quiet.each(+x: L.Wait, +h: quiet.know(x), +k: U32) -> quiet.goal(x, k):
  match x:
    case L.Wait.named{_, Nil{}}:
      {==}
    case L.Wait.named{+a, Con{+b, +r}}:
      K.ff(quiet.goal(L.Wait.named{a, Con{b, r}}, k), h)
    case L.Wait.any{}:
      {==}
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}

# a wait without names
def quiet(+x: L.Wait, h: So(Bool.not(L.Us.are(I.Wait.wakes(x))))) -> Lk.Sees(Lk.Seen{x, Tr.Tree.none{}}):
  Ev.in(~L.Wait, ~quiet.know, ~quiet.goal, ~quiet.each, x, h)

def seen.pick(l: L.Link, w: L.Who, -s: L.Side, v: L.Who) -> {Lk.seen(L.Link.set(l, w, s), v) == Bool.pick(Lk.Seen, L.Who.is_same(w, v), Lk.see(s), Lk.seen(l, v)) : Lk.Seen}:
  match l w v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.out{}:
      {==}

def sees.pick(b: Bool, -p: Lk.Seen, -q: Lk.Seen, h: Lk.Sees(p), g: Lk.Sees(q)) -> Lk.Sees(Bool.pick(Lk.Seen, b, p, q)):
  match b:
    case True{}:
      h
    case False{}:
      g

# another wait for the side w
def other(+v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, h: Lk.Looks(v, l), g: Lk.Sees(Lk.see(s))) -> Lk.Looks(v, L.Link.set(l, w, s)):
  %Equal.sym(Lk.Seen, Lk.seen(L.Link.set(l, w, s), v), Bool.pick(Lk.Seen, L.Who.is_same(w, v), Lk.see(s), Lk.seen(l, v)), seen.pick(l, w, s, v)) : Lk.Sees(_)
  sees.pick(L.Who.is_same(w, v), Lk.see(s), Lk.seen(l, v), g, h)

def rests.see(s: L.Side, -x: L.Wait, -a: L.Marks(), -f: L.Us()) -> {Lk.see(L.Side.rests(s, x, a, f)) == Lk.Seen{x, a} : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rests(+v: L.Who, +l: L.Link, +w: L.Who, +x: L.Wait, +a: L.Marks(), +f: L.Us(), h: Lk.Looks(v, l), g: Lk.Sees(Lk.Seen{x, a})) -> Lk.Looks(v, L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), x, a, f))):
  +s = {L.Side.rests(L.Link.side(l, w), x, a, f) : L.Side}
  other(v, l, w, s, h, (%Equal.sym(Lk.Seen, Lk.see(s), Lk.Seen{x, a}, rests.see(L.Link.side(l, w), x, a, f)) : Lk.Sees(_); g))

def waits(+v: L.Who, +l: L.Link, +w: L.Who, x: L.Waits, h: Lk.Looks(v, l), g: Whole(x)) -> Lk.Looks(v, L.Link.set(l, w, L.Side.waits(L.Link.side(l, w), x))):
  match x:
    case L.Waits{+cs, +a, +f}:
      rests(v, l, w, L.Wait.named{cs, cs}, a, f, h, g)

# LAW: the last word of a role
def last(x: Ro.Last, +v: L.Who, +w: L.Who, +l: L.Link, +q: Maybe<&2, L.Body>, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.last(x, w, l, q)):
  match x:
    case Ro.Last.go{}:
      rests(v, l, w, L.Wait.none{}, Tr.Tree.none{}, Nil{}, h, quiet(L.Wait.none{}, {==}))
    case Ro.Last.ask{_}:
      +m = {L.Link.set(l, w, L.Side.rests(L.Link.side(l, w), L.Wait.user{}, Tr.Tree.none{}, Nil{})) : L.Link}
      by(v, m, L.Link.with_ask(m, q), rests(v, l, w, L.Wait.user{}, Tr.Tree.none{}, Nil{}, h, quiet(L.Wait.user{}, {==})), ask.same(m, q, v))
    case Ro.Last.wait{Nil{}}:
      rests(v, l, w, L.Wait.any{}, Tr.Tree.none{}, Nil{}, h, quiet(L.Wait.any{}, {==}))
    case Ro.Last.wait{Con{+t, +ts}}:
      +z = {L.Waits{Nil{}, Tr.Tree.none{}, Nil{}} : L.Waits}
      waits(v, l, w, L.Waits.of(Con{t, ts}, l, w, z), h, waits.of(Con{t, ts}, l, w, z, quiet(L.Wait.named{Nil{}, Nil{}}, {==})))

def drop(c: Maybe<&2, U32>, +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.drop(l, c)):
  match c:
    case Some{+k}:
      Me.close(v, l, k, h)
    case None{}:
      h
