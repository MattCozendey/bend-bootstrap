# The answer that main waits for stays while role two speaks, wakes or ends
# =========================================================================
#
# A step of the pair can take in role two after the wake.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../read.bend as Rd
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./keys.bend as Ks
import ./supply.bend as Su
import ./marks_new.bend as Mn
import ./marks_call.bend as Mc
import ./marks_step.bend as Ms
import ./goes.bend as G
import ./goes_wake.bend as Wk
import ./goes_due.bend as Gd
import ./due.bend as D
import ./due_end.bend as De
import ./due_row.bend as Dr

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Blocks and keys of role two
# ---------------------------

def use(+v: U32, +l: L.Link, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.use(l, n)):
  D.same(v, l, L.Link.use(l, n), h, De.use.of(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))

def use_all(ns: L.Us(), +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.use_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      use_all(rest, v, L.Link.use(l, n), use(v, l, n, h))

def lose_all(ns: L.Us(), +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.lose_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      lose_all(rest, v, L.Link.lose(l, n), De.lose(v, l, n, h))

def lose_maybe(n: Maybe<&2, U32>, +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.lose_maybe(l, n)):
  match n:
    case Some{+k}:
      De.lose(v, l, k, h)
    case None{}:
      h

def shapes.open(l: L.Link, -x: L.Dict(L.Shape)) -> {D.open2(L.Link.with_shapes(l, x)) == D.open2(l) : L.Dict(U32)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def block(+v: U32, +l: L.Link, s: Ro.Slice<L.Body>, h: D.Due(v, l)) -> D.Due(v, L.Link.block(l, L.Who.two{}, s)):
  match s:
    case Ro.Slice{+k, +kids, L.Body{+n, +size}}:
      +t = {L.Link.side(l, L.Who.two{}) : L.Side}
      +ns = {L.Us.map(kids, L.Side.keys(t)) : L.Us()}
      +sh = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}) : L.Dict(L.Shape)}
      +p = {L.Link.with_shapes(l, sh) : L.Link}
      +u = {L.Side.key(t, k, n) : L.Side}
      +q = {L.Link.set(p, L.Who.two{}, u) : L.Link}
      +r = {L.Link.use_all(ns, q) : L.Link}
      lose_maybe(Tr.Tree.get(~U32, L.Side.keys(t), k), v, L.Link.use(r, n), use(v, r, n, use_all(ns, v, q, D.two(v, p, u, D.same(v, l, p, h, Dr.shapes.same(l, sh)),
        Equal.trans(L.Dict(U32), L.Side.open(u), D.open2(l), D.open2(p), D.keys.open(t, Tr.Tree.add(~U32, L.Side.keys(t), k, n)), Equal.sym(L.Dict(U32), D.open2(p), D.open2(l), shapes.open(l, sh)))))))

def unkeys(ks: L.Us(), +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.unkeys(ks, L.Who.two{}, l)):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +s = {L.Link.side(l, L.Who.two{}) : L.Side}
      +t = {L.Side.unkey(s, k) : L.Side}
      +m = {L.Link.set(l, L.Who.two{}, t) : L.Link}
      +n = {Tr.Tree.get(~U32, L.Side.keys(s), k) : Maybe<&2, U32>}
      unkeys(rest, v, L.Link.lose_maybe(m, n), lose_maybe(n, v, m, D.two(v, l, t, h, D.keys.open(s, Tr.Tree.del(~U32, L.Side.keys(s), k)))))

def parts(ps: List<&2, L.Part>, +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.parts(ps, L.Who.two{}, l)):
  match ps:
    case Nil{}:
      h
    case Con{L.Part.block{+s}, +rest}:
      parts(rest, v, L.Link.block(l, L.Who.two{}, s), block(v, l, s, h))
    case Con{L.Part.retire{+k}, +rest}:
      parts(rest, v, L.Link.unkeys([k], L.Who.two{}, l), unkeys([k], v, l, h))

# A new offer of role two
# -----------------------

# the side of the outside
def out(+v: U32, +l: L.Link, +s: L.Side, +h: D.Due(v, l), e: {L.Side.open(s) == L.Side.open(L.Link.side(l, L.Who.out{})) : L.Dict(U32)}) -> D.Due(v, L.Link.set(l, L.Who.out{}, s)):
  D.set(v, l, L.Who.out{}, s, h, Unit{}, Unit{}, D.opened(v, l, L.Link.set(l, L.Who.out{}, s), h, D.open.set(l, L.Who.out{}, s, e)))

def no(+v: U32, +l: L.Link, +c: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.no(l, c)):
  De.answer(v, l, c, L.Answer.local{}, h)

def nears(b: Bool, +v: U32, +l: L.Link, +c: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.nears(b, l, L.Who.two{}, c)):
  match b:
    case True{}:
      +s = {L.Link.side(l, L.Who.two{}) : L.Side}
      +t = {L.Marks.add(L.Side.near(s), c) : L.Marks()}
      D.two(v, l, L.Side.with_near(s, t), h, D.near.open(s, t))
    case False{}:
      h

# main takes no call
def main.can(m: Bool, a: Bool, b: Bool, h: So(m)) -> No((Bool.not(m) && a) && b):
  match m:
    case True{}:
      {==}
    case False{}:
      K.ff(No((Bool.not(False{}) && a) && b), h)

def main.of(-l: L.Link, h: Wk.Loud(True{}, l)) -> So(L.Link.main(l)):
  match h:
    case Tuple{a, _}:
      a

def sent(+v: U32, +l: L.Link, +c: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.send(True{}, l, c, L.Who.out{}, k => L.Link.no(k, c))):
  +m = {L.Link.edit(l, c, x => L.Call.with_runs(x, L.Runs.new{L.Who.out{}})) : L.Link}
  +s = {L.Side.add_work(L.Link.side(m, L.Who.out{}), c) : L.Side}
  D.push(v, L.Link.set(m, L.Who.out{}, s), L.Who.out{}, False{}, L.What.submit{}, c, out(v, m, s, De.edit.runs(v, l, c, L.Runs.new{L.Who.out{}}, h, {==}), D.work.open(L.Link.side(m, L.Who.out{}), c)), {==})

def offered(w: L.Who, +v: U32, +m: L.Link, +c: U32, +h: D.Due(v, m)) ->
  D.Due(v, L.Link.send(Bool.not(L.Who.is_same(L.Who.two{}, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, L.Who.two{}, c), c, w, k => L.Link.no(k, c))):
  match w:
    case L.Who.one{}:
      %Equal.sym(Bool, L.Link.can(m, L.Who.one{}, c), False{}, main.can(L.Link.main(m), Bool.not(L.Side.is_dead(L.Link.side(m, L.Who.one{}))), U32.is_lt(c, L.Link.slots(m)), main.of(m, D.loud(v, m, h)))) : D.Due(v, L.Link.send(_, L.Link.nears(L.Link.can(m, L.Who.one{}, c), m, L.Who.two{}, c), c, L.Who.one{}, k => L.Link.no(k, c)))
      no(v, L.Link.nears(L.Link.can(m, L.Who.one{}, c), m, L.Who.two{}, c), c, nears(L.Link.can(m, L.Who.one{}, c), v, m, c, h))
    case L.Who.two{}:
      no(v, L.Link.nears(L.Link.can(m, L.Who.two{}, c), m, L.Who.two{}, c), c, nears(L.Link.can(m, L.Who.two{}, c), v, m, c, h))
    case L.Who.out{}:
      sent(v, m, c, h)

def places.same(l: L.Link, -x: List<&2, L.Who>) -> D.Same(l, L.Link.with_places(l, x)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

def offer(b: Bool, +v: U32, +l: L.Link, +c: U32, +h: D.Due(v, l)) -> D.Due(v, L.Link.offer(b, l, c, L.Who.two{})):
  match b:
    case False{}:
      no(v, l, c, h)
    case True{}:
      Mc.takes(l, (+w) => (+m) => L.Link.send(Bool.not(L.Who.is_same(L.Who.two{}, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, L.Who.two{}, c), c, w, k => L.Link.no(k, c)), m => L.Link.no(m, c), m => D.Due(v, m), m => D.Due(v, m), h,
        +x => i => D.same(v, l, L.Link.with_places(l, x), i, places.same(l, x)),
        +w => +m => i => offered(w, v, m, c, i),
        i => no(v, l, c, i))

def parts.more(x: L.Call, +c: U32, +v: U32, h: D.Calm(v, x), g: No(U32.is_eq(c, v))) -> D.Calm(v, L.Call.with_parts(x, L.Marks.add(L.Call.parts(x), c))):
  match x h:
    case L.Call{_, _, _, _, _, _, _, _, +ps, _} Tuple{a, f}:
      Tuple{(%Equal.sym(Bool, L.Dict.has(~Unit, Tr.Tree.add(~Unit, ps, c, Unit{}), v), U32.is_eq(c, v) || L.Dict.has(~Unit, ps, v), Su.has.add(~Unit, ps, c, Unit{}, v)) : No(_); Su.or.no(U32.is_eq(c, v), L.Dict.has(~Unit, ps, v), g, a)), Ks.fit.add(~Unit, ps, c, Unit{}, f)}

def part(p: Maybe<&2, U32>, +v: U32, +l: L.Link, +c: U32, +h: D.Due(v, l), g: No(U32.is_eq(c, v))) -> D.Due(v, L.Link.part(l, p, c)):
  match p:
    case Some{+k}:
      +x = L.Link.call(l, k)
      De.edit.parts(v, l, k, L.Marks.add(L.Call.parts(x), c), h, parts.more(x, c, v, D.calm(v, l, k, h), g))
    case None{}:
      h

# a ticket more
type Q6 is Data:
  Q6{v: U32, o: L.Dict(U32), t: U32, c: U32}

def more.know(q: Q6) -> Data:
  match q:
    case Q6{+v, +o, _, +c}:
      K.P2(Ev.Every(t => D.Other(v, Tr.Tree.get(~U32, o, t))), No(U32.is_eq(c, v)))

def more.goal(q: Q6, +k: U32) -> Data:
  match q:
    case Q6{+v, +o, +t, +c}:
      D.Other(v, Tr.Tree.get(~U32, Tr.Tree.add(~U32, o, t, c), k))

def more.pick(b: Bool, -v: U32, -c: U32, -m: Maybe<&2, U32>, g: No(U32.is_eq(c, v)), h: D.Other(v, m)) -> D.Other(v, Tb.pick(U32, b, Some{c}, m)):
  match b:
    case True{}:
      g
    case False{}:
      h

def more.each(+q: Q6, +hs: more.know(q), +k: U32) -> more.goal(q, k):
  match q hs:
    case Q6{+v, +o, +t, +c} Tuple{+h, +g}:
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, o, t, c), k), Tb.pick(U32, U32.is_eq(t, k), Some{c}, Tr.Tree.get(~U32, o, k)), Tb.dict.add(~U32, o, t, c, k)) : D.Other(v, _)
      more.pick(U32.is_eq(t, k), v, c, Tr.Tree.get(~U32, o, k), g, Ev.out(j => D.Other(v, Tr.Tree.get(~U32, o, j)), h, k))

def opens.add(+v: U32, +o: L.Dict(U32), +t: U32, +c: U32, h: D.Opens(v, o), g: No(U32.is_eq(c, v))) -> D.Opens(v, Tr.Tree.add(~U32, o, t, c)):
  match h:
    case Tuple{a, f}:
      Tuple{Ev.in(~Q6, ~more.know, ~more.goal, ~more.each, Q6{v, o, t, c}, Tuple{a, g}), Ks.fit.add(~U32, o, t, c, f)}

def open.to(l: L.Link, -t: U32, -c: U32) -> {D.open2(L.Link.open(l, L.Who.two{}, t, c)) == Tr.Tree.add(~U32, D.open2(l), t, c) : L.Dict(U32)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _}:
      {==}

def open(+v: U32, +l: L.Link, +t: U32, +c: U32, +h: D.Due(v, l), g: No(U32.is_eq(c, v))) -> D.Due(v, L.Link.open(l, L.Who.two{}, t, c)):
  +s = {L.Link.side(l, L.Who.two{}) : L.Side}
  D.set(v, l, L.Who.two{}, L.Side.with_open(s, Tr.Tree.add(~U32, L.Side.open(s), t, c)), h, Unit{}, Unit{},
    (%Equal.sym(L.Dict(U32), D.open2(L.Link.open(l, L.Who.two{}, t, c)), Tr.Tree.add(~U32, D.open2(l), t, c), open.to(l, t, c)) : D.Opens(v, _); opens.add(v, D.open2(l), t, c, D.opens(v, l, h), g)))

def forked(n: L.Named, +v: U32, +t: U32, +p: Maybe<&2, U32>, +b: Bool, h: D.Due(v, Mc.Named.link(n)), +g: No(U32.is_eq(Mc.Named.c(n), v))) -> D.Due(v, L.Named.fork(n, L.Who.two{}, t, p, b)):
  match n:
    case L.Named{+l, +c}:
      +k = {L.Link.open(l, L.Who.two{}, t, c) : L.Link}
      offer(b, v, L.Link.part(k, p, c), c, part(p, v, k, c, open(v, l, t, c, h, g), g))

def add.same(l: L.Link, +x: L.Call) -> D.Same(L.Link.put(l, Mc.number(l), x), Mc.Named.link(L.Link.add(l, x))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

def add.c(l: L.Link, +x: L.Call) -> {Mc.Named.c(L.Link.add(l, x)) == Mc.number(l) : U32}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# a call that is there has not the next number
def there.some(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, Gd.got)), n: No(Maybe.is_some(&2, L.Call, m))) -> No(True{}):
  match m:
    case Some{_}:
      n
    case None{}:
      K.ff(No(True{}), h)

def else.if(b: Bool, +l: L.Link, +c: U32, +v: U32, e: {U32.is_eq(c, v) == b : Bool}, n: No(L.Dict.has(~L.Call, L.Link.calls(l), c)), h: So(I.of(l, v, Gd.got))) -> No(b):
  match b:
    case True{}:
      there.some(I.call(l, v), h, (%Q.eq.of(c, v, e) : No(L.Dict.has(~L.Call, L.Link.calls(l), _)); n))
    case False{}:
      {==}

def else(+v: U32, +l: L.Link, +h: D.Due(v, l), f: Mc.Free(l)) -> No(U32.is_eq(Mc.number(l), v)):
  else.if(U32.is_eq(Mc.number(l), v), l, Mc.number(l), v, {==}, f, De.fst(l, v, D.got(v, l, h)))

def named(+v: U32, +l: L.Link, +x: L.Call, +t: U32, +p: Maybe<&2, U32>, +b: Bool, +h: D.Due(v, l), +f: Mc.Free(l), a: D.Calm(v, x), n: No(L.Runs.is_new(L.Call.runs(x), L.Who.one{}))) -> D.Due(v, L.Named.fork(L.Link.add(l, x), L.Who.two{}, t, p, b)):
  +c = {Mc.number(l) : U32}
  +g = {else(v, l, h, f) : No(U32.is_eq(c, v))}
  +k = {L.Link.put(l, c, x) : L.Link}
  +z = {L.Link.add(l, x) : L.Named}
  forked(z, v, t, p, b, D.same(v, k, Mc.Named.link(z), De.put.else(v, l, c, x, h, a, n, g), add.same(l, x)), (%Equal.sym(U32, Mc.Named.c(z), c, add.c(l, x)) : No(U32.is_eq(_, v)); g))

def fork(+v: U32, +l: L.Link, +p: Maybe<&2, U32>, +t: U32, +at: U32, +h: D.Due(v, l), f: Mc.Free(l)) -> D.Due(v, L.Link.fork(l, L.Who.two{}, p, t, at)):
  +n = {L.Link.node(l, L.Who.two{}, at) : U32}
  +x = {L.Call{n, L.Who.two{}, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  named(v, L.Link.use(l, n), x, t, p, L.Under.is_ok(p, l, L.Who.two{}), use(v, l, n, h), Mc.use.free(l, n, f), Tuple{{==}, Unit{}}, {==})

# The notes, and the last word
# ----------------------------

# a ticket of role two is not the one of v
def drop(m: Maybe<&2, U32>, +v: U32, +l: L.Link, h: D.Due(v, l), g: D.Other(v, m)) -> D.Due(v, L.Link.drop(l, m)):
  match m:
    case Some{+k}:
      De.close(v, l, k, h, g)
    case None{}:
      h

def other(+v: U32, -o: L.Dict(U32), +t: U32, h: D.Opens(v, o)) -> D.Other(v, Tr.Tree.get(~U32, o, t)):
  match h:
    case Tuple{a, _}:
      Ev.out(k => D.Other(v, Tr.Tree.get(~U32, o, k)), a, t)

def note(n: Ro.Note, +v: U32, +l: L.Link, +h: D.Due(v, l), f: Mc.Free(l)) -> D.Due(v, L.Link.note(n, L.Who.two{}, l)):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork(v, l, p, t, at, h, f)
    case Ro.Note.ready{+c, +at}:
      De.ended(v, l, c, L.Answer.value{L.Link.node(l, L.Who.two{}, at)}, h)
    case Ro.Note.none{+c}:
      De.ended(v, l, c, L.Answer.local{}, h)
    case Ro.Note.drop{+t}:
      drop(L.Link.by_ticket(l, L.Who.two{}, t), v, l, h, other(v, D.open2(l), t, D.opens(v, l, h)))

# for each note the next number is free (Supplies of whole.bend)
def Frees(ns: List<&2, Ro.Note>, +w: L.Who, +l: L.Link) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{+n, rest}:
      K.P2(Mc.Free(l), Frees(rest, w, L.Link.note(n, w, l)))

def notes(ns: List<&2, Ro.Note>, +v: U32, +l: L.Link, +h: D.Due(v, l), f: Frees(ns, L.Who.two{}, l)) -> D.Due(v, L.Link.notes(ns, L.Who.two{}, l)):
  match ns f:
    case Nil{} _:
      h
    case Con{+n, +rest} Tuple{a, b}:
      notes(rest, v, L.Link.note(n, L.Who.two{}, l), note(n, v, l, h, a), b)

def ask.same(l: L.Link, -x: Maybe<&2, L.Body>) -> D.Same(l, L.Link.with_ask(l, x)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

def rests(+v: U32, +l: L.Link, +x: L.Wait, +a: L.Marks(), +f: L.Us(), h: D.Due(v, l)) -> D.Due(v, L.Link.set(l, L.Who.two{}, L.Side.rests(L.Link.side(l, L.Who.two{}), x, a, f))):
  D.two(v, l, L.Side.rests(L.Link.side(l, L.Who.two{}), x, a, f), h, D.rests.open(L.Link.side(l, L.Who.two{}), x, a, f))

def waits(x: L.Waits, +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.set(l, L.Who.two{}, L.Side.waits(L.Link.side(l, L.Who.two{}), x))):
  match x:
    case L.Waits{+cs, +a, +f}:
      rests(v, l, L.Wait.named{cs, cs}, a, f, h)

def last(x: Ro.Last, +v: U32, +l: L.Link, +q: Maybe<&2, L.Body>, h: D.Due(v, l)) -> D.Due(v, L.Link.last(x, L.Who.two{}, l, q)):
  match x:
    case Ro.Last.go{}:
      rests(v, l, L.Wait.none{}, Tr.Tree.none{}, Nil{}, h)
    case Ro.Last.ask{_}:
      +m = {L.Link.set(l, L.Who.two{}, L.Side.rests(L.Link.side(l, L.Who.two{}), L.Wait.user{}, Tr.Tree.none{}, Nil{})) : L.Link}
      D.same(v, m, L.Link.with_ask(m, q), rests(v, l, L.Wait.user{}, Tr.Tree.none{}, Nil{}, h), ask.same(m, q))
    case Ro.Last.wait{Nil{}}:
      rests(v, l, L.Wait.any{}, Tr.Tree.none{}, Nil{}, h)
    case Ro.Last.wait{Con{+t, +ts}}:
      waits(L.Waits.of(Con{t, ts}, l, L.Who.two{}, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}}), v, l, h)

def taken(+v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.taken(l, L.Who.two{})):
  D.two(v, l, L.Side.with_runs(L.Link.side(l, L.Who.two{}), False{}), h, D.runs.open(L.Link.side(l, L.Who.two{}), False{}))

# LAW: all that role two says in a step
def told(+v: U32, +l: L.Link, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>, h: D.Due(v, l), f: Frees(ns, L.Who.two{}, L.Link.parts(ps, L.Who.two{}, l))) -> D.Due(v, L.Link.told(l, L.Who.two{}, ps, ns, x, q)):
  +m = {L.Link.parts(ps, L.Who.two{}, l) : L.Link}
  last(x, v, L.Link.notes(ns, L.Who.two{}, m), q, notes(ns, v, m, parts(ps, v, l, h), f))

# Role two ends
# -------------

def end_all(cs: L.Us(), +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.end_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      end_all(rest, v, L.Link.ended(l, c, L.Answer.local{}), De.ended(v, l, c, L.Answer.local{}, h))

def unheld_all(ns: L.Us(), +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.unheld_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      unheld_all(rest, v, L.Link.unheld(l, n), Dr.unheld(v, l, n, h))

def Has(ks: L.Us(), +o: L.Dict(U32)) -> Data:
  Ev.Every(k => So(Tt.so(I.has(ks, k), L.Dict.has(~U32, o, k))))

type Q7 is Data:
  Q7{o: L.Dict(U32), k: U32, r: L.Us()}

def all.know(q: Q7) -> Data:
  match q:
    case Q7{+o, _, _}:
      Ks.Fit(U32, o)

def all.goal(q: Q7, +k: U32) -> Data:
  match q:
    case Q7{+o, _, _}:
      So(Tt.so(I.has(Tr.Tree.keys(~U32, o), k), L.Dict.has(~U32, o, k)))

def all.each(+q: Q7, +h: all.know(q), +k: U32) -> all.goal(q, k):
  match q:
    case Q7{+o, _, _}:
      %Equal.sym(Bool, I.has(Tr.Tree.keys(~U32, o), k), L.Dict.has(~U32, o, k), Ks.keys(~U32, o, k, h)) : So(Tt.so(_, L.Dict.has(~U32, o, k)))
      At.so.refl(L.Dict.has(~U32, o, k))

def all.keys(+o: L.Dict(U32), f: Ks.Fit(U32, o)) -> Has(Tr.Tree.keys(~U32, o), o):
  Ev.in(~Q7, ~all.know, ~all.goal, ~all.each, Q7{o, 0, Nil{}}, f)

def tail.know(q: Q7) -> Data:
  match q:
    case Q7{+o, +k, +r}:
      Has(Con{k, r}, o)

def tail.goal(q: Q7, +k: U32) -> Data:
  match q:
    case Q7{+o, _, +r}:
      So(Tt.so(I.has(r, k), L.Dict.has(~U32, o, k)))

def or.so(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a || b, c))) -> So(Tt.so(b, c)):
  match a b:
    case True{} True{}:
      h
    case False{} True{}:
      h
    case _ False{}:
      {==}

def tail.each(+q: Q7, +h: tail.know(q), +k: U32) -> tail.goal(q, k):
  match q:
    case Q7{+o, +j, +r}:
      or.so(U32.is_eq(j, k), I.has(r, k), L.Dict.has(~U32, o, k), Ev.out(i => So(Tt.so(I.has(Con{j, r}, i), L.Dict.has(~U32, o, i))), h, k))

def head.has(+o: L.Dict(U32), +j: U32, +r: L.Us(), h: Has(Con{j, r}, o)) -> So(L.Dict.has(~U32, o, j)):
  Tt.so.get(U32.is_eq(j, j) || I.has(r, j), L.Dict.has(~U32, o, j), Mn.or.l(U32.is_eq(j, j), I.has(r, j), At.eq.refl(j)), Ev.out(i => So(Tt.so(I.has(Con{j, r}, i), L.Dict.has(~U32, o, i))), h, j))

def one.else(m: Maybe<&2, U32>, +v: U32, h: So(Maybe.is_some(&2, U32, m)), g: D.Other(v, m)) -> No(U32.is_eq(Maybe.default(&2, U32, m, 0), v)):
  match m:
    case Some{_}:
      g
    case None{}:
      K.ff(No(U32.is_eq(0, v)), h)

def tickets(ks: L.Us(), +v: U32, +o: L.Dict(U32), +a: Has(ks, o), +h: D.Opens(v, o)) -> No(I.has(L.Us.map(ks, o), v)):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +r}:
      Su.or.no(U32.is_eq(Maybe.default(&2, U32, Tr.Tree.get(~U32, o, j), 0), v), I.has(L.Us.map(r, o), v), one.else(Tr.Tree.get(~U32, o, j), v, head.has(o, j, r, a), other(v, o, j, h)),
        tickets(r, v, o, Ev.in(~Q7, ~tail.know, ~tail.goal, ~tail.each, Q7{o, j, r}, a), h))

def fit(-v: U32, -o: L.Dict(U32), h: D.Opens(v, o)) -> Ks.Fit(U32, o):
  match h:
    case Tuple{_, f}:
      f

# what is left when the calls that it ran have ended. s: the side as it was
def dead(+v: U32, -l: L.Link, +s: L.Side, +m: L.Link, +h: D.Due(v, m)) -> D.Due(v, L.Link.unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), L.Link.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), L.Link.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, D.open2(m)), D.open2(m)), m)))):
  +o = {D.open2(m) : L.Dict(U32)}
  +a = {L.Link.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, o), o), m) : L.Link}
  +b = {L.Link.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), a) : L.Link}
  +p = {D.opens(v, m, h) : D.Opens(v, o)}
  unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), v, b, lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), v, a,
    De.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, o), o), v, m, h, tickets(Tr.Tree.keys(~U32, o), v, o, all.keys(o, fit(v, o, p)), p))))

# LAW
def died(+v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.died(l, L.Who.two{})):
  +s = {L.Link.side(l, L.Who.two{}) : L.Side}
  +e = {L.Link.set(l, L.Who.two{}, L.Side.end(s)) : L.Link}
  +ks = {Tr.Tree.keys(~Unit, L.Side.work(s)) : L.Us()}
  dead(v, l, s, L.Link.end_all(ks, e), end_all(ks, v, e, D.two(v, l, L.Side.end(s), h, D.ended.open(s))))

# What the next take is
# ---------------------

def loud.hears(-l: L.Link, h: Wk.Loud(True{}, l)) -> So(L.Side.hears(G.one(l))):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{a, _}}, _}}:
      a

def loud.idle(-l: L.Link, h: Wk.Loud(True{}, l)) -> So(L.Side.is_idle(G.one(l))):
  match h:
    case Tuple{_, Tuple{Tuple{a, _}, _}}:
      a

def near.two(x: L.Wait, +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, G.Woken.link(L.Wait.near(x, l, L.Who.two{}))):
  match x:
    case L.Wait.named{+cs, +wake}:
      +s = {L.Link.side(l, L.Who.two{}) : L.Side}
      +y = {L.Wait.named{cs, L.Calls.near(wake, l, L.Who.two{})} : L.Wait}
      D.two(v, l, L.Side.with_wait(s, y), h, D.wait.open(s, y))
    case L.Wait.any{}:
      h
    case L.Wait.none{}:
      h
    case L.Wait.user{}:
      h

def near.if(b: Bool, +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, G.Woken.link(L.Woken.if(b, l, L.Who.two{}))):
  match b:
    case True{}:
      near.two(L.Side.wait(L.Link.side(l, L.Who.two{})), v, l, h)
    case False{}:
      h

def looked(w: L.Who, +v: U32, +l: L.Link, +h: D.Due(v, l), g: No(L.Who.is_same(w, L.Who.out{}))) -> D.Due(v, G.Woken.link(L.Link.near(l, w))):
  match w:
    case L.Who.one{}:
      +i = {L.Side.is_idle(G.one(l)) : Bool}
      %Equal.sym(Bool, L.Side.hears(G.one(l)), True{}, loud.hears(l, D.loud(v, l, h))) : D.Due(v, G.Woken.link(L.Woken.if(i && Bool.not(_), l, L.Who.one{})))
      %Equal.sym(Bool, i && False{}, False{}, K.and.f(i)) : D.Due(v, G.Woken.link(L.Woken.if(_, l, L.Who.one{})))
      h
    case L.Who.two{}:
      near.if(L.Side.is_idle(L.Link.side(l, L.Who.two{})) && Bool.not(L.Side.hears(L.Link.side(l, L.Who.two{}))), v, l, h)
    case L.Who.out{}:
      K.ft(D.Due(v, G.Woken.link(L.Link.near(l, L.Who.out{}))), g)

def woken(x: L.Woken, -next: L.Link -> L.Acting, +v: U32, h: D.Due(v, G.Woken.link(x)), ih: @+m: L.Link -> D.Due(v, m) -> D.Due(v, Ms.Acting.link(next(m)))) -> D.Due(v, Ms.Acting.link(L.Woken.act(x, next))):
  match x:
    case L.Woken{_, Some{_}}:
      h
    case L.Woken{+l, None{}}:
      ih(l)(h)

def runs(b: Bool, +l: L.Link, +w: L.Who, -next: L.Link -> L.Acting, +v: U32, h: D.Due(v, l), g: No(L.Who.is_same(w, L.Who.out{})), ih: @+m: L.Link -> D.Due(v, m) -> D.Due(v, Ms.Acting.link(next(m)))) -> D.Due(v, Ms.Acting.link(L.Runs.act(b, l, w, next))):
  match b:
    case True{}:
      h
    case False{}:
      woken(L.Link.near(l, w), next, v, looked(w, v, l, h, g), ih)

def other.role(w: L.Who) -> No(L.Who.is_same(L.Who.other(w), L.Who.out{})):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      {==}

# LAW
def act(+v: U32, +l: L.Link, +w: L.Who, h: D.Due(v, l), g: No(L.Who.is_same(w, L.Who.out{}))) -> D.Due(v, Ms.Acting.link(L.Link.act(l, w))):
  runs(L.Side.runs(L.Link.side(l, w)), l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), v, h, g,
    +m => i => runs(L.Side.runs(L.Link.side(m, L.Who.other(w))), m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, v, i, other.role(w), +k => j => j))

# LAW
def wake(+v: U32, +l: L.Link, +c: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.wake(l, c)):
  De.stop_all(v, l, [c], h)
