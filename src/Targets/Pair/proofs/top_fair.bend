# The step of a right role is fair
# ================================
#
# FACT right: when the message of a role is right (Pulse.is_right of role.bend), it is fair (Pulse.is_fair of top_facts.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../body.bend as B
import ../instances.bend as I
import ../role.bend as Ro
import ../partner.bend as Pa
import ../link.bend as L
import ./top_facts.bend as Fa

def MB() -> Data:
  Maybe<&2, T.Bytes()>

# What can be read
# ----------------

# n bytes are there
def Reads(-x: I.X, -a: Nat, -n: Nat) -> Type:
  Sigma<T.Bytes(), bs => {I.read(x, a, n) == Some{bs} : MB()} & {Ro.size(bs) == n : Nat}>

def Exact(-m: MB(), -n: Nat, -q: T.Bytes()) -> Data:
  K.P2({m == Some{q} : MB()}, {Ro.size(q) == n : Nat})

def exact.pick(b: Bool, +n: Nat, +bs: T.Bytes(), +q: T.Bytes(), +e: {Nat.is_eq(Ro.size(bs), n) == b : Bool}, +h: {Bool.pick(MB(), b, Some{bs}, None{}) == Some{q} : MB()}) -> Exact(Some{bs}, n, q):
  match b:
    case True{}: (h, (%K.some.inj(T.Bytes(), bs, q, h) : {Ro.size(_) == n : Nat}; K.eq.nat(Ro.size(bs), n, e)))
    case False{}: K.none.some(T.Bytes(), Exact(Some{bs}, n, q), q, h)

def exact.inv(m: MB(), +n: Nat, +q: T.Bytes(), h: {Ro.Bytes.exact(m, n) == Some{q} : MB()}) -> Exact(m, n, q):
  match m:
    case Some{+bs}: exact.pick(Nat.is_eq(Ro.size(bs), n), n, bs, q, {==}, h)
    case None{}: K.none.some(T.Bytes(), Exact(None{}, n, q), q, h)

# The entries
# -----------

def MI() -> Data:
  Maybe<&2, B.Item>

# no bytes are no block
def body.none(+ns: B.Names, +vs: B.Vals()) -> {B.Body.is(ns, vs, Nil{}) == None{} : MI()}:
  {==}

def body.some(+ns: B.Names, +vs: B.Vals(), bs: T.Bytes(), +i: B.Item, h: {B.Body.is(ns, vs, bs) == Some{i} : MI()}) -> {Nat.is_lt(0n, Ro.size(bs)) == True{} : Bool}:
  match bs h:
    case Con{_, _} _: {==}
    case Nil{} h1: K.none.some(B.Item, {False{} == True{} : Bool}, i, Equal.trans(MI(), None{}, B.Body.is(ns, vs, Nil{}), Some{i}, Equal.sym(MI(), B.Body.is(ns, vs, Nil{}), None{}, body.none(ns, vs)), h1))

def Vals() -> Data:
  Maybe<&2, B.Vals()>

def Adds(-m: MB()) -> Type:
  Sigma<T.Bytes(), q => {m == Some{q} : MB()} & {Nat.is_lt(0n, Ro.size(q)) == True{} : Bool}>

def item.with(i: MI(), +ns: B.Names, +vs: B.Vals(), +b: Ro.Blocks(), +k: U32, +q: T.Bytes(), +now: Ro.Blocks(), +e: {B.Body.is(ns, vs, q) == i : MI()}, h: {Maybe.map(&2, B.Item, Ro.Blocks(), x => Ro.Table.put(~B.Item, b, k, x), i) == Some{now} : Maybe<&2, Ro.Blocks()>}) -> {Nat.is_lt(0n, Ro.size(q)) == True{} : Bool}:
  match i:
    case Some{+x}: body.some(ns, vs, q, x, e)
    case None{}: K.none.some(Ro.Blocks(), {Nat.is_lt(0n, Ro.size(q)) == True{} : Bool}, now, h)

def add.with(v: Vals(), m: MB(), +ns: B.Names, +b: Ro.Blocks(), +k: U32, +now: Ro.Blocks(),
  h: {Maybe.map(&2, B.Item, Ro.Blocks(), x => Ro.Table.put(~B.Item, b, k, x), Maybe.bind(&2, B.Vals(), B.Item, v, vs => Maybe.bind(&2, T.Bytes(), B.Item, m, body => B.Body.is(ns, vs, body)))) == Some{now} : Maybe<&2, Ro.Blocks()>}) -> Adds(m):
  match v m h:
    case Some{+vs} Some{+q} h1: (q, ({==}, item.with(B.Body.is(ns, vs, q), ns, vs, b, k, q, now, {==}, h1)))
    case Some{+vs} None{} h1: K.none.some(Ro.Blocks(), Adds(None{}), now, h1)
    case None{} +m1 h1: K.none.some(Ro.Blocks(), Adds(m1), now, h1)

def add(+ns: B.Names, +b: Ro.Blocks(), +k: U32, +kids: List<&2, U32>, +m: MB(), +now: Ro.Blocks(), h: {Ro.Blocks.add(ns, b, k, kids, m) == Some{now} : Maybe<&2, Ro.Blocks()>}) -> Adds(m):
  add.with(Ro.Blocks.values(b, kids), m, ns, b, k, now, h)

def MS() -> Data:
  Maybe<&2, Ro.Sent>

def with.some(m: Maybe<&2, Ro.Blocks()>, -l: List<&2, Ro.Spot>, +y: Ro.Sent, h: {Ro.Sent.with(l, m) == Some{y} : MS()}) -> Sigma<Ro.Blocks(), now => {m == Some{now} : Maybe<&2, Ro.Blocks()>}>:
  match m:
    case Some{+now}: (now, {==})
    case None{}: K.none.some(Ro.Sent, Sigma<Ro.Blocks(), now => {None{} == Some{now} : Maybe<&2, Ro.Blocks()>}>, y, h)

def reads(es: List<&2, Ro.Entry>, +ns: B.Names, +x: I.X, s: MS()) -> MS():
  Ro.Entries.read(~I.X, ~I.read, es, ns, x, s)

# what goes in is there when something comes out
def Is(-s: MS()) -> Type:
  Sigma<Ro.Sent, y => {s == Some{y} : MS()}>

def back.none(es: List<&2, Ro.Entry>, +ns: B.Names, +x: I.X) -> {reads(es, ns, x, None{}) == None{} : MS()}:
  match es:
    case Nil{}: {==}
    case Con{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _}: {==}
    case Con{Ro.Entry.retire{_}, _}: {==}

def some.back(+es: List<&2, Ro.Entry>, +ns: B.Names, +x: I.X, s: MS(), +out: Ro.Sent, h: {reads(es, ns, x, s) == Some{out} : MS()}) -> Is(s):
  match s h:
    case Some{+y} _: (y, {==})
    case None{} h1: K.none.some(Ro.Sent, Is(None{}), out, Equal.trans(MS(), None{}, reads(es, ns, x, None{}), Some{out}, Equal.sym(MS(), reads(es, ns, x, None{}), None{}, back.none(es, ns, x)), h1))

def spot.of(+x: I.X, +a: Nat, +n: Nat, +q: T.Bytes(), lt: {Nat.is_lt(0n, Ro.size(q)) == True{} : Bool}, h: Exact(I.read(x, a, n), n, q)) -> Fa.Spot.is_there(x, Ro.Spot{a, n}):
  match h:
    case Tuple{+e, +en}: ((%en : {Nat.is_lt(0n, _) == True{} : Bool}; lt), (q, (e, en)))

def spot(+x: I.X, +a: Nat, +n: Nat, h: Adds(Ro.Bytes.exact(I.read(x, a, n), n))) -> Fa.Spot.is_there(x, Ro.Spot{a, n}):
  match h:
    case Tuple{+q, Tuple{+e, lt}}: spot.of(x, a, n, q, lt, exact.inv(I.read(x, a, n), n, q, e))

def block.with(+ns: B.Names, +x: I.X, +b: Ro.Blocks(), +l: List<&2, Ro.Spot>, +a: Nat, +n: Nat, +k: U32, +kids: List<&2, U32>, h: Sigma<Ro.Sent, y => {Ro.Sent.with(l, Ro.Blocks.add(ns, b, k, kids, Ro.Bytes.exact(I.read(x, a, n), n))) == Some{y} : MS()}>) ->
  Sigma<Ro.Blocks(), now => {Ro.Blocks.add(ns, b, k, kids, Ro.Bytes.exact(I.read(x, a, n), n)) == Some{now} : Maybe<&2, Ro.Blocks()>}>:
  match h:
    case Tuple{+y, e}: with.some(Ro.Blocks.add(ns, b, k, kids, Ro.Bytes.exact(I.read(x, a, n), n)), l, y, e)

def block.spot(+ns: B.Names, +x: I.X, +b: Ro.Blocks(), +a: Nat, +n: Nat, +k: U32, +kids: List<&2, U32>, h: Sigma<Ro.Blocks(), now => {Ro.Blocks.add(ns, b, k, kids, Ro.Bytes.exact(I.read(x, a, n), n)) == Some{now} : Maybe<&2, Ro.Blocks()>}>) -> Fa.Spot.is_there(x, Ro.Spot{a, n}):
  match h:
    case Tuple{+now, e}: spot(x, a, n, add(ns, b, k, kids, Ro.Bytes.exact(I.read(x, a, n), n), now, e))

# LEMMA: each block of a right message can be read
def entries(es: List<&2, Ro.Entry>, +ns: B.Names, +x: I.X, s: MS(), +out: Ro.Sent, +h: {reads(es, ns, x, s) == Some{out} : MS()}) -> Fa.Entries.are_there(x, es):
  match es s h:
    case Nil{} _ _: Unit{}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} Some{Ro.Sent{+sent, +lent}} +h1:
      +s2 = {Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(I.read(x, a, n), n))) : MS()}
      (block.spot(ns, x, sent, a, n, k, kids, block.with(ns, x, sent, Con{Ro.Spot{a, n}, lent}, a, n, k, kids, some.back(rest, ns, x, s2, out, h1))), entries(rest, ns, x, s2, out, h1))
    case Con{Ro.Entry.retire{+k}, +rest} Some{Ro.Sent{+sent, +lent}} +h1: entries(rest, ns, x, Some{Ro.Sent{Ro.Table.del(~B.Item, sent, k), lent}}, out, h1)
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} None{} +h1: K.none.some(Ro.Sent, Fa.Entries.are_there(x, Con{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, rest}), out, h1)
    case Con{Ro.Entry.retire{+k}, +rest} None{} +h1: K.none.some(Ro.Sent, Fa.Entries.are_there(x, Con{Ro.Entry.retire{k}, rest}), out, h1)

# The notes
# ---------

# main offers no part of another call
def Own(main: Bool, ns: List<&2, Ro.Note>) -> Type:
  match main:
    case True{}: Fa.Notes.are_own(L.Who.one{}, ns)
    case False{}: Unit

def own.fork(main: Bool, parent: Maybe<&2, U32>, -work: Ro.Table(Pa.Offer), +k: U32, +at: U32, +rest: List<&2, Ro.Note>, ok: {Ro.Parent.is_ok(main, parent, work) == True{} : Bool}, h: Own(main, rest)) -> Own(main, Con{Ro.Note.fork{parent, k, at}, rest}):
  match main parent ok h:
    case True{} None{} _ h1: h1
    case True{} Some{+p} no _: K.ff(Own(True{}, Con{Ro.Note.fork{Some{p}, k, at}, rest}), no)
    case False{} _ _ _: Unit{}

def own.ready(main: Bool, +k: U32, +at: U32, +rest: List<&2, Ro.Note>, h: Own(main, rest)) -> Own(main, Con{Ro.Note.ready{k, at}, rest}):
  match main h:
    case True{} h1: h1
    case False{} _: Unit{}

def own.none(main: Bool, +k: U32, +rest: List<&2, Ro.Note>, h: Own(main, rest)) -> Own(main, Con{Ro.Note.none{k}, rest}):
  match main h:
    case True{} h1: h1
    case False{} _: Unit{}

def own.drop(main: Bool, +k: U32, +rest: List<&2, Ro.Note>, h: Own(main, rest)) -> Own(main, Con{Ro.Note.drop{k}, rest}):
  match main h:
    case True{} h1: h1
    case False{} _: Unit{}

def own.nil(main: Bool) -> Own(main, Nil{}):
  match main:
    case True{}: Unit{}
    case False{}: Unit{}

def second(-A: Type, -P: Type, -Q: Type, h: A & P, f: P -> Q) -> A & Q:
  (a, p) = h
  (a, f(p))

# LEMMA: what holds after right notes, with that they are own
def notes(ns: List<&2, Ro.Note>, +r: Ro.Run, +main: Bool, t: Ro.Talk, -next: Ro.Talk -> Type, -G: Type, f: @+v: Ro.Talk -> next(v) -> G, h: Ro.Notes.are_right(ns, r, main, t, next)) -> G & Own(main, ns):
  match ns t h:
    case Nil{} +t1 h1: (f(t1)(h1), own.nil(main))
    case Con{Ro.Note.fork{+parent, +k, +at}, +rest} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rs, +asked} Tuple{+ok, Tuple{_, Tuple{+o, Tuple{_, Tuple{_, nx}}}}}:
      second(G, Own(main, rest), Own(main, Con{Ro.Note.fork{parent, k, at}, rest}), notes(rest, r, main, Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, k, Ro.Open{parent, o}), work, rs, asked}, next, G, f, nx), x => own.fork(main, parent, work, k, at, rest, ok, x))
    case Con{Ro.Note.ready{+k, +at}, +rest} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rs, +asked} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, nx}}}}}:
      second(G, Own(main, rest), Own(main, Con{Ro.Note.ready{k, at}, rest}), notes(rest, r, main, Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rs, asked}, next, G, f, nx), x => own.ready(main, k, at, rest, x))
    case Con{Ro.Note.none{+k}, +rest} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rs, +asked} Tuple{_, nx}:
      second(G, Own(main, rest), Own(main, Con{Ro.Note.none{k}, rest}), notes(rest, r, main, Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rs, asked}, next, G, f, nx), x => own.none(main, k, rest, x))
    case Con{Ro.Note.drop{+k}, +rest} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rs, +asked} Tuple{_, nx}:
      second(G, Own(main, rest), Own(main, Con{Ro.Note.drop{k}, rest}), notes(rest, r, main, Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rs, asked}, next, G, f, nx), x => own.drop(main, k, rest, x))

# The message
# -----------

def ask.of(+x: I.X, +a: Nat, +n: Nat, +q: T.Bytes(), h: Exact(I.read(x, a, n), n, q)) -> Fa.Last.is_there(x, Ro.Last.ask{Ro.Spot{a, n}}):
  match h:
    case Tuple{+e, +en}: (q, (e, en))

def last(l: Ro.Last, r: Ro.Run, -main: Bool, +x: I.X, t: Ro.Talk, -next: Ro.Talk -> Type, h: Ro.Last.is_right(~I.X, ~I.read, l, r, main, x, t, next)) -> Fa.Last.is_there(x, l):
  match l r t h:
    case Ro.Last.go{} _ _ _: Unit{}
    case Ro.Last.wait{_} _ _ _: Unit{}
    case Ro.Last.ask{Ro.Spot{+a, +n}} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{+q, Tuple{_, Tuple{+e, _}}}}: ask.of(x, a, n, q, exact.inv(I.read(x, a, n), n, q, e))

def leads(w: L.Who) -> Bool:
  match w:
    case L.Who.one{}: True{}
    case _: False{}

def own.who(w: L.Who, ns: List<&2, Ro.Note>, h: Own(leads(w), ns)) -> Fa.Notes.are_own(w, ns):
  match w h:
    case L.Who.one{} h1: h1
    case L.Who.two{} _: Unit{}
    case L.Who.out{} _: Unit{}

def ends.with(+w: L.Who, +y: I.X, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +l: Ro.Last, there: Fa.Entries.are_there(y, es), h: Fa.Last.is_there(y, l) & Own(leads(w), ns)) -> Fa.Tell.is_there(y, Ro.Tell{es, ns, l}) & Fa.Tell.is_own(w, Ro.Tell{es, ns, l}):
  (a, b) = h
  ((there, a), own.who(w, ns, b))

def sent.on(s: Ro.Sent, t: Ro.Talk, -next: Ro.Talk -> Type, -G: Type, f: @+v: Ro.Talk -> next(v) -> G, h: Ro.Sent.next(t, s, next)) -> G:
  match s t h:
    case Ro.Sent{+sent, +lent} Ro.Talk{+got, _, _, +wait, +open, +work, +rs, +asked} h1: f(Ro.Talk{got, sent, lent, wait, open, work, rs, asked})(h1)

def tell(+w: L.Who, m: Ro.Tell, +r: Ro.Run, +ns: B.Names, +y: I.X, +t: Ro.Talk, -next: Ro.Talk -> Type, h: Ro.Tell.is_right(~I.X, ~I.read, m, r, leads(w), ns, y, t, next)) -> Fa.Tell.is_there(y, m) & Fa.Tell.is_own(w, m):
  match m h:
    case Ro.Tell{+es, +nn, +l} Tuple{+s, Tuple{+e, h1}}:
      ends.with(w, y, es, nn, l, entries(es, ns, y, Some{Ro.Talk.sent(t)}, s, e),
        sent.on(s, t, u => Ro.Notes.are_right(nn, r, leads(w), u, v => Ro.Last.is_right(~I.X, ~I.read, l, r, leads(w), y, v, next)), Fa.Last.is_there(y, l) & Own(leads(w), nn),
          +u => h2 => notes(nn, r, leads(w), u, v => Ro.Last.is_right(~I.X, ~I.read, l, r, leads(w), y, v, next), Fa.Last.is_there(y, l), +v => h3 => last(l, r, leads(w), y, v, next, h3), h2), h1))

def outcome(o: Oc.Outcome, r: Ro.Run, -main: Bool, -due: Bool, t: Ro.Talk, h: Ro.End.is_right(o, r, main, due, t)) -> Fa.Outcome.is_fair(o):
  match o r t h:
    case Oc.Outcome.halt{_, _} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} _: Unit{}
    case Oc.Outcome.yield{_} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} no: no
    case Oc.Outcome.unsupported{} Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} no: no
    case Oc.Outcome.not_done{} _ _ _: Unit{}
    case Oc.Outcome.out_of_memory{} _ _ _: Unit{}
    case Oc.Outcome.out_of_stack{} _ _ _: Unit{}
    case Oc.Outcome.refused{} _ _ _: Unit{}
    case Oc.Outcome.no_result{} _ _ _: Unit{}
    case Oc.Outcome.trap{} _ _ _: Unit{}

# FACT
def right(+w: L.Who, m: Maybe<&2, H.Pulse<I.X>>, +r: Ro.Run, +due: Ro.Due, +ns: B.Names, +t: Ro.Talk, -next: I.X -> Ro.Talk -> Type, h: Ro.Pulse.is_right(~I.X, ~I.read, m, r, leads(w), due, ns, t, next)) -> Fa.Pulse.is_fair(w, m):
  match m h:
    case None{} no: no
    case Some{H.Pulse.end{_, +o}} h1: outcome(o, r, leads(w), Ro.Due.is_due(due), t, h1)
    case Some{H.Pulse.reply{+y, +bs}} Tuple{+m1, Tuple{+e, Tuple{_, h1}}}: (m1, (e, tell(w, m1, r, ns, y, t, next(y), h1)))
