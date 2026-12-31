# The talk after a row and after a message
# =======================================
#
# A row lends nothing and asks nothing. A right message gives the talk after it, that has what the message lent.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../partner.bend as Pa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../Model/host.bend as H
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../nest.bend as Ne
import ./whole.bend as W
import ./pair_parts.bend as Pp

# A row
# -----

def Same(-t: Ro.Talk, -u: Ro.Talk) -> Data:
  K.P2({Ro.Talk.lent(u) == Ro.Talk.lent(t) : List<&2, Ro.Spot>}, {W.asked(u) == W.asked(t) : List<&2, T.Bytes()>})

def same.then(-t: Ro.Talk, -u: Ro.Talk, -v: Ro.Talk, a: Same(t, u), b: Same(u, v)) -> Same(t, v):
  match a b:
    case Tuple{x, y} Tuple{z, w}:
      Tuple{Equal.trans(List<&2, Ro.Spot>, Ro.Talk.lent(v), Ro.Talk.lent(u), Ro.Talk.lent(t), z, x), Equal.trans(List<&2, T.Bytes()>, W.asked(v), W.asked(u), W.asked(t), w, y)}

def Kept(-t: Ro.Talk, h: Maybe<&2, Ro.Heard>) -> Data:
  match h:
    case Some{Ro.Heard{u, _}}:
      Same(t, u)
    case None{}:
      Unit

def submit.of(m: Maybe<&2, Pa.Offer>, -t: Ro.Talk, -f: Pa.Offer -> Ro.Heard, h: @o: Pa.Offer -> Kept(t, Some{f(o)})) -> Kept(t, Maybe.map(&2, Pa.Offer, Ro.Heard, f, m)):
  match m:
    case Some{o}:
      h(o)
    case None{}:
      Unit{}

def value.of(m: Maybe<&2, Fl.Val>, -t: Ro.Talk, -f: Fl.Val -> Ro.Heard, h: @o: Fl.Val -> Kept(t, Some{f(o)})) -> Kept(t, Maybe.map(&2, Fl.Val, Ro.Heard, f, m)):
  match m:
    case Some{o}:
      h(o)
    case None{}:
      Unit{}

def open.of(m: Maybe<&2, Ro.Open>, -t: Ro.Talk, -f: Ro.Open -> Ro.Heard, h: @o: Ro.Open -> Kept(t, Some{f(o)})) -> Kept(t, Maybe.map(&2, Ro.Open, Ro.Heard, f, m)):
  match m:
    case Some{o}:
      h(o)
    case None{}:
      Unit{}

def bind.of(m: Maybe<&2, Ro.Open>, -t: Ro.Talk, -f: Ro.Open -> Maybe<&2, Ro.Heard>, h: @o: Ro.Open -> Kept(t, f(o))) -> Kept(t, Maybe.bind(&2, Ro.Open, Ro.Heard, m, f)):
  match m:
    case Some{o}:
      h(o)
    case None{}:
      Unit{}

def pick.of(b: Bool, -t: Ro.Talk, -x: Ro.Heard, h: Kept(t, Some{x})) -> Kept(t, Bool.pick(Maybe<&2, Ro.Heard>, b, Some{x}, None{})):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def submit(t: Ro.Talk, +k: U32, l: Maybe<&2, Ro.Landed>) -> Kept(t, Ro.Talk.submit(t, k, l)):
  match t l:
    case Ro.Talk{+got0, +sent, +lent, +wait, +open, +work, +rest, +asked} Some{Ro.Landed{+got, +x}}:
      submit.of(Ro.Work.new(Ro.Table.get(~Pa.Offer, work, k), x), Ro.Talk{got0, sent, lent, wait, open, work, rest, asked}, (+o) => Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, k, o), rest, asked}, [Ro.Claim.real{o}]}, _ => Tuple{{==}, {==}})
    case Ro.Talk{_, _, _, _, _, _, _, _} None{}:
      Unit{}

def value(t: Ro.Talk, +k: U32, l: Maybe<&2, Ro.Landed>) -> Kept(t, Ro.Talk.value(t, k, l)):
  match t l:
    case Ro.Talk{+got0, +sent, +lent, +wait, +open, +work, +rest, +asked} Some{Ro.Landed{+got, +x}}:
      bind.of(Ro.Table.get(~Ro.Open, open, k), Ro.Talk{got0, sent, lent, wait, open, work, rest, asked}, o => Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, Ro.Item.value(x)),
        (+o) => value.of(Ro.Item.value(x), Ro.Talk{got0, sent, lent, wait, open, work, rest, asked}, v => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, _ => Tuple{{==}, {==}}))
    case Ro.Talk{_, _, _, _, _, _, _, _} None{}:
      Unit{}

def local(t: Ro.Talk, +k: U32) -> Kept(t, Ro.Talk.local(t, k)):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      open.of(Ro.Table.get(~Ro.Open, open, k), Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, _ => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, Nil{}}, _ => Tuple{{==}, {==}})

def cancel(t: Ro.Talk, +k: U32) -> Kept(t, Ro.Talk.cancel(t, k)):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      pick.of(Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, work, k)), Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked}, Nil{}}, Tuple{{==}, {==}})

def ready(t: Ro.Talk) -> Kept(t, Ro.Talk.ready(t)):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      pick.of(Ro.Wait.is_over(wait, open), Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, Nil{}}, Tuple{{==}, {==}})

def say(s: Ro.Say<T.Bytes()>, main: Bool, +ns: Bo.Names, t: Ro.Talk) -> Kept(t, Ro.Say.hear(s, main, ns, t)):
  match s main t:
    case Ro.Say.begin{_} True{} Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, _, _}:
      Unit{}
    case Ro.Say.begin{_} True{} Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, _, _}:
      Tuple{{==}, {==}}
    case Ro.Say.begin{_} True{} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, _, _}:
      Unit{}
    case Ro.Say.begin{_} True{} Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, _, _}:
      Unit{}
    case Ro.Say.begin{_} False{} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}
    case Ro.Say.response{_} True{} Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, _, _}:
      Unit{}
    case Ro.Say.response{_} True{} Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, _, _}:
      Unit{}
    case Ro.Say.response{_} True{} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, Con{_, _}, _}:
      Tuple{{==}, {==}}
    case Ro.Say.response{_} True{} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, Nil{}, _}:
      Unit{}
    case Ro.Say.response{_} True{} Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, _, _}:
      Unit{}
    case Ro.Say.response{_} False{} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}
    case Ro.Say.submit{+k, +h} False{} +u:
      submit(u, k, Ro.Handle.read(ns, Ro.Talk.got(u), h))
    case Ro.Say.submit{_, _} True{} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}
    case Ro.Say.cancel{+k} False{} +u:
      cancel(u, k)
    case Ro.Say.cancel{_} True{} Ro.Talk{_, _, _, _, _, _, _, _}:
      Unit{}
    case Ro.Say.local{+k} True{} +u:
      local(u, k)
    case Ro.Say.value{+k, +h} True{} +u:
      value(u, k, Ro.Handle.read(ns, Ro.Talk.got(u), h))
    case Ro.Say.evict{_} True{} Ro.Talk{_, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}
    case Ro.Say.welcome{_} True{} +u:
      Tuple{{==}, {==}}
    case Ro.Say.local{+k} False{} +u:
      local(u, k)
    case Ro.Say.value{+k, +h} False{} +u:
      value(u, k, Ro.Handle.read(ns, Ro.Talk.got(u), h))
    case Ro.Say.evict{_} False{} Ro.Talk{_, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}
    case Ro.Say.welcome{_} False{} +u:
      Tuple{{==}, {==}}

def also(-cs: List<&2, Ro.Claim>, h: Maybe<&2, Ro.Heard>, -t: Ro.Talk, -u: Ro.Talk, a: Same(t, u), k: Kept(u, h)) -> Kept(t, Ro.Heard.also(cs, h)):
  match h:
    case Some{Ro.Heard{+v, _}}:
      same.then(t, u, v, a, k)
    case None{}:
      Unit{}

def next(h: Maybe<&2, Ro.Heard>, -t: Ro.Talk, more: Ro.Talk -> Maybe<&2, Ro.Heard>, k: Kept(t, h), ih: @+u: Ro.Talk -> Kept(u, more(u))) -> Kept(t, Ro.Heard.next(h, more)):
  match h:
    case Some{Ro.Heard{+u, +cs}}:
      also(cs, more(u), t, u, k, ih(u))
    case None{}:
      Unit{}

def says(ss: List<&2, Ro.Say<T.Bytes()>>, +main: Bool, +ns: Bo.Names, +t: Ro.Talk) -> Kept(t, Ro.Says.hear(ss, main, ns, t)):
  match ss:
    case Nil{}:
      ready(t)
    case Con{+s, +rest}:
      next(Ro.Say.hear(s, main, ns, t), t, u => Ro.Says.hear(rest, main, ns, u), say(s, main, ns, t), +u => says(rest, main, ns, u))

# LAW: a row changes neither the memory that the role lent nor its requests
def heard(+ss: List<&2, Ro.Say<T.Bytes()>>, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, -u: Ro.Talk, -cs: List<&2, Ro.Claim>, e: {Ro.Says.hear(ss, main, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Same(t, u):
  %e : Kept(t, _)
  says(ss, main, ns, t)

# A message
# ---------

def Next(-N: (Ro.Talk -> Type), -lent: List<&2, Ro.Spot>) -> Type:
  Sigma<Ro.Talk, v => N(v) & {Ro.Talk.lent(v) == lent : List<&2, Ro.Spot>}>

def next.lent(-N: (Ro.Talk -> Type), -a: List<&2, Ro.Spot>, -b: List<&2, Ro.Spot>, e: {a == b : List<&2, Ro.Spot>}, h: Next(N, a)) -> Next(N, b):
  match h:
    case Tuple{v, Tuple{n, l}}:
      Tuple{v, Tuple{n, Equal.trans(List<&2, Ro.Spot>, Ro.Talk.lent(v), a, b, l, e)}}

def fork(+r: Ro.Run, +main: Bool, +p: Maybe<&2, U32>, +k: U32, +at: U32, u: Ro.Talk, -Q: (Ro.Talk -> Type), -G: Type, h: Ro.Told.fork(r, main, p, k, at, u, Q), f: @+v: Ro.Talk -> {Ro.Talk.lent(v) == Ro.Talk.lent(u) : List<&2, Ro.Spot>} -> Q(v) -> G) -> G:
  match u h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{_, Tuple{_, Tuple{+o, Tuple{_, Tuple{_, q}}}}}:
      f(Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, k, Ro.Open{p, o}), work, rest, asked})({==})(q)

def ready.told(+r: Ro.Run, +k: U32, +at: U32, u: Ro.Talk, -Q: (Ro.Talk -> Type), -G: Type, h: Ro.Told.ready(r, k, at, u, Q), f: @+v: Ro.Talk -> {Ro.Talk.lent(v) == Ro.Talk.lent(u) : List<&2, Ro.Spot>} -> Q(v) -> G) -> G:
  match u h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, q}}}}}:
      f(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked})({==})(q)

def none.told(+k: U32, u: Ro.Talk, -Q: (Ro.Talk -> Type), -G: Type, h: Ro.Told.none(k, u, Q), f: @+v: Ro.Talk -> {Ro.Talk.lent(v) == Ro.Talk.lent(u) : List<&2, Ro.Spot>} -> Q(v) -> G) -> G:
  match u h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{_, q}:
      f(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked})({==})(q)

def drop.told(+k: U32, u: Ro.Talk, -Q: (Ro.Talk -> Type), -G: Type, h: Ro.Told.drop(k, u, Q), f: @+v: Ro.Talk -> {Ro.Talk.lent(v) == Ro.Talk.lent(u) : List<&2, Ro.Spot>} -> Q(v) -> G) -> G:
  match u h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{_, q}:
      f(Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked})({==})(q)

def note(n: Ro.Note, +r: Ro.Run, +main: Bool, +u: Ro.Talk, -Q: (Ro.Talk -> Type), -G: Type, h: Ro.Note.is_right(n, r, main, u, Q), f: @+v: Ro.Talk -> {Ro.Talk.lent(v) == Ro.Talk.lent(u) : List<&2, Ro.Spot>} -> Q(v) -> G) -> G:
  match n:
    case Ro.Note.fork{+p, +k, +at}:
      fork(r, main, p, k, at, u, Q, G, h, f)
    case Ro.Note.ready{+k, +at}:
      ready.told(r, k, at, u, Q, G, h, f)
    case Ro.Note.none{+k}:
      none.told(k, u, Q, G, h, f)
    case Ro.Note.drop{+k}:
      drop.told(k, u, Q, G, h, f)

def notes(ns: List<&2, Ro.Note>, +r: Ro.Run, +main: Bool, +u: Ro.Talk, -Q: (Ro.Talk -> Type), h: Ro.Notes.are_right(ns, r, main, u, Q)) -> Next(Q, Ro.Talk.lent(u)):
  match ns:
    case Nil{}:
      Tuple{u, Tuple{h, {==}}}
    case Con{+n, +rest}:
      note(n, r, main, u, v => Ro.Notes.are_right(rest, r, main, v, Q), Next(Q, Ro.Talk.lent(u)), h, +v => e => q => next.lent(Q, Ro.Talk.lent(v), Ro.Talk.lent(u), e, notes(rest, r, main, v, Q, q)))

def ask(r: Ro.Run, -main: Bool, u: Ro.Talk, -bs: Maybe<&2, T.Bytes()>, -Q: (Ro.Talk -> Type), h: Ro.Told.ask(r, main, u, bs, Q)) -> Next(Q, Ro.Talk.lent(u)):
  match r u h:
    case Ro.Run{_, _, _, _} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{_, Tuple{+q, Tuple{_, Tuple{_, Tuple{_, n}}}}}:
      Tuple{Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, rest, List.append(&2, T.Bytes(), asked, [q])}, Tuple{n, {==}}}

def wait(+ts: List<&2, U32>, u: Ro.Talk, -Q: (Ro.Talk -> Type), h: Ro.Told.wait(ts, u, Q)) -> Next(Q, Ro.Talk.lent(u)):
  match u h:
    case Ro.Talk{+got, +sent, +lent, +wait0, +open, +work, +rest, +asked} Tuple{_, n}:
      Tuple{Ro.Talk{got, sent, lent, Ro.Wait.any{Ro.Waits.of(ts, open)}, open, work, rest, asked}, Tuple{n, {==}}}

def last(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, x: Ro.Last, +r: Ro.Run, +main: Bool, +y: X, +u: Ro.Talk, -Q: (Ro.Talk -> Type), h: Ro.Last.is_right(~X, ~read, x, r, main, y, u, Q)) -> Next(Q, Ro.Talk.lent(u)):
  match x:
    case Ro.Last.go{}:
      Tuple{u, Tuple{h, {==}}}
    case Ro.Last.ask{Ro.Spot{+a, +n}}:
      ask(r, main, u, Ro.Bytes.exact(read(y)(a)(n), n), Q, h)
    case Ro.Last.wait{+ts}:
      wait(ts, u, Q, h)

# the entries lend what the pair says that they lend
def sent.lent(m: Maybe<&2, Ro.Sent>, -lent: List<&2, Ro.Spot>) -> Data:
  match m:
    case Some{Ro.Sent{_, x}}:
      {x == lent : List<&2, Ro.Spot>}
    case None{}:
      Unit

def lends.next(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Maybe<&2, Ro.Blocks()>, es: List<&2, Ro.Entry>, +ns: Bo.Names, +y: X, +lent: List<&2, Ro.Spot>, -to: List<&2, Ro.Spot>, no: sent.lent(Ro.Entries.read(~X, ~read, es, ns, y, None{}), to),
  ih: @+s: Ro.Blocks() -> sent.lent(Ro.Entries.read(~X, ~read, es, ns, y, Some{Ro.Sent{s, lent}}), to)) -> sent.lent(Ro.Entries.read(~X, ~read, es, ns, y, Ro.Sent.with(lent, m)), to):
  match m:
    case Some{+s}:
      ih(s)
    case None{}:
      no

def lends.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, es: List<&2, Ro.Entry>, -ns: Bo.Names, -y: X, -to: List<&2, Ro.Spot>) -> sent.lent(Ro.Entries.read(~X, ~read, es, ns, y, None{}), to):
  match es:
    case Nil{}:
      Unit{}
    case Con{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _}:
      Unit{}
    case Con{Ro.Entry.retire{_}, _}:
      Unit{}

def lends(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, es: List<&2, Ro.Entry>, +ns: Bo.Names, +y: X, +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>) -> sent.lent(Ro.Entries.read(~X, ~read, es, ns, y, Some{Ro.Sent{sent, lent}}), Ne.Entries.lend(es, lent)):
  match es:
    case Nil{}:
      {==}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest}:
      lends.next(~X, ~read, Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(read(y)(a)(n), n)), rest, ns, y, Con{Ro.Spot{a, n}, lent}, Ne.Entries.lend(rest, Con{Ro.Spot{a, n}, lent}), lends.none(~X, ~read, rest, ns, y, Ne.Entries.lend(rest, Con{Ro.Spot{a, n}, lent})),
        +s => lends(~X, ~read, rest, ns, y, s, Con{Ro.Spot{a, n}, lent}))
    case Con{Ro.Entry.retire{+k}, +rest}:
      lends(~X, ~read, rest, ns, y, Ro.Table.del(~Bo.Item, sent, k), lent)

def sent.is(s: Ro.Sent, -lent: List<&2, Ro.Spot>, u: Ro.Talk, -Q: (Ro.Talk -> Type), e: sent.lent(Some{s}, lent), h: Ro.Sent.next(u, s, Q)) -> Next(Q, lent):
  match s u:
    case Ro.Sent{+sent, +x} Ro.Talk{+got, _, _, +wait, +open, +work, +rest, +asked}:
      Tuple{Ro.Talk{got, sent, x, wait, open, work, rest, asked}, Tuple{h, e}}

def told.sent(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +ns: Bo.Names, +y: X, +es: List<&2, Ro.Entry>, u: Ro.Talk, -Q: (Ro.Talk -> Type), h: Ro.Told.sent(~X, ~read, ns, y, es, u, Q)) -> Next(Q, Ne.Entries.lend(es, Ro.Talk.lent(u))):
  match u h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{+s, Tuple{e, n}}:
      sent.is(s, Ne.Entries.lend(es, lent), Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Q, (%e : sent.lent(_, Ne.Entries.lend(es, lent)); lends(~X, ~read, es, ns, y, sent, lent)), n)

def told.last(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +x: Ro.Last, +r: Ro.Run, +main: Bool, +y: X, -lent: List<&2, Ro.Spot>, -Q: (Ro.Talk -> Type), h: Next(v => Ro.Last.is_right(~X, ~read, x, r, main, y, v, Q), lent)) -> Next(Q, lent):
  match h:
    case Tuple{+v, Tuple{n, e}}:
      next.lent(Q, Ro.Talk.lent(v), lent, e, last(~X, ~read, x, r, main, y, v, Q, n))

def told.notes(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +r: Ro.Run, +main: Bool, +y: X, -lent: List<&2, Ro.Spot>, -Q: (Ro.Talk -> Type), h: Next(u => Ro.Notes.are_right(ns, r, main, u, v => Ro.Last.is_right(~X, ~read, x, r, main, y, v, Q)), lent)) -> Next(Q, lent):
  match h:
    case Tuple{+u, Tuple{n, e}}:
      told.last(~X, ~read, x, r, main, y, lent, Q, next.lent(v => Ro.Last.is_right(~X, ~read, x, r, main, y, v, Q), Ro.Talk.lent(u), lent, e, notes(ns, r, main, u, v => Ro.Last.is_right(~X, ~read, x, r, main, y, v, Q), n)))

# LAW: Heard of pair_parts.bend
def message(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +r: Ro.Run, +main: Bool, +ns: Bo.Names, m: Ro.Tell, +y: X, +u: Ro.Talk, -N: (Ro.Talk -> Type), h: Ro.Tell.is_right(~X, ~read, m, r, main, ns, y, u, N)) -> Next(N, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(u))):
  match m:
    case Ro.Tell{+es, +nt, +x}:
      told.notes(~X, ~read, nt, x, r, main, y, Ne.Entries.lend(es, Ro.Talk.lent(u)), N, told.sent(~X, ~read, ns, y, es, u, w => Ro.Notes.are_right(nt, r, main, w, v => Ro.Last.is_right(~X, ~read, x, r, main, y, v, N)), h))

def nothing(-x: Unit) -> Nat -> Nat -> Maybe<&2, T.Bytes()>:
  _ => _ => None{}

# a use, so that the book has the templates
def use(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +m: Ro.Tell, +u: Ro.Talk, -N: (Ro.Talk -> Type), h: Ro.Tell.is_right(~Unit, ~nothing, m, r, main, ns, Unit{}, u, N)) -> Next(N, Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(u))):
  message(~Unit, ~nothing, r, main, ns, m, Unit{}, u, N, h)

# A message with another end
# --------------------------

def Carry(-P: (Ro.Talk -> Type), -Q: (Ro.Talk -> Type)) -> Type:
  @+v: Ro.Talk -> P(v) -> Q(v)

def note.map(n: Ro.Note, +r: Ro.Run, +main: Bool, u: Ro.Talk, -P: (Ro.Talk -> Type), -Q: (Ro.Talk -> Type), k: Carry(P, Q), h: Ro.Note.is_right(n, r, main, u, P)) -> Ro.Note.is_right(n, r, main, u, Q):
  match n u h:
    case Ro.Note.fork{+p, +j, +at} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{a, Tuple{b, Tuple{+o, Tuple{c, Tuple{d, q}}}}}:
      Tuple{a, Tuple{b, Tuple{o, Tuple{c, Tuple{d, k(Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, j, Ro.Open{p, o}), work, rest, asked})(q)}}}}}
    case Ro.Note.ready{+j, +at} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{e, q}}}}}:
      Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{e, k(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, j), Ro.Table.del(~Pa.Offer, work, j), rest, asked})(q)}}}}}
    case Ro.Note.none{+j} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{a, q}:
      Tuple{a, k(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, j), Ro.Table.del(~Pa.Offer, work, j), rest, asked})(q)}
    case Ro.Note.drop{+j} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{a, q}:
      Tuple{a, k(Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, j), work, rest, asked})(q)}

def notes.map(ns: List<&2, Ro.Note>, +r: Ro.Run, +main: Bool, +u: Ro.Talk, -P: (Ro.Talk -> Type), -Q: (Ro.Talk -> Type), k: Carry(P, Q), h: Ro.Notes.are_right(ns, r, main, u, P)) -> Ro.Notes.are_right(ns, r, main, u, Q):
  match ns:
    case Nil{}:
      k(u)(h)
    case Con{+n, +rest}:
      note.map(n, r, main, u, v => Ro.Notes.are_right(rest, r, main, v, P), v => Ro.Notes.are_right(rest, r, main, v, Q), +v => q => notes.map(rest, r, main, v, P, Q, k, q), h)

def ask.map(r: Ro.Run, -main: Bool, u: Ro.Talk, -bs: Maybe<&2, T.Bytes()>, -P: (Ro.Talk -> Type), -Q: (Ro.Talk -> Type), k: Carry(P, Q), h: Ro.Told.ask(r, main, u, bs, P)) -> Ro.Told.ask(r, main, u, bs, Q):
  match r u h:
    case Ro.Run{_, _, _, _} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{a, Tuple{+q, Tuple{b, Tuple{c, Tuple{d, n}}}}}:
      Tuple{a, Tuple{q, Tuple{b, Tuple{c, Tuple{d, k(Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, rest, List.append(&2, T.Bytes(), asked, [q])})(n)}}}}}

def wait.map(+ts: List<&2, U32>, u: Ro.Talk, -P: (Ro.Talk -> Type), -Q: (Ro.Talk -> Type), k: Carry(P, Q), h: Ro.Told.wait(ts, u, P)) -> Ro.Told.wait(ts, u, Q):
  match u h:
    case Ro.Talk{+got, +sent, +lent, +wait0, +open, +work, +rest, +asked} Tuple{a, n}:
      Tuple{a, k(Ro.Talk{got, sent, lent, Ro.Wait.any{Ro.Waits.of(ts, open)}, open, work, rest, asked})(n)}

def last.map(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, x: Ro.Last, +r: Ro.Run, +main: Bool, +y: X, +u: Ro.Talk, -P: (Ro.Talk -> Type), -Q: (Ro.Talk -> Type), k: Carry(P, Q), h: Ro.Last.is_right(~X, ~read, x, r, main, y, u, P)) -> Ro.Last.is_right(~X, ~read, x, r, main, y, u, Q):
  match x:
    case Ro.Last.go{}:
      k(u)(h)
    case Ro.Last.ask{Ro.Spot{+a, +n}}:
      ask.map(r, main, u, Ro.Bytes.exact(read(y)(a)(n), n), P, Q, k, h)
    case Ro.Last.wait{+ts}:
      wait.map(ts, u, P, Q, k, h)

def sent.map(s: Ro.Sent, u: Ro.Talk, -P: (Ro.Talk -> Type), -Q: (Ro.Talk -> Type), k: Carry(P, Q), h: Ro.Sent.next(u, s, P)) -> Ro.Sent.next(u, s, Q):
  match s u:
    case Ro.Sent{+sent, +x} Ro.Talk{+got, _, _, +wait, +open, +work, +rest, +asked}:
      k(Ro.Talk{got, sent, x, wait, open, work, rest, asked})(h)

# LAW: a right message is right for each end that follows from its end
def tell.map(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +y: X, +u: Ro.Talk, -P: (Ro.Talk -> Type), -Q: (Ro.Talk -> Type), k: Carry(P, Q), h: Ro.Tell.is_right(~X, ~read, m, r, main, ns, y, u, P)) ->
  Ro.Tell.is_right(~X, ~read, m, r, main, ns, y, u, Q):
  match m h:
    case Ro.Tell{+es, +nt, +x} Tuple{+s, Tuple{e, n}}:
      Tuple{s, Tuple{e, sent.map(s, u, w => Ro.Notes.are_right(nt, r, main, w, v => Ro.Last.is_right(~X, ~read, x, r, main, y, v, P)), w => Ro.Notes.are_right(nt, r, main, w, v => Ro.Last.is_right(~X, ~read, x, r, main, y, v, Q)),
        +w => q => notes.map(nt, r, main, w, v => Ro.Last.is_right(~X, ~read, x, r, main, y, v, P), v => Ro.Last.is_right(~X, ~read, x, r, main, y, v, Q), +v => p => last.map(~X, ~read, x, r, main, y, v, P, Q, k, p), q), n)}}

def pulse.reply(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +y: X, +bs: T.Bytes(), +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +u: Ro.Talk, -P: (X -> Ro.Talk -> Type), -Q: (X -> Ro.Talk -> Type), k: Carry(P(y), Q(y)), h: Ro.Pulse.is_right(~X, ~read, Some{H.Pulse.reply{y, bs}}, r, main, due, ns, u, P)) ->
  Ro.Pulse.is_right(~X, ~read, Some{H.Pulse.reply{y, bs}}, r, main, due, ns, u, Q):
  match h:
    case Tuple{+w, Tuple{a, Tuple{b, t}}}:
      Tuple{w, Tuple{a, Tuple{b, tell.map(~X, ~read, w, r, main, ns, y, u, P(y), Q(y), k, t)}}}

def pulse.map(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, p: Maybe<&2, H.Pulse<X>>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +u: Ro.Talk, -P: (X -> Ro.Talk -> Type), -Q: (X -> Ro.Talk -> Type), k: @+y: X -> Carry(P(y), Q(y)), h: Ro.Pulse.is_right(~X, ~read, p, r, main, due, ns, u, P)) ->
  Ro.Pulse.is_right(~X, ~read, p, r, main, due, ns, u, Q):
  match p:
    case None{}:
      h
    case Some{H.Pulse.end{_, _}}:
      h
    case Some{H.Pulse.reply{+y, +bs}}:
      pulse.reply(~X, ~read, y, bs, r, main, due, ns, u, P, Q, k(y), h)

def use.map(p: Maybe<&2, H.Pulse<Unit>>, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: Bo.Names, +u: Ro.Talk, -P: (Unit -> Ro.Talk -> Type), -Q: (Unit -> Ro.Talk -> Type), k: @+y: Unit -> Carry(P(y), Q(y)), h: Ro.Pulse.is_right(~Unit, ~nothing, p, r, main, due, ns, u, P)) -> Ro.Pulse.is_right(~Unit, ~nothing, p, r, main, due, ns, u, Q):
  pulse.map(~Unit, ~nothing, p, r, main, due, ns, u, P, Q, k, h)

# A main that has nothing more to do
# ----------------------------------

def Over(-t: Ro.Talk) -> Data:
  {Ro.Talk.is_over(t) == True{} : Bool}

def Overs(h: Maybe<&2, Ro.Heard>) -> Data:
  match h:
    case Some{Ro.Heard{u, _}}:
      Over(u)
    case None{}:
      Unit

def over.open(m: Maybe<&2, Ro.Open>, -f: Ro.Open -> Ro.Heard, h: @o: Ro.Open -> Overs(Some{f(o)})) -> Overs(Maybe.map(&2, Ro.Open, Ro.Heard, f, m)):
  match m:
    case Some{o}:
      h(o)
    case None{}:
      Unit{}

def over.bind(m: Maybe<&2, Ro.Open>, -f: Ro.Open -> Maybe<&2, Ro.Heard>, h: @o: Ro.Open -> Overs(f(o))) -> Overs(Maybe.bind(&2, Ro.Open, Ro.Heard, m, f)):
  match m:
    case Some{o}:
      h(o)
    case None{}:
      Unit{}

def over.map(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Ro.Heard, h: @o: Fl.Val -> Overs(Some{f(o)})) -> Overs(Maybe.map(&2, Fl.Val, Ro.Heard, f, m)):
  match m:
    case Some{o}:
      h(o)
    case None{}:
      Unit{}

def over.value(l: Maybe<&2, Ro.Landed>, +k: U32, -got0: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +asked: List<&2, T.Bytes()>) -> Overs(Ro.Talk.value(Ro.Talk{got0, sent, lent, Ro.Wait.response{}, open, work, Nil{}, asked}, k, l)):
  match l:
    case Some{Ro.Landed{+got, +x}}:
      over.bind(Ro.Table.get(~Ro.Open, open, k), o => Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.response{}, Ro.Table.del(~Ro.Open, open, k), work, Nil{}, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, Ro.Item.value(x)),
        (+o) => over.map(Ro.Item.value(x), v => Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.response{}, Ro.Table.del(~Ro.Open, open, k), work, Nil{}, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, _ => {==}))
    case None{}:
      Unit{}

def over.say(s: Ro.Say<T.Bytes()>, +ns: Bo.Names, t: Ro.Talk, h: Over(t)) -> Overs(Ro.Say.hear(s, True{}, ns, t)):
  match s t h:
    case +s0 Ro.Talk{+got, +sent, +lent, Ro.Wait.none{}, +open, +work, Nil{}, +asked} no:
      K.ff(Overs(Ro.Say.hear(s0, True{}, ns, Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, Nil{}, asked})), no)
    case +s0 Ro.Talk{+got, +sent, +lent, Ro.Wait.none{}, +open, +work, Con{+r1, +r2}, +asked} no:
      K.ff(Overs(Ro.Say.hear(s0, True{}, ns, Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, Con{r1, r2}, asked})), no)
    case +s0 Ro.Talk{+got, +sent, +lent, Ro.Wait.begin{}, +open, +work, Nil{}, +asked} no:
      K.ff(Overs(Ro.Say.hear(s0, True{}, ns, Ro.Talk{got, sent, lent, Ro.Wait.begin{}, open, work, Nil{}, asked})), no)
    case +s0 Ro.Talk{+got, +sent, +lent, Ro.Wait.begin{}, +open, +work, Con{+r1, +r2}, +asked} no:
      K.ff(Overs(Ro.Say.hear(s0, True{}, ns, Ro.Talk{got, sent, lent, Ro.Wait.begin{}, open, work, Con{r1, r2}, asked})), no)
    case +s0 Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Con{+r1, +r2}, +asked} no:
      K.ff(Overs(Ro.Say.hear(s0, True{}, ns, Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, Con{r1, r2}, asked})), no)
    case +s0 Ro.Talk{+got, +sent, +lent, Ro.Wait.any{+ts}, +open, +work, Nil{}, +asked} no:
      K.ff(Overs(Ro.Say.hear(s0, True{}, ns, Ro.Talk{got, sent, lent, Ro.Wait.any{ts}, open, work, Nil{}, asked})), no)
    case +s0 Ro.Talk{+got, +sent, +lent, Ro.Wait.any{+ts}, +open, +work, Con{+r1, +r2}, +asked} no:
      K.ff(Overs(Ro.Say.hear(s0, True{}, ns, Ro.Talk{got, sent, lent, Ro.Wait.any{ts}, open, work, Con{r1, r2}, asked})), no)
    case Ro.Say.begin{_} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Nil{}, +asked} _:
      Unit{}
    case Ro.Say.response{_} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Nil{}, +asked} _:
      Unit{}
    case Ro.Say.submit{_, _} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Nil{}, +asked} _:
      Unit{}
    case Ro.Say.cancel{_} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Nil{}, +asked} _:
      Unit{}
    case Ro.Say.evict{_} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Nil{}, +asked} _:
      {==}
    case Ro.Say.welcome{_} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Nil{}, +asked} _:
      {==}
    case Ro.Say.local{+k} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Nil{}, +asked} _:
      over.open(Ro.Table.get(~Ro.Open, open, k), _ => Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.response{}, Ro.Table.del(~Ro.Open, open, k), work, Nil{}, asked}, Nil{}}, _ => {==})
    case Ro.Say.value{+k, +hd} Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Nil{}, +asked} _:
      over.value(Ro.Handle.read(ns, got, hd), k, got, sent, lent, open, work, asked)

def over.ready(t: Ro.Talk, h: Over(t)) -> {Ro.Talk.ready(t) == None{} : Maybe<&2, Ro.Heard>}:
  match t h:
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.none{}, +open, +work, Nil{}, +asked} no:
      K.ff({Ro.Talk.ready(Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, Nil{}, asked}) == None{} : Maybe<&2, Ro.Heard>}, no)
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.none{}, +open, +work, Con{+r1, +r2}, +asked} no:
      K.ff({Ro.Talk.ready(Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, Con{r1, r2}, asked}) == None{} : Maybe<&2, Ro.Heard>}, no)
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.begin{}, +open, +work, Nil{}, +asked} no:
      K.ff({Ro.Talk.ready(Ro.Talk{got, sent, lent, Ro.Wait.begin{}, open, work, Nil{}, asked}) == None{} : Maybe<&2, Ro.Heard>}, no)
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.begin{}, +open, +work, Con{+r1, +r2}, +asked} no:
      K.ff({Ro.Talk.ready(Ro.Talk{got, sent, lent, Ro.Wait.begin{}, open, work, Con{r1, r2}, asked}) == None{} : Maybe<&2, Ro.Heard>}, no)
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Nil{}, +asked} _:
      {==}
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, Con{+r1, +r2}, +asked} no:
      K.ff({Ro.Talk.ready(Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, Con{r1, r2}, asked}) == None{} : Maybe<&2, Ro.Heard>}, no)
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.any{+ts}, +open, +work, Nil{}, +asked} no:
      K.ff({Ro.Talk.ready(Ro.Talk{got, sent, lent, Ro.Wait.any{ts}, open, work, Nil{}, asked}) == None{} : Maybe<&2, Ro.Heard>}, no)
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.any{+ts}, +open, +work, Con{+r1, +r2}, +asked} no:
      K.ff({Ro.Talk.ready(Ro.Talk{got, sent, lent, Ro.Wait.any{ts}, open, work, Con{r1, r2}, asked}) == None{} : Maybe<&2, Ro.Heard>}, no)

def over.also(h: Maybe<&2, Ro.Heard>, more: Ro.Talk -> Maybe<&2, Ro.Heard>, a: Overs(h), ih: @+u: Ro.Talk -> Over(u) -> {more(u) == None{} : Maybe<&2, Ro.Heard>}) -> {Ro.Heard.next(h, more) == None{} : Maybe<&2, Ro.Heard>}:
  match h:
    case Some{Ro.Heard{+u, +cs}}:
      %Equal.sym(Maybe<&2, Ro.Heard>, more(u), None{}, ih(u)(a)) : {Ro.Heard.also(cs, _) == None{} : Maybe<&2, Ro.Heard>}
      {==}
    case None{}:
      {==}

# LAW: such a main hears no row
def over.none(ss: List<&2, Ro.Say<T.Bytes()>>, +ns: Bo.Names, +t: Ro.Talk, +h: Over(t)) -> {Ro.Says.hear(ss, True{}, ns, t) == None{} : Maybe<&2, Ro.Heard>}:
  match ss:
    case Nil{}:
      over.ready(t, h)
    case Con{+s, +rest}:
      over.also(Ro.Say.hear(s, True{}, ns, t), u => Ro.Says.hear(rest, True{}, ns, u), over.say(s, ns, t, h), +u => g => over.none(rest, ns, u, g))
