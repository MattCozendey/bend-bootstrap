# A message to the outside in the making
# ======================================
#
# The link keeps the commands for the outside with the last one first. Each one gives entries and at most one note, and these stand after those of the commands before it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./blocks.bend as Bl
import ./talks.bend as Ta
import ./notes.bend as Nn
import ./entries.bend as Et

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What the commands say
# ---------------------

def Said.es(x: L.Said) -> List<&2, Ro.Entry>:
  match x:
    case L.Said{es, _}:
      es

def Said.ns(x: L.Said) -> List<&2, Ro.Note>:
  match x:
    case L.Said{_, ns}:
      ns

def one.es(p: L.Put) -> List<&2, Ro.Entry>:
  Said.es(L.Put.tell(p, L.Said{Nil{}, Nil{}}))

def one.ns(p: L.Put) -> List<&2, Ro.Note>:
  Said.ns(L.Put.tell(p, L.Said{Nil{}, Nil{}}))

def entries(rev: List<&2, L.Put>) -> List<&2, Ro.Entry>:
  Said.es(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}))

def notes(rev: List<&2, L.Put>) -> List<&2, Ro.Note>:
  Said.ns(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}))

def said.eta(x: L.Said) -> {L.Said{Said.es(x), Said.ns(x)} == x : L.Said}:
  match x:
    case L.Said{_, _}:
      {==}

def slices.app(ss: Bl.Slices(), -es: List<&2, Ro.Entry>) -> {L.Slices.entries(ss, es) == Et.ent.app(L.Slices.entries(ss, Nil{}), es) : List<&2, Ro.Entry>}:
  match ss:
    case Nil{}:
      {==}
    case Con{Ro.Slice{+k, +kids, L.Body{+n, +size}}, r}:
      Equal.cong(List<&2, Ro.Entry>, List<&2, Ro.Entry>, z => Con{Ro.Entry.block{Ro.Spot{U32.to_nat(n), size}, k, kids}, z}, L.Slices.entries(r, es), Et.ent.app(L.Slices.entries(r, Nil{}), es), slices.app(r, es))

def retire.app(ks: L.Us(), -es: List<&2, Ro.Entry>) -> {L.Us.retire(ks, es) == Et.ent.app(L.Us.retire(ks, Nil{}), es) : List<&2, Ro.Entry>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, r}:
      Equal.cong(List<&2, Ro.Entry>, List<&2, Ro.Entry>, z => Con{Ro.Entry.retire{k}, z}, L.Us.retire(r, es), Et.ent.app(L.Us.retire(r, Nil{}), es), retire.app(r, es))

def one.app(p: L.Put, -es: List<&2, Ro.Entry>, -ns: List<&2, Ro.Note>) -> {L.Put.tell(p, L.Said{es, ns}) == L.Said{Et.ent.app(one.es(p), es), Nn.app(one.ns(p), ns)} : L.Said}:
  match p:
    case L.Put.say{_}:
      {==}
    case L.Put.call{+q, +c, +cell, +ss}:
      Equal.cong(List<&2, Ro.Entry>, L.Said, z => L.Said{z, Con{Ro.Note.fork{q, c, cell}, ns}}, L.Slices.entries(ss, es), Et.ent.app(L.Slices.entries(ss, Nil{}), es), slices.app(ss, es))
    case L.Put.stop{_}:
      {==}
    case L.Put.value{+t, +cell, +ss}:
      Equal.cong(List<&2, Ro.Entry>, L.Said, z => L.Said{z, Con{Ro.Note.ready{t, cell}, ns}}, L.Slices.entries(ss, es), Et.ent.app(L.Slices.entries(ss, Nil{}), es), slices.app(ss, es))
    case L.Put.local{_}:
      {==}
    case L.Put.evict{+ks}:
      Equal.cong(List<&2, Ro.Entry>, L.Said, z => L.Said{z, ns}, L.Us.retire(ks, es), Et.ent.app(L.Us.retire(ks, Nil{}), es), retire.app(ks, es))

def assoc(-A: Data, xs: List<&2, A>, -ys: List<&2, A>, -zs: List<&2, A>) -> {List.append(&2, A, xs, List.append(&2, A, ys, zs)) == List.append(&2, A, List.append(&2, A, xs, ys), zs) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, r}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, r, List.append(&2, A, ys, zs)), List.append(&2, A, List.append(&2, A, r, ys), zs), assoc(A, r, ys, zs))

def con.said(+p: L.Put, +r: List<&2, L.Put>, ih: @-es: List<&2, Ro.Entry> -> @-ns: List<&2, Ro.Note> -> {L.Puts.tell(r, L.Said{es, ns}) == L.Said{Et.ent.app(entries(r), es), Nn.app(notes(r), ns)} : L.Said}) -> {L.Puts.tell(Con{p, r}, L.Said{Nil{}, Nil{}}) == L.Said{Et.ent.app(entries(r), one.es(p)), Nn.app(notes(r), one.ns(p))} : L.Said}:
  %said.eta(L.Put.tell(p, L.Said{Nil{}, Nil{}})) : {L.Puts.tell(r, _) == L.Said{Et.ent.app(entries(r), one.es(p)), Nn.app(notes(r), one.ns(p))} : L.Said}
  ih(one.es(p))(one.ns(p))

def tells.app(ps: List<&2, L.Put>, -es: List<&2, Ro.Entry>, -ns: List<&2, Ro.Note>) -> {L.Puts.tell(ps, L.Said{es, ns}) == L.Said{Et.ent.app(entries(ps), es), Nn.app(notes(ps), ns)} : L.Said}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      %Equal.sym(L.Said, L.Puts.tell(Con{p, r}, L.Said{Nil{}, Nil{}}), L.Said{Et.ent.app(entries(r), one.es(p)), Nn.app(notes(r), one.ns(p))}, con.said(p, r, xs => ys => tells.app(r, xs, ys))) :
        {L.Puts.tell(r, L.Put.tell(p, L.Said{es, ns})) == L.Said{Et.ent.app(Said.es(_), es), Nn.app(Said.ns(_), ns)} : L.Said}
      %Equal.sym(L.Said, L.Put.tell(p, L.Said{es, ns}), L.Said{Et.ent.app(one.es(p), es), Nn.app(one.ns(p), ns)}, one.app(p, es, ns)) : {L.Puts.tell(r, _) == L.Said{Et.ent.app(Et.ent.app(entries(r), one.es(p)), es), Nn.app(Nn.app(notes(r), one.ns(p)), ns)} : L.Said}
      %assoc(Ro.Entry, entries(r), one.es(p), es) : {L.Puts.tell(r, L.Said{Et.ent.app(one.es(p), es), Nn.app(one.ns(p), ns)}) == L.Said{_, Nn.app(Nn.app(notes(r), one.ns(p)), ns)} : L.Said}
      %assoc(Ro.Note, notes(r), one.ns(p), ns) : {L.Puts.tell(r, L.Said{Et.ent.app(one.es(p), es), Nn.app(one.ns(p), ns)}) == L.Said{Et.ent.app(entries(r), Et.ent.app(one.es(p), es)), _} : L.Said}
      tells.app(r, Et.ent.app(one.es(p), es), Nn.app(one.ns(p), ns))

# LAW: one command more
def put.entries(+p: L.Put, +r: List<&2, L.Put>) -> {entries(Con{p, r}) == Et.ent.app(entries(r), one.es(p)) : List<&2, Ro.Entry>}:
  Equal.cong(L.Said, List<&2, Ro.Entry>, z => Said.es(z), L.Puts.tell(Con{p, r}, L.Said{Nil{}, Nil{}}), L.Said{Et.ent.app(entries(r), one.es(p)), Nn.app(notes(r), one.ns(p))}, con.said(p, r, xs => ys => tells.app(r, xs, ys)))

def put.notes(+p: L.Put, +r: List<&2, L.Put>) -> {notes(Con{p, r}) == Nn.app(notes(r), one.ns(p)) : List<&2, Ro.Note>}:
  Equal.cong(L.Said, List<&2, Ro.Note>, z => Said.ns(z), L.Puts.tell(Con{p, r}, L.Said{Nil{}, Nil{}}), L.Said{Et.ent.app(entries(r), one.es(p)), Nn.app(notes(r), one.ns(p))}, con.said(p, r, xs => ys => tells.app(r, xs, ys)))

# What a command does to the talk
# -------------------------------

type Do is Data:
  # a call goes outside
  Do.fork{c: U32, p: Maybe<&2, U32>, o: Pa.Offer}
  # an answer goes outside
  Do.stop{j: U32}
  # nobody needs the call any more
  Do.drop{c: U32}
  # blocks came, or went
  Do.have{s: Ro.Sent}

def act(x: Do, u: Ro.Talk) -> Ro.Talk:
  match x u:
    case Do.fork{+c, p, o} Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, c, Ro.Open{p, o}), work, rest, asked}
    case Do.stop{+j} Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, j), Ro.Table.del(~Pa.Offer, work, j), rest, asked}
    case Do.drop{+c} Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, c), work, rest, asked}
    case Do.have{s} v:
      Nn.under(v, s)

def do4(x: Do, q: Ta.Four, +k: U32) -> Ta.Four:
  match x q:
    case Do.fork{c, p, o} Ta.Four{g, s, e, w}:
      Ta.Four{g, s, Tb.pick(Ro.Open, U32.is_eq(c, k), Some{Ro.Open{p, o}}, e), w}
    case Do.stop{+j} Ta.Four{g, s, e, w}:
      Ta.Four{g, s, Op.left(e, j), Tb.pick(Pa.Offer, U32.is_eq(j, k), None{}, w)}
    case Do.drop{c} Ta.Four{g, s, e, w}:
      Ta.Four{g, s, Tb.pick(Ro.Open, U32.is_eq(c, k), None{}, e), w}
    case Do.have{s1} Ta.Four{g, _, e, w}:
      Ta.Four{g, Ro.Table.get(~Bo.Item, Nn.Sent.of(s1), k), e, w}

def act.stop(u: Ro.Talk, +c: U32, +k: U32, h: W.Once(u)) -> {Ta.talk4(act(Do.stop{c}, u), k) == do4(Do.stop{c}, Ta.talk4(u, k), k) : Ta.Four}:
  match u h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{_, Tuple{_, Tuple{+x, _}}}:
      Ta.four.eq(Ro.Table.get(~Bo.Item, got, k), Ro.Table.get(~Bo.Item, got, k), Ro.Table.get(~Bo.Item, sent, k), Ro.Table.get(~Bo.Item, sent, k), Ro.Table.get(~Ro.Open, Ro.Opens.without(open, c), k), Op.left(Ro.Table.get(~Ro.Open, open, k), c), Ro.Table.get(~Pa.Offer, Ro.Table.del(~Pa.Offer, work, c), k), Tb.pick(Pa.Offer, U32.is_eq(c, k), None{}, Ro.Table.get(~Pa.Offer, work, k)),
        {==}, {==}, Op.without(open, c, k, x), Tb.table.del(~Pa.Offer, work, c, k))

def act.stop.once(u: Ro.Talk, +c: U32, h: W.Once(u)) -> W.Once(act(Do.stop{c}, u)):
  match u h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{a, Tuple{b, Tuple{x, e}}}:
      Tuple{a, Tuple{b, Tuple{Op.once.without(open, c, x), Op.once.del(~Pa.Offer, work, c, e)}}}

def act.tab(x: Do, u: Ro.Talk, +k: U32, h: W.Once(u)) -> {Ta.talk4(act(x, u), k) == do4(x, Ta.talk4(u, k), k) : Ta.Four}:
  match x u h:
    case Do.fork{+c, +p, +o} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} _:
      Equal.cong(Maybe<&2, Ro.Open>, Ta.Four, z => Ta.Four{Ro.Table.get(~Bo.Item, got, k), Ro.Table.get(~Bo.Item, sent, k), z, Ro.Table.get(~Pa.Offer, work, k)}, Ro.Table.get(~Ro.Open, Ro.Table.put(~Ro.Open, open, c, Ro.Open{p, o}), k), Tb.pick(Ro.Open, U32.is_eq(c, k), Some{Ro.Open{p, o}}, Ro.Table.get(~Ro.Open, open, k)), Tb.table.put(~Ro.Open, open, c, Ro.Open{p, o}, k))
    case Do.stop{+j} +u +h:
      act.stop(u, j, k, h)
    case Do.drop{+c} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} _:
      Equal.cong(Maybe<&2, Ro.Open>, Ta.Four, z => Ta.Four{Ro.Table.get(~Bo.Item, got, k), Ro.Table.get(~Bo.Item, sent, k), z, Ro.Table.get(~Pa.Offer, work, k)}, Ro.Table.get(~Ro.Open, Ro.Table.del(~Ro.Open, open, c), k), Tb.pick(Ro.Open, U32.is_eq(c, k), None{}, Ro.Table.get(~Ro.Open, open, k)), Tb.table.del(~Ro.Open, open, c, k))
    case Do.have{Ro.Sent{_, _}} Ro.Talk{_, _, _, _, _, _, _, _} _:
      {==}

# the new blocks have their keys once
def Once.new(x: Do) -> Data:
  match x:
    case Do.have{s}:
      Op.Once(~Bo.Item, Nn.Sent.of(s))
    case _:
      Unit

def act.once(x: Do, u: Ro.Talk, h: W.Once(u), hs: Once.new(x)) -> W.Once(act(x, u)):
  match x u h hs:
    case Do.fork{+c, +p, +o} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{a, Tuple{b, Tuple{d, e}}} _:
      Tuple{a, Tuple{b, Tuple{Op.once.put(~Ro.Open, open, c, Ro.Open{p, o}, d), e}}}
    case Do.stop{+j} +u +h _:
      act.stop.once(u, j, h)
    case Do.drop{+c} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{a, Tuple{b, Tuple{d, e}}} _:
      Tuple{a, Tuple{b, Tuple{Op.once.del(~Ro.Open, open, c, d), e}}}
    case Do.have{Ro.Sent{_, _}} Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, Tuple{_, r}} s:
      Tuple{a, Tuple{s, r}}

# The talk with the outside
# -------------------------

def Talks(-l: L.Link, -d: I.Items(), -u: Ro.Talk) -> Data:
  K.P2(Ev.Every(k => {Ta.talk4(u, k) == Ta.out4(d, l, k) : Ta.Four}), W.Once(u))

def Makes(x: Do, -d: I.Items(), -l: L.Link, -m: L.Link) -> Data:
  Ev.Every(k => {Ta.out4(d, m, k) == do4(x, Ta.out4(d, l, k), k) : Ta.Four})

type Ac is Data:
  Ac{d: I.Items(), l: L.Link, m: L.Link, u: Ro.Talk, x: Do}

def act.know(q: Ac) -> Data:
  match q:
    case Ac{d, l, m, u, x}:
      K.P2(Talks(l, d, u), Makes(x, d, l, m))

def act.goal(q: Ac, +k: U32) -> Data:
  match q:
    case Ac{d, _, m, u, x}:
      {Ta.talk4(act(x, u), k) == Ta.out4(d, m, k) : Ta.Four}

def act.each(+q: Ac, +h: act.know(q), +k: U32) -> act.goal(q, k):
  match q h:
    case Ac{+d, +l, +m, +u, +x} Tuple{Tuple{+a, +o}, +e}:
      Equal.trans(Ta.Four, Ta.talk4(act(x, u), k), do4(x, Ta.talk4(u, k), k), Ta.out4(d, m, k), act.tab(x, u, k, o),
        Equal.trans(Ta.Four, do4(x, Ta.talk4(u, k), k), do4(x, Ta.out4(d, l, k), k), Ta.out4(d, m, k), Equal.cong(Ta.Four, Ta.Four, z => do4(x, z, k), Ta.talk4(u, k), Ta.out4(d, l, k), Ev.out(i => {Ta.talk4(u, i) == Ta.out4(d, l, i) : Ta.Four}, a, k)),
          Equal.sym(Ta.Four, Ta.out4(d, m, k), do4(x, Ta.out4(d, l, k), k), Ev.out(i => {Ta.out4(d, m, i) == do4(x, Ta.out4(d, l, i), i) : Ta.Four}, e, k))))

def talks.once(-l: L.Link, -d: I.Items(), -u: Ro.Talk, h: Talks(l, d, u)) -> W.Once(u):
  match h:
    case Tuple{_, o}:
      o

def talks.at(-l: L.Link, -d: I.Items(), -u: Ro.Talk, h: Talks(l, d, u), +k: U32) -> {Ta.talk4(u, k) == Ta.out4(d, l, k) : Ta.Four}:
  match h:
    case Tuple{+a, _}:
      Ev.out(i => {Ta.talk4(u, i) == Ta.out4(d, l, i) : Ta.Four}, a, k)

# LAW: the talk after a command
def talks(+d: I.Items(), +l: L.Link, +m: L.Link, +u: Ro.Talk, +x: Do, +h: Talks(l, d, u), +e: Makes(x, d, l, m), hs: Once.new(x)) -> Talks(m, d, act(x, u)):
  Tuple{Ev.in(~Ac, ~act.know, ~act.goal, ~act.each, Ac{d, l, m, u, x}, Tuple{h, e}), act.once(x, u, talks.once(l, d, u, h), hs)}

def sent.at(+l: L.Link, +d: I.Items(), +u: Ro.Talk, h: Talks(l, d, u), +k: U32) -> {Ro.Table.get(~Bo.Item, W.sent(u), k) == I.out.sent(d, l, k) : Maybe<&2, Bo.Item>}:
  Equal.cong(Ta.Four, Maybe<&2, Bo.Item>, z => Ta.Four.sent(z), Ta.talk4(u, k), Ta.out4(d, l, k), talks.at(l, d, u, h, k))

def open.at(+l: L.Link, +d: I.Items(), +u: Ro.Talk, h: Talks(l, d, u), +k: U32) -> {Ro.Table.get(~Ro.Open, W.open(u), k) == I.out.open(d, l, k) : Maybe<&2, Ro.Open>}:
  Equal.cong(Ta.Four, Maybe<&2, Ro.Open>, z => Ta.Four.open(z), Ta.talk4(u, k), Ta.out4(d, l, k), talks.at(l, d, u, h, k))

def work.at(+l: L.Link, +d: I.Items(), +u: Ro.Talk, h: Talks(l, d, u), +k: U32) -> {Ro.Table.get(~Pa.Offer, W.work(u), k) == I.out.work(d, l, k) : Maybe<&2, Pa.Offer>}:
  Equal.cong(Ta.Four, Maybe<&2, Pa.Offer>, z => Ta.Four.work(z), Ta.talk4(u, k), Ta.out4(d, l, k), talks.at(l, d, u, h, k))

# Each note is right
# ------------------

def grows.at(-A: Data, m: Maybe<&2, A>, -a: Maybe<&2, A>, -x: A, e: {m == Some{x} : Maybe<&2, A>}, h: Tc.Few(A, m, a)) -> {a == Some{x} : Maybe<&2, A>}:
  match m:
    case Some{+y}:
      Equal.trans(Maybe<&2, A>, a, Some{y}, Some{x}, h, e)
    case None{}:
      K.none.some(A, {a == Some{x} : Maybe<&2, A>}, x, e)

def block.later(+a: Ro.Blocks(), -b: Ro.Blocks(), +k: U32, -i: Bo.Item, g: Nn.Grows(a, b), e: {Ro.Table.get(~Bo.Item, a, k) == Some{i} : Maybe<&2, Bo.Item>}) -> {Ro.Table.get(~Bo.Item, b, k) == Some{i} : Maybe<&2, Bo.Item>}:
  grows.at(Bo.Item, Ro.Table.get(~Bo.Item, a, k), Ro.Table.get(~Bo.Item, b, k), i, e, Ev.out(j => Tc.Few(Bo.Item, Ro.Table.get(~Bo.Item, a, j), Ro.Table.get(~Bo.Item, b, j)), g, k))
