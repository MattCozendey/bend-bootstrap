# What the talks have after the end of calls
# ==========================================
#
# The tables of a talk follow from the open tickets, and from the two questions of traces.bend. l: the link before, m: the link after. Both keep the clauses.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./traces.bend as Tc
import ./over.bend as Ov

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The clauses, with some lists of what may be wrong for a while
def Fine(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X) -> Data:
  W.Spots(y => I.Local(l, d, g, x, y))

# what a step does to the open calls, and to those that somebody runs
def Look.at(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), +k: U32) -> Data:
  K.P2({Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}, {Tc.has(m, k) == Tb.pick(Tc.Has, I.has(done, k), None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>})

def Turns(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us()) -> Data:
  Ev.Every(k => Look.at(l, m, cut, done, k))

def look.of(-b: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), +k: U32, h: Tc.Turn.on(b, l, m, cut, done, k)) -> Look.at(l, m, cut, done, k):
  match h:
    case Tuple{x, Tuple{y, _}}:
      Tuple{x, y}

type Lk is Data:
  Lk{b: Bool, l: L.Link, m: L.Link, cut: L.Us(), done: L.Us()}

def look.know(q: Lk) -> Data:
  match q:
    case Lk{+b, l, m, +cut, +done}:
      Ev.Every(k => Tc.Turn.on(b, l, m, cut, done, k))

def look.goal(q: Lk, +k: U32) -> Data:
  match q:
    case Lk{_, l, m, +cut, +done}:
      Look.at(l, m, cut, done, k)

def look.each(+q: Lk, +h: look.know(q), +k: U32) -> look.goal(q, k):
  match q:
    case Lk{+b, +l, +m, +cut, +done}:
      look.of(b, l, m, cut, done, k, Ev.out(j => Tc.Turn.on(b, l, m, cut, done, j), h, k))

def looks(+b: Bool, +l: L.Link, +m: L.Link, +cut: L.Us(), +done: L.Us(), t: Tc.Turns(b, l, m, cut, done)) -> Turns(l, m, cut, done):
  match t:
    case Tuple{_, +e}:
      Ev.in(~Lk, ~look.know, ~look.goal, ~look.each, Lk{b, l, m, cut, done}, e)

def turn.opn(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Turns(l, m, cut, done), k: U32) -> {Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}:
  K.p2.fst({Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}, {Tc.has(m, k) == Tb.pick(Tc.Has, I.has(done, k), None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>}, Ev.out(j => Look.at(l, m, cut, done, j), t, k))

def turn.has(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Turns(l, m, cut, done), k: U32) -> {Tc.has(m, k) == Tb.pick(Tc.Has, I.has(done, k), None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>}:
  K.p2.snd({Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}, {Tc.has(m, k) == Tb.pick(Tc.Has, I.has(done, k), None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>}, Ev.out(j => Look.at(l, m, cut, done, j), t, k))

# The call of a ticket
# --------------------

def tick(l: L.Link, w: L.Who, k: U32) -> Maybe<&2, U32>:
  Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k)

# an open call that w offered with the ticket k
def is_of(o: Maybe<&2, Tc.Opn>, w: L.Who, k: U32) -> Bool:
  match o:
    case Some{Tc.Opn{_, v, t, _, _}}:
      L.Who.is_same(v, w) && U32.is_eq(t, k)
    case None{}:
      False{}

def of.opn.at(m: Maybe<&2, L.Call>, -w: L.Who, -k: U32) ->
  {(I.there(L.Call, m, x => L.Call.is_open(x)) && (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), w)) && I.there(L.Call, m, x => U32.is_eq(L.Call.t(x), k)))) == is_of(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), w, k) : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, True{}, _, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      {==}
    case None{}:
      {==}

def of.opn(+l: L.Link, +c: U32, -w: L.Who, -k: U32) -> {(I.c.open(l, c) && (I.c.from(l, c, w) && I.c.ticket(l, c, k))) == is_of(Tc.opn(l, c), w, k) : Bool}:
  of.opn.at(I.call(l, c), w, k)

# a ticket names an open call
def names(+l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: Fine(l, d, g, x), +w: L.Who, +k: U32, +c: U32, e: {tick(l, w, k) == Some{c} : Maybe<&2, U32>}) -> So(is_of(Tc.opn(l, c), w, k)):
  %of.opn(l, c, w, k) : So(_)
  Tt.so.get(I.s.open(l, w, k, c), I.c.open(l, c) && (I.c.from(l, c, w) && I.c.ticket(l, c, k)), (%Equal.sym(Maybe<&2, U32>, tick(l, w, k), Some{c}, e) : So(I.is_at(_, c)); At.eq.refl(c)), Ge.names(l, d, g, x, h, w, c, k, 0))

def is.at(m: Maybe<&2, U32>, +c: U32, h: So(I.is_at(m, c))) -> {m == Some{c} : Maybe<&2, U32>}:
  match m:
    case Some{+j}:
      %Q.eq.of(j, c, h) : {Some{j} == Some{_} : Maybe<&2, U32>}
      {==}
    case None{}:
      K.ff({None{} == Some{c} : Maybe<&2, U32>}, h)

# and an open call has its ticket
def ticket(+l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: Fine(l, d, g, x), +w: L.Who, +k: U32, +c: U32, e: So(is_of(Tc.opn(l, c), w, k))) -> {tick(l, w, k) == Some{c} : Maybe<&2, U32>}:
  is.at(tick(l, w, k), c, Tt.so.get(I.c.open(l, c) && (I.c.from(l, c, w) && I.c.ticket(l, c, k)), I.s.open(l, w, k, c),
    (%Equal.sym(Bool, I.c.open(l, c) && (I.c.from(l, c, w) && I.c.ticket(l, c, k)), is_of(Tc.opn(l, c), w, k), of.opn(l, c, w, k)) : So(_); e), Ge.ticket(l, d, g, x, h, w, c, k, 0)))

# what is left of a ticket
def less(m: Maybe<&2, U32>, +cut: L.Us()) -> Maybe<&2, U32>:
  match m:
    case Some{+c}:
      Tb.pick(U32, I.has(cut, c), None{}, Some{c})
    case None{}:
      None{}

def tick.some(b: Bool, -a: Maybe<&2, U32>, +cut: L.Us(), +c: U32, -o: Maybe<&2, Tc.Opn>, -w: L.Who, -k: U32, +eb: {I.has(cut, c) == b : Bool}, e: So(is_of(Tb.pick(Tc.Opn, b, None{}, o), w, k)), f: So(is_of(o, w, k)) -> {a == Some{c} : Maybe<&2, U32>}) ->
  {Some{c} == less(a, cut) : Maybe<&2, U32>}:
  match b:
    case True{}:
      K.ff({Some{c} == less(a, cut) : Maybe<&2, U32>}, e)
    case False{}:
      %Equal.sym(Maybe<&2, U32>, a, Some{c}, f(e)) : {Some{c} == less(_, cut) : Maybe<&2, U32>}
      %Equal.sym(Bool, I.has(cut, c), False{}, eb) : {Some{c} == Tb.pick(U32, _, None{}, Some{c}) : Maybe<&2, U32>}
      {==}

def tick.none(b: Bool, +c: U32, -o: Maybe<&2, Tc.Opn>, -w: L.Who, -k: U32, e: So(is_of(o, w, k)), f: So(is_of(Tb.pick(Tc.Opn, b, None{}, o), w, k)) -> {None{} == Some{c} : Maybe<&2, U32>}) ->
  {None{} == Tb.pick(U32, b, None{}, Some{c}) : Maybe<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      f(e)

def tick.at(b: Maybe<&2, U32>, a: Maybe<&2, U32>, +l: L.Link, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Fine(l, d, g, x), +hm: Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +w: L.Who, +k: U32,
  +eb: {tick(m, w, k) == b : Maybe<&2, U32>}, +ea: {tick(l, w, k) == a : Maybe<&2, U32>}) -> {b == less(a, cut) : Maybe<&2, U32>}:
  match b a:
    case Some{+c} +a:
      tick.some(I.has(cut, c), a, cut, c, Tc.opn(l, c), w, k, {==}, (%turn.opn(l, m, cut, done, t, c) : So(is_of(_, w, k)); names(m, d, g, y, hm, w, k, c, eb)),
        e => (%ea : {_ == Some{c} : Maybe<&2, U32>}; ticket(l, d, g, x, hl, w, k, c, e)))
    case None{} None{}:
      {==}
    case None{} Some{+c}:
      tick.none(I.has(cut, c), c, Tc.opn(l, c), w, k, names(l, d, g, x, hl, w, k, c, ea),
        e => (%eb : {_ == Some{c} : Maybe<&2, U32>}; ticket(m, d, g, y, hm, w, k, c, (%Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(m, c), Tb.pick(Tc.Opn, I.has(cut, c), None{}, Tc.opn(l, c)), turn.opn(l, m, cut, done, t, c)) : So(is_of(_, w, k)); e))))

# The tickets: those of the calls that were cut are gone, and nothing else changes
def ticks(+l: L.Link, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Fine(l, d, g, x), +hm: Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +w: L.Who, +k: U32) ->
  {tick(m, w, k) == less(tick(l, w, k), cut) : Maybe<&2, U32>}:
  tick.at(tick(m, w, k), tick(l, w, k), l, m, d, g, x, y, hl, hm, cut, done, t, w, k, {==}, {==})

# What a role offered
# -------------------

def see.open(d: I.Items(), o: Tc.Opn) -> Maybe<&2, Ro.Open>:
  match o:
    case Tc.Opn{node, _, _, under, _}:
      I.opened(under, Ro.Item.offer(I.item(d, node)))

def see.offer(d: I.Items(), o: Tc.Opn) -> Maybe<&2, Pa.Offer>:
  match o:
    case Tc.Opn{node, _, _, _, _}:
      Ro.Item.offer(I.item(d, node))

# what the call c says to the one who offered it
def of.call(-A: Data, l: L.Link, c: U32, f: Tc.Opn -> Maybe<&2, A>) -> Maybe<&2, A>:
  I.by(Tc.Opn, A, Tc.opn(l, c), f)

def open.call(m: Maybe<&2, L.Call>, -d: I.Items(), -w: L.Who, -k: U32, h: So(is_of(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), w, k))) ->
  {I.by(L.Call, Ro.Open, m, (+x) => I.opened(L.Call.under(x), I.offer(d, x))) == I.by(Tc.Opn, Ro.Open, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), o => see.open(d, o)) : Maybe<&2, Ro.Open>}:
  match m:
    case Some{L.Call{_, _, _, _, _, True{}, _, _, _, _}}:
      {==}
    case Some{L.Call{+n, v, t, +u, r, False{}, s, a, p, q}}:
      K.ff({I.opened(u, I.offer(d, L.Call{n, v, t, u, r, False{}, s, a, p, q})) == None{} : Maybe<&2, Ro.Open>}, h)
    case None{}:
      {==}

def offer.call(m: Maybe<&2, L.Call>, -d: I.Items(), -w: L.Who, -k: U32, h: So(is_of(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), w, k))) ->
  {I.by(L.Call, Pa.Offer, m, x => I.offer(d, x)) == I.by(Tc.Opn, Pa.Offer, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), o => see.offer(d, o)) : Maybe<&2, Pa.Offer>}:
  match m:
    case Some{L.Call{_, _, _, _, _, True{}, _, _, _, _}}:
      {==}
    case Some{L.Call{+n, v, t, +u, r, False{}, s, a, p, q}}:
      K.ff({I.offer(d, L.Call{n, v, t, u, r, False{}, s, a, p, q}) == None{} : Maybe<&2, Pa.Offer>}, h)
    case None{}:
      {==}

def by.tick(-A: Data, a: Maybe<&2, U32>, l: L.Link, f: Tc.Opn -> Maybe<&2, A>) -> Maybe<&2, A>:
  match a:
    case Some{c}:
      of.call(A, l, c, f)
    case None{}:
      None{}

def open.at(a: Maybe<&2, U32>, +l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: Fine(l, d, g, x), +w: L.Who, +k: U32, +ea: {tick(l, w, k) == a : Maybe<&2, U32>}) ->
  {I.by(U32, Ro.Open, a, c => I.by(L.Call, Ro.Open, I.call(l, c), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == by.tick(Ro.Open, a, l, o => see.open(d, o)) : Maybe<&2, Ro.Open>}:
  match a:
    case Some{+c}:
      open.call(I.call(l, c), d, w, k, names(l, d, g, x, h, w, k, c, ea))
    case None{}:
      {==}

def offer.at(a: Maybe<&2, U32>, +l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: Fine(l, d, g, x), +w: L.Who, +k: U32, +ea: {tick(l, w, k) == a : Maybe<&2, U32>}) ->
  {I.by(U32, Pa.Offer, a, c => I.by(L.Call, Pa.Offer, I.call(l, c), x => I.offer(d, x))) == by.tick(Pa.Offer, a, l, o => see.offer(d, o)) : Maybe<&2, Pa.Offer>}:
  match a:
    case Some{+c}:
      offer.call(I.call(l, c), d, w, k, names(l, d, g, x, h, w, k, c, ea))
    case None{}:
      {==}

def role.open(+l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: Fine(l, d, g, x), +w: L.Who, +k: U32) -> {I.role.open(d, l, w, k) == by.tick(Ro.Open, tick(l, w, k), l, o => see.open(d, o)) : Maybe<&2, Ro.Open>}:
  open.at(tick(l, w, k), l, d, g, x, h, w, k, {==})

def out.work(+l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: Fine(l, d, g, x), +k: U32) -> {I.out.work(d, l, k) == by.tick(Pa.Offer, tick(l, L.Who.out{}, k), l, o => see.offer(d, o)) : Maybe<&2, Pa.Offer>}:
  offer.at(tick(l, L.Who.out{}, k), l, d, g, x, h, L.Who.out{}, k, {==})

# what stays of it is the same
def cut.pick(-A: Data, b: Bool, -l: L.Link, -m: L.Link, +c: U32, -f: Tc.Opn -> Maybe<&2, A>, e: {Tc.opn(m, c) == Tb.pick(Tc.Opn, b, None{}, Tc.opn(l, c)) : Maybe<&2, Tc.Opn>}) ->
  {by.tick(A, Tb.pick(U32, b, None{}, Some{c}), m, f) == Tb.pick(A, b, None{}, of.call(A, l, c, f)) : Maybe<&2, A>}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Maybe<&2, Tc.Opn>, Maybe<&2, A>, z => I.by(Tc.Opn, A, z, f), Tc.opn(m, c), Tc.opn(l, c), e)

# a: the ticket before
def cut.at(-A: Data, a: Maybe<&2, U32>, l: L.Link, +cut: L.Us(), f: Tc.Opn -> Maybe<&2, A>) -> Maybe<&2, A>:
  match a:
    case Some{+c}:
      Tb.pick(A, I.has(cut, c), None{}, of.call(A, l, c, f))
    case None{}:
      None{}

def less.by(-A: Data, a: Maybe<&2, U32>, -l: L.Link, -m: L.Link, +cut: L.Us(), -done: L.Us(), -f: Tc.Opn -> Maybe<&2, A>, t: Turns(l, m, cut, done)) -> {by.tick(A, less(a, cut), m, f) == cut.at(A, a, l, cut, f) : Maybe<&2, A>}:
  match a:
    case Some{+c}:
      cut.pick(A, I.has(cut, c), l, m, c, f, turn.opn(l, m, cut, done, t, c))
    case None{}:
      {==}

def role.open.turn(+l: L.Link, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Fine(l, d, g, x), +hm: Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +w: L.Who, +k: U32) ->
  {I.role.open(d, m, w, k) == cut.at(Ro.Open, tick(l, w, k), l, cut, o => see.open(d, o)) : Maybe<&2, Ro.Open>}:
  Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, w, k), by.tick(Ro.Open, tick(m, w, k), m, o => see.open(d, o)), cut.at(Ro.Open, tick(l, w, k), l, cut, o => see.open(d, o)), role.open(m, d, g, y, hm, w, k),
    (%Equal.sym(Maybe<&2, U32>, tick(m, w, k), less(tick(l, w, k), cut), ticks(l, m, d, g, x, y, hl, hm, cut, done, t, w, k)) : {by.tick(Ro.Open, _, m, o => see.open(d, o)) == cut.at(Ro.Open, tick(l, w, k), l, cut, o => see.open(d, o)) : Maybe<&2, Ro.Open>};
      less.by(Ro.Open, tick(l, w, k), l, m, cut, done, o => see.open(d, o), t)))

def out.work.turn(+l: L.Link, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Fine(l, d, g, x), +hm: Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +k: U32) ->
  {I.out.work(d, m, k) == cut.at(Pa.Offer, tick(l, L.Who.out{}, k), l, cut, o => see.offer(d, o)) : Maybe<&2, Pa.Offer>}:
  Equal.trans(Maybe<&2, Pa.Offer>, I.out.work(d, m, k), by.tick(Pa.Offer, tick(m, L.Who.out{}, k), m, o => see.offer(d, o)), cut.at(Pa.Offer, tick(l, L.Who.out{}, k), l, cut, o => see.offer(d, o)), out.work(m, d, g, y, hm, k),
    (%Equal.sym(Maybe<&2, U32>, tick(m, L.Who.out{}, k), less(tick(l, L.Who.out{}, k), cut), ticks(l, m, d, g, x, y, hl, hm, cut, done, t, L.Who.out{}, k)) :
        {by.tick(Pa.Offer, _, m, o => see.offer(d, o)) == cut.at(Pa.Offer, tick(l, L.Who.out{}, k), l, cut, o => see.offer(d, o)) : Maybe<&2, Pa.Offer>};
      less.by(Pa.Offer, tick(l, L.Who.out{}, k), l, m, cut, done, o => see.offer(d, o), t)))

# One call is closed
# ------------------

def pick.none(-A: Data, b: Bool) -> {None{} == Tb.pick(A, b, None{}, None{}) : Maybe<&2, A>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def both.so(a: Bool, b: Bool, f: So(a) -> So(b), g: So(b) -> So(a)) -> {a == b : Bool}:
  match a b:
    case True{} +b:
      Equal.sym(Bool, b, True{}, f({==}))
    case False{} True{}:
      g({==})
    case False{} False{}:
      {==}

def who.join(u: L.Who, w: L.Who, v: L.Who) -> So(Tt.so(L.Who.is_same(u, w) && L.Who.is_same(u, v), L.Who.is_same(w, v))):
  match u w v:
    case L.Who.one{} L.Who.one{} L.Who.one{}:
      {==}
    case L.Who.one{} L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.one{} L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.one{} L.Who.two{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.one{} L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.one{} L.Who.out{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.out{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.one{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.two{} L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.two{} L.Who.two{}:
      {==}
    case L.Who.two{} L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.out{} L.Who.two{}:
      {==}
    case L.Who.two{} L.Who.out{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.one{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.out{} L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.two{} L.Who.two{}:
      {==}
    case L.Who.out{} L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.out{} L.Who.two{}:
      {==}
    case L.Who.out{} L.Who.out{} L.Who.out{}:
      {==}

def num.join.if(b: Bool, +t: U32, +j: U32, +k: U32, e: {U32.is_eq(t, j) == b : Bool}) -> So(Tt.so(b && U32.is_eq(t, k), U32.is_eq(j, k))):
  match b:
    case True{}:
      %Q.eq.of(t, j, e) : So(Tt.so(U32.is_eq(t, k), U32.is_eq(_, k)))
      At.so.refl(U32.is_eq(t, k))
    case False{}:
      {==}

def num.join(+t: U32, +j: U32, +k: U32) -> So(Tt.so(U32.is_eq(t, j) && U32.is_eq(t, k), U32.is_eq(j, k))):
  num.join.if(U32.is_eq(t, j), t, j, k, {==})

def two.of(a: Bool, b: Bool, c: Bool, d: Bool, -p: Bool, -q: Bool, h: So(a && b), g: So(c && d), f: So(Tt.so(a && c, p)), e: So(Tt.so(b && d, q))) -> So(p && q):
  match a b c d:
    case True{} True{} True{} True{}:
      %Equal.sym(Bool, p, True{}, f) : So(_ && q)
      e
    case True{} True{} True{} False{}:
      K.ff(So(p && q), g)
    case True{} True{} False{} _:
      K.ff(So(p && q), g)
    case True{} False{} _ _:
      K.ff(So(p && q), h)
    case False{} _ _ _:
      K.ff(So(p && q), h)

def and.l(a: Bool, -b: Bool, h: So(a && b)) -> So(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: So(a && b)) -> So(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(So(b), h)

def who.is(a: L.Who, b: L.Who, h: So(L.Who.is_same(a, b))) -> {a == b : L.Who}:
  match a b:
    case L.Who.one{} L.Who.one{}:
      {==}
    case L.Who.one{} L.Who.two{}:
      K.ff({L.Who.one{} == L.Who.two{} : L.Who}, h)
    case L.Who.one{} L.Who.out{}:
      K.ff({L.Who.one{} == L.Who.out{} : L.Who}, h)
    case L.Who.two{} L.Who.one{}:
      K.ff({L.Who.two{} == L.Who.one{} : L.Who}, h)
    case L.Who.two{} L.Who.two{}:
      {==}
    case L.Who.two{} L.Who.out{}:
      K.ff({L.Who.two{} == L.Who.out{} : L.Who}, h)
    case L.Who.out{} L.Who.one{}:
      K.ff({L.Who.out{} == L.Who.one{} : L.Who}, h)
    case L.Who.out{} L.Who.two{}:
      K.ff({L.Who.out{} == L.Who.two{} : L.Who}, h)
    case L.Who.out{} L.Who.out{}:
      {==}

def some.is(-A: Data, -a: A, -b: A, -m: Maybe<&2, A>, h: {m == Some{a} : Maybe<&2, A>}, g: {m == Some{b} : Maybe<&2, A>}) -> {Some{a} == Some{b} : Maybe<&2, A>}:
  Equal.trans(Maybe<&2, A>, Some{a}, m, Some{b}, Equal.sym(Maybe<&2, A>, m, Some{a}, h), g)

# one ticket names one call
def tick.join(+w: L.Who, +v: L.Who, +j: U32, +k: U32, -l: L.Link, +c: U32, +i: U32, +e: So(L.Who.is_same(w, v) && U32.is_eq(j, k)), hc: {tick(l, w, j) == Some{c} : Maybe<&2, U32>}, hi: {tick(l, v, k) == Some{i} : Maybe<&2, U32>}) -> So(U32.is_eq(c, i)):
  %Equal.sym(Maybe<&2, U32>, Some{c}, Some{i}, some.is(U32, c, i, tick(l, w, j), hc,
      (%Equal.sym(L.Who, w, v, who.is(w, v, and.l(L.Who.is_same(w, v), U32.is_eq(j, k), e))) : {tick(l, _, j) == Some{i} : Maybe<&2, U32>};
        %Equal.sym(U32, j, k, Q.eq.of(j, k, and.r(L.Who.is_same(w, v), U32.is_eq(j, k), e))) : {tick(l, v, _) == Some{i} : Maybe<&2, U32>}; hi))) : So(I.is_at(_, i))
  At.eq.refl(i)

def same.of(o: Maybe<&2, Tc.Opn>, +w: L.Who, +v: L.Who, +j: U32, +k: U32, h: So(is_of(o, w, j)), g: So(is_of(o, v, k))) -> So(L.Who.is_same(w, v) && U32.is_eq(j, k)):
  match o:
    case Some{Tc.Opn{_, +u, +t, _, _}}:
      two.of(L.Who.is_same(u, w), U32.is_eq(t, j), L.Who.is_same(u, v), U32.is_eq(t, k), L.Who.is_same(w, v), U32.is_eq(j, k), h, g, who.join(u, w, v), num.join(t, j, k))
    case None{}:
      K.ff(So(L.Who.is_same(w, v) && U32.is_eq(j, k)), h)

# the closed call c had the ticket j of w
def one.if(a: Maybe<&2, U32>, -A: Data, +l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, +h: Fine(l, d, g, x), +w: L.Who, +j: U32, +c: U32, +hc: {tick(l, w, j) == Some{c} : Maybe<&2, U32>}, +v: L.Who, +k: U32, +ea: {tick(l, v, k) == a : Maybe<&2, U32>}, -f: Tc.Opn -> Maybe<&2, A>) ->
  {cut.at(A, a, l, [c], f) == Tb.pick(A, L.Who.is_same(w, v) && U32.is_eq(j, k), None{}, by.tick(A, a, l, f)) : Maybe<&2, A>}:
  match a:
    case None{}:
      pick.none(A, L.Who.is_same(w, v) && U32.is_eq(j, k))
    case Some{+i}:
      %At.or.false(U32.is_eq(c, i)) : {Tb.pick(A, _, None{}, of.call(A, l, i, f)) == Tb.pick(A, L.Who.is_same(w, v) && U32.is_eq(j, k), None{}, of.call(A, l, i, f)) : Maybe<&2, A>}
      %both.so(U32.is_eq(c, i), L.Who.is_same(w, v) && U32.is_eq(j, k),
          e => same.of(Tc.opn(l, c), w, v, j, k, names(l, d, g, x, h, w, j, c, hc), (%Equal.sym(U32, c, i, Q.eq.of(c, i, e)) : So(is_of(Tc.opn(l, _), v, k)); names(l, d, g, x, h, v, k, i, ea))),
          e => tick.join(w, v, j, k, l, c, i, e, hc, ea)) :
        {Tb.pick(A, U32.is_eq(c, i), None{}, of.call(A, l, i, f)) == Tb.pick(A, _, None{}, of.call(A, l, i, f)) : Maybe<&2, A>}
      {==}

# a role that closes its offer j, or hears its end
def role.open.one(+l: L.Link, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Fine(l, d, g, x), +hm: Fine(m, d, g, y), +w: L.Who, +j: U32, +c: U32, +hc: {tick(l, w, j) == Some{c} : Maybe<&2, U32>}, -done: L.Us(), +t: Turns(l, m, [c], done), +v: L.Who, +k: U32) ->
  {I.role.open(d, m, v, k) == Tb.pick(Ro.Open, L.Who.is_same(w, v) && U32.is_eq(j, k), None{}, I.role.open(d, l, v, k)) : Maybe<&2, Ro.Open>}:
  %Equal.sym(Maybe<&2, Ro.Open>, I.role.open(d, l, v, k), by.tick(Ro.Open, tick(l, v, k), l, o => see.open(d, o)), role.open(l, d, g, x, hl, v, k)) :
    {I.role.open(d, m, v, k) == Tb.pick(Ro.Open, L.Who.is_same(w, v) && U32.is_eq(j, k), None{}, _) : Maybe<&2, Ro.Open>}
  Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, v, k), cut.at(Ro.Open, tick(l, v, k), l, [c], o => see.open(d, o)), Tb.pick(Ro.Open, L.Who.is_same(w, v) && U32.is_eq(j, k), None{}, by.tick(Ro.Open, tick(l, v, k), l, o => see.open(d, o))),
    role.open.turn(l, m, d, g, x, y, hl, hm, [c], done, t, v, k), one.if(tick(l, v, k), Ro.Open, l, d, g, x, hl, w, j, c, hc, v, k, {==}, o => see.open(d, o)))

def out.work.one(+l: L.Link, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Fine(l, d, g, x), +hm: Fine(m, d, g, y), +w: L.Who, +j: U32, +c: U32, +hc: {tick(l, w, j) == Some{c} : Maybe<&2, U32>}, -done: L.Us(), +t: Turns(l, m, [c], done), +k: U32) ->
  {I.out.work(d, m, k) == Tb.pick(Pa.Offer, L.Who.is_same(w, L.Who.out{}) && U32.is_eq(j, k), None{}, I.out.work(d, l, k)) : Maybe<&2, Pa.Offer>}:
  %Equal.sym(Maybe<&2, Pa.Offer>, I.out.work(d, l, k), by.tick(Pa.Offer, tick(l, L.Who.out{}, k), l, o => see.offer(d, o)), out.work(l, d, g, x, hl, k)) :
    {I.out.work(d, m, k) == Tb.pick(Pa.Offer, L.Who.is_same(w, L.Who.out{}) && U32.is_eq(j, k), None{}, _) : Maybe<&2, Pa.Offer>}
  Equal.trans(Maybe<&2, Pa.Offer>, I.out.work(d, m, k), cut.at(Pa.Offer, tick(l, L.Who.out{}, k), l, [c], o => see.offer(d, o)),
    Tb.pick(Pa.Offer, L.Who.is_same(w, L.Who.out{}) && U32.is_eq(j, k), None{}, by.tick(Pa.Offer, tick(l, L.Who.out{}, k), l, o => see.offer(d, o))),
    out.work.turn(l, m, d, g, x, y, hl, hm, [c], done, t, k), one.if(tick(l, L.Who.out{}, k), Pa.Offer, l, d, g, x, hl, w, j, c, hc, L.Who.out{}, k, {==}, o => see.offer(d, o)))

# A call is over
# --------------

# it is a part of the call c
def is_part(o: Maybe<&2, Tc.Opn>, c: U32) -> Bool:
  match o:
    case Some{Tc.Opn{_, _, _, under, _}}:
      I.is_at(under, c)
    case None{}:
      False{}

def left.see(u: Maybe<&2, U32>, m: Maybe<&2, Pa.Offer>, +c: U32) -> {Tb.pick(Ro.Open, I.is_at(u, c), None{}, I.opened(u, m)) == Op.left(I.opened(u, m), c) : Maybe<&2, Ro.Open>}:
  match u m:
    case Some{_} Some{_}:
      {==}
    case None{} Some{_}:
      {==}
    case Some{+j} None{}:
      Equal.sym(Maybe<&2, Ro.Open>, None{}, Tb.pick(Ro.Open, U32.is_eq(j, c), None{}, None{}), pick.none(Ro.Open, U32.is_eq(j, c)))
    case None{} None{}:
      {==}

def left.opn(+d: I.Items(), o: Maybe<&2, Tc.Opn>, +c: U32) -> {Tb.pick(Ro.Open, is_part(o, c), None{}, I.by(Tc.Opn, Ro.Open, o, z => see.open(d, z))) == Op.left(I.by(Tc.Opn, Ro.Open, o, z => see.open(d, z)), c) : Maybe<&2, Ro.Open>}:
  match o:
    case Some{Tc.Opn{+n, _, _, +u, _}}:
      left.see(u, Ro.Item.offer(I.item(d, n)), c)
    case None{}:
      {==}

# cut: the open parts of c
def Parts(-l: L.Link, -cut: L.Us(), -c: U32) -> Data:
  Ev.Every(j => {I.has(cut, j) == is_part(Tc.opn(l, j), c) : Bool})

def left.at(a: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +cut: L.Us(), +c: U32, +hc: Parts(l, cut, c)) -> {cut.at(Ro.Open, a, l, cut, o => see.open(d, o)) == Op.left(by.tick(Ro.Open, a, l, o => see.open(d, o)), c) : Maybe<&2, Ro.Open>}:
  match a:
    case Some{+i}:
      %Equal.sym(Bool, I.has(cut, i), is_part(Tc.opn(l, i), c), Ev.out(j => {I.has(cut, j) == is_part(Tc.opn(l, j), c) : Bool}, hc, i)) :
        {Tb.pick(Ro.Open, _, None{}, of.call(Ro.Open, l, i, o => see.open(d, o))) == Op.left(of.call(Ro.Open, l, i, o => see.open(d, o)), c) : Maybe<&2, Ro.Open>}
      left.opn(d, Tc.opn(l, i), c)
    case None{}:
      {==}

# a role that is done with the call c: what it offered for it is gone
def role.open.over(+l: L.Link, +m: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Fine(l, d, g, x), +hm: Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +c: U32, +hc: Parts(l, cut, c), +w: L.Who, +k: U32) ->
  {I.role.open(d, m, w, k) == Op.left(I.role.open(d, l, w, k), c) : Maybe<&2, Ro.Open>}:
  %Equal.sym(Maybe<&2, Ro.Open>, I.role.open(d, l, w, k), by.tick(Ro.Open, tick(l, w, k), l, o => see.open(d, o)), role.open(l, d, g, x, hl, w, k)) : {I.role.open(d, m, w, k) == Op.left(_, c) : Maybe<&2, Ro.Open>}
  Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, w, k), cut.at(Ro.Open, tick(l, w, k), l, cut, o => see.open(d, o)), Op.left(by.tick(Ro.Open, tick(l, w, k), l, o => see.open(d, o)), c),
    role.open.turn(l, m, d, g, x, y, hl, hm, cut, done, t, w, k), left.at(tick(l, w, k), l, d, cut, c, hc))

# Who has a call
# --------------

def see.work(d: I.Items(), w: L.Who, h: Tc.Has) -> Maybe<&2, Pa.Offer>:
  match h:
    case Tc.Has{node, v, _}:
      Bool.pick(Maybe<&2, Pa.Offer>, L.Who.is_same(v, w), Ro.Item.offer(I.item(d, node)), None{})

def work.call(m: Maybe<&2, L.Call>, -d: I.Items(), -w: L.Who) ->
  {I.by(L.Call, Pa.Offer, m, (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), w), I.offer(d, x), None{})) == I.by(Tc.Has, Pa.Offer, I.by(L.Call, Tc.Has, m, Tc.Call.has), h => see.work(d, w, h)) : Maybe<&2, Pa.Offer>}:
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case None{}:
      {==}

def by.none(-A: Data, -B: Data, b: Bool, -m: Maybe<&2, A>, -f: A -> Maybe<&2, B>) -> {I.by(A, B, Tb.pick(A, b, None{}, m), f) == Tb.pick(B, b, None{}, I.by(A, B, m, f)) : Maybe<&2, B>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def role.work(-d: I.Items(), +l: L.Link, -w: L.Who, +c: U32) -> {I.role.work(d, l, w, c) == I.by(Tc.Has, Pa.Offer, Tc.has(l, c), h => see.work(d, w, h)) : Maybe<&2, Pa.Offer>}:
  work.call(I.call(l, c), d, w)

# done: the calls that nobody has any longer
def role.work.turn(+l: L.Link, +m: L.Link, -d: I.Items(), -cut: L.Us(), +done: L.Us(), t: Turns(l, m, cut, done), -w: L.Who, +c: U32) ->
  {I.role.work(d, m, w, c) == Tb.pick(Pa.Offer, I.has(done, c), None{}, I.role.work(d, l, w, c)) : Maybe<&2, Pa.Offer>}:
  %Equal.sym(Maybe<&2, Pa.Offer>, I.role.work(d, m, w, c), I.by(Tc.Has, Pa.Offer, Tc.has(m, c), h => see.work(d, w, h)), role.work(d, m, w, c)) : {_ == Tb.pick(Pa.Offer, I.has(done, c), None{}, I.role.work(d, l, w, c)) : Maybe<&2, Pa.Offer>}
  %Equal.sym(Maybe<&2, Pa.Offer>, I.role.work(d, l, w, c), I.by(Tc.Has, Pa.Offer, Tc.has(l, c), h => see.work(d, w, h)), role.work(d, l, w, c)) :
    {I.by(Tc.Has, Pa.Offer, Tc.has(m, c), h => see.work(d, w, h)) == Tb.pick(Pa.Offer, I.has(done, c), None{}, _) : Maybe<&2, Pa.Offer>}
  %Equal.sym(Maybe<&2, Tc.Has>, Tc.has(m, c), Tb.pick(Tc.Has, I.has(done, c), None{}, Tc.has(l, c)), turn.has(l, m, cut, done, t, c)) :
    {I.by(Tc.Has, Pa.Offer, _, h => see.work(d, w, h)) == Tb.pick(Pa.Offer, I.has(done, c), None{}, I.by(Tc.Has, Pa.Offer, Tc.has(l, c), h => see.work(d, w, h))) : Maybe<&2, Pa.Offer>}
  by.none(Tc.Has, Pa.Offer, I.has(done, c), Tc.has(l, c), h => see.work(d, w, h))

# What the outside runs
# ---------------------

# the ticket of a root that is open
def Opn.t(o: Tc.Opn) -> Maybe<&2, U32>:
  match o:
    case Tc.Opn{_, _, t, _, _}:
      Some{t}

def see.ticket(l: L.Link, root: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match root:
    case Some{r}:
      I.by(Tc.Opn, U32, Tc.opn(l, r), Opn.t)
    case None{}:
      None{}

def see.out(d: I.Items(), l: L.Link, h: Tc.Has) -> Maybe<&2, Ro.Open>:
  match h:
    case Tc.Has{node, v, root}:
      Bool.pick(Maybe<&2, Ro.Open>, L.Who.is_same(v, L.Who.out{}), I.opened(see.ticket(l, root), Ro.Item.offer(I.item(d, node))), None{})

def ticket.call(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, x => L.Call.is_open(x)))) -> {I.by(L.Call, U32, m, x => Some{L.Call.t(x)}) == I.by(Tc.Opn, U32, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), Opn.t) : Maybe<&2, U32>}:
  match m:
    case Some{L.Call{_, _, _, _, _, True{}, _, _, _, _}}:
      {==}
    case Some{L.Call{_, _, t, _, _, False{}, _, _, _, _}}:
      K.ff({Some{t} == None{} : Maybe<&2, U32>}, h)
    case None{}:
      {==}

def and.or(a: Bool, b: Bool) -> {a && (b || False{}) == a && b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def and.no(a: Bool) -> {a && (False{} || False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def is_out(h: Maybe<&2, Tc.Has>, r: U32) -> Bool:
  match h:
    case Some{Tc.Has{_, v, root}}:
      I.is_at(root, r) && L.Who.is_same(v, L.Who.out{})
    case None{}:
      False{}

def out.has(m: Maybe<&2, L.Call>, +r: U32) ->
  {(I.there(L.Call, m, x => I.is_at(L.Call.root(x), r)) && (I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.out{})) || I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), L.Who.out{})))) == is_out(I.by(L.Call, Tc.Has, m, Tc.Call.has), r) : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, root, _, L.Runs.at{v}, _, _, _}}:
      and.or(I.is_at(root, r), L.Who.is_same(v, L.Who.out{}))
    case Some{L.Call{_, _, _, _, root, _, L.Runs.stop{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, root, _, L.Runs.new{_}, _, _, _}}:
      and.no(I.is_at(root, r))
    case Some{L.Call{_, _, _, _, root, _, L.Runs.none{}, _, _, _}}:
      and.no(I.is_at(root, r))
    case None{}:
      {==}

# the root of a call that the outside has is open
def root.open(+l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: Fine(l, d, g, x), +c: U32, +r: U32, e: So(is_out(Tc.has(l, c), r))) -> So(I.c.open(l, r)):
  and.l(I.c.open(l, r), I.c.from(l, r, L.Who.out{}), Tt.so.get(I.c.root(l, c, r) && (I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{})), I.c.open(l, r) && I.c.from(l, r, L.Who.out{}),
    (%Equal.sym(Bool, I.c.root(l, c, r) && (I.c.at(l, c, L.Who.out{}) || I.c.stop(l, c, L.Who.out{})), is_out(Tc.has(l, c), r), out.has(I.call(l, c), r)) : So(_); e),
    Ge.root(l, d, g, x, h, L.Who.one{}, c, r, 0)))

def true.and(b: Bool, h: So(b)) -> So(b && True{}):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def out.at(root: Maybe<&2, U32>, v: L.Who, +n: U32, +l: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, +h: Fine(l, d, g, x), +c: U32, +hc: {Tc.has(l, c) == Some{Tc.Has{n, v, root}} : Maybe<&2, Tc.Has>}) ->
  {Bool.pick(Maybe<&2, Ro.Open>, L.Who.is_same(v, L.Who.out{}), I.opened(I.ticket(l, root), Ro.Item.offer(I.item(d, n))), None{}) == see.out(d, l, Tc.Has{n, v, root}) : Maybe<&2, Ro.Open>}:
  match root v:
    case _ L.Who.one{}:
      {==}
    case _ L.Who.two{}:
      {==}
    case None{} L.Who.out{}:
      {==}
    case Some{+r} L.Who.out{}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Ro.Open>, z => I.opened(z, Ro.Item.offer(I.item(d, n))), I.ticket(l, Some{r}), see.ticket(l, Some{r}),
        ticket.call(I.call(l, r), root.open(l, d, g, x, h, c, r, (%Equal.sym(Maybe<&2, Tc.Has>, Tc.has(l, c), Some{Tc.Has{n, L.Who.out{}, Some{r}}}, hc) : So(is_out(_, r)); true.and(U32.is_eq(r, r), At.eq.refl(r))))))

def out.call(m: Maybe<&2, L.Call>, +l: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, +h: Fine(l, d, g, x), +c: U32, +e: {I.call(l, c) == m : Maybe<&2, L.Call>}) ->
  {I.by(L.Call, Ro.Open, m, (+y) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(y), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(y)), I.offer(d, y)), None{})) == I.by(Tc.Has, Ro.Open, I.by(L.Call, Tc.Has, m, Tc.Call.has), z => see.out(d, l, z)) : Maybe<&2, Ro.Open>}:
  match m:
    case Some{L.Call{+n, +w, +t, +u, +root, +o, L.Runs.at{+v}, +a, +p, +q}}:
      out.at(root, v, n, l, d, g, x, h, c, Tc.ask.at(Tc.Has, l, c, L.Call{n, w, t, u, root, o, L.Runs.at{v}, a, p, q}, Tc.Call.has, e))
    case Some{L.Call{+n, +w, +t, +u, +root, +o, L.Runs.stop{+v}, +a, +p, +q}}:
      out.at(root, v, n, l, d, g, x, h, c, Tc.ask.at(Tc.Has, l, c, L.Call{n, w, t, u, root, o, L.Runs.stop{v}, a, p, q}, Tc.Call.has, e))
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case None{}:
      {==}

def out.open(+l: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, +h: Fine(l, d, g, x), +c: U32) -> {I.out.open(d, l, c) == I.by(Tc.Has, Ro.Open, Tc.has(l, c), z => see.out(d, l, z)) : Maybe<&2, Ro.Open>}:
  out.call(I.call(l, c), l, d, g, x, h, c, {==})

def open.some(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, x => L.Call.is_open(x)))) -> So(Maybe.is_some(&2, Tc.Opn, I.by(L.Call, Tc.Opn, m, Tc.Call.opn))):
  match m:
    case Some{L.Call{_, _, _, _, _, True{}, _, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      h
    case None{}:
      h

def opn.stays(b: Bool, -n: Maybe<&2, Tc.Opn>, -o: Maybe<&2, Tc.Opn>, +e: {n == Tb.pick(Tc.Opn, b, None{}, o) : Maybe<&2, Tc.Opn>}, h: So(Maybe.is_some(&2, Tc.Opn, n))) -> {n == o : Maybe<&2, Tc.Opn>}:
  match b:
    case True{}:
      K.ff({n == o : Maybe<&2, Tc.Opn>}, (%e : So(Maybe.is_some(&2, Tc.Opn, _)); h))
    case False{}:
      e

# the ticket of the root stays, as long as somebody outside has the call
def see.keep(+l: L.Link, +m: L.Link, +d: I.Items(), -g: I.Ranks(), -y: I.X, +hm: Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +c: U32, z: Tc.Has, +hc: {Tc.has(m, c) == Some{z} : Maybe<&2, Tc.Has>}) ->
  {see.out(d, m, z) == see.out(d, l, z) : Maybe<&2, Ro.Open>}:
  match z:
    case Tc.Has{_, L.Who.one{}, _}:
      {==}
    case Tc.Has{_, L.Who.two{}, _}:
      {==}
    case Tc.Has{_, L.Who.out{}, None{}}:
      {==}
    case Tc.Has{+n, L.Who.out{}, Some{+r}}:
      Equal.cong(Maybe<&2, Tc.Opn>, Maybe<&2, Ro.Open>, o => I.opened(I.by(Tc.Opn, U32, o, Opn.t), Ro.Item.offer(I.item(d, n))), Tc.opn(m, r), Tc.opn(l, r),
        opn.stays(I.has(cut, r), Tc.opn(m, r), Tc.opn(l, r), turn.opn(l, m, cut, done, t, r), open.some(I.call(m, r), root.open(m, d, g, y, hm, c, r, (%Equal.sym(Maybe<&2, Tc.Has>, Tc.has(m, c), Some{Tc.Has{n, L.Who.out{}, Some{r}}}, hc) : So(is_out(_, r)); true.and(U32.is_eq(r, r), At.eq.refl(r)))))))

def out.pick(b: Bool, n: Maybe<&2, Tc.Has>, +l: L.Link, +m: L.Link, +d: I.Items(), -g: I.Ranks(), -y: I.X, +hm: Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Turns(l, m, cut, done), +c: U32, +hc: {Tc.has(m, c) == Tb.pick(Tc.Has, b, None{}, n) : Maybe<&2, Tc.Has>}) ->
  {I.by(Tc.Has, Ro.Open, Tb.pick(Tc.Has, b, None{}, n), z => see.out(d, m, z)) == Tb.pick(Ro.Open, b, None{}, I.by(Tc.Has, Ro.Open, n, z => see.out(d, l, z))) : Maybe<&2, Ro.Open>}:
  match b n:
    case True{} _:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{+z}:
      see.keep(l, m, d, g, y, hm, cut, done, t, c, z, hc)

def out.open.turn(+l: L.Link, +m: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Fine(l, d, g, x), +hm: Fine(m, d, g, y), +cut: L.Us(), +done: L.Us(), +t: Turns(l, m, cut, done), +c: U32) ->
  {I.out.open(d, m, c) == Tb.pick(Ro.Open, I.has(done, c), None{}, I.out.open(d, l, c)) : Maybe<&2, Ro.Open>}:
  %Equal.sym(Maybe<&2, Ro.Open>, I.out.open(d, m, c), I.by(Tc.Has, Ro.Open, Tc.has(m, c), z => see.out(d, m, z)), out.open(m, d, g, y, hm, c)) : {_ == Tb.pick(Ro.Open, I.has(done, c), None{}, I.out.open(d, l, c)) : Maybe<&2, Ro.Open>}
  %Equal.sym(Maybe<&2, Ro.Open>, I.out.open(d, l, c), I.by(Tc.Has, Ro.Open, Tc.has(l, c), z => see.out(d, l, z)), out.open(l, d, g, x, hl, c)) :
    {I.by(Tc.Has, Ro.Open, Tc.has(m, c), z => see.out(d, m, z)) == Tb.pick(Ro.Open, I.has(done, c), None{}, _) : Maybe<&2, Ro.Open>}
  %Equal.sym(Maybe<&2, Tc.Has>, Tc.has(m, c), Tb.pick(Tc.Has, I.has(done, c), None{}, Tc.has(l, c)), turn.has(l, m, cut, done, t, c)) :
    {I.by(Tc.Has, Ro.Open, _, z => see.out(d, m, z)) == Tb.pick(Ro.Open, I.has(done, c), None{}, I.by(Tc.Has, Ro.Open, Tc.has(l, c), z => see.out(d, l, z))) : Maybe<&2, Ro.Open>}
  out.pick(I.has(done, c), Tc.has(l, c), l, m, d, g, y, hm, cut, done, t, c, turn.has(l, m, cut, done, t, c))
