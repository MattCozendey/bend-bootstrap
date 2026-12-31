# The outside hears of a new call
# ===============================
#
# Written by mkstarts.py. The outside has the call from now on, and the call of the outside that it is a part of knows that. The roles see nothing of it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./opens.bend as Op
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt

import ./tables.bend as Tb
import ./edits.bend as Ed
import ./sees.bend as Se

def started(+l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks()) -> L.Link:
  L.Link.away(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), L.Who.out{}, root, c)

def open.with(x: L.Call, -a: L.Marks(), -d: I.Items()) -> {I.opened(L.Call.under(L.Call.with_away(x, a)), I.offer(d, L.Call.with_away(x, a))) == I.opened(L.Call.under(x), I.offer(d, x)) : Maybe<&2, Ro.Open>}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def work.with(x: L.Call, -a: L.Marks(), -d: I.Items(), -v: L.Who) -> {Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(L.Call.with_away(x, a)), v), I.offer(d, L.Call.with_away(x, a)), None{}) == Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), v), I.offer(d, x), None{}) : Maybe<&2, Pa.Offer>}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def offer.with(x: L.Call, -a: L.Marks(), -d: I.Items()) -> {I.offer(d, L.Call.with_away(x, a)) == I.offer(d, x) : Maybe<&2, Pa.Offer>}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def t.with(x: L.Call, -a: L.Marks()) -> {Some{L.Call.t(L.Call.with_away(x, a))} == Some{L.Call.t(x)} : Maybe<&2, U32>}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

# a question that does not see the calls outside
def Blind(-B: Data, -q: L.Call -> Maybe<&2, B>) -> Type:
  @+x: L.Call -> @+a: L.Marks() -> {q(L.Call.with_away(x, a)) == q(x) : Maybe<&2, B>}

def ask.sent(-B: Data, +l: L.Link, root: Maybe<&2, U32>, +c: U32, +k: U32, -q: L.Call -> Maybe<&2, B>, b: Blind(B, q)) -> {Tc.ask(B, L.Link.away(l, L.Who.out{}, root, c), k, q) == Tc.ask(B, l, k, q) : Maybe<&2, B>}:
  match root:
    case Some{+r}:
      Tc.ask.edit.at(B, I.call(l, r), l, r, z => Ed.sent.f(c, z), k, q, {==}, +x => b(x)(L.Marks.add(L.Call.away(x), c)))
    case None{}:
      {==}

# what is not seen of the start
def ask.stay(-B: Data, +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +k: U32, -q: L.Call -> Maybe<&2, B>, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, b: Blind(B, q), e: {q(L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}) == q(L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}) : Maybe<&2, B>}) -> {Tc.ask(B, started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k, q) == Tc.ask(B, l, k, q) : Maybe<&2, B>}:
  Equal.trans(Maybe<&2, B>, Tc.ask(B, started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k, q), Tc.ask(B, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), k, q), Tc.ask(B, l, k, q), ask.sent(B, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), root, c, k, q, b), Tc.ask.keep(B, l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}, k, q, hx, e))

def side(+l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +v: L.Who) -> {L.Link.side(started(l, c, node, w1, j, under, root, is_open, ans, parts, away), v) == L.Link.side(l, v) : L.Side}:
  Equal.trans(L.Side, L.Link.side(started(l, c, node, w1, j, under, root, is_open, ans, parts, away), v), L.Link.side(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), v), L.Link.side(l, v), Ed.sent.side(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), L.Who.out{}, root, c, v), At.put.side(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}, v))

# a question behind a ticket
def by.stay(-A: Data, m: Maybe<&2, U32>, +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), -q: L.Call -> Maybe<&2, A>, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, b: Blind(A, q), e: {q(L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}) == q(L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}) : Maybe<&2, A>}) -> {I.by(U32, A, m, k => I.by(L.Call, A, I.call(started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k), q)) == I.by(U32, A, m, k => I.by(L.Call, A, I.call(l, k), q)) : Maybe<&2, A>}:
  match m:
    case Some{+k}:
      ask.stay(A, l, c, node, w1, j, under, root, is_open, ans, parts, away, k, q, hx, b, e)
    case None{}:
      {==}

def role(+d: I.Items(), +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +v: L.Who, +k: U32, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +e: {L.Who.is_same(L.Who.out{}, v) == False{} : Bool}) -> {Ta.role4(d, started(l, c, node, w1, j, under, root, is_open, ans, parts, away), v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  +m = {started(l, c, node, w1, j, under, root, is_open, ans, parts, away) : L.Link}
  +s = {side(l, c, node, w1, j, under, root, is_open, ans, parts, away, v) : {L.Link.side(m, v) == L.Link.side(l, v) : L.Side}}
  Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), I.role.work(d, l, v, k),
    Equal.cong(L.Side, Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(z)), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    Equal.cong(L.Side, Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(z), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    (%Equal.sym(L.Side, L.Link.side(m, v), L.Link.side(l, v), s) : {I.by(U32, Ro.Open, Tr.Tree.get(~U32, L.Side.open(_), k), i => I.by(L.Call, Ro.Open, I.call(m, i), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == I.role.open(d, l, v, k) : Maybe<&2, Ro.Open>};
      by.stay(Ro.Open, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), l, c, node, w1, j, under, root, is_open, ans, parts, away, (+x) => I.opened(L.Call.under(x), I.offer(d, x)), hx, +x => +a => open.with(x, a, d), {==})),
    ask.stay(Pa.Offer, l, c, node, w1, j, under, root, is_open, ans, parts, away, k, (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), v), I.offer(d, x), None{}), hx, +x => +a => work.with(x, a, d, v),
      (%Equal.sym(Bool, L.Who.is_same(L.Who.out{}, v), False{}, e) : {Bool.pick(Maybe<&2, Pa.Offer>, _, Ro.Item.offer(I.item(d, node)), None{}) == None{} : Maybe<&2, Pa.Offer>}; {==})))

# What the outside sees
# ---------------------

def by.point(-A: Data, m: Maybe<&2, L.Call>, -q: L.Call -> Maybe<&2, A>, -r: L.Call -> Maybe<&2, A>, h: @+x: L.Call -> {q(x) == r(x) : Maybe<&2, A>}) -> {I.by(L.Call, A, m, q) == I.by(L.Call, A, m, r) : Maybe<&2, A>}:
  match m:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def ticket(m: Maybe<&2, U32>, +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}) -> {I.ticket(started(l, c, node, w1, j, under, root, is_open, ans, parts, away), m) == I.ticket(l, m) : Maybe<&2, U32>}:
  match m:
    case Some{+r}:
      ask.stay(U32, l, c, node, w1, j, under, root, is_open, ans, parts, away, r, x => Some{L.Call.t(x)}, hx, +x => +a => t.with(x, a), {==})
    case None{}:
      {==}

# with the tickets of l
def seen(d: I.Items(), l: L.Link, +x: L.Call) -> Maybe<&2, Ro.Open>:
  Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(x)), I.offer(d, x)), None{})

def seen.with(x: L.Call, -a: L.Marks(), -d: I.Items(), -l: L.Link) -> {seen(d, l, L.Call.with_away(x, a)) == seen(d, l, x) : Maybe<&2, Ro.Open>}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def open.at(+d: I.Items(), +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +k: U32, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}) -> {I.out.open(d, started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k) == Tb.pick(Ro.Open, U32.is_eq(c, k), I.opened(I.ticket(l, root), Ro.Item.offer(I.item(d, node))), I.out.open(d, l, k)) : Maybe<&2, Ro.Open>}:
  +m = {started(l, c, node, w1, j, under, root, is_open, ans, parts, away) : L.Link}
  Equal.trans(Maybe<&2, Ro.Open>, I.out.open(d, m, k), Tc.ask(Ro.Open, m, k, (+x) => seen(d, l, x)), Tb.pick(Ro.Open, U32.is_eq(c, k), I.opened(I.ticket(l, root), Ro.Item.offer(I.item(d, node))), I.out.open(d, l, k)),
    by.point(Ro.Open, I.call(m, k), (+x) => seen(d, m, x), (+x) => seen(d, l, x), +x => Equal.cong(Maybe<&2, U32>, Maybe<&2, Ro.Open>, z => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(z, I.offer(d, x)), None{}), I.ticket(m, L.Call.root(x)), I.ticket(l, L.Call.root(x)), ticket(L.Call.root(x), l, c, node, w1, j, under, root, is_open, ans, parts, away, hx))),
    Equal.trans(Maybe<&2, Ro.Open>, Tc.ask(Ro.Open, m, k, (+x) => seen(d, l, x)), Tc.ask(Ro.Open, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), k, (+x) => seen(d, l, x)), Tb.pick(Ro.Open, U32.is_eq(c, k), I.opened(I.ticket(l, root), Ro.Item.offer(I.item(d, node))), I.out.open(d, l, k)),
      ask.sent(Ro.Open, L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), root, c, k, (+x) => seen(d, l, x), +x => +a => seen.with(x, a, d, l)), Tc.ask.put(Ro.Open, l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}, k, (+x) => seen(d, l, x))))

# LAW: what the outside sees
def out(+d: I.Items(), +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +k: U32, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(d, node)) == Some{o} : Maybe<&2, Pa.Offer>}) -> {Ta.out4(d, started(l, c, node, w1, j, under, root, is_open, ans, parts, away), k) == Ta.Four{I.out.got(d, l, k), I.out.sent(d, l, k), Tb.pick(Ro.Open, U32.is_eq(c, k), Some{Ro.Open{I.ticket(l, root), o}}, I.out.open(d, l, k)), I.out.work(d, l, k)} : Ta.Four}:
  +m = {started(l, c, node, w1, j, under, root, is_open, ans, parts, away) : L.Link}
  +s = {side(l, c, node, w1, j, under, root, is_open, ans, parts, away, L.Who.out{}) : {L.Link.side(m, L.Who.out{}) == L.Link.side(l, L.Who.out{}) : L.Side}}
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), Tb.pick(Ro.Open, U32.is_eq(c, k), Some{Ro.Open{I.ticket(l, root), o}}, I.out.open(d, l, k)), I.out.work(d, m, k), I.out.work(d, l, k),
    Equal.cong(L.Side, Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(z), k), n => I.item(d, n)), L.Link.side(m, L.Who.out{}), L.Link.side(l, L.Who.out{}), s),
    Equal.cong(L.Side, Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(z)), k), n => I.item(d, n)), L.Link.side(m, L.Who.out{}), L.Link.side(l, L.Who.out{}), s),
    (%ho : {I.out.open(d, m, k) == Tb.pick(Ro.Open, U32.is_eq(c, k), I.opened(I.ticket(l, root), _), I.out.open(d, l, k)) : Maybe<&2, Ro.Open>}; open.at(d, l, c, node, w1, j, under, root, is_open, ans, parts, away, k, hx)),
    (%Equal.sym(L.Side, L.Link.side(m, L.Who.out{}), L.Link.side(l, L.Who.out{}), s) : {I.by(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(_), k), i => I.by(L.Call, Pa.Offer, I.call(m, i), x => I.offer(d, x))) == I.out.work(d, l, k) : Maybe<&2, Pa.Offer>};
      by.stay(Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, L.Who.out{})), k), l, c, node, w1, j, under, root, is_open, ans, parts, away, x => I.offer(d, x), hx, +x => +a => offer.with(x, a, d), {==})))

# The roles
# ---------

type Nw is Data:
  Nw{d: I.Items(), l: L.Link, v: L.Who, c: U32, node: U32, w1: L.Who, j: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>, is_open: Bool, ans: L.Answer, parts: L.Marks(), away: L.Marks()}

def others.know(q: Nw) -> Data:
  match q:
    case Nw{_, +l, +v, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      K.P2({I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, {L.Who.is_same(L.Who.out{}, v) == False{} : Bool})

def others.goal(q: Nw, +k: U32) -> Data:
  match q:
    case Nw{+d, +l, +v, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away}:
      Ta.Same.at(d, l, started(l, c, node, w1, j, under, root, is_open, ans, parts, away), v, k)

def others.at(+d: I.Items(), +l: L.Link, v: L.Who, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +k: U32, +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, e: {L.Who.is_same(L.Who.out{}, v) == False{} : Bool}) -> Ta.Same.at(d, l, started(l, c, node, w1, j, under, root, is_open, ans, parts, away), v, k):
  match v:
    case L.Who.one{}:
      role(d, l, c, node, w1, j, under, root, is_open, ans, parts, away, L.Who.one{}, k, hx, {==})
    case L.Who.two{}:
      role(d, l, c, node, w1, j, under, root, is_open, ans, parts, away, L.Who.two{}, k, hx, {==})
    case L.Who.out{}:
      K.ft(Ta.Same.at(d, l, started(l, c, node, w1, j, under, root, is_open, ans, parts, away), L.Who.out{}, k), e)

def others.each(+q: Nw, +h: others.know(q), +k: U32) -> others.goal(q, k):
  match q h:
    case Nw{+d, +l, +v, +c, +node, +w1, +j, +under, +root, +is_open, +ans, +parts, +away} Tuple{+hx, +e}:
      others.at(d, l, v, c, node, w1, j, under, root, is_open, ans, parts, away, k, hx, e)

# LAW: the others see nothing of it
def others(+d: I.Items(), +l: L.Link, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}) -> Ta.Others(d, l, started(l, c, node, w1, j, under, root, is_open, ans, parts, away), L.Who.out{}):
  W.Three{Ev.in(~Nw, ~others.know, ~others.goal, ~others.each, Nw{d, l, L.Who.one{}, c, node, w1, j, under, root, is_open, ans, parts, away}, Tuple{hx, {==}}), Ev.in(~Nw, ~others.know, ~others.goal, ~others.each, Nw{d, l, L.Who.two{}, c, node, w1, j, under, root, is_open, ans, parts, away}, Tuple{hx, {==}}), Unit{}}
