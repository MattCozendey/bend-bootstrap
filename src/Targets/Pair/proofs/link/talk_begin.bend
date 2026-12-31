# A role hears of a new call
# ==========================
#
# Written by mktalks6.py. The one who gets the call has it from now on. The others see nothing of it.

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
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as En
import ./sees.bend as Se
import ./died.bend as Di

import ./talks.bend as Ta
import ./view.bend as Vw
import ./evict.bend as Ec
import ./release_run.bend as Rn
import ./look.bend as Lo

import ./talk_steps.bend as Ts

import ./talk_rows.bend as Rw

# a question to a call that does not see who runs it
def keep.by(-A: Data, m: Maybe<&2, U32>, +l: L.Link, +w: L.Who, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), -q: L.Call -> Maybe<&2, A>, h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}, e: {q(L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}) == q(L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}) : Maybe<&2, A>}) ->
  {I.by(U32, A, m, k => I.by(L.Call, A, I.call(L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), k), q)) == I.by(U32, A, m, k => I.by(L.Call, A, I.call(l, k), q)) : Maybe<&2, A>}:
  match m:
    case Some{+k}:
      Tc.ask.keep(A, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}, k, q, h, e)
    case None{}:
      {==}

# b: whether v is the one who gets it
def work(b: Bool, +d: I.Items(), +l: L.Link, +w: L.Who, +v: L.Who, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +k: U32, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}, +e: {L.Who.is_same(w, v) == b : Bool}) -> {I.role.work(d, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), v, k) == Bool.pick(Maybe<&2, Pa.Offer>, b, Tb.pick(Pa.Offer, U32.is_eq(c, k), Ro.Item.offer(I.item(d, node)), I.role.work(d, l, v, k)), I.role.work(d, l, v, k)) : Maybe<&2, Pa.Offer>}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Pa.Offer>, I.role.work(d, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), v, k), Tb.pick(Pa.Offer, U32.is_eq(c, k), Bool.pick(Maybe<&2, Pa.Offer>, L.Who.is_same(w, v), Ro.Item.offer(I.item(d, node)), None{}), I.role.work(d, l, v, k)), Tc.ask.put(Pa.Offer, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}, k, (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), v), I.offer(d, x), None{}))) :
        {_ == Tb.pick(Pa.Offer, U32.is_eq(c, k), Ro.Item.offer(I.item(d, node)), I.role.work(d, l, v, k)) : Maybe<&2, Pa.Offer>}
      %Equal.sym(Bool, L.Who.is_same(w, v), True{}, e) : {Tb.pick(Pa.Offer, U32.is_eq(c, k), Bool.pick(Maybe<&2, Pa.Offer>, _, Ro.Item.offer(I.item(d, node)), None{}), I.role.work(d, l, v, k)) == Tb.pick(Pa.Offer, U32.is_eq(c, k), Ro.Item.offer(I.item(d, node)), I.role.work(d, l, v, k)) : Maybe<&2, Pa.Offer>}
      {==}
    case False{}:
      Tc.ask.keep(Pa.Offer, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}, k, (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), v), I.offer(d, x), None{}), h, (%Equal.sym(Bool, L.Who.is_same(w, v), False{}, e) : {Bool.pick(Maybe<&2, Pa.Offer>, _, Ro.Item.offer(I.item(d, node)), None{}) == None{} : Maybe<&2, Pa.Offer>}; {==}))

def role(+d: I.Items(), +l: L.Link, +w: L.Who, +v: L.Who, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +k: U32, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}) ->
  {Ta.role4(d, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), v, k) == Ta.Four{I.role.got(d, l, v, k), I.role.sent(d, l, v, k), I.role.open(d, l, v, k), Bool.pick(Maybe<&2, Pa.Offer>, L.Who.is_same(w, v), Tb.pick(Pa.Offer, U32.is_eq(c, k), Ro.Item.offer(I.item(d, node)), I.role.work(d, l, v, k)), I.role.work(d, l, v, k))} : Ta.Four}:
  +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}) : L.Link}
  +s = {At.put.side(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}, v) : {L.Link.side(m, v) == L.Link.side(l, v) : L.Side}}
  Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), Bool.pick(Maybe<&2, Pa.Offer>, L.Who.is_same(w, v), Tb.pick(Pa.Offer, U32.is_eq(c, k), Ro.Item.offer(I.item(d, node)), I.role.work(d, l, v, k)), I.role.work(d, l, v, k)),
    Equal.cong(L.Side, Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(z)), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    Equal.cong(L.Side, Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(z), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    (%Equal.sym(L.Side, L.Link.side(m, v), L.Link.side(l, v), s) : {I.by(U32, Ro.Open, Tr.Tree.get(~U32, L.Side.open(_), k), i => I.by(L.Call, Ro.Open, I.call(m, i), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == I.role.open(d, l, v, k) : Maybe<&2, Ro.Open>};
      keep.by(Ro.Open, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, (+x) => I.opened(L.Call.under(x), I.offer(d, x)), h, {==})),
    work(L.Who.is_same(w, v), d, l, w, v, c, node, w1, t0, under, root, is_open, ans, parts, away, k, h, {==}))

# What the outside runs
# ---------------------

def see(z: Maybe<&2, L.Call>, +d: I.Items(), +l: L.Link, +w: L.Who, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}) -> {I.by(L.Call, Ro.Open, z, (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), L.Call.root(x)), I.offer(d, x)), None{})) == I.by(L.Call, Ro.Open, z, (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(x)), I.offer(d, x)), None{})) : Maybe<&2, Ro.Open>}:
  match z:
    case None{}:
      {==}
    case Some{L.Call{+n, _, _, _, +r, _, +s, _, _, _}}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Ro.Open>, y => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(s, L.Who.out{}), I.opened(y, Ro.Item.offer(I.item(d, n))), None{}), I.ticket(L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), r), I.ticket(l, r), keep.by(U32, r, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, x => Some{L.Call.t(x)}, h, {==}))

def open(+d: I.Items(), +l: L.Link, +w: L.Who, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +k: U32, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}) -> {I.out.open(d, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), k) == I.out.open(d, l, k) : Maybe<&2, Ro.Open>}:
  +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}) : L.Link}
  Equal.trans(Maybe<&2, Ro.Open>, I.out.open(d, m, k), I.by(L.Call, Ro.Open, I.call(l, k), (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(m, L.Call.root(x)), I.offer(d, x)), None{})), I.out.open(d, l, k), Tc.ask.keep(Ro.Open, l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}, k, (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{}), I.opened(I.ticket(m, L.Call.root(x)), I.offer(d, x)), None{}), h,
      (%Equal.sym(Bool, L.Who.is_same(w, L.Who.out{}), False{}, e) : {Bool.pick(Maybe<&2, Ro.Open>, _, I.opened(I.ticket(m, root), Ro.Item.offer(I.item(d, node))), None{}) == None{} : Maybe<&2, Ro.Open>}; {==})),
    see(I.call(l, k), d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, h))

def out(+d: I.Items(), +l: L.Link, +w: L.Who, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +k: U32, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}) -> {Ta.out4(d, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), k) == Ta.out4(d, l, k) : Ta.Four}:
  +m = {L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}) : L.Link}
  +v = {L.Who.out{} : L.Who}
  +s = {At.put.side(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}, v) : {L.Link.side(m, v) == L.Link.side(l, v) : L.Side}}
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), I.out.work(d, l, k),
    Equal.cong(L.Side, Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(z), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    Equal.cong(L.Side, Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(z)), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    open(d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, k, h, e),
    (%Equal.sym(L.Side, L.Link.side(m, v), L.Link.side(l, v), s) : {I.by(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(_), k), i => I.by(L.Call, Pa.Offer, I.call(m, i), x => I.offer(d, x))) == I.out.work(d, l, k) : Maybe<&2, Pa.Offer>};
      keep.by(Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, x => I.offer(d, x), h, {==})))

# All others
# ----------

type New is Data:
  New{d: I.Items(), l: L.Link, w: L.Who, c: U32, node: U32, w1: L.Who, t0: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>, is_open: Bool, ans: L.Answer, parts: L.Marks(), away: L.Marks(), v: L.Who}

def new.know(q: New) -> Data:
  match q:
    case New{d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, v}:
      K.P2({I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}, K.P2({L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, {L.Who.is_same(w, v) == False{} : Bool}))

def new.goal(q: New, +k: U32) -> Data:
  match q:
    case New{d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, v}:
      Ta.Same.at(d, l, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), v, k)

def new.role(+d: I.Items(), +l: L.Link, +w: L.Who, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +v: L.Who, +k: U32, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}, +e: {L.Who.is_same(w, v) == False{} : Bool}) -> {Ta.role4(d, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  Equal.trans(Ta.Four, Ta.role4(d, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), v, k), Ta.Four{I.role.got(d, l, v, k), I.role.sent(d, l, v, k), I.role.open(d, l, v, k), Bool.pick(Maybe<&2, Pa.Offer>, L.Who.is_same(w, v), Tb.pick(Pa.Offer, U32.is_eq(c, k), Ro.Item.offer(I.item(d, node)), I.role.work(d, l, v, k)), I.role.work(d, l, v, k))}, Ta.role4(d, l, v, k), role(d, l, w, v, c, node, w1, t0, under, root, is_open, ans, parts, away, k, h),
    (%Equal.sym(Bool, L.Who.is_same(w, v), False{}, e) : {Ta.Four{I.role.got(d, l, v, k), I.role.sent(d, l, v, k), I.role.open(d, l, v, k), Bool.pick(Maybe<&2, Pa.Offer>, _, Tb.pick(Pa.Offer, U32.is_eq(c, k), Ro.Item.offer(I.item(d, node)), I.role.work(d, l, v, k)), I.role.work(d, l, v, k))} == Ta.role4(d, l, v, k) : Ta.Four}; {==}))

def new.each(+q: New, +hs: new.know(q), +k: U32) -> new.goal(q, k):
  match q hs:
    case New{+d, +l, +w, +c, +node, +w1, +t0, +under, +root, +is_open, +ans, +parts, +away, L.Who.one{}} Tuple{+h, Tuple{+e, +n}}:
      new.role(d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, L.Who.one{}, k, h, n)
    case New{+d, +l, +w, +c, +node, +w1, +t0, +under, +root, +is_open, +ans, +parts, +away, L.Who.two{}} Tuple{+h, Tuple{+e, +n}}:
      new.role(d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, L.Who.two{}, k, h, n)
    case New{+d, +l, +w, +c, +node, +w1, +t0, +under, +root, +is_open, +ans, +parts, +away, L.Who.out{}} Tuple{+h, Tuple{+e, +n}}:
      out(d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, k, h, e)

def new.if(b: Bool, +d: I.Items(), +l: L.Link, +w: L.Who, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +v: L.Who, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, +n: {L.Who.is_same(w, v) == b : Bool}) -> W.Unless(b, Ev.Every(k => Ta.Same.at(d, l, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), v, k))):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Ev.in(~New, ~new.know, ~new.goal, ~new.each, New{d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, v}, Tuple{h, Tuple{e, n}})

# LAW: the others see nothing of it
def others.begin(+d: I.Items(), +l: L.Link, +w: L.Who, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}) -> Ta.Others(d, l, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), w):
  W.Three{new.if(L.Who.is_same(w, L.Who.one{}), d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, L.Who.one{}, h, e, {==}), new.if(L.Who.is_same(w, L.Who.two{}), d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, L.Who.two{}, h, e, {==}), new.if(L.Who.is_same(w, L.Who.out{}), d, l, w, c, node, w1, t0, under, root, is_open, ans, parts, away, L.Who.out{}, h, e, {==})}

def who.refl(w: L.Who) -> {L.Who.is_same(w, w) == True{} : Bool}:
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      {==}

# LAW: what the role w sees. o: the offer of the call
def own.begin(+d: I.Items(), +l: L.Link, +w: L.Who, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +o: Pa.Offer, +k: U32, +h: {I.call(l, c) == Some{L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}} : Maybe<&2, L.Call>}, +e: {Ro.Item.offer(I.item(d, node)) == Some{o} : Maybe<&2, Pa.Offer>}) -> {Ta.role4(d, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), w, k) == Rw.begun4(Ta.role4(d, l, w, k), I.role.got(d, l, w, k), U32.is_eq(c, k), o) : Ta.Four}:
  Equal.trans(Ta.Four, Ta.role4(d, L.Link.put(l, c, L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w}, ans, parts, away}), w, k), Ta.Four{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), I.role.open(d, l, w, k), Bool.pick(Maybe<&2, Pa.Offer>, L.Who.is_same(w, w), Tb.pick(Pa.Offer, U32.is_eq(c, k), Ro.Item.offer(I.item(d, node)), I.role.work(d, l, w, k)), I.role.work(d, l, w, k))}, Rw.begun4(Ta.role4(d, l, w, k), I.role.got(d, l, w, k), U32.is_eq(c, k), o), role(d, l, w, w, c, node, w1, t0, under, root, is_open, ans, parts, away, k, h),
    (%Equal.sym(Bool, L.Who.is_same(w, w), True{}, who.refl(w)) : {Ta.Four{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), I.role.open(d, l, w, k), Bool.pick(Maybe<&2, Pa.Offer>, _, Tb.pick(Pa.Offer, U32.is_eq(c, k), Ro.Item.offer(I.item(d, node)), I.role.work(d, l, w, k)), I.role.work(d, l, w, k))} == Rw.begun4(Ta.role4(d, l, w, k), I.role.got(d, l, w, k), U32.is_eq(c, k), o) : Ta.Four};
      %Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(I.item(d, node)), Some{o}, e) : {Ta.Four{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), I.role.open(d, l, w, k), Tb.pick(Pa.Offer, U32.is_eq(c, k), _, I.role.work(d, l, w, k))} == Rw.begun4(Ta.role4(d, l, w, k), I.role.got(d, l, w, k), U32.is_eq(c, k), o) : Ta.Four}; {==}))
