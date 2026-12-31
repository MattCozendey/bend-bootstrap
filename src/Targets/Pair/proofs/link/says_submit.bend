# A new call of the outside
# =========================
#
# c: its number, that no call had. t: its ticket, that the outside did not use. No role sees it before a row says it, so all tables stay but the work of the talk of the outside.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./supply.bend as Su
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cut.bend as Rc
import ./line.bend as Ln
import ./arrive.bend as Ar
import ./block_link.bend as Bk
import ./wide.bend as Wi
import ./born.bend as Bn
import ./aside.bend as As
import ./room.bend as Rm
import ./rekey.bend as Rk
import ./says_law.bend as Sl
import ./step.bend as Sp
import ../../../../Shared/proofs/tree.bend as Tp
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./unkey.bend as Uk
import ./says_block.bend as Sb
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./direct.bend as Dc
import ./sees.bend as Se
import ./sees_value.bend as Sv
import ./talk_value.bend as Tv
import ./talk_over.bend as To
import ./talk_rows.bend as Rt
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as Es
import ./ended.bend as Ed
import ./evict.bend as Ec
import ./says_evict.bend as Sv0
import ./call_over.bend as Co
import ./rest_use.bend as Us
import ./call_token.bend as Ct
import ./opens.bend as Os
import ./says_over.bend as So0
import ./firm.bend as Fm
import ./serve.bend as Se0
import ./new_call.bend as Nc

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The new call
# ------------

# m has the call y more than l, and w1 has the ticket t of it. What the sides see but for this stays
type New is Data:
  New{l: L.Link, m: L.Link, d: I.Items(), g: I.Ranks(), c: U32, n: U32, t: U32, r: L.Runs, a: L.Answer, u: Ro.Talk, o: Pa.Offer}

def call(+n: U32, +t: U32, +r: L.Runs, +a: L.Answer) -> L.Call:
  Se0.call(Se0.Fresh{n, L.Who.out{}, t, None{}, None{}}, r, a)

def Opens(s: Ts.Seen, +t: U32, +c: U32) -> Ts.Seen:
  match s:
    case Ts.Seen{v, k, o}:
      Ts.Seen{v, k, Tr.Tree.add(~U32, o, t, c)}

def know(q: New) -> Data:
  match q:
    case New{+l, +m, +d, +g, +c, +n, +t, +r, +a, +u, +o}:
      K.P2(Wi.Spots(l, d, g, Sp.none()), K.P2(Wi.Spots(m, d, g, Sp.none()), K.P2({I.call(l, c) == None{} : Maybe<&2, L.Call>}, K.P2(Ev.Every(j => {I.call(m, j) == Tb.pick(L.Call, U32.is_eq(c, j), Some{call(n, t, r, a)}, I.call(l, j)) : Maybe<&2, L.Call>}),
        K.P2(So(Se0.is.sent(r, a)), K.P2({Ts.seen(L.Link.side(m, L.Who.one{})) == Ts.seen(L.Link.side(l, L.Who.one{})) : Ts.Seen}, K.P2({Ts.seen(L.Link.side(m, L.Who.two{})) == Ts.seen(L.Link.side(l, L.Who.two{})) : Ts.Seen},
          K.P2({Ts.seen(L.Link.side(m, L.Who.out{})) == Opens(Ts.seen(L.Link.side(l, L.Who.out{})), t, c) : Ts.Seen}, K.P2({Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, Ev.Every(k => {Ta.talk4(u, k) == Ta.out4(d, l, k) : Ta.Four}))))))))))

def pick.no(-A: Data, -b: Bool, -x: Maybe<&2, A>, -y: Maybe<&2, A>, e: {b == False{} : Bool}) -> {Tb.pick(A, b, x, y) == y : Maybe<&2, A>}:
  %Equal.sym(Bool, b, False{}, e) : {Tb.pick(A, _, x, y) == y : Maybe<&2, A>}
  {==}

# a call that is there is another one
def other(b: Bool, +l: L.Link, +c: U32, +j: U32, eb: {U32.is_eq(c, j) == b : Bool}, hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, h: So(I.c.has(l, j))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%hc : So(Maybe.is_some(&2, L.Call, _)); %Equal.sym(U32, c, j, Q.eq.of(c, j, eb)) : So(I.c.has(l, _)); h))
    case False{}:
      {==}

def Calls(-l: L.Link, -m: L.Link, +c: U32, -y: L.Call) -> Data:
  Ev.Every(j => {I.call(m, j) == Tb.pick(L.Call, U32.is_eq(c, j), Some{y}, I.call(l, j)) : Maybe<&2, L.Call>})

def call.same(+l: L.Link, +m: L.Link, +c: U32, -y: L.Call, +j: U32, hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, he: Calls(l, m, c, y), h: So(I.c.has(l, j))) -> {I.call(m, j) == I.call(l, j) : Maybe<&2, L.Call>}:
  Equal.trans(Maybe<&2, L.Call>, I.call(m, j), Tb.pick(L.Call, U32.is_eq(c, j), Some{y}, I.call(l, j)), I.call(l, j), Ev.out(i => {I.call(m, i) == Tb.pick(L.Call, U32.is_eq(c, i), Some{y}, I.call(l, i)) : Maybe<&2, L.Call>}, he, j),
    pick.no(L.Call, U32.is_eq(c, j), Some{y}, I.call(l, j), other(U32.is_eq(c, j), l, c, j, {==}, hc, h)))

def there.has(m: Maybe<&2, L.Call>, -p: L.Call -> Bool, h: So(I.there(L.Call, m, p))) -> So(Maybe.is_some(&2, L.Call, m)):
  match m:
    case Some{+x}:
      {==}
    case None{}:
      h

# a ticket names a call that is there
def tick.has(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), +v: L.Who, +k: U32, +i: U32, h: {Se.tick(l, v, k) == Some{i} : Maybe<&2, U32>}) -> So(I.c.has(l, i)):
  there.has(I.call(l, i), x => L.Call.is_open(x), K.and.l(I.c.open(l, i), I.c.from(l, i, v) && I.c.ticket(l, i, k), Tt.so.get(I.s.open(l, v, k, i), I.c.open(l, i) && (I.c.from(l, i, v) && I.c.ticket(l, i, k)), Ec.is.at(Se.tick(l, v, k), i, h), Ge.names(l, d, g, Sp.none(), s, v, i, k, 0))))

def by.open(a: Maybe<&2, U32>, -B: Data, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), +c: U32, +y: L.Call, +v: L.Who, +k: U32, +hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, +he: Calls(l, m, c, y), +ea: {Se.tick(l, v, k) == a : Maybe<&2, U32>}, -f: L.Call -> Maybe<&2, B>) ->
  {I.by(U32, B, a, i => I.by(L.Call, B, I.call(m, i), f)) == I.by(U32, B, a, i => I.by(L.Call, B, I.call(l, i), f)) : Maybe<&2, B>}:
  match a:
    case None{}:
      {==}
    case Some{+i}:
      Equal.cong(Maybe<&2, L.Call>, Maybe<&2, B>, z => I.by(L.Call, B, z, f), I.call(m, i), I.call(l, i), call.same(l, m, c, y, i, hc, he, tick.has(l, d, g, s, v, k, i, ea)))

# nobody has the new call yet
def not.with(r: L.Runs, a: L.Answer, w: L.Who, h: So(Se0.is.sent(r, a))) -> {I.is_with(r, w) == False{} : Bool}:
  match r a:
    case L.Runs.new{_} _:
      {==}
    case L.Runs.none{} _:
      {==}
    case L.Runs.at{+v} a:
      K.ff({L.Who.is_same(v, w) == False{} : Bool}, h)
    case L.Runs.stop{+v} a:
      K.ff({L.Who.is_same(v, w) == False{} : Bool}, h)

def runs.call(+n: U32, +t: U32, +r: L.Runs, +a: L.Answer) -> {L.Call.runs(call(n, t, r, a)) == r : L.Runs}:
  {==}

def held.at(b: Bool, -B: Data, +l: L.Link, +c: U32, +n: U32, +t: U32, +r: L.Runs, +a: L.Answer, +w: L.Who, +k: U32, eb: {U32.is_eq(c, k) == b : Bool}, hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, hr: So(Se0.is.sent(r, a)), -f: L.Call -> Maybe<&2, B>) ->
  {I.by(L.Call, B, Tb.pick(L.Call, b, Some{call(n, t, r, a)}, I.call(l, k)), (+x) => Bool.pick(Maybe<&2, B>, I.is_with(L.Call.runs(x), w), f(x), None{})) == I.by(L.Call, B, I.call(l, k), (+x) => Bool.pick(Maybe<&2, B>, I.is_with(L.Call.runs(x), w), f(x), None{})) : Maybe<&2, B>}:
  match b:
    case True{}:
      %Q.eq.of(c, k, eb) : {Bool.pick(Maybe<&2, B>, I.is_with(r, w), f(call(n, t, r, a)), None{}) == I.by(L.Call, B, I.call(l, _), (+x) => Bool.pick(Maybe<&2, B>, I.is_with(L.Call.runs(x), w), f(x), None{})) : Maybe<&2, B>}
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hc) : {Bool.pick(Maybe<&2, B>, I.is_with(r, w), f(call(n, t, r, a)), None{}) == I.by(L.Call, B, _, (+x) => Bool.pick(Maybe<&2, B>, I.is_with(L.Call.runs(x), w), f(x), None{})) : Maybe<&2, B>}
      %Equal.sym(Bool, I.is_with(r, w), False{}, not.with(r, a, w, hr)) : {Bool.pick(Maybe<&2, B>, _, f(call(n, t, r, a)), None{}) == None{} : Maybe<&2, B>}
      {==}
    case False{}:
      {==}

def held(-B: Data, +l: L.Link, +m: L.Link, +c: U32, +n: U32, +t: U32, +r: L.Runs, +a: L.Answer, +w: L.Who, +k: U32, hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, hr: So(Se0.is.sent(r, a)), he: Calls(l, m, c, call(n, t, r, a)), -f: L.Call -> Maybe<&2, B>) ->
  {I.by(L.Call, B, I.call(m, k), (+x) => Bool.pick(Maybe<&2, B>, I.is_with(L.Call.runs(x), w), f(x), None{})) == I.by(L.Call, B, I.call(l, k), (+x) => Bool.pick(Maybe<&2, B>, I.is_with(L.Call.runs(x), w), f(x), None{})) : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(m, k), Tb.pick(L.Call, U32.is_eq(c, k), Some{call(n, t, r, a)}, I.call(l, k)), Ev.out(i => {I.call(m, i) == Tb.pick(L.Call, U32.is_eq(c, i), Some{call(n, t, r, a)}, I.call(l, i)) : Maybe<&2, L.Call>}, he, k)) :
    {I.by(L.Call, B, _, (+x) => Bool.pick(Maybe<&2, B>, I.is_with(L.Call.runs(x), w), f(x), None{})) == I.by(L.Call, B, I.call(l, k), (+x) => Bool.pick(Maybe<&2, B>, I.is_with(L.Call.runs(x), w), f(x), None{})) : Maybe<&2, B>}
  held.at(U32.is_eq(c, k), B, l, c, n, t, r, a, w, k, {==}, hc, hr, f)

# The sides
# ---------

def Seen.view(s: Ts.Seen) -> L.View:
  match s:
    case Ts.Seen{v, _, _}:
      v

def Seen.opens(s: Ts.Seen) -> L.Dict(U32):
  match s:
    case Ts.Seen{_, _, o}:
      o

def view.is(s: L.Side) -> {Seen.view(Ts.seen(s)) == L.Side.view(s) : L.View}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def open.is(s: L.Side) -> {Seen.opens(Ts.seen(s)) == L.Side.open(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def view.eq(s: L.Side, z: L.Side, e: {Seen.view(Ts.seen(s)) == Seen.view(Ts.seen(z)) : L.View}) -> {L.Side.view(s) == L.Side.view(z) : L.View}:
  Equal.trans(L.View, L.Side.view(s), Seen.view(Ts.seen(s)), L.Side.view(z), Equal.sym(L.View, Seen.view(Ts.seen(s)), L.Side.view(s), view.is(s)), Equal.trans(L.View, Seen.view(Ts.seen(s)), Seen.view(Ts.seen(z)), L.Side.view(z), e, view.is(z)))

def keys.eq(s: L.Side, z: L.Side, e: {Sv0.Seen.of(Ts.seen(s)) == Sv0.Seen.of(Ts.seen(z)) : L.Dict(U32)}) -> {L.Side.keys(s) == L.Side.keys(z) : L.Dict(U32)}:
  Equal.trans(L.Dict(U32), L.Side.keys(s), Sv0.Seen.of(Ts.seen(s)), L.Side.keys(z), Equal.sym(L.Dict(U32), Sv0.Seen.of(Ts.seen(s)), L.Side.keys(s), Sv0.seen.of(s)), Equal.trans(L.Dict(U32), Sv0.Seen.of(Ts.seen(s)), Sv0.Seen.of(Ts.seen(z)), L.Side.keys(z), e, Sv0.seen.of(z)))

def open.eq(s: L.Side, z: L.Side, e: {Seen.opens(Ts.seen(s)) == Seen.opens(Ts.seen(z)) : L.Dict(U32)}) -> {L.Side.open(s) == L.Side.open(z) : L.Dict(U32)}:
  Equal.trans(L.Dict(U32), L.Side.open(s), Seen.opens(Ts.seen(s)), L.Side.open(z), Equal.sym(L.Dict(U32), Seen.opens(Ts.seen(s)), L.Side.open(s), open.is(s)), Equal.trans(L.Dict(U32), Seen.opens(Ts.seen(s)), Seen.opens(Ts.seen(z)), L.Side.open(z), e, open.is(z)))

def got.eq(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +k: U32, e: {L.Side.view(L.Link.side(m, w)) == L.Side.view(L.Link.side(l, w)) : L.View}) -> {I.role.got(d, m, w, k) == I.role.got(d, l, w, k) : Maybe<&2, Bo.Item>}:
  Equal.cong(L.View, Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(z), k), n => I.item(d, n)), L.Side.view(L.Link.side(m, w)), L.Side.view(L.Link.side(l, w)), e)

def sent.eq(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +k: U32, e: {L.Side.keys(L.Link.side(m, w)) == L.Side.keys(L.Link.side(l, w)) : L.Dict(U32)}) -> {I.role.sent(d, m, w, k) == I.role.sent(d, l, w, k) : Maybe<&2, Bo.Item>}:
  Equal.cong(L.Dict(U32), Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, z, k), n => I.item(d, n)), L.Side.keys(L.Link.side(m, w)), L.Side.keys(L.Link.side(l, w)), e)

# LAW: a role sees nothing of it
def role4(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +n: U32, +t: U32, +r: L.Runs, +a: L.Answer, +v: L.Who, +k: U32, +s: Wi.Spots(l, d, g, Sp.none()), +hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, +he: Calls(l, m, c, call(n, t, r, a)), +hr: So(Se0.is.sent(r, a)), +es: {Ts.seen(L.Link.side(m, v)) == Ts.seen(L.Link.side(l, v)) : Ts.Seen}) ->
  {Ta.role4(d, m, v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  +sm = {L.Link.side(m, v) : L.Side}
  +sl = {L.Link.side(l, v) : L.Side}
  Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), I.role.work(d, l, v, k),
    got.eq(d, l, m, v, k, view.eq(sm, sl, Equal.cong(Ts.Seen, L.View, z => Seen.view(z), Ts.seen(sm), Ts.seen(sl), es))), sent.eq(d, l, m, v, k, keys.eq(sm, sl, Equal.cong(Ts.Seen, L.Dict(U32), z => Sv0.Seen.of(z), Ts.seen(sm), Ts.seen(sl), es))),
    Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, v, k), I.by(U32, Ro.Open, Se.tick(l, v, k), i => I.by(L.Call, Ro.Open, I.call(m, i), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))), I.role.open(d, l, v, k),
      Equal.cong(L.Dict(U32), Maybe<&2, Ro.Open>, z => I.by(U32, Ro.Open, Tr.Tree.get(~U32, z, k), i => I.by(L.Call, Ro.Open, I.call(m, i), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))), L.Side.open(sm), L.Side.open(sl), open.eq(sm, sl, Equal.cong(Ts.Seen, L.Dict(U32), z => Seen.opens(z), Ts.seen(sm), Ts.seen(sl), es))),
      by.open(Se.tick(l, v, k), Ro.Open, l, m, d, g, s, c, call(n, t, r, a), v, k, hc, he, {==}, (+x) => I.opened(L.Call.under(x), I.offer(d, x)))),
    held(Pa.Offer, l, m, c, n, t, r, a, v, k, hc, hr, he, x => I.offer(d, x)))

# The outside
# -----------

def quiet.call(+n: U32, +t: U32, r: L.Runs, a: L.Answer, h: So(Se0.is.sent(r, a))) -> {Tc.Call.has(call(n, t, r, a)) == None{} : Maybe<&2, Tc.Has>}:
  match r a:
    case L.Runs.new{_} _:
      {==}
    case L.Runs.none{} _:
      {==}
    case L.Runs.at{+v} _:
      K.ff({Some{Tc.Has{n, v, None{}}} == None{} : Maybe<&2, Tc.Has>}, h)
    case L.Runs.stop{+v} _:
      K.ff({Some{Tc.Has{n, v, None{}}} == None{} : Maybe<&2, Tc.Has>}, h)

def has.at(b: Bool, +l: L.Link, +c: U32, -y: L.Call, +k: U32, eb: {U32.is_eq(c, k) == b : Bool}, hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, hy: {Tc.Call.has(y) == None{} : Maybe<&2, Tc.Has>}) -> {I.by(L.Call, Tc.Has, Tb.pick(L.Call, b, Some{y}, I.call(l, k)), Tc.Call.has) == Tc.has(l, k) : Maybe<&2, Tc.Has>}:
  match b:
    case True{}:
      %Q.eq.of(c, k, eb) : {Tc.Call.has(y) == I.by(L.Call, Tc.Has, I.call(l, _), Tc.Call.has) : Maybe<&2, Tc.Has>}
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hc) : {Tc.Call.has(y) == I.by(L.Call, Tc.Has, _, Tc.Call.has) : Maybe<&2, Tc.Has>}
      hy
    case False{}:
      {==}

def has.same(+l: L.Link, +m: L.Link, +c: U32, -y: L.Call, +k: U32, hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, he: Calls(l, m, c, y), hy: {Tc.Call.has(y) == None{} : Maybe<&2, Tc.Has>}) -> {Tc.has(m, k) == Tc.has(l, k) : Maybe<&2, Tc.Has>}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(m, k), Tb.pick(L.Call, U32.is_eq(c, k), Some{y}, I.call(l, k)), Ev.out(i => {I.call(m, i) == Tb.pick(L.Call, U32.is_eq(c, i), Some{y}, I.call(l, i)) : Maybe<&2, L.Call>}, he, k)) : {I.by(L.Call, Tc.Has, _, Tc.Call.has) == Tc.has(l, k) : Maybe<&2, Tc.Has>}
  has.at(U32.is_eq(c, k), l, c, y, k, {==}, hc, hy)

def see.same(z: Maybe<&2, Tc.Has>, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), +c: U32, -y: L.Call, +k: U32, hz: {Tc.has(l, k) == z : Maybe<&2, Tc.Has>}, hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, he: Calls(l, m, c, y)) ->
  {I.by(Tc.Has, Ro.Open, z, x => Se.see.out(d, m, x)) == I.by(Tc.Has, Ro.Open, z, x => Se.see.out(d, l, x)) : Maybe<&2, Ro.Open>}:
  match z:
    case None{}:
      {==}
    case Some{Tc.Has{_, L.Who.one{}, _}}:
      {==}
    case Some{Tc.Has{_, L.Who.two{}, _}}:
      {==}
    case Some{Tc.Has{_, L.Who.out{}, None{}}}:
      {==}
    case Some{Tc.Has{+n, L.Who.out{}, Some{+r}}}:
      Equal.cong(Maybe<&2, L.Call>, Maybe<&2, Ro.Open>, w => I.opened(I.by(Tc.Opn, U32, I.by(L.Call, Tc.Opn, w, Tc.Call.opn), Se.Opn.t), Ro.Item.offer(I.item(d, n))), I.call(m, r), I.call(l, r),
        call.same(l, m, c, y, r, hc, he, there.has(I.call(l, r), x => L.Call.is_open(x), Se.root.open(l, d, g, Sp.none(), s, k, r, (%Equal.sym(Maybe<&2, Tc.Has>, Tc.has(l, k), Some{Tc.Has{n, L.Who.out{}, Some{r}}}, hz) : So(Se.is_out(_, r)); Se.true.and(U32.is_eq(r, r), At.eq.refl(r)))))))

def open.same(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +y: L.Call, +k: U32, +s: Wi.Spots(l, d, g, Sp.none()), +z: Wi.Spots(m, d, g, Sp.none()), +hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, +he: Calls(l, m, c, y), hy: {Tc.Call.has(y) == None{} : Maybe<&2, Tc.Has>}) -> {I.out.open(d, m, k) == I.out.open(d, l, k) : Maybe<&2, Ro.Open>}:
  %Equal.sym(Maybe<&2, Ro.Open>, I.out.open(d, m, k), I.by(Tc.Has, Ro.Open, Tc.has(m, k), x => Se.see.out(d, m, x)), Se.out.open(m, d, g, Sp.none(), z, k)) : {_ == I.out.open(d, l, k) : Maybe<&2, Ro.Open>}
  %Equal.sym(Maybe<&2, Ro.Open>, I.out.open(d, l, k), I.by(Tc.Has, Ro.Open, Tc.has(l, k), x => Se.see.out(d, l, x)), Se.out.open(l, d, g, Sp.none(), s, k)) : {I.by(Tc.Has, Ro.Open, Tc.has(m, k), x => Se.see.out(d, m, x)) == _ : Maybe<&2, Ro.Open>}
  %Equal.sym(Maybe<&2, Tc.Has>, Tc.has(m, k), Tc.has(l, k), has.same(l, m, c, y, k, hc, he, hy)) : {I.by(Tc.Has, Ro.Open, _, x => Se.see.out(d, m, x)) == I.by(Tc.Has, Ro.Open, Tc.has(l, k), x => Se.see.out(d, l, x)) : Maybe<&2, Ro.Open>}
  see.same(Tc.has(l, k), l, m, d, g, s, c, y, k, {==}, hc, he)

def call.this(+l: L.Link, +m: L.Link, +c: U32, -y: L.Call, he: Calls(l, m, c, y)) -> {I.call(m, c) == Some{y} : Maybe<&2, L.Call>}:
  Equal.trans(Maybe<&2, L.Call>, I.call(m, c), Tb.pick(L.Call, U32.is_eq(c, c), Some{y}, I.call(l, c)), Some{y}, Ev.out(i => {I.call(m, i) == Tb.pick(L.Call, U32.is_eq(c, i), Some{y}, I.call(l, i)) : Maybe<&2, L.Call>}, he, c),
    (%Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : {Tb.pick(L.Call, _, Some{y}, I.call(l, c)) == Some{y} : Maybe<&2, L.Call>}; {==}))

def work.at(b: Bool, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), +c: U32, +n: U32, +t: U32, +r: L.Runs, +a: L.Answer, +k: U32, +o: Pa.Offer, +hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, +he: Calls(l, m, c, call(n, t, r, a)), ho: {Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}) ->
  {I.by(U32, Pa.Offer, Tb.pick(U32, b, Some{c}, Se.tick(l, L.Who.out{}, k)), i => I.by(L.Call, Pa.Offer, I.call(m, i), x => I.offer(d, x))) == Tb.pick(Pa.Offer, b, Some{o}, I.out.work(d, l, k)) : Maybe<&2, Pa.Offer>}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, L.Call>, I.call(m, c), Some{call(n, t, r, a)}, call.this(l, m, c, call(n, t, r, a), he)) : {I.by(L.Call, Pa.Offer, _, x => I.offer(d, x)) == Some{o} : Maybe<&2, Pa.Offer>}
      ho
    case False{}:
      by.open(Se.tick(l, L.Who.out{}, k), Pa.Offer, l, m, d, g, s, c, call(n, t, r, a), L.Who.out{}, k, hc, he, {==}, x => I.offer(d, x))

def Opens.of(s: Ts.Seen, -t: U32, -c: U32) -> {Seen.opens(Opens(s, t, c)) == Tr.Tree.add(~U32, Seen.opens(s), t, c) : L.Dict(U32)}:
  match s:
    case Ts.Seen{_, _, _}:
      {==}

def Opens.view(s: Ts.Seen, -t: U32, -c: U32) -> {Seen.view(Opens(s, t, c)) == Seen.view(s) : L.View}:
  match s:
    case Ts.Seen{_, _, _}:
      {==}

def Opens.keys(s: Ts.Seen, -t: U32, -c: U32) -> {Sv0.Seen.of(Opens(s, t, c)) == Sv0.Seen.of(s) : L.Dict(U32)}:
  match s:
    case Ts.Seen{_, _, _}:
      {==}

def opens.is(+sm: L.Side, +sl: L.Side, +t: U32, +c: U32, es: {Ts.seen(sm) == Opens(Ts.seen(sl), t, c) : Ts.Seen}) -> {L.Side.open(sm) == Tr.Tree.add(~U32, L.Side.open(sl), t, c) : L.Dict(U32)}:
  %open.is(sm) : {_ == Tr.Tree.add(~U32, L.Side.open(sl), t, c) : L.Dict(U32)}
  %open.is(sl) : {Seen.opens(Ts.seen(sm)) == Tr.Tree.add(~U32, _, t, c) : L.Dict(U32)}
  %Equal.sym(Ts.Seen, Ts.seen(sm), Opens(Ts.seen(sl), t, c), es) : {Seen.opens(_) == Tr.Tree.add(~U32, Seen.opens(Ts.seen(sl)), t, c) : L.Dict(U32)}
  Opens.of(Ts.seen(sl), t, c)

def new4(q: Ta.Four, b: Bool, o: Pa.Offer) -> Ta.Four:
  match q:
    case Ta.Four{g, s, p, w}:
      Ta.Four{g, s, p, Tb.pick(Pa.Offer, b, Some{o}, w)}

# LAW: the outside has one call more in its work
def out4(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +n: U32, +t: U32, +r: L.Runs, +a: L.Answer, +o: Pa.Offer, +k: U32, +s: Wi.Spots(l, d, g, Sp.none()), +z: Wi.Spots(m, d, g, Sp.none()), +hc: {I.call(l, c) == None{} : Maybe<&2, L.Call>}, +he: Calls(l, m, c, call(n, t, r, a)), +hr: So(Se0.is.sent(r, a)),
  +es: {Ts.seen(L.Link.side(m, L.Who.out{})) == Opens(Ts.seen(L.Link.side(l, L.Who.out{})), t, c) : Ts.Seen}, +ho: {Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}) -> {Ta.out4(d, m, k) == new4(Ta.out4(d, l, k), U32.is_eq(t, k), o) : Ta.Four}:
  +w = {L.Who.out{} : L.Who}
  +sm = {L.Link.side(m, w) : L.Side}
  +sl = {L.Link.side(l, w) : L.Side}
  +sn = {Ts.seen(sl) : Ts.Seen}
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), Tb.pick(Pa.Offer, U32.is_eq(t, k), Some{o}, I.out.work(d, l, k)),
    sent.eq(d, l, m, w, k, keys.eq(sm, sl, Equal.trans(L.Dict(U32), Sv0.Seen.of(Ts.seen(sm)), Sv0.Seen.of(Opens(sn, t, c)), Sv0.Seen.of(sn), Equal.cong(Ts.Seen, L.Dict(U32), x => Sv0.Seen.of(x), Ts.seen(sm), Opens(sn, t, c), es), Opens.keys(sn, t, c)))),
    got.eq(d, l, m, w, k, view.eq(sm, sl, Equal.trans(L.View, Seen.view(Ts.seen(sm)), Seen.view(Opens(sn, t, c)), Seen.view(sn), Equal.cong(Ts.Seen, L.View, x => Seen.view(x), Ts.seen(sm), Opens(sn, t, c), es), Opens.view(sn, t, c)))),
    open.same(l, m, d, g, c, call(n, t, r, a), k, s, z, hc, he, quiet.call(n, t, r, a, hr)),
    (%Equal.sym(L.Dict(U32), L.Side.open(sm), Tr.Tree.add(~U32, L.Side.open(sl), t, c), opens.is(sm, sl, t, c, es)) : {I.by(U32, Pa.Offer, Tr.Tree.get(~U32, _, k), i => I.by(L.Call, Pa.Offer, I.call(m, i), x => I.offer(d, x))) == Tb.pick(Pa.Offer, U32.is_eq(t, k), Some{o}, I.out.work(d, l, k)) : Maybe<&2, Pa.Offer>};
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, L.Side.open(sl), t, c), k), Tb.pick(U32, U32.is_eq(t, k), Some{c}, Tr.Tree.get(~U32, L.Side.open(sl), k)), Tb.dict.add(~U32, L.Side.open(sl), t, c, k)) : {I.by(U32, Pa.Offer, _, i => I.by(L.Call, Pa.Offer, I.call(m, i), x => I.offer(d, x))) == Tb.pick(Pa.Offer, U32.is_eq(t, k), Some{o}, I.out.work(d, l, k)) : Maybe<&2, Pa.Offer>};
      work.at(U32.is_eq(t, k), l, m, d, g, s, c, n, t, r, a, k, o, hc, he, ho)))

# For all numbers
# ---------------

def out.goal(q: New, +k: U32) -> Data:
  match q:
    case New{_, m, d, _, _, _, +t, _, _, +u, +o}:
      {Ta.talk4(Sa.begun(u, t, Ro.Talk.got(u), o), k) == Ta.out4(d, m, k) : Ta.Four}

def new4.is(u: Ro.Talk, +t: U32, +o: Pa.Offer, +k: U32) -> {Ta.talk4(Sa.begun(u, t, Ro.Talk.got(u), o), k) == new4(Ta.talk4(u, k), U32.is_eq(t, k), o) : Ta.Four}:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      Equal.cong(Maybe<&2, Pa.Offer>, Ta.Four, z => Ta.Four{Ro.Table.get(~Bo.Item, got, k), Ro.Table.get(~Bo.Item, sent, k), Ro.Table.get(~Ro.Open, open, k), z}, Ro.Table.get(~Pa.Offer, Ro.Table.put(~Pa.Offer, work, t, o), k), Tb.pick(Pa.Offer, U32.is_eq(t, k), Some{o}, Ro.Table.get(~Pa.Offer, work, k)), Tb.table.put(~Pa.Offer, work, t, o, k))

def out.each(+q: New, +h: know(q), +k: U32) -> out.goal(q, k):
  match q h:
    case New{+l, +m, +d, +g, +c, +n, +t, +r, +a, +u, +o} Tuple{+s, Tuple{+z, Tuple{+hc, Tuple{+he, Tuple{+hr, Tuple{_, Tuple{_, Tuple{+es, Tuple{+ho, +ht}}}}}}}}}:
      %Equal.sym(Ta.Four, Ta.out4(d, m, k), new4(Ta.out4(d, l, k), U32.is_eq(t, k), o), out4(l, m, d, g, c, n, t, r, a, o, k, s, z, hc, he, hr, es, ho)) : {Ta.talk4(Sa.begun(u, t, Ro.Talk.got(u), o), k) == _ : Ta.Four}
      %Ev.out(j => {Ta.talk4(u, j) == Ta.out4(d, l, j) : Ta.Four}, ht, k) : {Ta.talk4(Sa.begun(u, t, Ro.Talk.got(u), o), k) == new4(_, U32.is_eq(t, k), o) : Ta.Four}
      new4.is(u, t, o, k)

def one.goal(q: New, +k: U32) -> Data:
  match q:
    case New{+l, +m, +d, _, _, _, _, _, _, _, _}:
      {Ta.role4(d, m, L.Who.one{}, k) == Ta.role4(d, l, L.Who.one{}, k) : Ta.Four}

def one.each(+q: New, +h: know(q), +k: U32) -> one.goal(q, k):
  match q h:
    case New{+l, +m, +d, +g, +c, +n, +t, +r, +a, _, _} Tuple{+s, Tuple{_, Tuple{+hc, Tuple{+he, Tuple{+hr, Tuple{+es, _}}}}}}:
      role4(l, m, d, g, c, n, t, r, a, L.Who.one{}, k, s, hc, he, hr, es)

def two.goal(q: New, +k: U32) -> Data:
  match q:
    case New{+l, +m, +d, _, _, _, _, _, _, _, _}:
      {Ta.role4(d, m, L.Who.two{}, k) == Ta.role4(d, l, L.Who.two{}, k) : Ta.Four}

def two.each(+q: New, +h: know(q), +k: U32) -> two.goal(q, k):
  match q h:
    case New{+l, +m, +d, +g, +c, +n, +t, +r, +a, _, _} Tuple{+s, Tuple{_, Tuple{+hc, Tuple{+he, Tuple{+hr, Tuple{_, Tuple{+es, _}}}}}}}:
      role4(l, m, d, g, c, n, t, r, a, L.Who.two{}, k, s, hc, he, hr, es)

# an open call that is not of the outside was open
def old.goal(q: New, +k: U32) -> Data:
  match q:
    case New{l, +m, _, _, _, _, _, _, _, _, _}:
      Sl.Older.at(l, m, k)

def old.at(b: Bool, +l: L.Link, +c: U32, +y: L.Call, +k: U32, hy: So(L.Who.is_same(L.Call.from(y), L.Who.out{}))) -> W.Unless(I.there(L.Call, Tb.pick(L.Call, b, Some{y}, I.call(l, k)), x => L.Who.is_same(L.Call.from(x), L.Who.out{})), Tc.Few(Tc.Opn, I.by(L.Call, Tc.Opn, Tb.pick(L.Call, b, Some{y}, I.call(l, k)), Tc.Call.opn), Tc.opn(l, k))):
  match b:
    case True{}:
      %Equal.sym(Bool, L.Who.is_same(L.Call.from(y), L.Who.out{}), True{}, hy) : W.Unless(_, Tc.Few(Tc.Opn, Tc.Call.opn(y), Tc.opn(l, k)))
      Unit{}
    case False{}:
      As.unless(I.c.from(l, k, L.Who.out{}), Tc.Few(Tc.Opn, Tc.opn(l, k), Tc.opn(l, k)), Tc.few.same(Tc.Opn, Tc.opn(l, k)))

def old.each(+q: New, +h: know(q), +k: U32) -> old.goal(q, k):
  match q h:
    case New{+l, +m, +d, +g, +c, +n, +t, +r, +a, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+he, _}}}}:
      %Equal.sym(Maybe<&2, L.Call>, I.call(m, k), Tb.pick(L.Call, U32.is_eq(c, k), Some{call(n, t, r, a)}, I.call(l, k)), Ev.out(i => {I.call(m, i) == Tb.pick(L.Call, U32.is_eq(c, i), Some{call(n, t, r, a)}, I.call(l, i)) : Maybe<&2, L.Call>}, he, k)) :
        W.Unless(I.there(L.Call, _, x => L.Who.is_same(L.Call.from(x), L.Who.out{})), Tc.Few(Tc.Opn, I.by(L.Call, Tc.Opn, _, Tc.Call.opn), Tc.opn(l, k)))
      old.at(U32.is_eq(c, k), l, c, call(n, t, r, a), k, {==})

# The token
# ---------

def ok.goal(q: New, +k: U32) -> Data:
  match q:
    case New{l, m, _, _, +c, _, _, _, _, _, _}:
      Tk.Ok.at(I.has([c], k), I.has(Nil{}, k), l, m, k)

def ok.at(b: Bool, +l: L.Link, +m: L.Link, -y: L.Call, +k: U32, +e: {I.call(m, k) == Tb.pick(L.Call, b, Some{y}, I.call(l, k)) : Maybe<&2, L.Call>}) -> Tk.Ok.at(b || False{}, False{}, l, m, k):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Tuple{Tc.few.eq(Tc.Has, Tc.new(m, k), Tc.new(l, k), Equal.cong(Maybe<&2, L.Call>, Maybe<&2, Tc.Has>, z => I.by(L.Call, Tc.Has, z, Tc.Call.new), I.call(m, k), I.call(l, k), e)),
        Tc.few.eq(Tc.Val, Tc.val(m, k), Tc.val(l, k), Equal.cong(Maybe<&2, L.Call>, Maybe<&2, Tc.Val>, z => I.by(L.Call, Tc.Val, z, Tc.Call.val), I.call(m, k), I.call(l, k), e))}

def ok.each(+q: New, +h: know(q), +k: U32) -> ok.goal(q, k):
  match q h:
    case New{+l, +m, +d, +g, +c, +n, +t, +r, +a, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+he, _}}}}:
      ok.at(U32.is_eq(c, k), l, m, call(n, t, r, a), k, Ev.out(i => {I.call(m, i) == Tb.pick(L.Call, U32.is_eq(c, i), Some{call(n, t, r, a)}, I.call(l, i)) : Maybe<&2, L.Call>}, he, k))

def tok.of(r: L.Runs, a: L.Answer, +x: Ro.Run, +d: I.Items(), +n: U32, +t: U32, h: So(Se0.is.sent(r, a)), k: Tk.Real(x, Ro.Item.offer(I.item(d, n)))) -> (Tk.New(x, d, Tc.Call.new(call(n, t, r, a))) & Tk.Val(x, d, Tc.Call.val(call(n, t, r, a)))):
  match r a:
    case L.Runs.new{+w} L.Answer.none{}:
      Tuple{k, Unit{}}
    case L.Runs.none{} L.Answer.local{}:
      Tuple{Unit{}, Unit{}}
    case L.Runs.new{+w} L.Answer.value{+v}:
      K.ff((Tk.New(x, d, Tc.Call.new(call(n, t, L.Runs.new{w}, L.Answer.value{v}))) & Tk.Val(x, d, Tc.Call.val(call(n, t, L.Runs.new{w}, L.Answer.value{v})))), h)
    case L.Runs.new{+w} L.Answer.local{}:
      K.ff((Tk.New(x, d, Tc.Call.new(call(n, t, L.Runs.new{w}, L.Answer.local{}))) & Tk.Val(x, d, Tc.Call.val(call(n, t, L.Runs.new{w}, L.Answer.local{})))), h)
    case L.Runs.none{} L.Answer.value{+v}:
      K.ff((Tk.New(x, d, Tc.Call.new(call(n, t, L.Runs.none{}, L.Answer.value{v}))) & Tk.Val(x, d, Tc.Call.val(call(n, t, L.Runs.none{}, L.Answer.value{v})))), h)
    case L.Runs.none{} L.Answer.none{}:
      K.ff((Tk.New(x, d, Tc.Call.new(call(n, t, L.Runs.none{}, L.Answer.none{}))) & Tk.Val(x, d, Tc.Call.val(call(n, t, L.Runs.none{}, L.Answer.none{})))), h)
    case L.Runs.at{+w} +b:
      K.ff((Tk.New(x, d, Tc.Call.new(call(n, t, L.Runs.at{w}, b))) & Tk.Val(x, d, Tc.Call.val(call(n, t, L.Runs.at{w}, b)))), h)
    case L.Runs.stop{+w} +b:
      K.ff((Tk.New(x, d, Tc.Call.new(call(n, t, L.Runs.stop{w}, b))) & Tk.Val(x, d, Tc.Call.val(call(n, t, L.Runs.stop{w}, b)))), h)

# LAW: the new call has its token
def tokens(+x: Ro.Run, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +n: U32, +t: U32, +r: L.Runs, +a: L.Answer, +u: Ro.Talk, +o: Pa.Offer, +h: know(New{l, m, d, g, c, n, t, r, a, u, o}), k: Ro.Claim.holds(x, Ro.Claim.real{o}), tk: Tk.Tokens(x, l, d)) -> Tk.Tokens(x, m, d):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+he, Tuple{+hr, Tuple{_, Tuple{_, Tuple{_, Tuple{+ho, _}}}}}}}}}:
      Tk.add(x, l, m, d, c, Ev.in(~New, ~know, ~ok.goal, ~ok.each, New{l, m, d, g, c, n, t, r, a, u, o}, h),
        (%Equal.sym(Maybe<&2, L.Call>, I.call(m, c), Some{call(n, t, r, a)}, call.this(l, m, c, call(n, t, r, a), he)) : (Tk.New(x, d, I.by(L.Call, Tc.Has, _, Tc.Call.new)) & Tk.Val(x, d, I.by(L.Call, Tc.Val, _, Tc.Call.val)));
          tok.of(r, a, x, d, n, t, hr, (%Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(I.item(d, n)), Some{o}, ho) : Tk.Real(x, _); k))), tk)

# The wait
# --------

# the talk has no call to wait for any longer, and did not wait for the user
def begun.wait(u: Ro.Talk, -t: U32, -g: Ro.Blocks(), -o: Pa.Offer) -> {W.wait(Sa.begun(u, t, g, o)) == Ro.Wait.none{} : Ro.Wait}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def begun.asked(u: Ro.Talk, -t: U32, -g: Ro.Blocks(), -o: Pa.Offer) -> {W.asked(Sa.begun(u, t, g, o)) == W.asked(u) : List<&2, I.Bs()>}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def begun.rest(u: Ro.Talk, -t: U32, -g: Ro.Blocks(), -o: Pa.Offer) -> {W.rest(Sa.begun(u, t, g, o)) == W.rest(u) : List<&2, I.Bs()>}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# the pair is a helper, so nobody waits for the user
def user.no(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), hm: So(Bool.not(L.Link.main(l)))) -> {I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))) && Bool.not(I.s.word(l, L.Who.one{})) == False{} : Bool}:
  To.no.is(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))) && Bool.not(I.s.word(l, L.Who.one{})),
    Tt.by(4n, [Tt.F.so{Tt.F.or{Tt.F.v{2n}, Tt.F.and{Tt.F.v{0n}, Tt.F.not{Tt.F.v{1n}}}}, Tt.F.and{Tt.F.v{3n}, Tt.F.v{0n}}}, Tt.F.not{Tt.F.v{3n}}], Tt.F.not{Tt.F.and{Tt.F.and{Tt.F.v{0n}, Tt.F.not{Tt.F.v{1n}}}, Tt.F.not{Tt.F.v{2n}}}},
      [I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), L.Side.runs(L.Link.side(l, L.Who.one{})), I.s.word(l, L.Who.one{}), L.Link.main(l)], Tuple{Ge.word(l, d, g, Sp.none(), s, L.Who.one{}, 0, 0, 0), Tuple{hm, Unit{}}}, Unit{}, {==}))

def asked.none(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), +a: Ro.Talk, +u: Ro.Talk, +t: U32, +b: Ro.Blocks(), +o: Pa.Offer, hm: So(Bool.not(L.Link.main(l))), h: W.Asked(l, a, u)) -> W.Asked(l, a, Sa.begun(u, t, b, o)):
  match h:
    case Tuple{+x, Tuple{y, Tuple{z, w}}}:
      +p = {I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))) && Bool.not(I.s.word(l, L.Who.one{})) : Bool}
      +f = {user.no(l, d, g, s, hm) : {p == False{} : Bool}}
      Tuple{(%Equal.sym(Ro.Wait, W.wait(Sa.begun(u, t, b, o)), Ro.Wait.none{}, begun.wait(u, t, b, o)) : {I.is.asked(l, W.wait(a), _) == True{} : Bool};
          %Equal.sym(Bool, p, False{}, f) : {Tt.same(_, False{}) && Tt.so(False{}, Tt.same(I.Wait.is_begin(W.wait(a)), False{})) == True{} : Bool}; {==}),
        Tuple{(%Equal.sym(List<&2, I.Bs()>, W.asked(Sa.begun(u, t, b, o)), W.asked(u), begun.asked(u, t, b, o)) : {W.asked(a) == _ : List<&2, I.Bs()>}; y),
          Tuple{z, (%Equal.sym(List<&2, I.Bs()>, W.rest(Sa.begun(u, t, b, o)), W.rest(u), begun.rest(u, t, b, o)) : W.Rests(I.s.word(l, L.Who.one{}) && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), _); w)}}}
