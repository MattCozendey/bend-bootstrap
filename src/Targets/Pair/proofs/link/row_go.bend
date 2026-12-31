# A step of a role starts
# =======================
#
# Written by mkrowgo.py. The side gives up the cells that nobody needs, and the role gets its row. When no command ends its wait, it gets nothing, and all that it knows stays.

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
import ./rows.bend as R
import ./line.bend as Ln

import ../../nest.bend as Ne
import ./tables.bend as Tb
import ./hears.bend as He
import ./sees.bend as Se
import ./look.bend as Lo
import ./release_run.bend as Rn
import ./evict.bend as Ec
import ./to_run.bend as Tr0
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./row_start.bend as Rw
import ./row_shut.bend as Rh
import ./row_answer.bend as Ra
import ./row_cut.bend as Rc0
import ./row_cancel.bend as Ca
import ./row_submit.bend as Su
import ./row_end.bend as Re2

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The cells that w gives up
# -------------------------

def Veiled(-l: L.Link, -m: L.Link, -w: L.Who) -> Data:
  {Ec.veil(Rn.hush(m), w) == Ec.veil(Rn.hush(l), w) : Rn.Hush}

def Hush.calls(h: Rn.Hush) -> L.Dict(L.Call):
  match h:
    case Rn.Hush{_, _, _, _, x, _, _, _, _, _, _}:
      x

def Hush.side(h: Rn.Hush, w: L.Who) -> L.Side:
  match h w:
    case Rn.Hush{_, _, _, _, _, x, _, _, _, _, _} L.Who.one{}:
      x
    case Rn.Hush{_, _, _, _, _, _, x, _, _, _, _} L.Who.two{}:
      x
    case Rn.Hush{_, _, _, _, _, _, _, x, _, _, _} L.Who.out{}:
      x

def veil.calls(l: L.Link, w: L.Who) -> {Hush.calls(Ec.veil(Rn.hush(l), w)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def calls.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Veiled(l, m, w)) -> {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}:
  %veil.calls(m, w) : {_ == L.Link.calls(l) : L.Dict(L.Call)}
  %veil.calls(l, w) : {Hush.calls(Ec.veil(Rn.hush(m), w)) == _ : L.Dict(L.Call)}
  Equal.cong(Rn.Hush, L.Dict(L.Call), z => Hush.calls(z), Ec.veil(Rn.hush(m), w), Ec.veil(Rn.hush(l), w), e)

# what stays of w itself
def own(s: L.Side) -> L.Side:
  L.Side.with_view(Lo.bare(s), Ec.blank())

def veil.own(l: L.Link, w: L.Who) -> {Hush.side(Ec.veil(Rn.hush(l), w), w) == own(L.Link.side(l, w)) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def own.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Veiled(l, m, w)) -> {own(L.Link.side(m, w)) == own(L.Link.side(l, w)) : L.Side}:
  %veil.own(m, w) : {_ == own(L.Link.side(l, w)) : L.Side}
  %veil.own(l, w) : {Hush.side(Ec.veil(Rn.hush(m), w), w) == _ : L.Side}
  Equal.cong(Rn.Hush, L.Side, z => Hush.side(z, w), Ec.veil(Rn.hush(m), w), Ec.veil(Rn.hush(l), w), e)

def veil.other(b: Bool, l: L.Link, w: L.Who, v: L.Who, e: {L.Who.is_same(w, v) == b : Bool}) -> W.Unless(b, {Hush.side(Ec.veil(Rn.hush(l), w), v) == Lo.bare(L.Link.side(l, v)) : L.Side}):
  match b l w v:
    case True{} _ _ _:
      Unit{}
    case False{} L.Link{+m0, +c0, +s0, +n0, +sh0, +ca0, +a10, +a20, +a30, +pl0, +as0, +ad0, +lo0, +go0} L.Who.one{} L.Who.one{}:
      K.ft({Hush.side(Ec.veil(Rn.hush(L.Link{m0, c0, s0, n0, sh0, ca0, a10, a20, a30, pl0, as0, ad0, lo0, go0}), L.Who.one{}), L.Who.one{}) == Lo.bare(L.Link.side(L.Link{m0, c0, s0, n0, sh0, ca0, a10, a20, a30, pl0, as0, ad0, lo0, go0}, L.Who.one{})) : L.Side}, e)
    case False{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case False{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case False{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case False{} L.Link{+m0, +c0, +s0, +n0, +sh0, +ca0, +a10, +a20, +a30, +pl0, +as0, +ad0, +lo0, +go0} L.Who.two{} L.Who.two{}:
      K.ft({Hush.side(Ec.veil(Rn.hush(L.Link{m0, c0, s0, n0, sh0, ca0, a10, a20, a30, pl0, as0, ad0, lo0, go0}), L.Who.two{}), L.Who.two{}) == Lo.bare(L.Link.side(L.Link{m0, c0, s0, n0, sh0, ca0, a10, a20, a30, pl0, as0, ad0, lo0, go0}, L.Who.two{})) : L.Side}, e)
    case False{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case False{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case False{} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case False{} L.Link{+m0, +c0, +s0, +n0, +sh0, +ca0, +a10, +a20, +a30, +pl0, +as0, +ad0, +lo0, +go0} L.Who.out{} L.Who.out{}:
      K.ft({Hush.side(Ec.veil(Rn.hush(L.Link{m0, c0, s0, n0, sh0, ca0, a10, a20, a30, pl0, as0, ad0, lo0, go0}), L.Who.out{}), L.Who.out{}) == Lo.bare(L.Link.side(L.Link{m0, c0, s0, n0, sh0, ca0, a10, a20, a30, pl0, as0, ad0, lo0, go0}, L.Who.out{})) : L.Side}, e)

def look.if(b: Bool, +l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: Veiled(l, m, w), a: W.Unless(b, {Hush.side(Ec.veil(Rn.hush(l), w), v) == Lo.bare(L.Link.side(l, v)) : L.Side}), c: W.Unless(b, {Hush.side(Ec.veil(Rn.hush(m), w), v) == Lo.bare(L.Link.side(m, v)) : L.Side})) -> W.Unless(b, {Ts.seen(L.Link.side(m, v)) == Ts.seen(L.Link.side(l, v)) : Ts.Seen}):
  match b:
    case True{}:
      Unit{}
    case False{}:
      %Ts.seen.bare(L.Link.side(m, v)) : {_ == Ts.seen(L.Link.side(l, v)) : Ts.Seen}
      %Ts.seen.bare(L.Link.side(l, v)) : {Ts.seen(Lo.bare(L.Link.side(m, v))) == _ : Ts.Seen}
      Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), Lo.bare(L.Link.side(m, v)), Lo.bare(L.Link.side(l, v)), Equal.trans(L.Side, Lo.bare(L.Link.side(m, v)), Hush.side(Ec.veil(Rn.hush(m), w), v), Lo.bare(L.Link.side(l, v)), Equal.sym(L.Side, Hush.side(Ec.veil(Rn.hush(m), w), v), Lo.bare(L.Link.side(m, v)), c),
        Equal.trans(L.Side, Hush.side(Ec.veil(Rn.hush(m), w), v), Hush.side(Ec.veil(Rn.hush(l), w), v), Lo.bare(L.Link.side(l, v)), Equal.cong(Rn.Hush, L.Side, z => Hush.side(z, v), Ec.veil(Rn.hush(m), w), Ec.veil(Rn.hush(l), w), e), a)))

def others.veil(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +e: Veiled(l, m, w)) -> Ta.Others(d, l, m, w):
  Ts.others.same(d, l, m, w, calls.eq(l, m, w, e), W.Three{look.if(L.Who.is_same(w, L.Who.one{}), l, m, w, L.Who.one{}, e, veil.other(L.Who.is_same(w, L.Who.one{}), l, w, L.Who.one{}, {==}), veil.other(L.Who.is_same(w, L.Who.one{}), m, w, L.Who.one{}, {==})), look.if(L.Who.is_same(w, L.Who.two{}), l, m, w, L.Who.two{}, e, veil.other(L.Who.is_same(w, L.Who.two{}), l, w, L.Who.two{}, {==}), veil.other(L.Who.is_same(w, L.Who.two{}), m, w, L.Who.two{}, {==})), look.if(L.Who.is_same(w, L.Who.out{}), l, m, w, L.Who.out{}, e, veil.other(L.Who.is_same(w, L.Who.out{}), l, w, L.Who.out{}, {==}), veil.other(L.Who.is_same(w, L.Who.out{}), m, w, L.Who.out{}, {==}))})

# what the others see, read from it
def of.veil(h: Rn.Hush, w: L.Who) -> Tc.Calm:
  match h w:
    case Rn.Hush{main, cap, slots, _, _, _, two, out, places, ask, asked} L.Who.one{}:
      Tc.Calm{main, cap, slots, Tr.Tree.none{}, R.nothing(), Rw.of.side(two), Rw.of.side(out), places, ask, asked, Nil{}}
    case Rn.Hush{main, cap, slots, _, _, one, _, out, places, ask, asked} L.Who.two{}:
      Tc.Calm{main, cap, slots, Tr.Tree.none{}, Rw.of.side(one), R.nothing(), Rw.of.side(out), places, ask, asked, Nil{}}
    case Rn.Hush{main, cap, slots, _, _, one, two, _, places, ask, asked} L.Who.out{}:
      Tc.Calm{main, cap, slots, Tr.Tree.none{}, Rw.of.side(one), Rw.of.side(two), R.nothing(), places, ask, asked, Nil{}}

def veil.aside(l: L.Link, w: L.Who) -> {of.veil(Ec.veil(Rn.hush(l), w), w) == Rw.of.hush(Rn.hush(l), w) : Tc.Calm}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def quiet.veil(+l: L.Link, +m: L.Link, +w: L.Who, +e: Veiled(l, m, w)) -> R.Quiet(l, m, w):
  Tuple{(%Rw.hush.aside(m, w) : {_ == R.aside(Tc.calm(l), w) : Tc.Calm}; %Rw.hush.aside(l, w) : {Rw.of.hush(Rn.hush(m), w) == _ : Tc.Calm};
      %veil.aside(m, w) : {_ == Rw.of.hush(Rn.hush(l), w) : Tc.Calm}; %veil.aside(l, w) : {of.veil(Ec.veil(Rn.hush(m), w), w) == _ : Tc.Calm};
      Equal.cong(Rn.Hush, Tc.Calm, z => of.veil(z, w), Ec.veil(Rn.hush(m), w), Ec.veil(Rn.hush(l), w), e)), R.older.calls(l, m, calls.eq(l, m, w, e))}

def own.idle(s: L.Side) -> {L.Side.is_idle(own(s)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}

def own.user(s: L.Side) -> {L.Side.user(own(s)) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def own.keys(s: L.Side) -> {L.Side.keys(own(s)) == L.Side.keys(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def own.open(s: L.Side) -> {L.Side.open(own(s)) == L.Side.open(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def idle.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Veiled(l, m, w)) -> {L.Side.is_idle(L.Link.side(m, w)) == L.Side.is_idle(L.Link.side(l, w)) : Bool}:
  %own.idle(L.Link.side(m, w)) : {_ == L.Side.is_idle(L.Link.side(l, w)) : Bool}
  %own.idle(L.Link.side(l, w)) : {L.Side.is_idle(own(L.Link.side(m, w))) == _ : Bool}
  Equal.cong(L.Side, Bool, z => L.Side.is_idle(z), own(L.Link.side(m, w)), own(L.Link.side(l, w)), own.eq(l, m, w, e))

def user.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Veiled(l, m, w)) -> {L.Side.user(L.Link.side(m, w)) == L.Side.user(L.Link.side(l, w)) : Maybe<&2, Ro.Say<L.Body>>}:
  %own.user(L.Link.side(m, w)) : {_ == L.Side.user(L.Link.side(l, w)) : Maybe<&2, Ro.Say<L.Body>>}
  %own.user(L.Link.side(l, w)) : {L.Side.user(own(L.Link.side(m, w))) == _ : Maybe<&2, Ro.Say<L.Body>>}
  Equal.cong(L.Side, Maybe<&2, Ro.Say<L.Body>>, z => L.Side.user(z), own(L.Link.side(m, w)), own(L.Link.side(l, w)), own.eq(l, m, w, e))

def keys.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Veiled(l, m, w)) -> {L.Side.keys(L.Link.side(m, w)) == L.Side.keys(L.Link.side(l, w)) : L.Dict(U32)}:
  %own.keys(L.Link.side(m, w)) : {_ == L.Side.keys(L.Link.side(l, w)) : L.Dict(U32)}
  %own.keys(L.Link.side(l, w)) : {L.Side.keys(own(L.Link.side(m, w))) == _ : L.Dict(U32)}
  Equal.cong(L.Side, L.Dict(U32), z => L.Side.keys(z), own(L.Link.side(m, w)), own(L.Link.side(l, w)), own.eq(l, m, w, e))

def open.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Veiled(l, m, w)) -> {L.Side.open(L.Link.side(m, w)) == L.Side.open(L.Link.side(l, w)) : L.Dict(U32)}:
  %own.open(L.Link.side(m, w)) : {_ == L.Side.open(L.Link.side(l, w)) : L.Dict(U32)}
  %own.open(L.Link.side(l, w)) : {L.Side.open(own(L.Link.side(m, w))) == _ : L.Dict(U32)}
  Equal.cong(L.Side, L.Dict(U32), z => L.Side.open(z), own(L.Link.side(m, w)), own(L.Link.side(l, w)), own.eq(l, m, w, e))

type Gv is Data:
  Gv{l: L.Link, m: L.Link, d: I.Items(), w: L.Who, u: Ro.Talk, ks: L.Us()}

def gave.know(q: Gv) -> Data:
  match q:
    case Gv{l, m, d, w, u, +ks}:
      K.P2(Veiled(l, m, w), K.P2(Ev.Every(c => {Tr.Tree.get(~U32, Ec.cells(m, w), c) == Tb.pick(U32, I.has(ks, c), None{}, Tr.Tree.get(~U32, Ec.cells(l, w), c)) : Maybe<&2, U32>}), Ta.Talks(l, d, w, u)))

def gave.goal(q: Gv, +k: U32) -> Data:
  match q:
    case Gv{+l, +m, +d, +w, +u, +ks}:
      {Ta.role4(d, m, w, k) == Rt.with4(Ta.role4(d, l, w, k), Ro.Table.get(~Bo.Item, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(u)), k)) : Ta.Four}

def gone.item(b: Bool, a: Maybe<&2, U32>, -d: I.Items()) -> {I.by(U32, Bo.Item, Tb.pick(U32, b, None{}, a), n => I.item(d, n)) == Tb.pick(Bo.Item, b, None{}, I.by(U32, Bo.Item, a, n => I.item(d, n))) : Maybe<&2, Bo.Item>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def gave.got(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +ks: L.Us(), +k: U32, +c: {Tr.Tree.get(~U32, Ec.cells(m, w), k) == Tb.pick(U32, I.has(ks, k), None{}, Tr.Tree.get(~U32, Ec.cells(l, w), k)) : Maybe<&2, U32>}, +ht: Ta.Talks(l, d, w, u)) -> {I.role.got(d, m, w, k) == Ro.Table.get(~Bo.Item, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(u)), k) : Maybe<&2, Bo.Item>}:
  %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(u)), k), Tb.pick(Bo.Item, I.has(ks, k), None{}, Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k)), Op.table.cut(~Bo.Item, ks, Ro.Talk.got(u), k)) : {I.role.got(d, m, w, k) == _ : Maybe<&2, Bo.Item>}
  %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k), I.role.got(d, l, w, k), Rh.got.at(l, d, w, u, ht, k)) : {I.role.got(d, m, w, k) == Tb.pick(Bo.Item, I.has(ks, k), None{}, _) : Maybe<&2, Bo.Item>}
  %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Ec.cells(m, w), k), Tb.pick(U32, I.has(ks, k), None{}, Tr.Tree.get(~U32, Ec.cells(l, w), k)), c) : {I.by(U32, Bo.Item, _, n => I.item(d, n)) == Tb.pick(Bo.Item, I.has(ks, k), None{}, I.role.got(d, l, w, k)) : Maybe<&2, Bo.Item>}
  gone.item(I.has(ks, k), Tr.Tree.get(~U32, Ec.cells(l, w), k), d)

def gave.each(+q: Gv, +h: gave.know(q), +k: U32) -> gave.goal(q, k):
  match q h:
    case Gv{+l, +m, +d, +w, +u, +ks} Tuple{+e, Tuple{+c, +ht}}:
      +ec = {calls.eq(l, m, w, e) : {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}
      Ta.four.eq(I.role.got(d, m, w, k), Ro.Table.get(~Bo.Item, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(u)), k), I.role.sent(d, m, w, k), I.role.sent(d, l, w, k), I.role.open(d, m, w, k), I.role.open(d, l, w, k), I.role.work(d, m, w, k), I.role.work(d, l, w, k),
        gave.got(l, m, d, w, u, ks, k, Ev.out(j => {Tr.Tree.get(~U32, Ec.cells(m, w), j) == Tb.pick(U32, I.has(ks, j), None{}, Tr.Tree.get(~U32, Ec.cells(l, w), j)) : Maybe<&2, U32>}, c, k), ht),
        Equal.cong(L.Dict(U32), Maybe<&2, Bo.Item>, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, z, k), n => I.item(d, n)), L.Side.keys(L.Link.side(m, w)), L.Side.keys(L.Link.side(l, w)), keys.eq(l, m, w, e)),
        (%Equal.sym(L.Dict(U32), L.Side.open(L.Link.side(m, w)), L.Side.open(L.Link.side(l, w)), open.eq(l, m, w, e)) : {I.by(U32, Ro.Open, Tr.Tree.get(~U32, _, k), c0 => I.by(L.Call, Ro.Open, I.call(m, c0), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == I.role.open(d, l, w, k) : Maybe<&2, Ro.Open>};
          %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), ec) : {I.by(U32, Ro.Open, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), c0 => I.by(L.Call, Ro.Open, Tr.Tree.get(~L.Call, _, c0), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == I.role.open(d, l, w, k) : Maybe<&2, Ro.Open>}; {==}),
        Equal.cong(L.Dict(L.Call), Maybe<&2, Pa.Offer>, z => I.by(L.Call, Pa.Offer, Tr.Tree.get(~L.Call, z, k), (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), w), I.offer(d, x), None{})), L.Link.calls(m), L.Link.calls(l), ec))

# LAW: the talk without these cells
def talks.gave(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +ks: L.Us(), +g: Ec.Gave(l, m, w, ks), +ht: Ta.Talks(l, d, w, u)) -> Ta.Talks(m, d, w, Sa.with(u, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(u)))):
  match g:
    case Tuple{+e, Tuple{+c, _}}:
      Rt.having(d, l, m, w, u, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(u)), Op.once.cut(~Bo.Item, ks, Ro.Talk.got(u), Rh.once.got(u, Rh.talks.once(l, d, w, u, ht))), ht, Ev.in(~Gv, ~gave.know, ~gave.goal, ~gave.each, Gv{l, m, d, w, u, ks}, Tuple{e, Tuple{c, ht}}))

def with.got(u: Ro.Talk) -> {Sa.with(u, Ro.Talk.got(u)) == u : Ro.Talk}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def evict.hear(u: Ro.Talk, +ks: L.Us(), -main: Bool, -ns: Bo.Names) -> {Ro.Say.hear(Ro.Say.evict{ks}, main, ns, u) == Some{Ro.Heard{Sa.with(u, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(u))), Nil{}}} : Maybe<&2, Ro.Heard>}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def evicted(ks: L.Us(), cs: Ln.Claims()) -> Ln.Claims():
  match ks:
    case Nil{}:
      cs
    case Con{_, _}:
      List.append(&2, Ro.Claim, cs, Nil{})

# the command, when there are cells
def evict.heard(ks: L.Us(), +f: R.Fix, +rev: List<&2, L.Put>, +u: Ro.Talk, +cs: Ln.Claims(), +e: {Ln.heard(f, rev) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> {Ln.heard(f, L.Puts.evict(ks, rev)) == Some{Ro.Heard{Sa.with(u, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(u))), evicted(ks, cs)}} : Maybe<&2, Ro.Heard>}:
  match ks:
    case Nil{}:
      %Equal.sym(Ro.Talk, Sa.with(u, Ro.Talk.got(u)), u, with.got(u)) : {Ln.heard(f, rev) == Some{Ro.Heard{_, cs}} : Maybe<&2, Ro.Heard>}
      e
    case Con{+k, +r}:
      Ra.ok.put(f, R.Fix.l0(f), rev, u, cs, L.Put.evict{Con{k, r}}, Sa.with(u, Ro.Table.cut(~Bo.Item, Con{k, r}, Ro.Talk.got(u))), Nil{}, e, evict.hear(u, Con{k, r}, R.Fix.main(f), R.Fix.ns(f)))

def evict.holds(ks: L.Us(), +r: Ro.Run, +cs: Ln.Claims(), h: Ro.Claims.hold(r, cs)) -> Ro.Claims.hold(r, evicted(ks, cs)):
  match ks:
    case Nil{}:
      h
    case Con{_, _}:
      He.hold.append(r, cs, Nil{}, h, Unit{})

def ready.with(over: Bool, +f: R.Fix, +l: L.Link, +m: L.Link, +u: Ro.Talk, +g: Ro.Blocks(), +rev: List<&2, L.Put>, -r2: List<&2, L.Put>, ho: {over == True{} : Bool}, h: Ln.Ready(f, l, u, over, rev)) -> Ln.Ready(f, m, Sa.with(u, g), over, r2):
  match over:
    case True{}:
      %Equal.sym(Ro.Wait, W.wait(Sa.with(u, g)), W.wait(u), Ra.with.wait(u, g)) : So(Ro.Wait.is_over(_, W.open(Sa.with(u, g))))
      %Equal.sym(Ro.Table(Ro.Open), W.open(Sa.with(u, g)), W.open(u), Ra.with.open(u, g)) : So(Ro.Wait.is_over(W.wait(u), _))
      h
    case False{}:
      K.ff(Ln.Ready(f, m, Sa.with(u, g), False{}, r2), ho)

def evict.at(+f: R.Fix, +l: L.Link, +m: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +ks: L.Us(), +u: Ro.Talk, +cs: Ln.Claims(), +e: {Ln.heard(f, rev) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, +k: Re2.Holds(f, l, over), +ht: Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u), +hr: Ln.Ready(f, l, u, over, rev), +aw: R.Awake(l, R.Fix.w(f)), +us: {L.Side.user(L.Link.side(l, R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, +ho: {over == True{} : Bool},
  g: K.P2(St.Fine(m, Re2.mid0(f, over), Nil{}, 0n, 0n), Ec.Gave(l, m, R.Fix.w(f), ks)), hold: Ro.Claims.hold(R.Fix.r(f), cs), tok: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f))) -> Re2.Ok0(f, L.Line{m, L.Puts.evict(ks, rev), room, over}):
  match g:
    case Tuple{+fm, Tuple{+v, Tuple{+c, +fw}}}:
      Tuple{Sa.with(u, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(u))), Tuple{evicted(ks, cs), Tuple{evict.heard(ks, f, rev, u, cs, e), Tuple{evict.holds(ks, R.Fix.r(f), cs, hold), Tuple{Ln.tokens.calls(R.Fix.r(f), l, m, R.Fix.d(f), calls.eq(l, m, R.Fix.w(f), v), tok),
        Tuple{Re2.holds.of(f, l, m, over, k, over, fm, others.veil(R.Fix.d(f), l, m, R.Fix.w(f), v), fw, quiet.veil(l, m, R.Fix.w(f), v)), Tuple{talks.gave(l, m, R.Fix.d(f), R.Fix.w(f), u, ks, Tuple{v, Tuple{c, fw}}, ht), Tuple{ready.with(over, f, l, m, u, Ro.Table.cut(~Bo.Item, ks, Ro.Talk.got(u)), rev, L.Puts.evict(ks, rev), ho, hr),
          Tuple{(%Equal.sym(Bool, L.Side.is_idle(L.Link.side(m, R.Fix.w(f))), L.Side.is_idle(L.Link.side(l, R.Fix.w(f))), idle.eq(l, m, R.Fix.w(f), v)) : {_ == True{} : Bool}; aw), (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, R.Fix.w(f))), L.Side.user(L.Link.side(l, R.Fix.w(f))), user.eq(l, m, R.Fix.w(f), v)) : {_ == None{} : Maybe<&2, Ro.Say<L.Body>>}; us)}}}}}}}}}

# LAW: the cells of w that nobody needs are gone
def evict(+f: R.Fix, x: L.Line, x1: Re2.Ok0(f, x), +ho: {L.Line.is_over(x) == True{} : Bool}) -> Re2.Ok0(f, L.Line.evict(x, R.Fix.w(f))):
  match x x1:
    case L.Line{+l, +rev, +room, +over} Tuple{+u, Tuple{+cs, Tuple{+e, Tuple{hold, Tuple{tok, Tuple{+k, Tuple{+ht, Tuple{+hr, Tuple{+aw, +us}}}}}}}}}:
      +ks = {Ec.given(Ec.turned(l, R.Fix.w(f))) : L.Us()}
      +m = {Ec.after(Ec.turned(l, R.Fix.w(f)), R.Fix.w(f)) : L.Link}
      +g = {Ec.evict(l, R.Fix.w(f), Re2.mid0(f, over), Nil{}, 0n, 0n, Re2.holds.fine(f, l, over, k)) : K.P2(St.Fine(m, Re2.mid0(f, over), Nil{}, 0n, 0n), Ec.Gave(l, m, R.Fix.w(f), ks))}
      %Equal.sym(L.Line, L.Evicted.line(Ec.turned(l, R.Fix.w(f)), R.Fix.w(f), rev, room, over), L.Line{m, L.Puts.evict(ks, rev), room, over}, Ec.line.is(Ec.turned(l, R.Fix.w(f)), R.Fix.w(f), rev, room, over)) : Re2.Ok0(f, _)
      evict.at(f, l, m, rev, room, over, ks, u, cs, e, k, ht, hr, aw, us, ho, g, hold, tok)

# The step runs
# -------------

def readied(u: Ro.Talk) -> Ro.Talk:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}

def ready.is(u: Ro.Talk, h: So(Ro.Wait.is_over(W.wait(u), W.open(u)))) -> {Ro.Talk.ready(u) == Some{Ro.Heard{readied(u), Nil{}}} : Maybe<&2, Ro.Heard>}:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      %Equal.sym(Bool, Ro.Wait.is_over(wait, open), True{}, h) : {Bool.pick(Maybe<&2, Ro.Heard>, _, Some{Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, Nil{}}}, None{}) == Some{Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, Nil{}}} : Maybe<&2, Ro.Heard>}
      {==}

def readied.tab(u: Ro.Talk, -k: U32) -> {Ta.talk4(readied(u), k) == Ta.talk4(u, k) : Ta.Four}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def readied.once(u: Ro.Talk, h: W.Once(u)) -> W.Once(readied(u)):
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def readied.wait(u: Ro.Talk) -> {W.wait(readied(u)) == Ro.Wait.none{} : Ro.Wait}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

type Rd is Data:
  Rd{u: Ro.Talk}

def rd.know(q: Rd) -> Data:
  Unit

def rd.goal(q: Rd, +k: U32) -> Data:
  match q:
    case Rd{+u}:
      {Ta.talk4(readied(u), k) == Ta.talk4(u, k) : Ta.Four}

def rd.each(+q: Rd, +h: rd.know(q), +k: U32) -> rd.goal(q, k):
  match q:
    case Rd{+u}:
      readied.tab(u, k)

def Rows() -> Data:
  Maybe<&2, List<&2, Ro.Say<L.Body>>>

# l: the link when w starts or not
def Runs(-l: L.Link, -w: L.Who, +b: Bool) -> Data:
  K.P2({L.Side.runs(L.Link.side(l, w)) == b : Bool}, K.P2({L.Side.is_dead(L.Link.side(l, w)) == False{} : Bool}, {L.Side.user(L.Link.side(l, w)) == None{} : Maybe<&2, Ro.Say<L.Body>>}))

# LAW of a start. No row: all that w knows stays. A row: w hears it, and may count on what it says
def Launched(+f: R.Fix, y: L.Launch) -> Type:
  match y:
    case L.Launch{+l, None{}}:
      Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)) & K.P2(Re2.Holds(f, l, False{}), K.P2(Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), R.Fix.t(f)), K.P2(Ln.Waits(l, R.Fix.w(f), R.Fix.t(f)), Runs(l, R.Fix.w(f), False{}))))
    case L.Launch{+l, Some{+ss}}:
      Sigma<Ro.Talk, v => Sigma<Ln.Claims(), cs => {Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, Ln.heap(f)), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f)) == Some{Ro.Heard{v, cs}} : Maybe<&2, Ro.Heard>} & Ro.Claims.hold(R.Fix.r(f), cs) & Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)) &
        K.P2(Re2.Holds(f, l, False{}), K.P2(Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), v), K.P2({W.wait(v) == Ro.Wait.none{} : Ro.Wait}, Runs(l, R.Fix.w(f), True{}))))>>

def runs.of(s: L.Side) -> {L.Side.runs(L.Side.with_runs(s, True{})) == True{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.dead(s: L.Side) -> {L.Side.is_dead(L.Side.with_runs(s, True{})) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.user(s: L.Side) -> {L.Side.user(L.Side.with_runs(s, True{})) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def not.is(b: Bool, h: So(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def run(+f: R.Fix, x: L.Line, x1: Re2.Ok0(f, x), +ho: {L.Line.is_over(x) == True{} : Bool}) -> Launched(f, L.Line.start.if(True{}, x, R.Fix.w(f))):
  match x x1:
    case L.Line{+l, +rev, _, True{}} Tuple{+u, Tuple{+cs, Tuple{+e, Tuple{hold, Tuple{tok, Tuple{+k, Tuple{+ht, Tuple{+hr, Tuple{+aw, +us}}}}}}}}}:
      +s = {L.Side.with_runs(L.Link.side(l, R.Fix.w(f)), True{}) : L.Side}
      +m = {L.Link.set(l, R.Fix.w(f), s) : L.Link}
      +fl = {Re2.holds.fine(f, l, True{}, k) : St.Fine(l, Re2.mid0(f, True{}), Nil{}, 0n, 0n)}
      +hd = {Rc0.dead.no(L.Link.side(l, R.Fix.w(f)), aw) : So(Bool.not(L.Side.is_dead(L.Link.side(l, R.Fix.w(f)))))}
      +es = {Rw.side.set(l, R.Fix.w(f), s) : {L.Link.side(m, R.Fix.w(f)) == s : L.Side}}
      Tuple{readied(u), Tuple{List.append(&2, Ro.Claim, cs, Nil{}), Tuple{He.ready(L.Puts.says(rev, Nil{}), R.Fix.main(f), R.Fix.ns(f), Ln.heap(f), R.Fix.t(f), u, cs, readied(u), e, ready.is(u, hr)), Tuple{He.hold.append(R.Fix.r(f), cs, Nil{}, hold, Unit{}), Tuple{Ln.tokens.calls(R.Fix.r(f), l, m, R.Fix.d(f), At.set.calls(l, R.Fix.w(f), s), tok),
        Tuple{Re2.holds.of(f, l, m, True{}, k, False{}, Tuple{Tr0.to_run(l, R.Fix.d(f), R.Fix.g(f), R.Fix.w(f), Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, I.Due{None{}, None{}}, Fr.fine.spots(l, Re2.mid0(f, True{}), Nil{}, 0n, 0n, fl), hd), Re2.rest.side(l, R.Fix.w(f), s, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, Re2.runs.kept(L.Link.side(l, R.Fix.w(f))), z => Re2.runs.fits(L.Link.side(l, R.Fix.w(f)), z), Fr.fine.rest(l, Re2.mid0(f, True{}), Nil{}, 0n, 0n, fl))},
            Ts.others.set(R.Fix.d(f), l, R.Fix.w(f), s), Re2.shapes.set(l, R.Fix.w(f), s), R.quiet.set(l, R.Fix.w(f), s)),
          Tuple{Ln.talks.same(l, m, R.Fix.d(f), R.Fix.w(f), readied(u), u, ht, Ev.in(~Rd, ~rd.know, ~rd.goal, ~rd.each, Rd{u}, Unit{}), z => readied.once(u, z), At.set.calls(l, R.Fix.w(f), s), Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, R.Fix.w(f))), Ts.seen(s), Ts.seen(L.Link.side(l, R.Fix.w(f))), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(m, R.Fix.w(f)), s, es), Re2.runs.seen(L.Link.side(l, R.Fix.w(f))))),
            Tuple{readied.wait(u), Tuple{(%Equal.sym(L.Side, L.Link.side(m, R.Fix.w(f)), s, es) : {L.Side.runs(_) == True{} : Bool}; runs.of(L.Link.side(l, R.Fix.w(f)))), Tuple{(%Equal.sym(L.Side, L.Link.side(m, R.Fix.w(f)), s, es) : {L.Side.is_dead(_) == False{} : Bool}; %Equal.sym(Bool, L.Side.is_dead(s), L.Side.is_dead(L.Link.side(l, R.Fix.w(f))), runs.dead(L.Link.side(l, R.Fix.w(f)))) : {_ == False{} : Bool}; not.is(L.Side.is_dead(L.Link.side(l, R.Fix.w(f))), hd)),
              (%Equal.sym(L.Side, L.Link.side(m, R.Fix.w(f)), s, es) : {L.Side.user(_) == None{} : Maybe<&2, Ro.Say<L.Body>>}; %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(s), L.Side.user(L.Link.side(l, R.Fix.w(f))), runs.user(L.Link.side(l, R.Fix.w(f)))) : {_ == None{} : Maybe<&2, Ro.Say<L.Body>>}; us)}}}}}}}}}}
    case L.Line{+l, +rev, _, False{}} _:
      K.ff(Launched(f, L.Launch{L.Link.set(l, R.Fix.w(f), L.Side.with_runs(L.Link.side(l, R.Fix.w(f)), True{})), Some{L.Puts.says(rev, Nil{})}}), ho)

def wait(+f: R.Fix, x: L.Line, x1: Re2.Ok0(f, x), +ho: {L.Line.is_over(x) == False{} : Bool}) -> Launched(f, L.Line.start.if(False{}, x, R.Fix.w(f))):
  match x x1:
    case L.Line{+l, +rev, _, True{}} _:
      K.ft(Launched(f, L.Launch{l, None{}}), ho)
    case L.Line{+l, +rev, _, False{}} Tuple{+u, Tuple{_, Tuple{_, Tuple{_, Tuple{tok, Tuple{+k, Tuple{+ht, Tuple{Tuple{_, Tuple{+eu, +hq}}, Tuple{+aw, +us}}}}}}}}}:
      Tuple{tok, Tuple{k, Tuple{(%eu : Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), _); ht), Tuple{(%eu : Ln.Waits(l, R.Fix.w(f), _); hq), Tuple{not.is(L.Side.runs(L.Link.side(l, R.Fix.w(f))), Su.runs.no(L.Link.side(l, R.Fix.w(f)), aw)), Tuple{not.is(L.Side.is_dead(L.Link.side(l, R.Fix.w(f))), Rc0.dead.no(L.Link.side(l, R.Fix.w(f)), aw)), us}}}}}}

def over.line(x: L.Evicted, -o: Bool, -w: L.Who, -rev: List<&2, L.Put>, -room: Nat) -> {L.Line.is_over(L.Evicted.line(x, w, rev, room, o)) == o : Bool}:
  match x:
    case L.Evicted{_, _, _, _, _}:
      {==}

def over.evict(x: L.Line, +w: L.Who) -> {L.Line.is_over(L.Line.evict(x, w)) == L.Line.is_over(x) : Bool}:
  match x:
    case L.Line{+l, rev, room, +o}:
      over.line(L.Evicted.all(L.Side.drops(L.Link.side(l, w)), w, L.Evicted{L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), Nil{})), L.Side.view(L.Link.side(l, w)), Nil{}, L.Link.cap(l), Nil{}}), o, w, rev, room)

def start(+x: L.Line, +f: R.Fix, b: Bool, +e: {L.Line.is_over(x) == b : Bool}, x1: Re2.Ok0(f, x)) -> Launched(f, L.Line.start.if(b, L.Line.last(b, x, R.Fix.w(f)), R.Fix.w(f))):
  match b:
    case True{}:
      run(f, L.Line.evict(x, R.Fix.w(f)), evict(f, x, x1, e), Equal.trans(Bool, L.Line.is_over(L.Line.evict(x, R.Fix.w(f))), L.Line.is_over(x), True{}, over.evict(x, R.Fix.w(f)), e))
    case False{}:
      wait(f, x, x1, e)

# LAW: a role that can start hears a right row, or nothing changes for it
def launch(+f: R.Fix, +l: L.Link, +e0: {R.Fix.l0(f) == l : L.Link}, +fl: St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), hb: Bl.Blocks(l, R.mean(f)), ha: R.Awake(l, R.Fix.w(f)), ht: Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), R.Fix.t(f)), hq: Ln.Waits(l, R.Fix.w(f), R.Fix.t(f)), +hu: Ln.Speaks(f, L.Side.user(L.Link.side(l, R.Fix.w(f)))), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), tk: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f))) -> Launched(f, L.Link.launch.if(True{}, l, R.Fix.w(f))):
  +x = {L.Link.line(R.Fix.w(f), L.Line{l, Nil{}, L.Link.cap(l), L.Wait.is_none(L.Side.wait(L.Link.side(l, R.Fix.w(f))))}) : L.Line}
  start(x, f, L.Line.is_over(x), {==}, Re2.line(f, l, L.Link.cap(l), e0, fl, hb, ha, ht, hq, hu, hw, hm, tk))
