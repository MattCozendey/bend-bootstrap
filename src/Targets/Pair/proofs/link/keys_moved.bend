# The keys of a side change
# =========================
#
# Only the side w gets other keys. The other talks see nothing, and the talk of w has other blocks.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./opens.bend as Op
import ./tables.bend as Tb
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./release_run.bend as Rn
import ./rows.bend as R
import ./row_start.bend as Rw
import ./left.bend as Gs
import ./look.bend as Lo
import ./going.bend as Go
import ./bond.bend as Bd
import ./kids_read.bend as Kr
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# t: the new keys
def Moved(-l: L.Link, -m: L.Link, -d: I.Items(), +w: L.Who, -t: L.Dict(U32)) -> Data:
  K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, K.P2({Ts.seen(L.Link.side(m, w)) == Ts.Seen{L.Side.view(L.Link.side(l, w)), t, L.Side.open(L.Link.side(l, w))} : Ts.Seen},
    K.P2(Ta.Others(d, l, m, w), K.P2(R.Quiet(l, m, w), K.P2(R.Awake(m, w), {Gs.left(m) == Gs.left(l) : Gs.Left})))))

def with.seen(s: L.Side, -t: L.Dict(U32)) -> {Ts.seen(L.Side.with_keys(s, t)) == Ts.Seen{L.Side.view(s), t, L.Side.open(s)} : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with.idle(s: L.Side, -t: L.Dict(U32), h: So(L.Side.is_idle(s))) -> So(L.Side.is_idle(L.Side.with_keys(s, t))):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      h
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      h
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      h

def with.old(s: L.Side, -t: L.Dict(U32)) -> {Gs.old(L.Side.with_keys(s, t)) == Gs.old(s) : Gs.Old}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def idle.bare(s: L.Side) -> {L.Side.is_idle(Lo.bare(s)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      {==}

def hush.idle(+l: L.Link, +m: L.Link, +w: L.Who, e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}, h: R.Awake(l, w)) -> R.Awake(m, w):
  %idle.bare(L.Link.side(m, w)) : So(_)
  %Equal.sym(L.Side, Lo.bare(L.Link.side(m, w)), Lo.bare(L.Link.side(l, w)), Rn.side.eq(l, m, w, e)) : So(L.Side.is_idle(_))
  %Equal.sym(Bool, L.Side.is_idle(Lo.bare(L.Link.side(l, w))), L.Side.is_idle(L.Link.side(l, w)), idle.bare(L.Link.side(l, w))) : So(_)
  h

def seen.is(s: L.Side) -> {Ts.seen(s) == Ts.Seen{L.Side.view(s), L.Side.keys(s), L.Side.open(s)} : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with.t(z: Ts.Seen, t: L.Dict(U32)) -> Ts.Seen:
  match z:
    case Ts.Seen{v, _, o}:
      Ts.Seen{v, t, o}

# the same view and tickets
def seen.over(+s: L.Side, +s1: L.Side, +t: L.Dict(U32), e: {Ts.seen(s1) == Ts.seen(s) : Ts.Seen}) -> {Ts.Seen{L.Side.view(s1), t, L.Side.open(s1)} == Ts.Seen{L.Side.view(s), t, L.Side.open(s)} : Ts.Seen}:
  Equal.trans(Ts.Seen, Ts.Seen{L.Side.view(s1), t, L.Side.open(s1)}, with.t(Ts.seen(s1), t), Ts.Seen{L.Side.view(s), t, L.Side.open(s)}, Equal.cong(Ts.Seen, Ts.Seen, z => with.t(z, t), Ts.Seen{L.Side.view(s1), L.Side.keys(s1), L.Side.open(s1)}, Ts.seen(s1), Equal.sym(Ts.Seen, Ts.seen(s1), Ts.Seen{L.Side.view(s1), L.Side.keys(s1), L.Side.open(s1)}, seen.is(s1))),
    Equal.trans(Ts.Seen, with.t(Ts.seen(s1), t), with.t(Ts.seen(s), t), Ts.Seen{L.Side.view(s), t, L.Side.open(s)}, Equal.cong(Ts.Seen, Ts.Seen, z => with.t(z, t), Ts.seen(s1), Ts.seen(s), e), Equal.cong(Ts.Seen, Ts.Seen, z => with.t(z, t), Ts.seen(s), Ts.Seen{L.Side.view(s), L.Side.keys(s), L.Side.open(s)}, seen.is(s))))

def set.keys.quiet(+l1: L.Link, +w: L.Who, +t: L.Dict(U32)) -> R.Quiet(l1, L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), w):
  R.quiet.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t))

def near.hush(-l: L.Link, -m: L.Link, h: Go.Near(l, m)) -> {Rn.hush(m) == Rn.hush(l) : Rn.Hush}:
  match h:
    case Tuple{a, _}:
      a

def near.fewer(-l: L.Link, -m: L.Link, h: Go.Near(l, m)) -> Rn.Fewer(l, m):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def near.left(-l: L.Link, -m: L.Link, h: Go.Near(l, m)) -> {Gs.left(m) == Gs.left(l) : Gs.Left}:
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

# LAW: steps that change the keys of w alone
def moved(+l: L.Link, +l1: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +t: L.Dict(U32), +e1: {Rn.hush(l1) == Rn.hush(l) : Rn.Hush}, +g1: {Gs.left(l1) == Gs.left(l) : Gs.Left}, +n: Go.Near(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), m), +aw: R.Awake(l, w)) -> Moved(l, m, d, w, t):
  +e2 = {near.hush(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), m, n) : {Rn.hush(m) == Rn.hush(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t))) : Rn.Hush}}
  Tuple{Equal.trans(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t))), L.Link.calls(l), Rn.calls.eq(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), m, e2), Equal.trans(L.Dict(L.Call), L.Link.calls(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t))), L.Link.calls(l1), L.Link.calls(l), At.set.calls(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), Rn.calls.eq(l, l1, e1))),
    Tuple{Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, w)), Ts.seen(L.Link.side(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), w)), Ts.Seen{L.Side.view(L.Link.side(l, w)), t, L.Side.open(L.Link.side(l, w))}, Ts.seen.hush(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), m, w, e2),
        (%Equal.sym(L.Side, L.Link.side(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), w), L.Side.with_keys(L.Link.side(l1, w), t), Rw.side.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t))) : {Ts.seen(_) == Ts.Seen{L.Side.view(L.Link.side(l, w)), t, L.Side.open(L.Link.side(l, w))} : Ts.Seen};
          Equal.trans(Ts.Seen, Ts.seen(L.Side.with_keys(L.Link.side(l1, w), t)), Ts.Seen{L.Side.view(L.Link.side(l1, w)), t, L.Side.open(L.Link.side(l1, w))}, Ts.Seen{L.Side.view(L.Link.side(l, w)), t, L.Side.open(L.Link.side(l, w))}, with.seen(L.Link.side(l1, w), t), seen.over(L.Link.side(l, w), L.Link.side(l1, w), t, Ts.seen.hush(l, l1, w, e1))))),
      Tuple{Ts.others.then(d, l, l1, m, w, Ts.others.hush(d, l, l1, w, e1), Ts.others.then(d, l1, L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), m, w, Ts.others.set(d, l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), Ts.others.hush(d, L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), m, w, e2))),
        Tuple{R.quiet.then(l, l1, m, w, Rw.quiet.hush(l, l1, w, e1), R.quiet.then(l1, L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), m, w, set.keys.quiet(l1, w, t), Rw.quiet.hush(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), m, w, e2))),
          Tuple{hush.idle(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), m, w, e2, (%Equal.sym(L.Side, L.Link.side(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), w), L.Side.with_keys(L.Link.side(l1, w), t), Rw.side.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t))) : So(L.Side.is_idle(_)); with.idle(L.Link.side(l1, w), t, hush.idle(l, l1, w, e1, aw)))),
            Equal.trans(Gs.Left, Gs.left(m), Gs.left(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t))), Gs.left(l), near.left(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t)), m, n), Equal.trans(Gs.Left, Gs.left(L.Link.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t))), Gs.left(l1), Gs.left(l), Gs.set(l1, w, L.Side.with_keys(L.Link.side(l1, w), t), w, with.old(L.Link.side(l1, w), t)), g1))}}}}}

# The talk of w
# -------------

def Four.sent.to(z: Ta.Four, x: Maybe<&2, Bo.Item>) -> Ta.Four:
  match z:
    case Ta.Four{a, _, c, e}:
      Ta.Four{a, x, c, e}

def Four.got.to(z: Ta.Four, x: Maybe<&2, Bo.Item>) -> Ta.Four:
  match z:
    case Ta.Four{_, b, c, e}:
      Ta.Four{x, b, c, e}

def Four.to(w: L.Who, z: Ta.Four, x: Maybe<&2, Bo.Item>) -> Ta.Four:
  match w:
    case L.Who.one{}:
      Four.sent.to(z, x)
    case L.Who.two{}:
      Four.sent.to(z, x)
    case L.Who.out{}:
      Four.got.to(z, x)

def talk.to(w: L.Who, u: Ro.Talk, -t: Ro.Blocks(), -k: U32) -> {Ta.talk4(Kr.with(w, u, t), k) == Four.to(w, Ta.talk4(u, k), Ro.Table.get(~Bo.Item, t, k)) : Ta.Four}:
  match w u:
    case L.Who.one{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.two{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}
    case L.Who.out{} Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def side.to(w: L.Who, -d: I.Items(), -cs: L.Dict(L.Call), s: Ts.Seen, -t: L.Dict(U32), -k: U32) -> {Ts.side.of(d, cs, with.t(s, t), w, k) == Four.to(w, Ts.side.of(d, cs, s, w, k), Kr.key(d, t, k)) : Ta.Four}:
  match w s:
    case L.Who.one{} Ts.Seen{_, _, _}:
      {==}
    case L.Who.two{} Ts.Seen{_, _, _}:
      {==}
    case L.Who.out{} Ts.Seen{_, _, _}:
      {==}

def once.to(w: L.Who, u: Ro.Talk, -t: Ro.Blocks(), o: Op.Once(~Bo.Item, t), h: W.Once(u)) -> W.Once(Kr.with(w, u, t)):
  match w u h:
    case L.Who.one{} Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, Tuple{_, c}}:
      Tuple{a, Tuple{o, c}}
    case L.Who.two{} Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, Tuple{_, c}}:
      Tuple{a, Tuple{o, c}}
    case L.Who.out{} Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, c}:
      Tuple{o, c}

type Tb7 is Data:
  Tb7{l: L.Link, m: L.Link, d: I.Items(), w: L.Who, u: Ro.Talk, t: L.Dict(U32), tab: Ro.Blocks()}

def tab.know(q: Tb7) -> Data:
  match q:
    case Tb7{l, m, d, +w, u, t, tab}:
      K.P2(Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(d, l, w, k) : Ta.Four}), K.P2(Kr.Reads(tab, t, d), K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, {Ts.seen(L.Link.side(m, w)) == with.t(Ts.seen(L.Link.side(l, w)), t) : Ts.Seen})))

def tab.goal(q: Tb7, +k: U32) -> Data:
  match q:
    case Tb7{_, +m, +d, +w, +u, _, +tab}:
      {Ta.talk4(Kr.with(w, u, tab), k) == Ta.side4(d, m, w, k) : Ta.Four}

def tab.each(+q: Tb7, +h: tab.know(q), +k: U32) -> tab.goal(q, k):
  match q h:
    case Tb7{+l, +m, +d, +w, +u, +t, +tab} Tuple{+a, Tuple{+r, Tuple{+ec, +es}}}:
      %Equal.sym(Ta.Four, Ta.talk4(Kr.with(w, u, tab), k), Four.to(w, Ta.talk4(u, k), Ro.Table.get(~Bo.Item, tab, k)), talk.to(w, u, tab, k)) : {_ == Ta.side4(d, m, w, k) : Ta.Four}
      %Equal.sym(Ta.Four, Ta.side4(d, m, w, k), Ts.side.of(d, L.Link.calls(m), Ts.seen(L.Link.side(m, w)), w, k), Ts.side.is(d, m, w, k)) : {Four.to(w, Ta.talk4(u, k), Ro.Table.get(~Bo.Item, tab, k)) == _ : Ta.Four}
      %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), ec) : {Four.to(w, Ta.talk4(u, k), Ro.Table.get(~Bo.Item, tab, k)) == Ts.side.of(d, _, Ts.seen(L.Link.side(m, w)), w, k) : Ta.Four}
      %Equal.sym(Ts.Seen, Ts.seen(L.Link.side(m, w)), with.t(Ts.seen(L.Link.side(l, w)), t), es) : {Four.to(w, Ta.talk4(u, k), Ro.Table.get(~Bo.Item, tab, k)) == Ts.side.of(d, L.Link.calls(l), _, w, k) : Ta.Four}
      %Equal.sym(Ta.Four, Ts.side.of(d, L.Link.calls(l), with.t(Ts.seen(L.Link.side(l, w)), t), w, k), Four.to(w, Ts.side.of(d, L.Link.calls(l), Ts.seen(L.Link.side(l, w)), w, k), Kr.key(d, t, k)), side.to(w, d, L.Link.calls(l), Ts.seen(L.Link.side(l, w)), t, k)) :
        {Four.to(w, Ta.talk4(u, k), Ro.Table.get(~Bo.Item, tab, k)) == _ : Ta.Four}
      %Ts.side.is(d, l, w, k) : {Four.to(w, Ta.talk4(u, k), Ro.Table.get(~Bo.Item, tab, k)) == Four.to(w, _, Kr.key(d, t, k)) : Ta.Four}
      %Ev.out(i => {Ta.talk4(u, i) == Ta.side4(d, l, w, i) : Ta.Four}, a, k) : {Four.to(w, Ta.talk4(u, k), Ro.Table.get(~Bo.Item, tab, k)) == Four.to(w, _, Kr.key(d, t, k)) : Ta.Four}
      Equal.cong(Maybe<&2, Bo.Item>, Ta.Four, z => Four.to(w, Ta.talk4(u, k), z), Ro.Table.get(~Bo.Item, tab, k), Kr.key(d, t, k), Ev.out(i => {Ro.Table.get(~Bo.Item, tab, i) == Kr.key(d, t, i) : Maybe<&2, Bo.Item>}, r, k))

# LAW: the talk of w with other blocks
def tabs(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +t: L.Dict(U32), +tab: Ro.Blocks(), +r: Kr.Reads(tab, t, d), o: Op.Once(~Bo.Item, tab), +ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, es: {Ts.seen(L.Link.side(m, w)) == Ts.Seen{L.Side.view(L.Link.side(l, w)), t, L.Side.open(L.Link.side(l, w))} : Ts.Seen}, h: Bd.Tabs(l, d, w, u)) -> Bd.Tabs(m, d, w, Kr.with(w, u, tab)):
  match h:
    case Tuple{+a, b}:
      Tuple{Ev.in(~Tb7, ~tab.know, ~tab.goal, ~tab.each, Tb7{l, m, d, w, u, t, tab}, Tuple{a, Tuple{r, Tuple{ec,
          Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, w)), Ts.Seen{L.Side.view(L.Link.side(l, w)), t, L.Side.open(L.Link.side(l, w))}, with.t(Ts.seen(L.Link.side(l, w)), t), es, Equal.sym(Ts.Seen, with.t(Ts.seen(L.Link.side(l, w)), t), Ts.Seen{L.Side.view(L.Link.side(l, w)), t, L.Side.open(L.Link.side(l, w))}, Equal.cong(Ts.Seen, Ts.Seen, z => with.t(z, t), Ts.seen(L.Link.side(l, w)), Ts.Seen{L.Side.view(L.Link.side(l, w)), L.Side.keys(L.Link.side(l, w)), L.Side.open(L.Link.side(l, w))}, seen.is(L.Link.side(l, w)))))}}}), once.to(w, u, tab, o, b)}

# The new blocks
# --------------

type Rp is Data:
  Rp{tab: Ro.Blocks(), t: L.Dict(U32), d: I.Items(), k: U32, n: U32, x: Bo.Item}

def put.know(q: Rp) -> Data:
  match q:
    case Rp{tab, t, d, _, n, x}:
      K.P2(Kr.Reads(tab, t, d), {I.item(d, n) == Some{x} : Maybe<&2, Bo.Item>})

def put.goal(q: Rp, +j: U32) -> Data:
  match q:
    case Rp{+tab, +t, +d, +k, +n, +x}:
      {Ro.Table.get(~Bo.Item, Ro.Table.put(~Bo.Item, tab, k, x), j) == Kr.key(d, Tr.Tree.add(~U32, t, k, n), j) : Maybe<&2, Bo.Item>}

def put.if(b: Bool, +d: I.Items(), +n: U32, +x: Bo.Item, -m: Maybe<&2, Bo.Item>, -a: Maybe<&2, U32>, e: {I.item(d, n) == Some{x} : Maybe<&2, Bo.Item>}, h: {m == I.by(U32, Bo.Item, a, i => I.item(d, i)) : Maybe<&2, Bo.Item>}) -> {Tb.pick(Bo.Item, b, Some{x}, m) == I.by(U32, Bo.Item, Tb.pick(U32, b, Some{n}, a), i => I.item(d, i)) : Maybe<&2, Bo.Item>}:
  match b:
    case True{}:
      Equal.sym(Maybe<&2, Bo.Item>, I.item(d, n), Some{x}, e)
    case False{}:
      h

def put.each(+q: Rp, +h: put.know(q), +j: U32) -> put.goal(q, j):
  match q h:
    case Rp{+tab, +t, +d, +k, +n, +x} Tuple{+a, +e}:
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Table.put(~Bo.Item, tab, k, x), j), Tb.pick(Bo.Item, U32.is_eq(k, j), Some{x}, Ro.Table.get(~Bo.Item, tab, j)), Tb.table.put(~Bo.Item, tab, k, x, j)) : {_ == Kr.key(d, Tr.Tree.add(~U32, t, k, n), j) : Maybe<&2, Bo.Item>}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, t, k, n), j), Tb.pick(U32, U32.is_eq(k, j), Some{n}, Tr.Tree.get(~U32, t, j)), Tb.dict.add(~U32, t, k, n, j)) : {Tb.pick(Bo.Item, U32.is_eq(k, j), Some{x}, Ro.Table.get(~Bo.Item, tab, j)) == I.by(U32, Bo.Item, _, i => I.item(d, i)) : Maybe<&2, Bo.Item>}
      put.if(U32.is_eq(k, j), d, n, x, Ro.Table.get(~Bo.Item, tab, j), Tr.Tree.get(~U32, t, j), e, Ev.out(i => {Ro.Table.get(~Bo.Item, tab, i) == Kr.key(d, t, i) : Maybe<&2, Bo.Item>}, a, j))

def reads.put(+tab: Ro.Blocks(), +t: L.Dict(U32), +d: I.Items(), +k: U32, +n: U32, +x: Bo.Item, +a: Kr.Reads(tab, t, d), +e: {I.item(d, n) == Some{x} : Maybe<&2, Bo.Item>}) -> Kr.Reads(Ro.Table.put(~Bo.Item, tab, k, x), Tr.Tree.add(~U32, t, k, n), d):
  Ev.in(~Rp, ~put.know, ~put.goal, ~put.each, Rp{tab, t, d, k, n, x}, Tuple{a, e})

def del.know(q: Rp) -> Data:
  match q:
    case Rp{tab, t, d, _, _, _}:
      Kr.Reads(tab, t, d)

def del.goal(q: Rp, +j: U32) -> Data:
  match q:
    case Rp{+tab, +t, +d, +k, _, _}:
      {Ro.Table.get(~Bo.Item, Ro.Table.del(~Bo.Item, tab, k), j) == Kr.key(d, Tr.Tree.del(~U32, t, k), j) : Maybe<&2, Bo.Item>}

def del.if(b: Bool, +d: I.Items(), -m: Maybe<&2, Bo.Item>, -a: Maybe<&2, U32>, h: {m == I.by(U32, Bo.Item, a, i => I.item(d, i)) : Maybe<&2, Bo.Item>}) -> {Tb.pick(Bo.Item, b, None{}, m) == I.by(U32, Bo.Item, Tb.pick(U32, b, None{}, a), i => I.item(d, i)) : Maybe<&2, Bo.Item>}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def del.each(+q: Rp, +h: del.know(q), +j: U32) -> del.goal(q, j):
  match q:
    case Rp{+tab, +t, +d, +k, _, _}:
      %Equal.sym(Maybe<&2, Bo.Item>, Ro.Table.get(~Bo.Item, Ro.Table.del(~Bo.Item, tab, k), j), Tb.pick(Bo.Item, U32.is_eq(k, j), None{}, Ro.Table.get(~Bo.Item, tab, j)), Tb.table.del(~Bo.Item, tab, k, j)) : {_ == Kr.key(d, Tr.Tree.del(~U32, t, k), j) : Maybe<&2, Bo.Item>}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), j), Tb.pick(U32, U32.is_eq(k, j), None{}, Tr.Tree.get(~U32, t, j)), Tb.dict.del(~U32, t, k, j)) : {Tb.pick(Bo.Item, U32.is_eq(k, j), None{}, Ro.Table.get(~Bo.Item, tab, j)) == I.by(U32, Bo.Item, _, i => I.item(d, i)) : Maybe<&2, Bo.Item>}
      del.if(U32.is_eq(k, j), d, Ro.Table.get(~Bo.Item, tab, j), Tr.Tree.get(~U32, t, j), Ev.out(i => {Ro.Table.get(~Bo.Item, tab, i) == Kr.key(d, t, i) : Maybe<&2, Bo.Item>}, h, j))

def reads.del(+tab: Ro.Blocks(), +t: L.Dict(U32), +d: I.Items(), +k: U32, +a: Kr.Reads(tab, t, d)) -> Kr.Reads(Ro.Table.del(~Bo.Item, tab, k), Tr.Tree.del(~U32, t, k), d):
  Ev.in(~Rp, ~del.know, ~del.goal, ~del.each, Rp{tab, t, d, k, 0, Bo.Item.val{Fl.Val.nil{}}}, a)

def once.said(w: L.Who, u: Ro.Talk, h: W.Once(u)) -> Op.Once(~Bo.Item, Kr.said(w, u)):
  match w u h:
    case L.Who.one{} Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{b, _}}:
      b
    case L.Who.two{} Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{b, _}}:
      b
    case L.Who.out{} Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, _}:
      a
