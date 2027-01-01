# What a role said, step by step
# ==============================
#
# The state between two words of a message, and what the others see of one word.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./traces.bend as Tc
import ./stops.bend as St
import ./blocks.bend as Bl
import ./firm.bend as Fm
import ./talks.bend as Ta
import ./rows.bend as R
import ./told_law.bend as Tl

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What stays of the link
# ----------------------

# the request to be said, and the word that w has of the user
type Own is Data:
  Own{ask: Maybe<&2, L.Body>, word: Maybe<&2, Ro.Say<L.Body>>}

def own(+l: L.Link, +w: L.Who) -> Own:
  Own{L.Link.ask(l), L.Side.user(L.Link.side(l, w))}

type View is Data:
  View{side: Tl.Aside, own: Own}

def view(+l: L.Link, +w: L.Who) -> View:
  View{Tl.aside(l, w), own(l, w)}

def Keep(+l: L.Link, +m: L.Link, +w: L.Who) -> Data:
  {view(m, w) == view(l, w) : View}

def View.side(v: View) -> Tl.Aside:
  match v:
    case View{a, _}:
      a

def View.own(v: View) -> Own:
  match v:
    case View{_, a}:
      a

def keep.then(+l: L.Link, +m: L.Link, +n: L.Link, +w: L.Who, a: Keep(l, m, w), b: Keep(m, n, w)) -> Keep(l, n, w):
  Equal.trans(View, view(n, w), view(m, w), view(l, w), b, a)

def keep.aside(+l: L.Link, +m: L.Link, +w: L.Who, a: Keep(l, m, w)) -> {Tl.aside(m, w) == Tl.aside(l, w) : Tl.Aside}:
  Equal.cong(View, Tl.Aside, z => View.side(z), view(m, w), view(l, w), a)

def keep.own(+l: L.Link, +m: L.Link, +w: L.Who, a: Keep(l, m, w)) -> {own(m, w) == own(l, w) : Own}:
  Equal.cong(View, Own, z => View.own(z), view(m, w), view(l, w), a)

def Own.ask(v: Own) -> Maybe<&2, L.Body>:
  match v:
    case Own{a, _}:
      a

def Own.word(v: Own) -> Maybe<&2, Ro.Say<L.Body>>:
  match v:
    case Own{_, a}:
      a

def word.of(c: Tc.CalmSide) -> Maybe<&2, Ro.Say<L.Body>>:
  match c:
    case Tc.CalmSide{_, _, _, _, _, a, _, _}:
      a

def at.who(w: L.Who, a: Tc.CalmSide, b: Tc.CalmSide, c: Tc.CalmSide) -> Maybe<&2, Ro.Say<L.Body>>:
  match w:
    case L.Who.one{}:
      word.of(a)
    case L.Who.two{}:
      word.of(b)
    case L.Who.out{}:
      word.of(c)

def word.is(s: L.Side) -> {word.of(Tc.calm.side(s)) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def hide(v: L.Who, w: L.Who, s: Tc.CalmSide) -> Tc.CalmSide:
  Bool.pick(Tc.CalmSide, L.Who.is_same(v, w), R.nothing(), R.less(s))

def of.calm(c: Tc.Calm, +w: L.Who) -> View:
  match c:
    case Tc.Calm{main, cap, slots, _, +one, +two, +out, _, ask, asked, gone}:
      View{Tl.Aside{main, cap, slots, hide(L.Who.one{}, w, one), hide(L.Who.two{}, w, two), hide(L.Who.out{}, w, out), asked, gone}, Own{ask, at.who(w, one, two, out)}}

def calm.is(l: L.Link, w: L.Who) -> {of.calm(Tc.calm(l), w) == view(l, w) : View}:
  match l w:
    case L.Link{main, cap, slots, _, _, _, +one, two, out, _, ask, asked, _, gone} L.Who.one{}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, View, z => View{Tl.Aside{main, cap, slots, R.nothing(), R.less(Tc.calm.side(two)), R.less(Tc.calm.side(out)), asked, gone}, Own{ask, z}}, word.of(Tc.calm.side(one)), L.Side.user(one), word.is(one))
    case L.Link{main, cap, slots, _, _, _, one, +two, out, _, ask, asked, _, gone} L.Who.two{}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, View, z => View{Tl.Aside{main, cap, slots, R.less(Tc.calm.side(one)), R.nothing(), R.less(Tc.calm.side(out)), asked, gone}, Own{ask, z}}, word.of(Tc.calm.side(two)), L.Side.user(two), word.is(two))
    case L.Link{main, cap, slots, _, _, _, one, two, +out, _, ask, asked, _, gone} L.Who.out{}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, View, z => View{Tl.Aside{main, cap, slots, R.less(Tc.calm.side(one)), R.less(Tc.calm.side(two)), R.nothing(), asked, gone}, Own{ask, z}}, word.of(Tc.calm.side(out)), L.Side.user(out), word.is(out))

def keep.calm(+l: L.Link, +m: L.Link, +w: L.Who, e: {Tc.calm(m) == Tc.calm(l) : Tc.Calm}) -> Keep(l, m, w):
  %calm.is(m, w) : {_ == view(l, w) : View}
  %calm.is(l, w) : {of.calm(Tc.calm(m), w) == _ : View}
  Equal.cong(Tc.Calm, View, z => of.calm(z, w), Tc.calm(m), Tc.calm(l), e)

def of.still(s: Fm.Still) -> Tc.CalmSide:
  match s:
    case Fm.Still{view, keys, _, wait, awaits, drops, user, runs, is_dead}:
      Tc.CalmSide{view, keys, wait, awaits, drops, user, runs, is_dead}

def of.firm(h: Fm.Firm, +w: L.Who) -> View:
  match h:
    case Fm.Firm{main, cap, slots, _, _, +one, +two, +out, ask, asked, _, gone}:
      View{Tl.Aside{main, cap, slots, hide(L.Who.one{}, w, of.still(one)), hide(L.Who.two{}, w, of.still(two)), hide(L.Who.out{}, w, of.still(out)), asked, gone}, Own{ask, at.who(w, of.still(one), of.still(two), of.still(out))}}

def firm.is(l: L.Link, w: L.Who) -> {of.firm(Fm.firm(l), w) == view(l, w) : View}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def keep.firm(+l: L.Link, +m: L.Link, +w: L.Who, e: Fm.Same(l, m)) -> Keep(l, m, w):
  %firm.is(m, w) : {_ == view(l, w) : View}
  %firm.is(l, w) : {of.firm(Fm.firm(m), w) == _ : View}
  Equal.cong(Fm.Firm, View, z => of.firm(z, w), Fm.firm(m), Fm.firm(l), e)

# only the side w changes
def keep.set(l: L.Link, w: L.Who, s: L.Side, e: {L.Side.user(s) == L.Side.user(L.Link.side(l, w)) : Maybe<&2, Ro.Say<L.Body>>}) -> Keep(l, L.Link.set(l, w, s), w):
  match l w:
    case L.Link{main, cap, slots, _, _, _, one, two, out, _, ask, asked, _, gone} L.Who.one{}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, View, z => View{Tl.Aside{main, cap, slots, R.nothing(), R.less(Tc.calm.side(two)), R.less(Tc.calm.side(out)), asked, gone}, Own{ask, z}}, L.Side.user(s), L.Side.user(one), e)
    case L.Link{main, cap, slots, _, _, _, one, two, out, _, ask, asked, _, gone} L.Who.two{}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, View, z => View{Tl.Aside{main, cap, slots, R.less(Tc.calm.side(one)), R.nothing(), R.less(Tc.calm.side(out)), asked, gone}, Own{ask, z}}, L.Side.user(s), L.Side.user(two), e)
    case L.Link{main, cap, slots, _, _, _, one, two, out, _, ask, asked, _, gone} L.Who.out{}:
      Equal.cong(Maybe<&2, Ro.Say<L.Body>>, View, z => View{Tl.Aside{main, cap, slots, R.less(Tc.calm.side(one)), R.less(Tc.calm.side(two)), R.nothing(), asked, gone}, Own{ask, z}}, L.Side.user(s), L.Side.user(out), e)

def keys.word(s: L.Side, -k: L.Dict(U32)) -> {L.Side.user(L.Side.with_keys(s, k)) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# What stays of the talk
# ----------------------

type Frame is Data:
  Frame{wait: Ro.Wait, rest: List<&2, I.Bs()>, asked: List<&2, I.Bs()>}

def frame(t: Ro.Talk) -> Frame:
  match t:
    case Ro.Talk{_, _, _, wait, _, _, rest, asked}:
      Frame{wait, rest, asked}

def Kin(-t: Ro.Talk, -v: Ro.Talk) -> Data:
  {frame(v) == frame(t) : Frame}

def Frame.wait(x: Frame) -> Ro.Wait:
  match x:
    case Frame{a, _, _}:
      a

def Frame.rest(x: Frame) -> List<&2, I.Bs()>:
  match x:
    case Frame{_, a, _}:
      a

def Frame.asked(x: Frame) -> List<&2, I.Bs()>:
  match x:
    case Frame{_, _, a}:
      a

def wait.is(t: Ro.Talk) -> {Frame.wait(frame(t)) == W.wait(t) : Ro.Wait}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def rest.is(t: Ro.Talk) -> {Frame.rest(frame(t)) == W.rest(t) : List<&2, I.Bs()>}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def asked.is(t: Ro.Talk) -> {Frame.asked(frame(t)) == W.asked(t) : List<&2, I.Bs()>}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def kin.wait(+t: Ro.Talk, +v: Ro.Talk, e: Kin(t, v)) -> {W.wait(v) == W.wait(t) : Ro.Wait}:
  %wait.is(v) : {_ == W.wait(t) : Ro.Wait}
  %wait.is(t) : {Frame.wait(frame(v)) == _ : Ro.Wait}
  Equal.cong(Frame, Ro.Wait, z => Frame.wait(z), frame(v), frame(t), e)

def kin.rest(+t: Ro.Talk, +v: Ro.Talk, e: Kin(t, v)) -> {W.rest(v) == W.rest(t) : List<&2, I.Bs()>}:
  %rest.is(v) : {_ == W.rest(t) : List<&2, I.Bs()>}
  %rest.is(t) : {Frame.rest(frame(v)) == _ : List<&2, I.Bs()>}
  Equal.cong(Frame, List<&2, I.Bs()>, z => Frame.rest(z), frame(v), frame(t), e)

def kin.asked(+t: Ro.Talk, +v: Ro.Talk, e: Kin(t, v)) -> {W.asked(v) == W.asked(t) : List<&2, I.Bs()>}:
  %asked.is(v) : {_ == W.asked(t) : List<&2, I.Bs()>}
  %asked.is(t) : {Frame.asked(frame(v)) == _ : List<&2, I.Bs()>}
  Equal.cong(Frame, List<&2, I.Bs()>, z => Frame.asked(z), frame(v), frame(t), e)

# The calls and the bodies
# ------------------------

def unless(b: Bool, -P: Data, h: P) -> W.Unless(b, P):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h

type Trio is Data:
  Trio{l: L.Link, m: L.Link, n: L.Link, w: L.Who}

def few.know(q: Trio) -> Data:
  match q:
    case Trio{l, m, _, _}:
      R.Older(l, m)

def few.goal(q: Trio, +k: U32) -> Data:
  match q:
    case Trio{l, +m, _, +w}:
      Tl.Older.at(l, m, w, k)

def few.each(+q: Trio, +h: few.know(q), +k: U32) -> few.goal(q, k):
  match q:
    case Trio{+l, +m, _, +w}:
      unless(I.c.from(m, k, w), Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k)), Ev.out(j => Tc.Few(Tc.Opn, Tc.opn(m, j), Tc.opn(l, j)), h, k))

# nothing new is open
def older.few(+l: L.Link, +m: L.Link, +w: L.Who, +h: R.Older(l, m)) -> Ev.Every(k => Tl.Older.at(l, m, w, k)):
  Ev.in(~Trio, ~few.know, ~few.goal, ~few.each, Trio{l, m, m, w}, h)

def of.who(x: Tc.Opn, w: L.Who) -> Bool:
  match x:
    case Tc.Opn{_, v, _, _, _}:
      L.Who.is_same(v, w)

def from.is(m: Maybe<&2, L.Call>, -x: Tc.Opn, +w: L.Who, h: {I.by(L.Call, Tc.Opn, m, Tc.Call.opn) == Some{x} : Maybe<&2, Tc.Opn>}) -> {I.there(L.Call, m, z => L.Who.is_same(L.Call.from(z), w)) == of.who(x, w) : Bool}:
  match m:
    case Some{L.Call{+n, +v, +t, +u, +r, True{}, _, _, _, _}}:
      %K.some.inj(Tc.Opn, Tc.Opn{n, v, t, u, r}, x, h) : {L.Who.is_same(v, w) == of.who(_, w) : Bool}
      {==}
    case Some{L.Call{_, +v, _, _, _, False{}, _, _, _, _}}:
      K.none.some(Tc.Opn, {L.Who.is_same(v, w) == of.who(x, w) : Bool}, x, h)
    case None{}:
      K.none.some(Tc.Opn, {False{} == of.who(x, w) : Bool}, x, h)

def older.if(b: Bool, c: Bool, n: Maybe<&2, Tc.Opn>, -m: Maybe<&2, Tc.Opn>, -o: Maybe<&2, Tc.Opn>, +w: L.Who, hb: @+x: Tc.Opn -> {n == Some{x} : Maybe<&2, Tc.Opn>} -> {b == of.who(x, w) : Bool}, hc: @+x: Tc.Opn -> {m == Some{x} : Maybe<&2, Tc.Opn>} -> {c == of.who(x, w) : Bool},
  f: W.Unless(c, Tc.Few(Tc.Opn, m, o)), g: W.Unless(b, Tc.Few(Tc.Opn, n, m))) -> W.Unless(b, Tc.Few(Tc.Opn, n, o)):
  match b c n:
    case True{} _ _:
      Unit{}
    case False{} False{} Some{x}:
      Tc.few.then(Tc.Opn, Some{x}, m, o, g, f)
    case False{} False{} None{}:
      Unit{}
    case False{} True{} None{}:
      Unit{}
    case False{} True{} Some{+x}:
      K.ft(Tc.Few(Tc.Opn, Some{x}, o), Equal.trans(Bool, True{}, of.who(x, w), False{}, hc(x)(g), Equal.sym(Bool, False{}, of.who(x, w), hb(x)({==}))))

def older.know(q: Trio) -> Data:
  match q:
    case Trio{l, m, n, w}:
      K.P2(Ev.Every(k => Tl.Older.at(l, m, w, k)), Ev.Every(k => Tl.Older.at(m, n, w, k)))

def older.goal(q: Trio, +k: U32) -> Data:
  match q:
    case Trio{l, _, +n, +w}:
      Tl.Older.at(l, n, w, k)

def older.each(+q: Trio, +h: older.know(q), +k: U32) -> older.goal(q, k):
  match q h:
    case Trio{+l, +m, +n, +w} Tuple{+a, +b}:
      older.if(I.c.from(n, k, w), I.c.from(m, k, w), Tc.opn(n, k), Tc.opn(m, k), Tc.opn(l, k), w, +x => e => from.is(I.call(n, k), x, w, e), +x => e => from.is(I.call(m, k), x, w, e), Ev.out(j => Tl.Older.at(l, m, w, j), a, k), Ev.out(j => Tl.Older.at(m, n, w, j), b, k))

type Heaps is Data:
  Heaps{a: L.Dict(T.Bytes()), b: L.Dict(T.Bytes()), c: L.Dict(T.Bytes())}

def Fewer(-a: L.Dict(T.Bytes()), -b: L.Dict(T.Bytes())) -> Data:
  Ev.Every(n => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), a, n), Tr.Tree.get(~T.Bytes(), b, n)))

def bytes.know(q: Heaps) -> Data:
  match q:
    case Heaps{a, b, c}:
      K.P2(Fewer(a, b), Fewer(b, c))

def bytes.goal(q: Heaps, +n: U32) -> Data:
  match q:
    case Heaps{a, _, c}:
      Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), a, n), Tr.Tree.get(~T.Bytes(), c, n))

def bytes.each(+q: Heaps, +h: bytes.know(q), +n: U32) -> bytes.goal(q, n):
  match q h:
    case Heaps{+a, +b, +c} Tuple{+x, +y}:
      Tc.few.then(T.Bytes(), Tr.Tree.get(~T.Bytes(), a, n), Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~T.Bytes(), c, n), Ev.out(j => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), a, j), Tr.Tree.get(~T.Bytes(), b, j)), x, n), Ev.out(j => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, j), Tr.Tree.get(~T.Bytes(), c, j)), y, n))

def self.know(q: Heaps) -> Data:
  Unit

def self.goal(q: Heaps, +n: U32) -> Data:
  match q:
    case Heaps{a, _, _}:
      Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), a, n), Tr.Tree.get(~T.Bytes(), a, n))

def self.each(+q: Heaps, +h: Unit, +n: U32) -> self.goal(q, n):
  match q:
    case Heaps{+a, _, _}:
      Tc.few.same(T.Bytes(), Tr.Tree.get(~T.Bytes(), a, n))

def fewer.self(+a: L.Dict(T.Bytes())) -> Fewer(a, a):
  Ev.in(~Heaps, ~self.know, ~self.goal, ~self.each, Heaps{a, a, a}, Unit{})

# The talks of the others
# -----------------------

type Pairs is Data:
  Pairs{d: I.Items(), l: L.Link, e: I.Items(), m: L.Link, f: I.Items(), n: L.Link, v: L.Who}

def same.know(q: Pairs) -> Data:
  match q:
    case Pairs{d, l, e, m, f, n, v}:
      K.P2(Ev.Every(k => Tl.Same.at(d, l, e, m, v, k)), Ev.Every(k => Tl.Same.at(e, m, f, n, v, k)))

def same.goal(q: Pairs, +k: U32) -> Data:
  match q:
    case Pairs{d, l, _, _, f, n, v}:
      Tl.Same.at(d, l, f, n, v, k)

def same.each(+q: Pairs, +h: same.know(q), +k: U32) -> same.goal(q, k):
  match q h:
    case Pairs{+d, +l, +e, +m, +f, +n, +v} Tuple{+a, +b}:
      Equal.trans(Ta.Four, Ta.side4(f, n, v, k), Ta.side4(e, m, v, k), Ta.side4(d, l, v, k), Ev.out(j => Tl.Same.at(e, m, f, n, v, j), b, k), Ev.out(j => Tl.Same.at(d, l, e, m, v, j), a, k))

def same.if(b: Bool, +d: I.Items(), +l: L.Link, +e: I.Items(), +m: L.Link, +f: I.Items(), +n: L.Link, +v: L.Who, x: W.Unless(b, Ev.Every(k => Tl.Same.at(d, l, e, m, v, k))), y: W.Unless(b, Ev.Every(k => Tl.Same.at(e, m, f, n, v, k)))) -> W.Unless(b, Ev.Every(k => Tl.Same.at(d, l, f, n, v, k))):
  match b x y:
    case True{} _ _:
      Unit{}
    case False{} +x1 +y1:
      Ev.in(~Pairs, ~same.know, ~same.goal, ~same.each, Pairs{d, l, e, m, f, n, v}, Tuple{x1, y1})

def Others(-w: L.Who, -d: I.Items(), -l: L.Link, -e: I.Items(), -m: L.Link) -> Data:
  W.Sides(v => W.Unless(L.Who.is_same(w, v), Ev.Every(k => Tl.Same.at(d, l, e, m, v, k))))

def others.then(+w: L.Who, +d: I.Items(), +l: L.Link, +e: I.Items(), +m: L.Link, +f: I.Items(), +n: L.Link, a: Others(w, d, l, e, m), b: Others(w, e, m, f, n)) -> Others(w, d, l, f, n):
  match a b:
    case W.Three{a1, a2, a3} W.Three{b1, b2, b3}:
      W.Three{same.if(L.Who.is_same(w, L.Who.one{}), d, l, e, m, f, n, L.Who.one{}, a1, b1), same.if(L.Who.is_same(w, L.Who.two{}), d, l, e, m, f, n, L.Who.two{}, a2, b2), same.if(L.Who.is_same(w, L.Who.out{}), d, l, e, m, f, n, L.Who.out{}, a3, b3)}

# Two words are one
# -----------------

def beside.then(+w: L.Who, +d: I.Items(), +l: L.Link, +b: L.Dict(T.Bytes()), +e: I.Items(), +m: L.Link, +c: L.Dict(T.Bytes()), +f: I.Items(), +n: L.Link, +h: L.Dict(T.Bytes()), x: Tl.Beside.of(w, d, l, b, e, m, c), y: Tl.Beside.of(w, e, m, c, f, n, h)) -> Tl.Beside.of(w, d, l, b, f, n, h):
  match x y:
    case Tuple{x1, Tuple{x2, Tuple{+x3, +x4}}} Tuple{y1, Tuple{y2, Tuple{+y3, +y4}}}:
      Tuple{Equal.trans(Tl.Aside, Tl.aside(n, w), Tl.aside(m, w), Tl.aside(l, w), y1, x1), Tuple{others.then(w, d, l, e, m, f, n, x2, y2),
        Tuple{Ev.in(~Trio, ~older.know, ~older.goal, ~older.each, Trio{l, m, n, w}, Tuple{x3, y3}), Ev.in(~Heaps, ~bytes.know, ~bytes.goal, ~bytes.each, Heaps{b, c, h}, Tuple{x4, y4})}}}

# only calls, and what the sides know of them
def beside.calls(+w: L.Who, +d: I.Items(), +l: L.Link, +b: L.Dict(T.Bytes()), +m: L.Link, k: Keep(l, m, w), o: Ta.Others(d, l, m, w), +q: R.Older(l, m)) -> Tl.Beside.of(w, d, l, b, d, m, b):
  Tuple{keep.aside(l, m, w, k), Tuple{o, Tuple{older.few(l, m, w, q), fewer.self(b)}}}

# The state
# ---------

def row(w: L.Who) -> I.Row:
  I.Row{w, Nil{}, Nil{}, Nil{}, Nil{}}

# w waits for nothing now, whatever the link says
def mid(+y: R.Fix) -> St.Mid:
  R.mid(y, True{}, row(R.Fix.w(y)))

def Fine(+y: R.Fix) -> Data:
  St.Fine(R.Fix.l0(y), mid(y), Nil{}, 0n, 0n)

# y: the link, the talk of w and the ghosts now
def Now(+y: R.Fix) -> Data:
  K.P2(Fine(y), K.P2(Bl.Blocks(R.Fix.l0(y), R.mean(y)), K.P2(Ta.Talks(R.Fix.l0(y), R.Fix.d(y), R.Fix.w(y), R.Fix.t(y)), R.Awake(R.Fix.l0(y), R.Fix.w(y)))))

# from f to y
def Since(+f: R.Fix, +y: R.Fix) -> Data:
  K.P2(Tl.Beside.of(R.Fix.w(f), R.Fix.d(f), R.Fix.l0(f), R.Fix.b(f), R.Fix.d(y), R.Fix.l0(y), R.Fix.b(y)), K.P2({own(R.Fix.l0(y), R.Fix.w(f)) == own(R.Fix.l0(f), R.Fix.w(f)) : Own}, Kin(R.Fix.t(f), R.Fix.t(y))))

def since.then(+f: R.Fix, +y: R.Fix, +z: R.Fix, +e: {R.Fix.w(y) == R.Fix.w(f) : L.Who}, a: Since(f, y), b: Since(y, z)) -> Since(f, z):
  match a b:
    case Tuple{a1, Tuple{a2, a3}} Tuple{b1, Tuple{b2, b3}}:
      Tuple{beside.then(R.Fix.w(f), R.Fix.d(f), R.Fix.l0(f), R.Fix.b(f), R.Fix.d(y), R.Fix.l0(y), R.Fix.b(y), R.Fix.d(z), R.Fix.l0(z), R.Fix.b(z), a1, (%e : Tl.Beside.of(_, R.Fix.d(y), R.Fix.l0(y), R.Fix.b(y), R.Fix.d(z), R.Fix.l0(z), R.Fix.b(z)); b1)),
        Tuple{Equal.trans(Own, own(R.Fix.l0(z), R.Fix.w(f)), own(R.Fix.l0(y), R.Fix.w(f)), own(R.Fix.l0(f), R.Fix.w(f)), (%e : {own(R.Fix.l0(z), _) == own(R.Fix.l0(y), _) : Own}; b2), a2), Equal.trans(Frame, frame(R.Fix.t(z)), frame(R.Fix.t(y)), frame(R.Fix.t(f)), b3, a3)}}
