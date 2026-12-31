# The marks while calls end
# =========================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./marks.bend as Ma
import ./keys.bend as Ks

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def near(s: L.Side) -> L.Marks():
  L.Side.near(s)

# the marks of v stay as they are, and are right
def Kept(+v: L.Who, +l: L.Link, +m: L.Link) -> Data:
  K.P2({Ma.near(m, v) == Ma.near(l, v) : L.Marks()}, Ma.Marks(v, m))

def right(-v: L.Who, -l: L.Link, -m: L.Link, a: Kept(v, l, m)) -> Ma.Marks(v, m):
  match a:
    case Tuple{_, h}:
      h

def then(-v: L.Who, -l: L.Link, -m: L.Link, -n: L.Link, a: Kept(v, l, m), b: Kept(v, m, n)) -> Kept(v, l, n):
  match a b:
    case Tuple{e, _} Tuple{f, h}:
      Tuple{Equal.trans(L.Marks(), Ma.near(n, v), Ma.near(m, v), Ma.near(l, v), f, e), h}

def self(-v: L.Who, -l: L.Link, h: Ma.Marks(v, l)) -> Kept(v, l, l):
  Tuple{{==}, h}

# the same calls and the same marks
def same(+v: L.Who, +l: L.Link, +m: L.Link, +e: {L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}, +f: {Ma.near(m, v) == Ma.near(l, v) : L.Marks()}, h: Ma.Marks(v, l)) -> Kept(v, l, m):
  Tuple{f, (%Equal.sym(Ma.Calls(), L.Link.calls(m), L.Link.calls(l), e) : K.P2(Ma.Table(v, _, Ma.near(m, v)), Ks.Fit(Unit, Ma.near(m, v))); %Equal.sym(L.Marks(), Ma.near(m, v), Ma.near(l, v), f) : K.P2(Ma.Table(v, L.Link.calls(l), _), Ks.Fit(Unit, _)); h)}

# Sides
# -----

def set.near(l: L.Link, w: L.Who, -s: L.Side, v: L.Who, e: {near(s) == near(L.Link.side(l, w)) : L.Marks()}) -> {Ma.near(L.Link.set(l, w, s), v) == Ma.near(l, v) : L.Marks()}:
  match l w v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.one{}:
      e
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.two{}:
      e
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.out{}:
      e

def set(+v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, +h: Ma.Marks(v, l), +e: {near(s) == near(L.Link.side(l, w)) : L.Marks()}) -> Kept(v, l, L.Link.set(l, w, s)):
  same(v, l, L.Link.set(l, w, s), At.set.calls(l, w, s), set.near(l, w, s, v, e), h)

def open.near(s: L.Side, -x: L.Dict(U32)) -> {near(L.Side.with_open(s, x)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def view.near(s: L.Side, -x: L.View) -> {near(L.Side.with_view(s, x)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def drops.near(s: L.Side, -x: L.Us()) -> {near(L.Side.with_drops(s, x)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def news.near(s: L.Side, -x: L.News) -> {near(L.Side.with_news(s, x)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keys.near(s: L.Side, -x: L.Dict(U32)) -> {near(L.Side.with_keys(s, x)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wait.near(s: L.Side, -x: L.Wait) -> {near(L.Side.with_wait(s, x)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.near(s: L.Side, -x: Bool) -> {near(L.Side.with_runs(s, x)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user.near(s: L.Side, -x: Maybe<&2, Ro.Say<L.Body>>) -> {near(L.Side.with_user(s, x)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def unheard.near(s: L.Side) -> {near(L.Side.unheard(s)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def work.near(s: L.Side, -x: U32) -> {near(L.Side.add_work(s, x)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def push.near(s: L.Side, -b: Bool, -x: L.What, -c: U32) -> {near(L.Side.push(s, b, x, c)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rests.near(s: L.Side, -x: L.Wait, -a: L.Marks(), -f: L.Us()) -> {near(L.Side.rests(s, x, a, f)) == near(s) : L.Marks()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def work.near.if(b: Bool, s: L.Side, -c: U32) -> {near(L.Side.del_work.if(b, s, c)) == near(s) : L.Marks()}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def push.if(b: Bool, +v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, +h: Ma.Marks(v, l), e: {near(s) == near(L.Link.side(l, w)) : L.Marks()}) -> Kept(v, l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      self(v, l, h)
    case False{}:
      set(v, l, w, s, h, e)

def push(+v: L.Who, +l: L.Link, +w: L.Who, +b: Bool, +x: L.What, +c: U32, h: Ma.Marks(v, l)) -> Kept(v, l, L.Link.push(l, w, b, x, c)):
  +s = {L.Link.side(l, w) : L.Side}
  push.if(L.Side.is_dead(s), v, l, w, L.Side.push(s, b, x, c), h, push.near(s, b, x, c))

def unopen(+v: L.Who, +l: L.Link, +w: L.Who, +t: U32, h: Ma.Marks(v, l)) -> Kept(v, l, L.Link.unopen(l, w, t)):
  +s = {L.Link.side(l, w) : L.Side}
  +o = {Tr.Tree.del(~U32, L.Side.open(s), t) : L.Dict(U32)}
  set(v, l, w, L.Side.with_open(s, o), h, open.near(s, o))

def del_work(+v: L.Who, +l: L.Link, +w: L.Who, +c: U32, h: Ma.Marks(v, l)) -> Kept(v, l, L.Link.del_work(l, w, c)):
  +s = {L.Link.side(l, w) : L.Side}
  set(v, l, w, L.Side.del_work(s, c), h, work.near.if(L.Dict.has(~Unit, L.Side.work(s), c), s, c))

# Calls
# -----

# the call that is there, or none
def there(m: Maybe<&2, L.Call>, +v: L.Who) -> So(Tt.so(I.there(L.Call, m, x => Ma.live(v, x)), Ma.live(v, Maybe.default(&2, L.Call, m, L.Call.none())))):
  match m:
    case Some{+x}:
      At.so.refl(Ma.live(v, x))
    case None{}:
      {==}

# a mark says that its call lives
def marked(+v: L.Who, +l: L.Link, +c: U32, h: Ma.Marks(v, l)) -> So(Tt.so(L.Dict.has(~Unit, Ma.near(l, v), c), Ma.live(v, L.Link.call(l, c)))):
  Ma.so.then(L.Dict.has(~Unit, Ma.near(l, v), c), Ma.lives(v, L.Link.calls(l), c), Ma.live(v, L.Link.call(l, c)), Ev.out(k => Ma.At(v, L.Link.calls(l), Ma.near(l, v), k), Ma.table(v, l, h), c), there(I.call(l, c), v))

def put.near(l: L.Link, -c: U32, -y: L.Call, v: L.Who) -> {Ma.near(L.Link.put(l, c, y), v) == Ma.near(l, v) : L.Marks()}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def put.any(+v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Ma.Marks(v, l), +g: So(Tt.so(L.Dict.has(~Unit, Ma.near(l, v), c), Ma.live(v, y)))) -> Kept(v, l, L.Link.put(l, c, y)):
  Tuple{put.near(l, c, y, v), (%Equal.sym(L.Marks(), Ma.near(L.Link.put(l, c, y), v), Ma.near(l, v), put.near(l, c, y, v)) : K.P2(Ma.Table(v, L.Link.calls(L.Link.put(l, c, y)), _), Ks.Fit(Unit, _));
    %Equal.sym(Ma.Calls(), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : K.P2(Ma.Table(v, _, Ma.near(l, v)), Ks.Fit(Unit, Ma.near(l, v))); Tuple{Ma.table.put(v, L.Link.calls(l), Ma.near(l, v), c, y, Ma.table(v, l, h), g), Ma.fit(v, l, h)})}

# the same call with something else that says nothing of its life
def put(+v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Ma.Marks(v, l), e: {Ma.live(v, L.Link.call(l, c)) == Ma.live(v, y) : Bool}) -> Kept(v, l, L.Link.put(l, c, y)):
  put.any(v, l, c, y, h, (%e : So(Tt.so(L.Dict.has(~Unit, Ma.near(l, v), c), _)); marked(v, l, c, h)))

def edit.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Ma.Marks(v, l), e: {Ma.live(v, L.Link.call(l, c)) == Ma.live(v, y) : Bool}) -> Kept(v, l, L.Link.edit.if(b, l, c, y)):
  match b:
    case True{}:
      put(v, l, c, y, h, e)
    case False{}:
      self(v, l, h)

def runs.live(x: L.Call, -r: L.Runs, -v: L.Who) -> {Ma.live(v, x) == Ma.live(v, L.Call.with_runs(x, r)) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def parts.live(x: L.Call, -r: L.Marks(), -v: L.Who) -> {Ma.live(v, x) == Ma.live(v, L.Call.with_parts(x, r)) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def away.live(x: L.Call, -r: L.Marks(), -v: L.Who) -> {Ma.live(v, x) == Ma.live(v, L.Call.with_away(x, r)) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

# The end of an offer
# -------------------

def who.eq(a: L.Who, b: L.Who, h: So(L.Who.is_same(a, b))) -> {a == b : L.Who}:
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

def far.same(l: L.Link, w: L.Who, -c: U32) -> {Ma.near(L.Link.far(l, w, c), w) == Tr.Tree.del(~Unit, Ma.near(l, w), c) : L.Marks()}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def far.other(l: L.Link, w: L.Who, -c: U32, v: L.Who, h: {L.Who.is_same(w, v) == False{} : Bool}) -> {Ma.near(L.Link.far(l, w, c), v) == Ma.near(l, v) : L.Marks()}:
  match l w v:
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, +pl, +q, +qs, +lo, +go} L.Who.one{} L.Who.one{}:
      K.ft({Ma.near(L.Link.far(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.one{}, c), L.Who.one{}) == Ma.near(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.one{}) : L.Marks()}, h)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, +pl, +q, +qs, +lo, +go} L.Who.two{} L.Who.two{}:
      K.ft({Ma.near(L.Link.far(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.two{}, c), L.Who.two{}) == Ma.near(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.two{}) : L.Marks()}, h)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, +pl, +q, +qs, +lo, +go} L.Who.out{} L.Who.out{}:
      K.ft({Ma.near(L.Link.far(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.out{}, c), L.Who.out{}) == Ma.near(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.out{}) : L.Marks()}, h)

def no.mark(a: Bool, -b: Bool, -c: Bool, g: So(Tt.so(a, b)), e: {b == False{} : Bool}) -> So(Tt.so(a, c)):
  match a:
    case True{}:
      K.ff(So(c), Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, e), g))
    case False{}:
      {==}

# p: the link when the call c of w has ended or has its answer. The mark that w had of it goes
def far(b: Bool, +v: L.Who, +l: L.Link, +p: L.Link, +c: U32, +y: L.Call, +w: L.Who, +ec: {L.Link.calls(p) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, y) : Ma.Calls()}, +en: {Ma.near(p, v) == Ma.near(l, v) : L.Marks()}, +h: Ma.Marks(v, l),
  g: So(Tt.so(L.Dict.has(~Unit, Ma.near(l, v), c), L.Who.is_same(w, v))), +e: {L.Who.is_same(w, v) == b : Bool}) -> Ma.Marks(v, L.Link.far(p, w, c)):
  match b:
    case True{}:
      +q = {who.eq(w, v, e) : {w == v : L.Who}}
      %Equal.sym(Ma.Calls(), L.Link.calls(L.Link.far(p, w, c)), L.Link.calls(p), At.set.calls(p, w, L.Side.with_near(L.Link.side(p, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(p, w)), c)))) : K.P2(Ma.Table(v, _, Ma.near(L.Link.far(p, w, c), v)), Ks.Fit(Unit, Ma.near(L.Link.far(p, w, c), v)))
      %Equal.sym(Ma.Calls(), L.Link.calls(p), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), ec) : K.P2(Ma.Table(v, _, Ma.near(L.Link.far(p, w, c), v)), Ks.Fit(Unit, Ma.near(L.Link.far(p, w, c), v)))
      %Equal.sym(L.Who, w, v, q) : K.P2(Ma.Table(v, Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), Ma.near(L.Link.far(p, _, c), v)), Ks.Fit(Unit, Ma.near(L.Link.far(p, _, c), v)))
      %Equal.sym(L.Marks(), Ma.near(L.Link.far(p, v, c), v), Tr.Tree.del(~Unit, Ma.near(p, v), c), far.same(p, v, c)) : K.P2(Ma.Table(v, Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), _), Ks.Fit(Unit, _))
      %Equal.sym(L.Marks(), Ma.near(p, v), Ma.near(l, v), en) : K.P2(Ma.Table(v, Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), Tr.Tree.del(~Unit, _, c)), Ks.Fit(Unit, Tr.Tree.del(~Unit, _, c)))
      Tuple{Ma.table.cut(v, L.Link.calls(l), Ma.near(l, v), c, y, Ma.table(v, l, h)), Ks.fit.del(~Unit, Ma.near(l, v), c, Ma.fit(v, l, h))}
    case False{}:
      %Equal.sym(Ma.Calls(), L.Link.calls(L.Link.far(p, w, c)), L.Link.calls(p), At.set.calls(p, w, L.Side.with_near(L.Link.side(p, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(p, w)), c)))) : K.P2(Ma.Table(v, _, Ma.near(L.Link.far(p, w, c), v)), Ks.Fit(Unit, Ma.near(L.Link.far(p, w, c), v)))
      %Equal.sym(Ma.Calls(), L.Link.calls(p), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), ec) : K.P2(Ma.Table(v, _, Ma.near(L.Link.far(p, w, c), v)), Ks.Fit(Unit, Ma.near(L.Link.far(p, w, c), v)))
      %Equal.sym(L.Marks(), Ma.near(L.Link.far(p, w, c), v), Ma.near(p, v), far.other(p, w, c, v, e)) : K.P2(Ma.Table(v, Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), _), Ks.Fit(Unit, _))
      %Equal.sym(L.Marks(), Ma.near(p, v), Ma.near(l, v), en) : K.P2(Ma.Table(v, Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), _), Ks.Fit(Unit, _))
      Tuple{Ma.table.put(v, L.Link.calls(l), Ma.near(l, v), c, y, Ma.table(v, l, h), no.mark(L.Dict.has(~Unit, Ma.near(l, v), c), L.Who.is_same(w, v), Ma.live(v, y), g, e)), Ma.fit(v, l, h)}
