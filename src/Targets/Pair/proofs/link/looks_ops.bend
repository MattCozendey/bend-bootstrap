# What a side looks at stays while calls end
# ==========================================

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
import ./looks.bend as Lk
import ./keys.bend as Ks

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def near(s: L.Side) -> Lk.Seen:
  Lk.see(s)

# the marks of v stay as they are, and are right
def Kept(+v: L.Who, +l: L.Link, +m: L.Link) -> Data:
  K.P2({Lk.seen(m, v) == Lk.seen(l, v) : Lk.Seen}, Lk.Looks(v, m))

def right(-v: L.Who, -l: L.Link, -m: L.Link, a: Kept(v, l, m)) -> Lk.Looks(v, m):
  match a:
    case Tuple{_, h}:
      h

def then(-v: L.Who, -l: L.Link, -m: L.Link, -n: L.Link, a: Kept(v, l, m), b: Kept(v, m, n)) -> Kept(v, l, n):
  match a b:
    case Tuple{e, _} Tuple{f, h}:
      Tuple{Equal.trans(Lk.Seen, Lk.seen(n, v), Lk.seen(m, v), Lk.seen(l, v), f, e), h}

def self(-v: L.Who, -l: L.Link, h: Lk.Looks(v, l)) -> Kept(v, l, l):
  Tuple{{==}, h}

# Sides
# -----

def same(+v: L.Who, +l: L.Link, +m: L.Link, +f: {Lk.seen(m, v) == Lk.seen(l, v) : Lk.Seen}, h: Lk.Looks(v, l)) -> Kept(v, l, m):
  Tuple{f, (%Equal.sym(Lk.Seen, Lk.seen(m, v), Lk.seen(l, v), f) : Lk.Sees(_); h)}

def set.near(l: L.Link, w: L.Who, -s: L.Side, v: L.Who, e: {near(s) == near(L.Link.side(l, w)) : Lk.Seen}) -> {Lk.seen(L.Link.set(l, w, s), v) == Lk.seen(l, v) : Lk.Seen}:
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

def set(+v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, +h: Lk.Looks(v, l), +e: {near(s) == near(L.Link.side(l, w)) : Lk.Seen}) -> Kept(v, l, L.Link.set(l, w, s)):
  same(v, l, L.Link.set(l, w, s), set.near(l, w, s, v, e), h)

def open.near(s: L.Side, -x: L.Dict(U32)) -> {near(L.Side.with_open(s, x)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def mark.near(s: L.Side, -x: L.Marks()) -> {near(L.Side.with_near(s, x)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def view.near(s: L.Side, -x: L.View) -> {near(L.Side.with_view(s, x)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def drops.near(s: L.Side, -x: L.Us()) -> {near(L.Side.with_drops(s, x)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def news.near(s: L.Side, -x: L.News) -> {near(L.Side.with_news(s, x)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keys.near(s: L.Side, -x: L.Dict(U32)) -> {near(L.Side.with_keys(s, x)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.near(s: L.Side, -x: Bool) -> {near(L.Side.with_runs(s, x)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user.near(s: L.Side, -x: Maybe<&2, Ro.Say<L.Body>>) -> {near(L.Side.with_user(s, x)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def unheard.near(s: L.Side) -> {near(L.Side.unheard(s)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def work.near(s: L.Side, -x: U32) -> {near(L.Side.add_work(s, x)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def push.near(s: L.Side, -b: Bool, -x: L.What, -c: U32) -> {near(L.Side.push(s, b, x, c)) == near(s) : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def work.near.if(b: Bool, s: L.Side, -c: U32) -> {near(L.Side.del_work.if(b, s, c)) == near(s) : Lk.Seen}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def push.if(b: Bool, +v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, +h: Lk.Looks(v, l), e: {near(s) == near(L.Link.side(l, w)) : Lk.Seen}) -> Kept(v, l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      self(v, l, h)
    case False{}:
      set(v, l, w, s, h, e)

def push(+v: L.Who, +l: L.Link, +w: L.Who, +b: Bool, +x: L.What, +c: U32, h: Lk.Looks(v, l)) -> Kept(v, l, L.Link.push(l, w, b, x, c)):
  +s = {L.Link.side(l, w) : L.Side}
  push.if(L.Side.is_dead(s), v, l, w, L.Side.push(s, b, x, c), h, push.near(s, b, x, c))

def unopen(+v: L.Who, +l: L.Link, +w: L.Who, +t: U32, h: Lk.Looks(v, l)) -> Kept(v, l, L.Link.unopen(l, w, t)):
  +s = {L.Link.side(l, w) : L.Side}
  +o = {Tr.Tree.del(~U32, L.Side.open(s), t) : L.Dict(U32)}
  set(v, l, w, L.Side.with_open(s, o), h, open.near(s, o))

def del_work(+v: L.Who, +l: L.Link, +w: L.Who, +c: U32, h: Lk.Looks(v, l)) -> Kept(v, l, L.Link.del_work(l, w, c)):
  +s = {L.Link.side(l, w) : L.Side}
  set(v, l, w, L.Side.del_work(s, c), h, work.near.if(L.Dict.has(~Unit, L.Side.work(s), c), s, c))

# Calls
# -----

def put.near(l: L.Link, -c: U32, -y: L.Call, v: L.Who) -> {Lk.seen(L.Link.put(l, c, y), v) == Lk.seen(l, v) : Lk.Seen}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# The end of an offer
# -------------------

def put(+v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Lk.Looks(v, l)) -> Kept(v, l, L.Link.put(l, c, y)):
  same(v, l, L.Link.put(l, c, y), put.near(l, c, y, v), h)

def edit.if(b: Bool, +v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Lk.Looks(v, l)) -> Kept(v, l, L.Link.edit.if(b, l, c, y)):
  match b:
    case True{}:
      put(v, l, c, y, h)
    case False{}:
      self(v, l, h)

def far(+v: L.Who, +l: L.Link, +w: L.Who, +c: U32, +h: Lk.Looks(v, l)) -> Kept(v, l, L.Link.far(l, w, c)):
  +s = {L.Link.side(l, w) : L.Side}
  +t = {Tr.Tree.del(~Unit, L.Side.near(s), c) : L.Marks()}
  set(v, l, w, L.Side.with_near(s, t), h, mark.near(s, t))
