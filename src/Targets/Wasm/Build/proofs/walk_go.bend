# Build: a walk from its start to its end
# =======================================
#
# For any get that gives the objects obj(x, h) of the homes h, whatever its state is, as long
# as I(x, state, items) holds. x is what all of it depends on. A home with an object is a side of a
# def of dom(x). These are templates, since a fact on a function can be used once only.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Naive/proofs/kit.bend as Nk
import ../../../../Compiler/Build/proofs/kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ../impl.bend as Bui
import ../../../../Shared/proofs/bools.bend as Boo

# One home
# --------

# get gave the object of h, which was wanted for p, after the items qs
def Right(-T: Data, g: Bui.Got<T>, h: Nt.Home, -p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: T -> List<&2, H.Item> -> Data) -> Data:
  match g h:
    case Bui.Got{Some{Bui.Out{ob, _, _}}, st} Nt.Home.def{+s, +k}:
      K.P2({obj(Nt.Home.def{s, k}) == Some{ob} : Maybe<&2, Ob.Obj>}, I(st, Con{H.Item{s, k, Bui.Seen{ob, List.length(&2, H.Item, qs), p}}, qs}))
    case Bui.Got{Some{Bui.Out{ob, _, _}}, _} Nt.Home.rt{}:
      {obj(Nt.Home.rt{}) == Some{ob} : Maybe<&2, Ob.Obj>}
    case Bui.Got{None{}, st} g0:
      K.P2({obj(g0) == None{} : Maybe<&2, Ob.Obj>}, I(st, qs))

# an item is found by its home
def item.found(+s: Nt.Side, +k: List<&2, Word(8n)>, -v: Bui.Seen, -qs: List<&2, H.Item>) -> {H.Items.find(Con{H.Item{s, k, v}, qs}, Nt.Home.def{s, k}) == Some{v} : Maybe<&2, Bui.Seen>}:
  %Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), True{}, H.home.refl(Nt.Home.def{s, k})) : {H.Items.find.if(_, v, u => H.Items.find(qs, Nt.Home.def{s, k})) == Some{v} : Maybe<&2, Bui.Seen>}
  {==}

def found.done(-h: Nt.Home, -qs: List<&2, H.Item>, -v: Bui.Seen, -o: Maybe<&2, Ob.Obj>, e: {H.Items.find(qs, h) == Some{v} : Maybe<&2, Bui.Seen>}) -> Boo.True(S.Done(h, qs, o)):
  %Equal.sym(Maybe<&2, Bui.Seen>, H.Items.find(qs, h), Some{v}, e) : Boo.True(Bool.or(Maybe.is_some(&2, Bui.Seen, _), Bool.not(Maybe.is_some(&2, Ob.Obj, o))))
  {==}

def none.done(+h: Nt.Home, +qs: List<&2, H.Item>, -o: Maybe<&2, Ob.Obj>, e: {o == None{} : Maybe<&2, Ob.Obj>}) -> Boo.True(S.Done(h, qs, o)):
  Boo.or.r(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, h)), Bool.not(Maybe.is_some(&2, Ob.Obj, o)), (%Equal.sym(Maybe<&2, Ob.Obj>, o, None{}, e) : Boo.True(Bool.not(Maybe.is_some(&2, Ob.Obj, _))); {==}))

# the home def{s, k} came with the object o
def Inv.new(+s: Nt.Side, +k: List<&2, Word(8n)>, +o: Ob.Obj, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, e: {obj(Nt.Home.def{s, k}) == Some{o} : Maybe<&2, Ob.Obj>},
  +f: {H.Items.find(qs, Nt.Home.def{s, k}) == None{} : Maybe<&2, Bui.Seen>}, v: S.Inv(Con{Bd.Want{Nt.Home.def{s, k}, p}, js}, ns, qs, ss, obj)) ->
  S.Inv(js, Bd.Homes.wants(Ob.Obj.homes(o, Nil{}), Some{Nt.Home.def{s, k}}, ns), Con{H.Item{s, k, Bui.Seen{o, List.length(&2, H.Item, qs), p}}, qs}, ss, obj):
  (io, ((n, wj), (wn, (cs, cl)))) = v
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +w = {Bui.Seen{o, List.length(&2, H.Item, qs), p} : Bui.Seen}
  +hs = Ob.Obj.homes(o, Nil{})
  +new = {[H.Item{s, k, w}] : List<&2, H.Item>}
  +fr = {(f, Unit{}) : S.Fresh(new, qs)}
  +fd = {item.found(s, k, w, qs) : {H.Items.find(Con{H.Item{s, k, w}, qs}, h) == Some{w} : Maybe<&2, Bui.Seen>}}
  +d = {found.done(h, Con{H.Item{s, k, w}, qs}, w, obj(h), fd) : Boo.True(S.Done(h, S.more(new, qs), obj(h)))}
  ((e, (f, ({==}, (n, io)))), (S.wants.keep(js, new, qs, ss, fr, wj), (S.wants.add(hs, h, w, ns, Con{H.Item{s, k, w}, qs}, ss, fd, S.sub.refl(hs), S.wants.keep(ns, new, qs, ss, fr, wn)),
    (S.covers.step(ss, h, p, js, ns, hs, Some{h}, new, qs, obj, d, cs), (S.covers.new(hs, hs, Some{h}, js, ns, Con{H.Item{s, k, w}, qs}, obj, S.sub.refl(hs)), S.closed.step(qs, h, p, js, ns, hs, Some{h}, new, qs, obj, d, cl))))))

# the home h is there already, or it has no object
def Inv.old(+h: Nt.Home, -p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, +d: Boo.True(S.Done(h, qs, obj(h))), v: S.Inv(Con{Bd.Want{h, p}, js}, ns, qs, ss, obj)) -> S.Inv(js, ns, qs, ss, obj):
  (io, ((n, wj), (wn, (cs, cl)))) = v
  (io, (wj, (wn, (S.covers.step(ss, h, p, js, ns, Nil{}, None{}, Nil{}, qs, obj, d, cs), S.closed.step(qs, h, p, js, ns, Nil{}, None{}, Nil{}, qs, obj, d, cl)))))

def got.ok(~T: Data, g: Bui.Got<T>, h: Nt.Home, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: T -> List<&2, H.Item> -> Data, -n0: List<&2, Bd.Want>, +m: Nat, -ds: Nm.Trie<Bk.Def>,
  r: Right(T, g, h, p, qs, obj, I), f: {H.Items.find(qs, h) == None{} : Maybe<&2, Bui.Seen>}, kn: Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, obj(h))), Bp.Home.is_known(h, ds))), v: S.Inv(Con{Bd.Want{h, p}, js}, ns, qs, ss, obj), mv: S.Moved(n0, m, ns, qs)) ->
  S.At(T, Bui.Walk.got(~T, g, h, p, ns, H.Items.table(qs), List.length(&2, H.Item, qs), H.Items.homes(qs)), js, ss, obj, I, n0, m):
  match g h:
    case Bui.Got{Some{Bui.Out{+o, +lg, +ks}}, +st} Nt.Home.def{+s, +k}:
      (e, i) = r
      (Con{H.Item{s, k, Bui.Seen{o, List.length(&2, H.Item, qs), p}}, qs}, ({==}, ({==}, ({==}, (i, (Inv.new(s, k, o, p, js, ns, qs, ss, obj, e, f, v),
        S.moved.more(n0, m, ns, Bd.Homes.wants(Ob.Obj.homes(o, Nil{}), Some{Nt.Home.def{s, k}}, ns), H.Item{s, k, Bui.Seen{o, List.length(&2, H.Item, qs), p}}, qs, mv)))))))
    case Bui.Got{Some{Bui.Out{+o, +lg, +ks}}, +st} Nt.Home.rt{}:
      K.ff(S.At(T, Bui.Walk.got(~T, Bui.Got{Some{Bui.Out{o, lg, ks}}, st}, Nt.Home.rt{}, p, ns, H.Items.table(qs), List.length(&2, H.Item, qs), H.Items.homes(qs)), js, ss, obj, I, n0, m), S.known.by(obj(Nt.Home.rt{}), o, False{}, r, kn))
    case Bui.Got{None{}, +st} +h0:
      (e, i) = r
      (qs, ({==}, ({==}, ({==}, (i, (Inv.old(h0, p, js, ns, qs, ss, obj, none.done(h0, qs, obj(h0), e), v), mv))))))

def none.of(m: Maybe<&2, Bui.Seen>, e: {Maybe.is_some(&2, Bui.Seen, m) == False{} : Bool}) -> {m == None{} : Maybe<&2, Bui.Seen>}:
  match m:
    case Some{+v}:
      K.ft({Some{v} == None{} : Maybe<&2, Bui.Seen>}, e)
    case None{}:
      {==}

def if.ok(~X: Data, ~T: Data, ~get: T -> Nt.Home -> Bui.Got<T>, ~I: X -> T -> List<&2, H.Item> -> Data, ~obj: X -> Nt.Home -> Maybe<&2, Ob.Obj>, ~dom: X -> Nm.Trie<Bk.Def>, ~ok: @+x: X -> @+st: T -> @+h: Nt.Home -> @+p: Maybe<&2, Nt.Home> -> @+qs: List<&2, H.Item> -> @i: I(x, st, qs) -> Right(T, get(st, h), h, p, qs, g => obj(x, g), s => q => I(x, s, q)),
  ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  has: Bool, +x: X, +h: Nt.Home, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, +st: T, -n0: List<&2, Bd.Want>, +m: Nat, +eq: {Bui.Homes.has(Bui.Seen, h, H.Items.table(qs)) == has : Bool}, i: I(x, st, qs),
  v: S.Inv(Con{Bd.Want{h, p}, js}, ns, qs, ss, g => obj(x, g)), mv: S.Moved(n0, m, ns, qs)) ->
  S.At(T, Bui.Walk.if(~T, ~get, has, h, p, ns, H.Items.table(qs), List.length(&2, H.Item, qs), H.Items.homes(qs), st), js, ss, g => obj(x, g), s => q => I(x, s, q), n0, m):
  match has:
    case True{}:
      (qs, ({==}, ({==}, ({==}, (i, (Inv.old(h, p, js, ns, qs, ss, g => obj(x, g), Boo.or.l(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, h)), Bool.not(Maybe.is_some(&2, Ob.Obj, obj(x, h))), (%H.table.find(qs, h) : Boo.True(Maybe.is_some(&2, Bui.Seen, _)); eq)), v), mv))))))
    case False{}:
      got.ok(~T, get(st, h), h, p, js, ns, qs, ss, g => obj(x, g), s => q => I(x, s, q), n0, m, dom(x), ok(x, st, h, p, qs, i), none.of(H.Items.find(qs, h), (%H.table.find(qs, h) : {Maybe.is_some(&2, Bui.Seen, _) == False{} : Bool}; eq)), kn(x, h), v, mv)

# One round
# ---------

def round.ok(~X: Data, ~T: Data, ~get: T -> Nt.Home -> Bui.Got<T>, ~I: X -> T -> List<&2, H.Item> -> Data, ~obj: X -> Nt.Home -> Maybe<&2, Ob.Obj>, ~dom: X -> Nm.Trie<Bk.Def>, ~ok: @+x: X -> @+st: T -> @+h: Nt.Home -> @+p: Maybe<&2, Nt.Home> -> @+qs: List<&2, H.Item> -> @i: I(x, st, qs) -> Right(T, get(st, h), h, p, qs, g => obj(x, g), s => q => I(x, s, q)),
  ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  js: List<&2, Bd.Want>, w: Bui.Walk<T>, +x: X, +ss: List<&2, Nt.Home>, -n0: List<&2, Bd.Want>, +m: Nat, h: S.At(T, w, js, ss, g => obj(x, g), s => q => I(x, s, q), n0, m)) -> S.At(T, Bui.Walk.round(~T, ~get, js, w), Nil{}, ss, g => obj(x, g), s => q => I(x, s, q), n0, m):
  match js w:
    case Nil{} +w0:
      h
    case Con{Bd.Want{+g, +p}, +rest} Bui.Walk{+ns, +hs, +k, +ts, +st}:
      (+qs, (e1, (e2, (e3, (i, (v, mv)))))) = h
      %Equal.sym(Lk.Homes<Bui.Seen>, hs, H.Items.table(qs), e1) : S.At(T, Bui.Walk.round(~T, ~get, Con{Bd.Want{g, p}, rest}, Bui.Walk{ns, _, k, ts, st}), Nil{}, ss, a => obj(x, a), s => q => I(x, s, q), n0, m)
      %Equal.sym(Nat, k, List.length(&2, H.Item, qs), e2) : S.At(T, Bui.Walk.round(~T, ~get, Con{Bd.Want{g, p}, rest}, Bui.Walk{ns, H.Items.table(qs), _, ts, st}), Nil{}, ss, a => obj(x, a), s => q => I(x, s, q), n0, m)
      %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(qs), e3) : S.At(T, Bui.Walk.round(~T, ~get, Con{Bd.Want{g, p}, rest}, Bui.Walk{ns, H.Items.table(qs), List.length(&2, H.Item, qs), _, st}), Nil{}, ss, a => obj(x, a), s => q => I(x, s, q), n0, m)
      round.ok(~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, rest, Bui.Walk.if(~T, ~get, Bui.Homes.has(Bui.Seen, g, H.Items.table(qs)), g, p, ns, H.Items.table(qs), List.length(&2, H.Item, qs), H.Items.homes(qs), st), x, ss, n0, m,
        if.ok(~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, Bui.Homes.has(Bui.Seen, g, H.Items.table(qs)), x, g, p, rest, ns, qs, ss, st, n0, m, {==}, i, v, mv))

# From round to round
# -------------------

# the homes that are wanted next are wanted now
def covers.swap(gs: List<&2, Nt.Home>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, c: S.Covers(gs, Nil{}, ns, qs, obj)) -> S.Covers(gs, ns, Nil{}, qs, obj):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      (a, b) = c
      (a, covers.swap(rest, ns, qs, obj, b))

def closed.swap(ms: List<&2, H.Item>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, c: S.Closed(ms, Nil{}, ns, qs, obj)) -> S.Closed(ms, ns, Nil{}, qs, obj):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (a, b) = c
      (covers.swap(Ob.Obj.homes(S.Seen.obj(v), Nil{}), ns, qs, obj, a), closed.swap(rest, ns, qs, obj, b))

def Inv.swap(+ns: List<&2, Bd.Want>, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, v: S.Inv(Nil{}, ns, qs, ss, obj)) -> S.Inv(ns, Nil{}, qs, ss, obj):
  (io, (_, (wn, (cs, cl)))) = v
  (io, (wn, (Unit{}, (covers.swap(ss, ns, qs, obj, cs), closed.swap(qs, ns, qs, obj, cl)))))

# the walk is between two rounds
def Between(-T: Data, w: Bui.Walk<T>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: T -> List<&2, H.Item> -> Data, -qs: List<&2, H.Item>) -> Data:
  match w:
    case Bui.Walk{ns, hs, k, ts, st}:
      H.P5({hs == H.Items.table(qs) : Lk.Homes<Bui.Seen>}, {k == List.length(&2, H.Item, qs) : Nat}, {ts == H.Items.homes(qs) : List<&2, Nt.Home>}, I(st, qs), S.Inv(Nil{}, ns, qs, ss, obj))

# no home is wanted
def Walk.is_done(-T: Data, w: Bui.Walk<T>) -> Bool:
  match w:
    case Bui.Walk{Nil{}, _, _, _, _}:
      True{}
    case Bui.Walk{Con{_, _}, _, _, _, _}:
      False{}

# after n rounds more no home is wanted, or n items came
def Went(-T: Data, w: Bui.Walk<T>, -n: Nat, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: T -> List<&2, H.Item> -> Data) -> Data:
  Sigma<&2, &2, List<&2, H.Item>, qs => K.P2(Between(T, w, ss, obj, I, qs), H.Alt(Boo.True(Walk.is_done(T, w)), Boo.True(Nat.is_le(n, List.length(&2, H.Item, qs)))))>

def go.done(~T: Data, ~get: T -> Nt.Home -> Bui.Got<T>, n: Nat, -hs: Lk.Homes<Bui.Seen>, -k: Nat, -ts: List<&2, Nt.Home>, -st: T) -> {Bui.Walk{Nil{}, hs, k, ts, st} == Bui.Walk.go(~T, ~get, n, Bui.Walk{Nil{}, hs, k, ts, st}) : Bui.Walk<T>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def lt.le(a: Nat, b: Nat, h: Boo.True(Nat.is_lt(a, b))) -> Boo.True(Nat.is_le(1n+a, b)):
  match a b:
    case 0n 0n:
      K.ff(Boo.True(Nat.is_le(1n, 0n)), h)
    case 0n 1n+0n:
      {==}
    case 0n 1n+1n+_:
      {==}
    case 1n+p 0n:
      K.ff(Boo.True(Nat.is_le(2n+p, 0n)), h)
    case 1n+p 1n+q:
      lt.le(p, q, h)

def le.trans(a: Nat, b: Nat, c: Nat, h: Boo.True(Nat.is_le(a, b)), g: Boo.True(Nat.is_le(b, c))) -> Boo.True(Nat.is_le(a, c)):
  match a b c:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+_:
      {==}
    case 1n+p 0n _:
      K.ff(Boo.True(Nat.is_le(1n+p, c)), h)
    case 1n+p 1n+q 0n:
      K.ff(Boo.True(Nat.is_le(1n+p, 0n)), g)
    case 1n+p 1n+q 1n+r:
      le.trans(p, q, r, h, g)

def Wants.are_some(js: List<&2, Bd.Want>) -> Bool:
  match js:
    case Con{_, _}:
      True{}
    case Nil{}:
      False{}

# a round that ended with wants had a new item
def moved.on(b: Bool, -m: Nat, -y: Bd.Want, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item>, h: H.Pick(b, K.P2({Con{y, ns} == Nil{} : List<&2, Bd.Want>}, {List.length(&2, H.Item, qs) == m : Nat}), Boo.True(Nat.is_lt(m, List.length(&2, H.Item, qs))))) -> Boo.True(Nat.is_lt(m, List.length(&2, H.Item, qs))):
  match b:
    case True{}:
      (e, _) = h
      K.ft(Boo.True(Nat.is_lt(m, List.length(&2, H.Item, qs))), Equal.cong(List<&2, Bd.Want>, Bool, l => Wants.are_some(l), Con{y, ns}, Nil{}, e))
    case False{}:
      h

# after a round: the walk is done, or it goes on with one item more
def next.ok(~T: Data, ~get: T -> Nt.Home -> Bui.Got<T>, n: Nat, w: Bui.Walk<T>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: T -> List<&2, H.Item> -> Data, +m: Nat, +a: Nat, l: Boo.True(Nat.is_le(a, m)), h: S.At(T, w, Nil{}, ss, obj, I, Nil{}, m),
  go: @+qs: List<&2, H.Item> -> @b: Between(T, w, ss, obj, I, qs) -> @l: Boo.True(Nat.is_le(1n+a, List.length(&2, H.Item, qs))) -> Went(T, Bui.Walk.go(~T, ~get, n, w), Nat.add(n, 1n+a), ss, obj, I)) -> Went(T, Bui.Walk.go(~T, ~get, n, w), Nat.add(n, 1n+a), ss, obj, I):
  match w:
    case Bui.Walk{Nil{}, +hs, +k, +ts, +st}:
      (+qs, (e1, (e2, (e3, (i, (v, _)))))) = h
      %go.done(~T, ~get, n, hs, k, ts, st) : Went(T, _, Nat.add(n, 1n+a), ss, obj, I)
      (qs, ((e1, (e2, (e3, (i, v)))), (True{}, {==})))
    case Bui.Walk{Con{+y, +ns}, +hs, +k, +ts, +st}:
      (+qs, (e1, (e2, (e3, (i, (v, (b, mv))))))) = h
      go(qs, (e1, (e2, (e3, (i, v)))), le.trans(1n+a, 1n+m, List.length(&2, H.Item, qs), l, lt.le(m, List.length(&2, H.Item, qs), moved.on(b, m, y, ns, qs, mv))))

# n rounds, after a items
def go.ok(~X: Data, ~T: Data, ~get: T -> Nt.Home -> Bui.Got<T>, ~I: X -> T -> List<&2, H.Item> -> Data, ~obj: X -> Nt.Home -> Maybe<&2, Ob.Obj>, ~dom: X -> Nm.Trie<Bk.Def>, ~ok: @+x: X -> @+st: T -> @+h: Nt.Home -> @+p: Maybe<&2, Nt.Home> -> @+qs: List<&2, H.Item> -> @i: I(x, st, qs) -> Right(T, get(st, h), h, p, qs, g => obj(x, g), s => q => I(x, s, q)),
  ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  n: Nat, w: Bui.Walk<T>, +x: X, +ss: List<&2, Nt.Home>, +qs: List<&2, H.Item>, b: Between(T, w, ss, g => obj(x, g), s => q => I(x, s, q), qs), +a: Nat, l: Boo.True(Nat.is_le(a, List.length(&2, H.Item, qs)))) -> Went(T, Bui.Walk.go(~T, ~get, n, w), Nat.add(n, a), ss, g => obj(x, g), s => q => I(x, s, q)):
  match n w:
    case 0n +w0:
      (qs, (b, (False{}, l)))
    case 1n+m Bui.Walk{Nil{}, +hs, +k, +ts, +st}:
      (qs, (b, (True{}, {==})))
    case 1n+(+m) Bui.Walk{Con{+y, +ns}, +hs, +k, +ts, +st}:
      (e1, (e2, (e3, (i, v)))) = b
      +w1 = Bui.Walk.round(~T, ~get, Con{y, ns}, Bui.Walk{Nil{}, hs, k, ts, st})
      %Nk.add_succ(m, a) : Went(T, Bui.Walk.go(~T, ~get, m, w1), _, ss, g => obj(x, g), s => q => I(x, s, q))
      next.ok(~T, ~get, m, w1, ss, g => obj(x, g), s => q => I(x, s, q), List.length(&2, H.Item, qs), a, l,
        round.ok(~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, Con{y, ns}, Bui.Walk{Nil{}, hs, k, ts, st}, x, ss, Nil{}, List.length(&2, H.Item, qs), (qs, (e1, (e2, (e3, (i, (Inv.swap(Con{y, ns}, qs, ss, g => obj(x, g), v), (True{}, ({==}, {==}))))))))),
        qs2 => b2 => l2 => go.ok(~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, m, w1, x, ss, qs2, b2, 1n+a, l2))
