# Build: a walk from its start to its end
# =======================================
#
# For any get that gives the objects obj(x, h) of the homes h, whatever its state is, as long
# as I(x, state, items) holds. x is what all of it depends on. A home with an object is a side of a
# def of dom(x). These are templates, since a fact on a function can be used once only.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../Build/impl.bend as Bd
import ../../../Build/program.bend as Bp
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ../impl.bend as Bui
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/kit.bend as K1
import ../../../Spirv/Build/proofs/terms.bend as Te

# One home
# --------

# get gave the object of h, which was wanted for p, after the items qs
def Right(-T: Data, g: Bui.Got<T>, h: Nt.Home, -p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: T -> List<&2, H.Item> -> Data) -> Data:
  match g h:
    case Bui.Got{Some{Bui.Out{ob, _, _}}, st} Nt.Home.def{+s, +k}:
      K1.P2({obj(h) == Some{ob} : Maybe<&2, Ob.Obj>}, I(st, Con{H.Item{s, k, Bui.Seen{ob, List.length(&2, H.Item, qs), p}}, qs}))
    case Bui.Got{Some{Bui.Out{ob, _, _}}, _} Nt.Home.rt{}:
      {obj(h) == Some{ob} : Maybe<&2, Ob.Obj>}
    case Bui.Got{None{}, st} g0:
      K1.P2({obj(g0) == None{} : Maybe<&2, Ob.Obj>}, I(st, qs))

# an item is found by its home
def item.found(+s: Nt.Side, +k: List<&2, Word(8n)>, -v: Bui.Seen, -qs: List<&2, H.Item>) -> {H.Items.find(Con{H.Item{s, k, v}, qs}, Nt.Home.def{s, k}) == Some{v} : Maybe<&2, Bui.Seen>}:
  %Equal.sym(Bool, Te.is_eq.def(s, k), True{}, H.home.refl(Nt.Home.def{s, k})) : {H.Items.find.if(_, v, u => H.Items.find(qs, Nt.Home.def{s, k})) == Some{v} : Maybe<&2, Bui.Seen>}
  {==}

# the home h is there already, or it has no object
def Inv.old(+h: Nt.Home, -p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, +d: K1.Yes(S.Done(h, qs, obj(h))), v: S.Inv(Con{Bd.Want{h, p}, js}, ns, qs, ss, obj)) -> S.Inv(js, ns, qs, ss, obj):
  (io, ((n, wj), (wn, (cs, cl)))) = v
  (io, (wj, (wn, (S.covers.step(ss, h, p, js, ns, Nil{}, None{}, Nil{}, qs, obj, d, cs), S.closed.step(qs, h, p, js, ns, Nil{}, None{}, Nil{}, qs, obj, d, cl)))))

def got.ok(~T: Data, g: Bui.Got<T>, h: Nt.Home, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: T -> List<&2, H.Item> -> Data, -n0: List<&2, Bd.Want>, +m: Nat, -ds: Nm.Trie<Bk.Def>,
  r: Right(T, g, h, p, qs, obj, I), +f: {H.Items.find(qs, h) == None{} : Maybe<&2, Bui.Seen>}, kn: K1.Yes(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, obj(h))), Bp.Home.is_known(h, ds))), v: S.Inv(Con{Bd.Want{h, p}, js}, ns, qs, ss, obj), mv: S.Moved(n0, m, ns, qs)) ->
  S.At(T, Bui.Walk.got(~T, g, h, p, ns, H.Items.table(qs), List.length(&2, H.Item, qs), H.Items.homes(qs)), js, ss, obj, I, n0, m):
  match g h:
    case Bui.Got{Some{Bui.Out{+o, _, _}}, _} Nt.Home.def{+s, +k}:
      (e, i) = r
      +t1: Bui.Seen = Bui.Seen{o, List.length(&2, H.Item, qs), p}
      (Con{H.Item{s, k, t1}, qs}, ({==}, ({==}, ({==}, (i, ({\{Tuple: io => \{Tuple: \{Tuple: n => wj => \{Tuple: wn => \{Tuple: cs => cl => (+h2 = {Nt.Home.def{s, k} : Nt.Home}; +w = {t1 : Bui.Seen}; +t2: H.Item = H.Item{s, k, w}; +hs = Ob.Obj.homes(o, Nil{}); +new = {[t2] : List<&2, H.Item>}; +fr = {(f, Unit{}) : S.Fresh(new, qs)}; +fd = {item.found(s, k, w, qs) : {H.Items.find(Con{t2, qs}, h2) == Some{w} : Maybe<&2, Bui.Seen>}}; +d = {(%Equal.sym(Maybe<&2, Bui.Seen>, H.Items.find(Con{t2, qs}, h2), Some{w}, fd) : K1.Yes(Bool.or(Maybe.is_some(&2, Bui.Seen, _), Bool.not(Maybe.is_some(&2, Ob.Obj, obj(h2))))); {==}) : K1.Yes(S.Done(h2, S.more(new, qs), obj(h2)))}; ((e, (f, ({==}, (n, io)))), (S.wants.keep(js, new, qs, ss, fr, wj), (S.wants.add(hs, h2, w, ns, Con{t2, qs}, ss, fd, S.sub.refl(hs), S.wants.keep(ns, new, qs, ss, fr, wn)), (S.covers.step(ss, h2, p, js, ns, hs, Some{h2}, new, qs, obj, d, cs), (S.covers.new(hs, hs, Some{h2}, js, ns, Con{t2, qs}, obj, S.sub.refl(hs)), S.closed.step(qs, h2, p, js, ns, hs, Some{h2}, new, qs, obj, d, cl))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @v2: S.Inv(Con{Bd.Want{Nt.Home.def{s, k}, p}, js}, ns, qs, ss, obj) -> S.Inv(js, Bd.Homes.wants(Ob.Obj.homes(o, Nil{}), Some{Nt.Home.def{s, k}}, ns), Con{H.Item{s, k, t1}, qs}, ss, obj)}(v),
        S.moved.more(n0, m, ns, Bd.Homes.wants(Ob.Obj.homes(o, Nil{}), Some{h}, ns), H.Item{s, k, t1}, qs, mv)))))))
    case Bui.Got{Some{Bui.Out{+o, _, _}}, _} Nt.Home.rt{}:
      K1.ff(S.At(T, Bui.Walk.got(~T, g, h, p, ns, H.Items.table(qs), List.length(&2, H.Item, qs), H.Items.homes(qs)), js, ss, obj, I, n0, m), S.known.by(obj(h), o, False{}, r, kn))
    case Bui.Got{None{}, _} +h0:
      (e, i) = r
      (qs, ({==}, ({==}, ({==}, (i, (Inv.old(h0, p, js, ns, qs, ss, obj, Boo.or.r(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, h0)), Bool.not(Maybe.is_some(&2, Ob.Obj, obj(h0))), (%Equal.sym(Maybe<&2, Ob.Obj>, obj(h0), None{}, e) : K1.Yes(Bool.not(Maybe.is_some(&2, Ob.Obj, _))); {==})), v), mv))))))

def if.ok(~X: Data, ~T: Data, ~get: T -> Nt.Home -> Bui.Got<T>, ~I: X -> T -> List<&2, H.Item> -> Data, ~obj: X -> Nt.Home -> Maybe<&2, Ob.Obj>, ~dom: X -> Nm.Trie<Bk.Def>, ~ok: @+x: X -> @+st: T -> @+h: Nt.Home -> @+p: Maybe<&2, Nt.Home> -> @+qs: List<&2, H.Item> -> @i: I(x, st, qs) -> Right(T, get(st, h), h, p, qs, g => obj(x, g), s => q => I(x, s, q)),
  ~kn: @+x: X -> @+h: Nt.Home -> K1.Yes(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  has: Bool, +x: X, +h: Nt.Home, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, +st: T, -n0: List<&2, Bd.Want>, +m: Nat, +eq: {Bui.Homes.has(Bui.Seen, h, H.Items.table(qs)) == has : Bool}, i: I(x, st, qs),
  v: S.Inv(Con{Bd.Want{h, p}, js}, ns, qs, ss, g => obj(x, g)), mv: S.Moved(n0, m, ns, qs)) ->
  S.At(T, Bui.Walk.if(~T, ~get, has, h, p, ns, H.Items.table(qs), List.length(&2, H.Item, qs), H.Items.homes(qs), st), js, ss, g => obj(x, g), s => q => I(x, s, q), n0, m):
  match has:
    case True{}:
      (qs, ({==}, ({==}, ({==}, (i, (Inv.old(h, p, js, ns, qs, ss, g => obj(x, g), Boo.or.l(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, h)), Bool.not(Maybe.is_some(&2, Ob.Obj, obj(x, h))), (%H.table.find(qs, h) : K1.Yes(Maybe.is_some(&2, Bui.Seen, _)); eq)), v), mv))))))
    case False{}:
      got.ok(~T, get(st, h), h, p, js, ns, qs, ss, g => obj(x, g), s => q => I(x, s, q), n0, m, dom(x), ok(x, st, h, p, qs, i), {\{Some: w189 => e2 => K1.ft({Some{w189} == None{} : Maybe<&2, Bui.Seen>}, e2); \{None: e2 => {==}; \{}}} : @m2: Maybe<&2, Bui.Seen> -> @e2: K1.No(Maybe.is_some(&2, Bui.Seen, m2)) -> {m2 == None{} : Maybe<&2, Bui.Seen>}}(H.Items.find(qs, h), (%H.table.find(qs, h) : {Maybe.is_some(&2, Bui.Seen, _) == has : Bool}; eq)), kn(x, h), v, mv)

# One round
# ---------

def round.ok(~X: Data, ~T: Data, ~get: T -> Nt.Home -> Bui.Got<T>, ~I: X -> T -> List<&2, H.Item> -> Data, ~obj: X -> Nt.Home -> Maybe<&2, Ob.Obj>, ~dom: X -> Nm.Trie<Bk.Def>, ~ok: @+x: X -> @+st: T -> @+h: Nt.Home -> @+p: Maybe<&2, Nt.Home> -> @+qs: List<&2, H.Item> -> @i: I(x, st, qs) -> Right(T, get(st, h), h, p, qs, g => obj(x, g), s => q => I(x, s, q)),
  ~kn: @+x: X -> @+h: Nt.Home -> K1.Yes(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  js: List<&2, Bd.Want>, w: Bui.Walk<T>, +x: X, +ss: List<&2, Nt.Home>, -n0: List<&2, Bd.Want>, +m: Nat, h: S.At(T, w, js, ss, g => obj(x, g), s => q => I(x, s, q), n0, m)) -> S.At(T, Bui.Walk.round(~T, ~get, js, w), Nil{}, ss, g => obj(x, g), s => q => I(x, s, q), n0, m):
  match js w:
    case Nil{} +w0:
      h
    case Con{Bd.Want{+g, +p}, +rest} Bui.Walk{+ns, +hs, +k, +ts, +st}:
      (+qs, (e1, (e2, (e3, (i, (v, mv)))))) = h
      +t1 = H.Items.table(qs)
      %Equal.sym(Lk.Homes<Bui.Seen>, hs, t1, e1) : S.At(T, Bui.Walk.round(~T, ~get, js, Bui.Walk{ns, _, k, ts, st}), Nil{}, ss, a => obj(x, a), s => q => I(x, s, q), n0, m)
      %Equal.sym(Nat, k, List.length(&2, H.Item, qs), e2) : S.At(T, Bui.Walk.round(~T, ~get, js, Bui.Walk{ns, t1, _, ts, st}), Nil{}, ss, a => obj(x, a), s => q => I(x, s, q), n0, m)
      %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(qs), e3) : S.At(T, Bui.Walk.round(~T, ~get, js, Bui.Walk{ns, t1, List.length(&2, H.Item, qs), _, st}), Nil{}, ss, a => obj(x, a), s => q => I(x, s, q), n0, m)
      round.ok(~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, rest, Bui.Walk.if(~T, ~get, Bui.Homes.has(Bui.Seen, g, t1), g, p, ns, t1, List.length(&2, H.Item, qs), H.Items.homes(qs), st), x, ss, n0, m,
        if.ok(~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, Bui.Homes.has(Bui.Seen, g, t1), x, g, p, rest, ns, qs, ss, st, n0, m, {==}, i, v, mv))

# From round to round
# -------------------

# the homes that are wanted next are wanted now
def covers.swap(gs: List<&2, Nt.Home>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, c: S.Covers(gs, Nil{}, ns, qs, obj)) -> S.Covers(gs, ns, Nil{}, qs, obj):
  match gs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (a, b) = c
      (a, covers.swap(rest, ns, qs, obj, b))

def closed.swap(ms: List<&2, H.Item>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, c: S.Closed(ms, Nil{}, ns, qs, obj)) -> S.Closed(ms, ns, Nil{}, qs, obj):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{_, _, +v}, +rest}:
      (a, b) = c
      (covers.swap(Ob.Obj.homes(S.Seen.obj(v), Nil{}), ns, qs, obj, a), closed.swap(rest, ns, qs, obj, b))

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
  Sigma<&2, &2, List<&2, H.Item>, qs => K1.P2(Between(T, w, ss, obj, I, qs), K1.Alt(K1.Yes(Walk.is_done(T, w)), K1.Yes(Nat.is_le(n, List.length(&2, H.Item, qs)))))>

def go.done(~T: Data, ~get: T -> Nt.Home -> Bui.Got<T>, n: Nat, -hs: Lk.Homes<Bui.Seen>, -k: Nat, -ts: List<&2, Nt.Home>, -st: T) -> {Bui.Walk{Nil{}, hs, k, ts, st} == Bui.Walk.go(~T, ~get, n, Bui.Walk{Nil{}, hs, k, ts, st}) : Bui.Walk<T>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def lt.le(a: Nat, b: Nat, h: K1.Yes(Nat.is_lt(a, b))) -> K1.Yes(Nat.is_le(1n+a, b)):
  match a b:
    case 0n 0n:
      K1.ff(K1.Yes(Nat.is_le(1n, 0n)), h)
    case 0n 1n+0n:
      {==}
    case 0n 1n+1n+_:
      {==}
    case 1n+p 0n:
      K1.ff(K1.Yes(Nat.is_le(2n+p, 0n)), h)
    case 1n+p 1n+q:
      lt.le(p, q, h)

def le.trans(a: Nat, b: Nat, c: Nat, h: K1.Yes(Nat.is_le(a, b)), g: K1.Yes(Nat.is_le(b, c))) -> K1.Yes(Nat.is_le(a, c)):
  match a b c:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+_:
      {==}
    case 1n+p 0n _:
      K1.ff(K1.Yes(Nat.is_le(1n+p, c)), h)
    case 1n+p 1n+q 0n:
      K1.ff(K1.Yes(Nat.is_le(1n+p, 0n)), g)
    case 1n+p 1n+q 1n+r:
      le.trans(p, q, r, h, g)

# after a round: the walk is done, or it goes on with one item more
def next.ok(~T: Data, ~get: T -> Nt.Home -> Bui.Got<T>, n: Nat, w: Bui.Walk<T>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: T -> List<&2, H.Item> -> Data, +m: Nat, +a: Nat, l: K1.Yes(Nat.is_le(a, m)), h: S.At(T, w, Nil{}, ss, obj, I, Nil{}, m),
  go: @+qs: List<&2, H.Item> -> @b: Between(T, w, ss, obj, I, qs) -> @l: K1.Yes(Nat.is_le(1n+a, List.length(&2, H.Item, qs))) -> Went(T, Bui.Walk.go(~T, ~get, n, w), Nat.add(n, 1n+a), ss, obj, I)) -> Went(T, Bui.Walk.go(~T, ~get, n, w), Nat.add(n, 1n+a), ss, obj, I):
  match w:
    case Bui.Walk{Nil{}, +hs, +k, +ts, +st}:
      (+qs, (e1, (e2, (e3, (i, (v, _)))))) = h
      %go.done(~T, ~get, n, hs, k, ts, st) : Went(T, _, Nat.add(n, 1n+a), ss, obj, I)
      (qs, ((e1, (e2, (e3, (i, v)))), (True{}, {==})))
    case Bui.Walk{Con{+y, +ns}, _, _, _, _}:
      (+qs, (e1, (e2, (e3, (i, (v, (b, mv))))))) = h
      -t1 = K1.Yes(Nat.is_lt(m, List.length(&2, H.Item, qs)))
      go(qs, (e1, (e2, (e3, (i, v)))), le.trans(1n+a, 1n+m, List.length(&2, H.Item, qs), l, lt.le(m, List.length(&2, H.Item, qs), {\{True: \{Tuple: e => _ => K1.ft(t1, Equal.cong(List<&2, Bd.Want>, Bool, l2 => {\{Con: _ => _ => True{}; \{Nil: False{}; \{}}} : @js2: List<&2, Bd.Want> -> Bool}(l2), Con{y, ns}, Nil{}, e)); \{}}; \{False: h2 => h2; \{}}} : @b2: Bool -> @h2: K1.Data.if(b2, K1.P2({Con{y, ns} == Nil{} : List<&2, Bd.Want>}, {List.length(&2, H.Item, qs) == m : Nat}), t1) -> t1}(b, mv))))

# n rounds, after a items
def go.ok(~X: Data, ~T: Data, ~get: T -> Nt.Home -> Bui.Got<T>, ~I: X -> T -> List<&2, H.Item> -> Data, ~obj: X -> Nt.Home -> Maybe<&2, Ob.Obj>, ~dom: X -> Nm.Trie<Bk.Def>, ~ok: @+x: X -> @+st: T -> @+h: Nt.Home -> @+p: Maybe<&2, Nt.Home> -> @+qs: List<&2, H.Item> -> @i: I(x, st, qs) -> Right(T, get(st, h), h, p, qs, g => obj(x, g), s => q => I(x, s, q)),
  ~kn: @+x: X -> @+h: Nt.Home -> K1.Yes(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  n: Nat, w: Bui.Walk<T>, +x: X, +ss: List<&2, Nt.Home>, +qs: List<&2, H.Item>, b: Between(T, w, ss, g => obj(x, g), s => q => I(x, s, q), qs), +a: Nat, l: K1.Yes(Nat.is_le(a, List.length(&2, H.Item, qs)))) -> Went(T, Bui.Walk.go(~T, ~get, n, w), Nat.add(n, a), ss, g => obj(x, g), s => q => I(x, s, q)):
  match n w:
    case 0n +w0:
      (qs, (b, (False{}, l)))
    case 1n+m Bui.Walk{Nil{}, _, _, _, _}:
      (qs, (b, (True{}, {==})))
    case 1n+(+m) Bui.Walk{Con{+y, +ns}, +hs, +k, +ts, +st}:
      (e1, (e2, (e3, (i, v)))) = b
      +w1 = Bui.Walk.round(~T, ~get, Con{y, ns}, Bui.Walk{Nil{}, hs, k, ts, st})
      %K1.add.succ(m, a) : Went(T, Bui.Walk.go(~T, ~get, m, w1), _, ss, g => obj(x, g), s => q => I(x, s, q))
      next.ok(~T, ~get, m, w1, ss, g => obj(x, g), s => q => I(x, s, q), List.length(&2, H.Item, qs), a, l,
        round.ok(~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, Con{y, ns}, Bui.Walk{Nil{}, hs, k, ts, st}, x, ss, Nil{}, List.length(&2, H.Item, qs), (qs, (e1, (e2, (e3, (i, ({\{Tuple: io => \{Tuple: _ => \{Tuple: wn => \{Tuple: cs => cl => (io, (wn, (Unit{}, (covers.swap(ss, Con{y, ns}, qs, g => obj(x, g), cs), closed.swap(qs, Con{y, ns}, qs, g => obj(x, g), cl))))); \{}}; \{}}; \{}}; \{}} : @v2: S.Inv(Nil{}, Con{y, ns}, qs, ss, g => obj(x, g)) -> S.Inv(Con{y, ns}, Nil{}, qs, ss, g => obj(x, g))}(v), (True{}, ({==}, {==}))))))))),
        qs2 => b2 => l2 => go.ok(~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, m, w1, x, ss, qs2, b2, 1n+a, l2))
