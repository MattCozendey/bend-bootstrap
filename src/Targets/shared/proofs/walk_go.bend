# Build: a walk from its start to its end
# =======================================
#
# For any get that gives the objects obj(x, h) of the homes h, whatever its state is, as long
# as I(x, state, items) holds. x is what all of it depends on. A home with an object is a side of a
# def of dom(x). These are templates, since a fact on a function can be used once only.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../Wasm/Link/impl.bend as Lk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Naive/proofs/kit.bend as Nk
import ../../../Compiler/Build/proofs/kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ../walk.bend as Wk
import ../../../Shared/proofs/bools.bend as Boo

# One home
# --------

# get gave the object of h, which was wanted for p, after the items qs
def Right(-O: Data, -T: Data, g: Wk.Got<T, O>, h: Nt.Home, -p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data) -> Data:
  match g h:
    case Wk.Got{Some{Wk.Out{ob, _, _}}, st} Nt.Home.def{+s, +k}:
      K.P2({obj(Nt.Home.def{s, k}) == Some{ob} : Maybe<&2, O>}, I(st, Con{H.Item{s, k, Wk.Seen{ob, List.length(&2, H.Item<O>, qs), p}}, qs}))
    case Wk.Got{Some{Wk.Out{ob, _, _}}, _} Nt.Home.rt{}:
      {obj(Nt.Home.rt{}) == Some{ob} : Maybe<&2, O>}
    case Wk.Got{None{}, st} g0:
      K.P2({obj(g0) == None{} : Maybe<&2, O>}, I(st, qs))

# an item is found by its home
def item.found(-O: Data, +s: Nt.Side, +k: List<&2, Word(8n)>, -v: Wk.Seen<O>, -qs: List<&2, H.Item<O>>) -> {H.Items.find(O, Con{H.Item{s, k, v}, qs}, Nt.Home.def{s, k}) == Some{v} : Maybe<&2, Wk.Seen<O>>}:
  %Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), True{}, H.home.refl(Nt.Home.def{s, k})) : {H.Items.find.if(O, _, v, u => H.Items.find(O, qs, Nt.Home.def{s, k})) == Some{v} : Maybe<&2, Wk.Seen<O>>}
  {==}

def found.done(-O: Data, -h: Nt.Home, -qs: List<&2, H.Item<O>>, -v: Wk.Seen<O>, -o: Maybe<&2, O>, e: {H.Items.find(O, qs, h) == Some{v} : Maybe<&2, Wk.Seen<O>>}) -> Boo.True(S.Done(O, h, qs, o)):
  %Equal.sym(Maybe<&2, Wk.Seen<O>>, H.Items.find(O, qs, h), Some{v}, e) : Boo.True(Bool.or(Maybe.is_some(&2, Wk.Seen<O>, _), Bool.not(Maybe.is_some(&2, O, o))))
  {==}

def none.done(-O: Data, +h: Nt.Home, +qs: List<&2, H.Item<O>>, -o: Maybe<&2, O>, e: {o == None{} : Maybe<&2, O>}) -> Boo.True(S.Done(O, h, qs, o)):
  Boo.or.r(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, qs, h)), Bool.not(Maybe.is_some(&2, O, o)), (%Equal.sym(Maybe<&2, O>, o, None{}, e) : Boo.True(Bool.not(Maybe.is_some(&2, O, _))); {==}))

# the home def{s, k} came with the object o
def Inv.new(~O: Data, ~homes: O -> List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: O, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item<O>>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, e: {obj(Nt.Home.def{s, k}) == Some{o} : Maybe<&2, O>},
  +f: {H.Items.find(O, qs, Nt.Home.def{s, k}) == None{} : Maybe<&2, Wk.Seen<O>>}, v: S.Inv(O, homes, Con{Bd.Want{Nt.Home.def{s, k}, p}, js}, ns, qs, ss, obj)) ->
  S.Inv(O, homes, js, Bd.Homes.wants(homes(o), Some{Nt.Home.def{s, k}}, ns), Con{H.Item{s, k, Wk.Seen{o, List.length(&2, H.Item<O>, qs), p}}, qs}, ss, obj):
  (io, ((n, wj), (wn, (cs, cl)))) = v
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +w = {Wk.Seen{o, List.length(&2, H.Item<O>, qs), p} : Wk.Seen<O>}
  +hs = homes(o)
  +new = {[H.Item{s, k, w}] : List<&2, H.Item<O>>}
  +fr = {(f, Unit{}) : S.Fresh(O, new, qs)}
  +fd = {item.found(O, s, k, w, qs) : {H.Items.find(O, Con{H.Item{s, k, w}, qs}, h) == Some{w} : Maybe<&2, Wk.Seen<O>>}}
  +d = {found.done(O, h, Con{H.Item{s, k, w}, qs}, w, obj(h), fd) : Boo.True(S.Done(O, h, S.more(O, new, qs), obj(h)))}
  ((e, (f, ({==}, (n, io)))), (S.wants.keep(~O, ~homes, js, new, qs, ss, fr, wj), (S.wants.add(~O, ~homes, hs, h, w, ns, Con{H.Item{s, k, w}, qs}, ss, fd, S.sub.refl(hs), S.wants.keep(~O, ~homes, ns, new, qs, ss, fr, wn)),
    (S.covers.step(O, ss, h, p, js, ns, hs, Some{h}, new, qs, obj, d, cs), (S.covers.new(O, hs, hs, Some{h}, js, ns, Con{H.Item{s, k, w}, qs}, obj, S.sub.refl(hs)), S.closed.step(~O, ~homes, qs, h, p, js, ns, hs, Some{h}, new, qs, obj, d, cl))))))

# the home h is there already, or it has no object
def Inv.old(~O: Data, ~homes: O -> List<&2, Nt.Home>, +h: Nt.Home, -p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item<O>>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, +d: Boo.True(S.Done(O, h, qs, obj(h))), v: S.Inv(O, homes, Con{Bd.Want{h, p}, js}, ns, qs, ss, obj)) -> S.Inv(O, homes, js, ns, qs, ss, obj):
  (io, ((n, wj), (wn, (cs, cl)))) = v
  (io, (wj, (wn, (S.covers.step(O, ss, h, p, js, ns, Nil{}, None{}, Nil{}, qs, obj, d, cs), S.closed.step(~O, ~homes, qs, h, p, js, ns, Nil{}, None{}, Nil{}, qs, obj, d, cl)))))

def got.ok(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~T: Data, g: Wk.Got<T, O>, h: Nt.Home, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item<O>>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data, -n0: List<&2, Bd.Want>, +m: Nat, -ds: Nm.Trie<Bk.Def>,
  r: Right(O, T, g, h, p, qs, obj, I), f: {H.Items.find(O, qs, h) == None{} : Maybe<&2, Wk.Seen<O>>}, kn: Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, obj(h))), Bp.Home.is_known(h, ds))), v: S.Inv(O, homes, Con{Bd.Want{h, p}, js}, ns, qs, ss, obj), mv: S.Moved(O, n0, m, ns, qs)) ->
  S.At(O, homes, T, Wk.Walk.got(~T, ~O, ~homes, g, h, p, ns, H.Items.table(O, qs), List.length(&2, H.Item<O>, qs), H.Items.homes(O, qs)), js, ss, obj, I, n0, m):
  match g h:
    case Wk.Got{Some{Wk.Out{+o, +lg, +ks}}, +st} Nt.Home.def{+s, +k}:
      (e, i) = r
      (Con{H.Item{s, k, Wk.Seen{o, List.length(&2, H.Item<O>, qs), p}}, qs}, ({==}, ({==}, ({==}, (i, (Inv.new(~O, ~homes, s, k, o, p, js, ns, qs, ss, obj, e, f, v),
        S.moved.more(O, n0, m, ns, Bd.Homes.wants(homes(o), Some{Nt.Home.def{s, k}}, ns), H.Item{s, k, Wk.Seen{o, List.length(&2, H.Item<O>, qs), p}}, qs, mv)))))))
    case Wk.Got{Some{Wk.Out{+o, +lg, +ks}}, +st} Nt.Home.rt{}:
      K.ff(S.At(O, homes, T, Wk.Walk.got(~T, ~O, ~homes, Wk.Got{Some{Wk.Out{o, lg, ks}}, st}, Nt.Home.rt{}, p, ns, H.Items.table(O, qs), List.length(&2, H.Item<O>, qs), H.Items.homes(O, qs)), js, ss, obj, I, n0, m), S.known.by(O, obj(Nt.Home.rt{}), o, False{}, r, kn))
    case Wk.Got{None{}, +st} +h0:
      (e, i) = r
      (qs, ({==}, ({==}, ({==}, (i, (Inv.old(~O, ~homes, h0, p, js, ns, qs, ss, obj, none.done(O, h0, qs, obj(h0), e), v), mv))))))

def none.of(-O: Data, m: Maybe<&2, Wk.Seen<O>>, e: {Maybe.is_some(&2, Wk.Seen<O>, m) == False{} : Bool}) -> {m == None{} : Maybe<&2, Wk.Seen<O>>}:
  match m:
    case Some{+v}:
      K.ft({Some{v} == None{} : Maybe<&2, Wk.Seen<O>>}, e)
    case None{}:
      {==}

def if.ok(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~X: Data, ~T: Data, ~get: T -> Nt.Home -> Wk.Got<T, O>, ~I: X -> T -> List<&2, H.Item<O>> -> Data, ~obj: X -> Nt.Home -> Maybe<&2, O>, ~dom: X -> Nm.Trie<Bk.Def>, ~ok: @+x: X -> @+st: T -> @+h: Nt.Home -> @+p: Maybe<&2, Nt.Home> -> @+qs: List<&2, H.Item<O>> -> @i: I(x, st, qs) -> Right(O, T, get(st, h), h, p, qs, g => obj(x, g), s => q => I(x, s, q)),
  ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  has: Bool, +x: X, +h: Nt.Home, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item<O>>, +ss: List<&2, Nt.Home>, +st: T, -n0: List<&2, Bd.Want>, +m: Nat, +eq: {Wk.Homes.has(Wk.Seen<O>, h, H.Items.table(O, qs)) == has : Bool}, i: I(x, st, qs),
  v: S.Inv(O, homes, Con{Bd.Want{h, p}, js}, ns, qs, ss, g => obj(x, g)), mv: S.Moved(O, n0, m, ns, qs)) ->
  S.At(O, homes, T, Wk.Walk.if(~T, ~O, ~homes, ~get, has, h, p, ns, H.Items.table(O, qs), List.length(&2, H.Item<O>, qs), H.Items.homes(O, qs), st), js, ss, g => obj(x, g), s => q => I(x, s, q), n0, m):
  match has:
    case True{}:
      (qs, ({==}, ({==}, ({==}, (i, (Inv.old(~O, ~homes, h, p, js, ns, qs, ss, g => obj(x, g), Boo.or.l(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, qs, h)), Bool.not(Maybe.is_some(&2, O, obj(x, h))), (%H.table.find(O, qs, h) : Boo.True(Maybe.is_some(&2, Wk.Seen<O>, _)); eq)), v), mv))))))
    case False{}:
      got.ok(~O, ~homes, ~T, get(st, h), h, p, js, ns, qs, ss, g => obj(x, g), s => q => I(x, s, q), n0, m, dom(x), ok(x, st, h, p, qs, i), none.of(O, H.Items.find(O, qs, h), (%H.table.find(O, qs, h) : {Maybe.is_some(&2, Wk.Seen<O>, _) == False{} : Bool}; eq)), kn(x, h), v, mv)

# One round
# ---------

def round.ok(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~X: Data, ~T: Data, ~get: T -> Nt.Home -> Wk.Got<T, O>, ~I: X -> T -> List<&2, H.Item<O>> -> Data, ~obj: X -> Nt.Home -> Maybe<&2, O>, ~dom: X -> Nm.Trie<Bk.Def>, ~ok: @+x: X -> @+st: T -> @+h: Nt.Home -> @+p: Maybe<&2, Nt.Home> -> @+qs: List<&2, H.Item<O>> -> @i: I(x, st, qs) -> Right(O, T, get(st, h), h, p, qs, g => obj(x, g), s => q => I(x, s, q)),
  ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  js: List<&2, Bd.Want>, w: Wk.Walk<T, O>, +x: X, +ss: List<&2, Nt.Home>, -n0: List<&2, Bd.Want>, +m: Nat, h: S.At(O, homes, T, w, js, ss, g => obj(x, g), s => q => I(x, s, q), n0, m)) -> S.At(O, homes, T, Wk.Walk.round(~T, ~O, ~homes, ~get, js, w), Nil{}, ss, g => obj(x, g), s => q => I(x, s, q), n0, m):
  match js w:
    case Nil{} +w0:
      h
    case Con{Bd.Want{+g, +p}, +rest} Wk.Walk{+ns, +hs, +k, +ts, +st}:
      (+qs, (e1, (e2, (e3, (i, (v, mv)))))) = h
      %Equal.sym(Lk.Homes<Wk.Seen<O>>, hs, H.Items.table(O, qs), e1) : S.At(O, homes, T, Wk.Walk.round(~T, ~O, ~homes, ~get, Con{Bd.Want{g, p}, rest}, Wk.Walk{ns, _, k, ts, st}), Nil{}, ss, a => obj(x, a), s => q => I(x, s, q), n0, m)
      %Equal.sym(Nat, k, List.length(&2, H.Item<O>, qs), e2) : S.At(O, homes, T, Wk.Walk.round(~T, ~O, ~homes, ~get, Con{Bd.Want{g, p}, rest}, Wk.Walk{ns, H.Items.table(O, qs), _, ts, st}), Nil{}, ss, a => obj(x, a), s => q => I(x, s, q), n0, m)
      %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(O, qs), e3) : S.At(O, homes, T, Wk.Walk.round(~T, ~O, ~homes, ~get, Con{Bd.Want{g, p}, rest}, Wk.Walk{ns, H.Items.table(O, qs), List.length(&2, H.Item<O>, qs), _, st}), Nil{}, ss, a => obj(x, a), s => q => I(x, s, q), n0, m)
      round.ok(~O, ~homes, ~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, rest, Wk.Walk.if(~T, ~O, ~homes, ~get, Wk.Homes.has(Wk.Seen<O>, g, H.Items.table(O, qs)), g, p, ns, H.Items.table(O, qs), List.length(&2, H.Item<O>, qs), H.Items.homes(O, qs), st), x, ss, n0, m,
        if.ok(~O, ~homes, ~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, Wk.Homes.has(Wk.Seen<O>, g, H.Items.table(O, qs)), x, g, p, rest, ns, qs, ss, st, n0, m, {==}, i, v, mv))

# From round to round
# -------------------

# the homes that are wanted next are wanted now
def covers.swap(-O: Data, gs: List<&2, Nt.Home>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>, c: S.Covers(O, gs, Nil{}, ns, qs, obj)) -> S.Covers(O, gs, ns, Nil{}, qs, obj):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      (a, b) = c
      (a, covers.swap(O, rest, ns, qs, obj, b))

def closed.swap(~O: Data, ~homes: O -> List<&2, Nt.Home>, ms: List<&2, H.Item<O>>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>, c: S.Closed(O, homes, ms, Nil{}, ns, qs, obj)) -> S.Closed(O, homes, ms, ns, Nil{}, qs, obj):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (a, b) = c
      (covers.swap(O, homes(S.Seen.obj(O, v)), ns, qs, obj, a), closed.swap(~O, ~homes, rest, ns, qs, obj, b))

def Inv.swap(~O: Data, ~homes: O -> List<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +qs: List<&2, H.Item<O>>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, v: S.Inv(O, homes, Nil{}, ns, qs, ss, obj)) -> S.Inv(O, homes, ns, Nil{}, qs, ss, obj):
  (io, (_, (wn, (cs, cl)))) = v
  (io, (wn, (Unit{}, (covers.swap(O, ss, ns, qs, obj, cs), closed.swap(~O, ~homes, qs, ns, qs, obj, cl)))))

# the walk is between two rounds
def Between(-O: Data, -homes: O -> List<&2, Nt.Home>, -T: Data, w: Wk.Walk<T, O>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data, -qs: List<&2, H.Item<O>>) -> Data:
  match w:
    case Wk.Walk{ns, hs, k, ts, st}:
      H.P5({hs == H.Items.table(O, qs) : Lk.Homes<Wk.Seen<O>>}, {k == List.length(&2, H.Item<O>, qs) : Nat}, {ts == H.Items.homes(O, qs) : List<&2, Nt.Home>}, I(st, qs), S.Inv(O, homes, Nil{}, ns, qs, ss, obj))

# no home is wanted
def Walk.is_done(-O: Data, -T: Data, w: Wk.Walk<T, O>) -> Bool:
  match w:
    case Wk.Walk{Nil{}, _, _, _, _}:
      True{}
    case Wk.Walk{Con{_, _}, _, _, _, _}:
      False{}

# after n rounds more no home is wanted, or n items came
def Went(-O: Data, -homes: O -> List<&2, Nt.Home>, -T: Data, w: Wk.Walk<T, O>, -n: Nat, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data) -> Data:
  Sigma<&2, &2, List<&2, H.Item<O>>, qs => K.P2(Between(O, homes, T, w, ss, obj, I, qs), H.Alt(Boo.True(Walk.is_done(O, T, w)), Boo.True(Nat.is_le(n, List.length(&2, H.Item<O>, qs)))))>

def go.done(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~T: Data, ~get: T -> Nt.Home -> Wk.Got<T, O>, n: Nat, -hs: Lk.Homes<Wk.Seen<O>>, -k: Nat, -ts: List<&2, Nt.Home>, -st: T) -> {Wk.Walk{Nil{}, hs, k, ts, st} == Wk.Walk.go(~T, ~O, ~homes, ~get, n, Wk.Walk{Nil{}, hs, k, ts, st}) : Wk.Walk<T, O>}:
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
def moved.on(-O: Data, b: Bool, -m: Nat, -y: Bd.Want, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>, h: H.Pick(b, K.P2({Con{y, ns} == Nil{} : List<&2, Bd.Want>}, {List.length(&2, H.Item<O>, qs) == m : Nat}), Boo.True(Nat.is_lt(m, List.length(&2, H.Item<O>, qs))))) -> Boo.True(Nat.is_lt(m, List.length(&2, H.Item<O>, qs))):
  match b:
    case True{}:
      (e, _) = h
      K.ft(Boo.True(Nat.is_lt(m, List.length(&2, H.Item<O>, qs))), Equal.cong(List<&2, Bd.Want>, Bool, l => Wants.are_some(l), Con{y, ns}, Nil{}, e))
    case False{}:
      h

# after a round: the walk is done, or it goes on with one item more
def next.ok(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~T: Data, ~get: T -> Nt.Home -> Wk.Got<T, O>, n: Nat, w: Wk.Walk<T, O>, +ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data, +m: Nat, +a: Nat, l: Boo.True(Nat.is_le(a, m)), h: S.At(O, homes, T, w, Nil{}, ss, obj, I, Nil{}, m),
  go: @+qs: List<&2, H.Item<O>> -> @b: Between(O, homes, T, w, ss, obj, I, qs) -> @l: Boo.True(Nat.is_le(1n+a, List.length(&2, H.Item<O>, qs))) -> Went(O, homes, T, Wk.Walk.go(~T, ~O, ~homes, ~get, n, w), Nat.add(n, 1n+a), ss, obj, I)) -> Went(O, homes, T, Wk.Walk.go(~T, ~O, ~homes, ~get, n, w), Nat.add(n, 1n+a), ss, obj, I):
  match w:
    case Wk.Walk{Nil{}, +hs, +k, +ts, +st}:
      (+qs, (e1, (e2, (e3, (i, (v, _)))))) = h
      %go.done(~O, ~homes, ~T, ~get, n, hs, k, ts, st) : Went(O, homes, T, _, Nat.add(n, 1n+a), ss, obj, I)
      (qs, ((e1, (e2, (e3, (i, v)))), (True{}, {==})))
    case Wk.Walk{Con{+y, +ns}, +hs, +k, +ts, +st}:
      (+qs, (e1, (e2, (e3, (i, (v, (b, mv))))))) = h
      go(qs, (e1, (e2, (e3, (i, v)))), le.trans(1n+a, 1n+m, List.length(&2, H.Item<O>, qs), l, lt.le(m, List.length(&2, H.Item<O>, qs), moved.on(O, b, m, y, ns, qs, mv))))

# n rounds, after a items
def go.ok(~O: Data, ~homes: O -> List<&2, Nt.Home>, ~X: Data, ~T: Data, ~get: T -> Nt.Home -> Wk.Got<T, O>, ~I: X -> T -> List<&2, H.Item<O>> -> Data, ~obj: X -> Nt.Home -> Maybe<&2, O>, ~dom: X -> Nm.Trie<Bk.Def>, ~ok: @+x: X -> @+st: T -> @+h: Nt.Home -> @+p: Maybe<&2, Nt.Home> -> @+qs: List<&2, H.Item<O>> -> @i: I(x, st, qs) -> Right(O, T, get(st, h), h, p, qs, g => obj(x, g), s => q => I(x, s, q)),
  ~kn: @+x: X -> @+h: Nt.Home -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, obj(x, h))), Bp.Home.is_known(h, dom(x)))),
  n: Nat, w: Wk.Walk<T, O>, +x: X, +ss: List<&2, Nt.Home>, +qs: List<&2, H.Item<O>>, b: Between(O, homes, T, w, ss, g => obj(x, g), s => q => I(x, s, q), qs), +a: Nat, l: Boo.True(Nat.is_le(a, List.length(&2, H.Item<O>, qs)))) -> Went(O, homes, T, Wk.Walk.go(~T, ~O, ~homes, ~get, n, w), Nat.add(n, a), ss, g => obj(x, g), s => q => I(x, s, q)):
  match n w:
    case 0n +w0:
      (qs, (b, (False{}, l)))
    case 1n+m Wk.Walk{Nil{}, +hs, +k, +ts, +st}:
      (qs, (b, (True{}, {==})))
    case 1n+(+m) Wk.Walk{Con{+y, +ns}, +hs, +k, +ts, +st}:
      (e1, (e2, (e3, (i, v)))) = b
      +w1 = Wk.Walk.round(~T, ~O, ~homes, ~get, Con{y, ns}, Wk.Walk{Nil{}, hs, k, ts, st})
      %Nk.add_succ(m, a) : Went(O, homes, T, Wk.Walk.go(~T, ~O, ~homes, ~get, m, w1), _, ss, g => obj(x, g), s => q => I(x, s, q))
      next.ok(~O, ~homes, ~T, ~get, m, w1, ss, g => obj(x, g), s => q => I(x, s, q), List.length(&2, H.Item<O>, qs), a, l,
        round.ok(~O, ~homes, ~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, Con{y, ns}, Wk.Walk{Nil{}, hs, k, ts, st}, x, ss, Nil{}, List.length(&2, H.Item<O>, qs), (qs, (e1, (e2, (e3, (i, (Inv.swap(~O, ~homes, Con{y, ns}, qs, ss, g => obj(x, g), v), (True{}, ({==}, {==}))))))))),
        qs2 => b2 => l2 => go.ok(~O, ~homes, ~X, ~T, ~get, ~I, ~obj, ~dom, ~ok, ~kn, m, w1, x, ss, qs2, b2, 1n+a, l2))
