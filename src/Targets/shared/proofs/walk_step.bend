# Build: one step of a walk
# =========================
#
# What a walk knows while it goes (Inv): each home that is there has its object, and is there
# for a home that names it; and each home that an object there names is there too, or is
# wanted, or has no object.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../Wasm/Link/impl.bend as Lk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ./walk_homes.bend as H
import ../walk.bend as Wk
import ../../../Shared/proofs/bools.bend as Boo

# What is there
# -------------

def Seen.obj(-O: Data, v: Wk.Seen<O>) -> O:
  match v:
    case Wk.Seen{o, _, _}:
      o

def Seen.rank(-O: Data, v: Wk.Seen<O>) -> Nat:
  match v:
    case Wk.Seen{_, k, _}:
      k

def Seen.for(-O: Data, v: Wk.Seen<O>) -> Maybe<&2, Nt.Home>:
  match v:
    case Wk.Seen{_, _, p}:
      p

# p names h: the start (its homes ss), or a home of qs
def Named(-O: Data, -homes: O -> List<&2, Nt.Home>, -h: Nt.Home, p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>) -> Data:
  match p:
    case None{}:
      Boo.True(Bp.Homes.has(ss, h))
    case Some{g}:
      Sigma<&2, &2, Wk.Seen<O>, v => K.P2({H.Items.find(O, qs, g) == Some{v} : Maybe<&2, Wk.Seen<O>>}, Boo.True(Bp.Homes.has(homes(Seen.obj(O, v)), h)))>

# obj: the object of each home, if it has one. An item was new when it came, and its rank is
# how many came before it
def Items.ok(-O: Data, -homes: O -> List<&2, Nt.Home>, qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, v}, rest}:
      H.P5({obj(Nt.Home.def{s, k}) == Some{Seen.obj(O, v)} : Maybe<&2, O>}, {H.Items.find(O, rest, Nt.Home.def{s, k}) == None{} : Maybe<&2, Wk.Seen<O>>}, {Seen.rank(O, v) == List.length(&2, H.Item<O>, rest) : Nat},
        Named(O, homes, Nt.Home.def{s, k}, Seen.for(O, v), rest, ss), Items.ok(O, homes, rest, ss, obj))

# What is wanted
# --------------

def Wants.has(js: List<&2, Bd.Want>, +h: Nt.Home) -> Bool:
  match js:
    case Nil{}:
      False{}
    case Con{Bd.Want{g, _}, rest}:
      Bool.or(Nt.Home.is_eq(g, h), Wants.has(rest, h))

def Wants.ok(-O: Data, -homes: O -> List<&2, Nt.Home>, js: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{Bd.Want{h, p}, rest}:
      K.P2(Named(O, homes, h, p, qs, ss), Wants.ok(O, homes, rest, qs, ss))

# the home g is there, or it has no object (o)
def Done(-O: Data, +g: Nt.Home, qs: List<&2, H.Item<O>>, o: Maybe<&2, O>) -> Bool:
  Bool.or(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, qs, g)), Bool.not(Maybe.is_some(&2, O, o)))

# or it is wanted, now or in the next round
def Cov(-O: Data, +g: Nt.Home, js: List<&2, Bd.Want>, ns: List<&2, Bd.Want>, qs: List<&2, H.Item<O>>, o: Maybe<&2, O>) -> Bool:
  Bool.or(Wants.has(js, g), Bool.or(Wants.has(ns, g), Done(O, g, qs, o)))

def Covers(-O: Data, gs: List<&2, Nt.Home>, -js: List<&2, Bd.Want>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{g, rest}:
      K.P2(Boo.True(Cov(O, g, js, ns, qs, obj(g))), Covers(O, rest, js, ns, qs, obj))

# the homes that the objects of the items name
def Closed(-O: Data, -homes: O -> List<&2, Nt.Home>, ms: List<&2, H.Item<O>>, -js: List<&2, Bd.Want>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{H.Item{_, _, v}, rest}:
      K.P2(Covers(O, homes(Seen.obj(O, v)), js, ns, qs, obj), Closed(O, homes, rest, js, ns, qs, obj))

def Inv(-O: Data, -homes: O -> List<&2, Nt.Home>, -js: List<&2, Bd.Want>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>) -> Data:
  H.P5(Items.ok(O, homes, qs, ss, obj), Wants.ok(O, homes, js, qs, ss), Wants.ok(O, homes, ns, qs, ss), Covers(O, ss, js, ns, qs, obj), Closed(O, homes, qs, js, ns, qs, obj))

# More items
# ----------

def more(-O: Data, new: List<&2, H.Item<O>>, qs: List<&2, H.Item<O>>) -> List<&2, H.Item<O>>:
  List.append(&2, H.Item<O>, new, qs)

# the items new are new for qs
def Fresh(-O: Data, new: List<&2, H.Item<O>>, -qs: List<&2, H.Item<O>>) -> Data:
  match new:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2({H.Items.find(O, more(O, rest, qs), Nt.Home.def{s, k}) == None{} : Maybe<&2, Wk.Seen<O>>}, Fresh(O, rest, qs))

def none.some(-O: Data, -G: Type, -x: Wk.Seen<O>, e: {None{} == Some{x} : Maybe<&2, Wk.Seen<O>>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Wk.Seen<O>>, Bool, m => Maybe.is_some(&2, Wk.Seen<O>, m), None{}, Some{x}, e))

def find.if(-O: Data, hit: Bool, +i: Nt.Home, +g: Nt.Home, -u: Wk.Seen<O>, -v: Wk.Seen<O>, +ms: List<&2, H.Item<O>>, eq: {Nt.Home.is_eq(i, g) == hit : Bool}, n: {H.Items.find(O, ms, i) == None{} : Maybe<&2, Wk.Seen<O>>}, e: {H.Items.find(O, ms, g) == Some{v} : Maybe<&2, Wk.Seen<O>>}) ->
  {H.Items.find.if(O, hit, u, x => H.Items.find(O, ms, g)) == Some{v} : Maybe<&2, Wk.Seen<O>>}:
  match hit:
    case True{}:
      none.some(O, {Some{u} == Some{v} : Maybe<&2, Wk.Seen<O>>}, v, Equal.trans(Maybe<&2, Wk.Seen<O>>, None{}, H.Items.find(O, ms, i), Some{v}, Equal.sym(Maybe<&2, Wk.Seen<O>>, H.Items.find(O, ms, i), None{}, n),
        (%Equal.sym(Nt.Home, i, g, H.home.eq(i, g, eq)) : {H.Items.find(O, ms, _) == Some{v} : Maybe<&2, Wk.Seen<O>>}; e)))
    case False{}:
      e

# what is there stays
def find.keep(-O: Data, new: List<&2, H.Item<O>>, +qs: List<&2, H.Item<O>>, +g: Nt.Home, -v: Wk.Seen<O>, f: Fresh(O, new, qs), e: {H.Items.find(O, qs, g) == Some{v} : Maybe<&2, Wk.Seen<O>>}) -> {H.Items.find(O, more(O, new, qs), g) == Some{v} : Maybe<&2, Wk.Seen<O>>}:
  match new:
    case Nil{}:
      e
    case Con{H.Item{+s, +k, +u}, +rest}:
      (n, f2) = f
      find.if(O, Nt.Home.is_eq(Nt.Home.def{s, k}, g), Nt.Home.def{s, k}, g, u, v, more(O, rest, qs), {==}, n, find.keep(O, rest, qs, g, v, f2, e))

def has.if(-O: Data, hit: Bool, -u: Wk.Seen<O>, m: Maybe<&2, Wk.Seen<O>>, h: Boo.True(Maybe.is_some(&2, Wk.Seen<O>, m))) -> Boo.True(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find.if(O, hit, u, x => m))):
  match hit:
    case True{}:
      {==}
    case False{}:
      h

def has.keep(-O: Data, new: List<&2, H.Item<O>>, +qs: List<&2, H.Item<O>>, +g: Nt.Home, h: Boo.True(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, qs, g)))) -> Boo.True(Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, more(O, new, qs), g))):
  match new:
    case Nil{}:
      h
    case Con{H.Item{+s, +k, +u}, +rest}:
      has.if(O, Nt.Home.is_eq(Nt.Home.def{s, k}, g), u, H.Items.find(O, more(O, rest, qs), g), has.keep(O, rest, qs, g, h))

def named.keep(~O: Data, ~homes: O -> List<&2, Nt.Home>, -h: Nt.Home, p: Maybe<&2, Nt.Home>, +new: List<&2, H.Item<O>>, +qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>, f: Fresh(O, new, qs), n: Named(O, homes, h, p, qs, ss)) -> Named(O, homes, h, p, more(O, new, qs), ss):
  match p:
    case None{}:
      n
    case Some{+g}:
      (+v, (e, b)) = n
      (v, (find.keep(O, new, qs, g, v, f, e), b))

def wants.keep(~O: Data, ~homes: O -> List<&2, Nt.Home>, js: List<&2, Bd.Want>, +new: List<&2, H.Item<O>>, +qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>, +f: Fresh(O, new, qs), h: Wants.ok(O, homes, js, qs, ss)) -> Wants.ok(O, homes, js, more(O, new, qs), ss):
  match js:
    case Nil{}:
      Unit{}
    case Con{Bd.Want{+g, +p}, +rest}:
      (a, b) = h
      (named.keep(~O, ~homes, g, p, new, qs, ss, f, a), wants.keep(~O, ~homes, rest, new, qs, ss, f, b))

# New wants
# ---------

def or.swap(e: Bool, b: Bool, -r: Bool, h: Boo.True(Bool.or(Bool.or(e, b), r))) -> Boo.True(Bool.or(b, Bool.or(e, r))):
  match e b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      h

# the homes hs are wanted, and those of r stay so
def wants.in(hs: List<&2, Nt.Home>, +q: Maybe<&2, Nt.Home>, +r: List<&2, Bd.Want>, +g: Nt.Home, h: Boo.True(Bool.or(Bp.Homes.has(hs, g), Wants.has(r, g)))) -> Boo.True(Wants.has(Bd.Homes.wants(hs, q, r), g)):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      wants.in(rest, q, Con{Bd.Want{x, q}, r}, g, or.swap(Nt.Home.is_eq(x, g), Bp.Homes.has(rest, g), Wants.has(r, g), h))

# each home of hs is one of gs
def Sub(hs: List<&2, Nt.Home>, -gs: List<&2, Nt.Home>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2(Boo.True(Bp.Homes.has(gs, h)), Sub(rest, gs))

def sub.weak(hs: List<&2, Nt.Home>, +gs: List<&2, Nt.Home>, +g: Nt.Home, h: Sub(hs, gs)) -> Sub(hs, Con{g, gs}):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, b) = h
      (Boo.or.r(Nt.Home.is_eq(g, x), Bp.Homes.has(gs, x), a), sub.weak(rest, gs, g, b))

def sub.refl(hs: List<&2, Nt.Home>) -> Sub(hs, hs):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (Boo.or.l(Nt.Home.is_eq(x, x), Bp.Homes.has(rest, x), H.home.refl(x)), sub.weak(rest, rest, x, sub.refl(rest)))

# the homes hs that the object of h names are wanted for h
def wants.add(~O: Data, ~homes: O -> List<&2, Nt.Home>, hs: List<&2, Nt.Home>, +h: Nt.Home, +v: Wk.Seen<O>, +r: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>, +e: {H.Items.find(O, qs, h) == Some{v} : Maybe<&2, Wk.Seen<O>>}, s: Sub(hs, homes(Seen.obj(O, v))), k: Wants.ok(O, homes, r, qs, ss)) ->
  Wants.ok(O, homes, Bd.Homes.wants(hs, Some{h}, r), qs, ss):
  match hs:
    case Nil{}:
      k
    case Con{+x, +rest}:
      (a, b) = s
      wants.add(~O, ~homes, rest, h, v, Con{Bd.Want{x, Some{h}}, r}, qs, ss, e, b, ((v, (e, a)), k))

# Homes that are covered
# ----------------------

# a: wanted now; e: the home at hand; b: wanted later; f: there; n: it has no object
def cov.if(a: Bool, e: Bool, b: Bool, f: Bool, -n: Bool, +b2: Bool, +f2: Bool, c: Boo.True(Bool.or(Bool.or(e, a), Bool.or(b, Bool.or(f, n)))), he: @x: Boo.True(e) -> Boo.True(Bool.or(f2, n)), hb: @x: Boo.True(b) -> Boo.True(b2), hf: @x: Boo.True(f) -> Boo.True(f2)) ->
  Boo.True(Bool.or(a, Bool.or(b2, Bool.or(f2, n)))):
  match a e b f:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      Boo.or.r(b2, Bool.or(f2, n), he({==}))
    case False{} False{} True{} _:
      Boo.or.l(b2, Bool.or(f2, n), hb({==}))
    case False{} False{} False{} True{}:
      Boo.or.r(b2, Bool.or(f2, n), Boo.or.l(f2, n, hf({==})))
    case False{} False{} False{} False{}:
      Boo.or.r(b2, Bool.or(f2, n), Boo.or.r(f2, n, c))

# the home h is done: it is there with the items new, or it has no object
def cov.step(-O: Data, +g: Nt.Home, +h: Nt.Home, -p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +hs: List<&2, Nt.Home>, +q: Maybe<&2, Nt.Home>, +new: List<&2, H.Item<O>>, +qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>,
  d: Boo.True(Done(O, h, more(O, new, qs), obj(h))), c: Boo.True(Cov(O, g, Con{Bd.Want{h, p}, js}, ns, qs, obj(g)))) -> Boo.True(Cov(O, g, js, Bd.Homes.wants(hs, q, ns), more(O, new, qs), obj(g))):
  cov.if(Wants.has(js, g), Nt.Home.is_eq(h, g), Wants.has(ns, g), Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, qs, g)), Bool.not(Maybe.is_some(&2, O, obj(g))), Wants.has(Bd.Homes.wants(hs, q, ns), g), Maybe.is_some(&2, Wk.Seen<O>, H.Items.find(O, more(O, new, qs), g)),
    c, +x => (%H.home.eq(h, g, x) : Boo.True(Done(O, _, more(O, new, qs), obj(_))); d), y => wants.in(hs, q, ns, g, Boo.or.r(Bp.Homes.has(hs, g), Wants.has(ns, g), y)), z => has.keep(O, new, qs, g, z))

def covers.step(-O: Data, gs: List<&2, Nt.Home>, +h: Nt.Home, -p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +hs: List<&2, Nt.Home>, +q: Maybe<&2, Nt.Home>, +new: List<&2, H.Item<O>>, +qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>,
  +d: Boo.True(Done(O, h, more(O, new, qs), obj(h))), c: Covers(O, gs, Con{Bd.Want{h, p}, js}, ns, qs, obj)) -> Covers(O, gs, js, Bd.Homes.wants(hs, q, ns), more(O, new, qs), obj):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      (a, b) = c
      (cov.step(O, g, h, p, js, ns, hs, q, new, qs, obj, d, a), covers.step(O, rest, h, p, js, ns, hs, q, new, qs, obj, d, b))

def closed.step(~O: Data, ~homes: O -> List<&2, Nt.Home>, ms: List<&2, H.Item<O>>, +h: Nt.Home, -p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +hs: List<&2, Nt.Home>, +q: Maybe<&2, Nt.Home>, +new: List<&2, H.Item<O>>, +qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>,
  +d: Boo.True(Done(O, h, more(O, new, qs), obj(h))), c: Closed(O, homes, ms, Con{Bd.Want{h, p}, js}, ns, qs, obj)) -> Closed(O, homes, ms, js, Bd.Homes.wants(hs, q, ns), more(O, new, qs), obj):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (a, b) = c
      (covers.step(O, homes(Seen.obj(O, v)), h, p, js, ns, hs, q, new, qs, obj, d, a), closed.step(~O, ~homes, rest, h, p, js, ns, hs, q, new, qs, obj, d, b))

# what the new object names is wanted
def covers.new(-O: Data, gs: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +q: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>, s: Sub(gs, hs)) -> Covers(O, gs, js, Bd.Homes.wants(hs, q, ns), qs, obj):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      (a, b) = s
      (Boo.or.r(Wants.has(js, g), Bool.or(Wants.has(Bd.Homes.wants(hs, q, ns), g), Done(O, g, qs, obj(g))), Boo.or.l(Wants.has(Bd.Homes.wants(hs, q, ns), g), Done(O, g, qs, obj(g)), wants.in(hs, q, ns, g, Boo.or.l(Bp.Homes.has(hs, g), Wants.has(ns, g), a)))),
        covers.new(O, rest, hs, q, js, ns, qs, obj, b))

# The step
# --------

# since a round began with the wants n0 and m items: nothing came, or an item did
def Moved(-O: Data, -n0: List<&2, Bd.Want>, -m: Nat, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item<O>>) -> Data:
  H.Alt(K.P2({ns == n0 : List<&2, Bd.Want>}, {List.length(&2, H.Item<O>, qs) == m : Nat}), Boo.True(Nat.is_lt(m, List.length(&2, H.Item<O>, qs))))

# the walk w, with the wants js of this round. I: what is known of its state and the items
def At(-O: Data, -homes: O -> List<&2, Nt.Home>, -S: Data, w: Wk.Walk<S, O>, -js: List<&2, Bd.Want>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, -I: S -> List<&2, H.Item<O>> -> Data, -n0: List<&2, Bd.Want>, -m: Nat) -> Data:
  match w:
    case Wk.Walk{ns, hs, k, ts, st}:
      Sigma<&2, &2, List<&2, H.Item<O>>, qs => K.P2({hs == H.Items.table(O, qs) : Lk.Homes<Wk.Seen<O>>}, H.P5({k == List.length(&2, H.Item<O>, qs) : Nat}, {ts == H.Items.homes(O, qs) : List<&2, Nt.Home>}, I(st, qs), Inv(O, homes, js, ns, qs, ss, obj), Moved(O, n0, m, ns, qs)))>

def lt.succ(m: Nat) -> Boo.True(Nat.is_lt(m, 1n+m)):
  match m:
    case 0n:
      {==}
    case 1n+p:
      lt.succ(p)

def lt.next(m: Nat, n: Nat, h: Boo.True(Nat.is_lt(m, n))) -> Boo.True(Nat.is_lt(m, 1n+n)):
  match m n:
    case 0n _:
      {==}
    case 1n+p 0n:
      K.ff(Boo.True(Nat.is_lt(1n+p, 1n)), h)
    case 1n+p 1n+q:
      lt.next(p, q, h)

def moved.if(-O: Data, b: Bool, -n0: List<&2, Bd.Want>, +m: Nat, -ns: List<&2, Bd.Want>, +qs: List<&2, H.Item<O>>, h: H.Pick(b, K.P2({ns == n0 : List<&2, Bd.Want>}, {List.length(&2, H.Item<O>, qs) == m : Nat}), Boo.True(Nat.is_lt(m, List.length(&2, H.Item<O>, qs))))) -> Boo.True(Nat.is_lt(m, 1n+List.length(&2, H.Item<O>, qs))):
  match b:
    case True{}:
      (_, e) = h
      %e : Boo.True(Nat.is_lt(_, 1n+List.length(&2, H.Item<O>, qs)))
      lt.succ(List.length(&2, H.Item<O>, qs))
    case False{}:
      lt.next(m, List.length(&2, H.Item<O>, qs), h)

def moved.more(-O: Data, -n0: List<&2, Bd.Want>, +m: Nat, -ns: List<&2, Bd.Want>, -n2: List<&2, Bd.Want>, +i: H.Item<O>, +qs: List<&2, H.Item<O>>, h: Moved(O, n0, m, ns, qs)) -> Moved(O, n0, m, n2, Con{i, qs}):
  (b, a) = h
  (False{}, moved.if(O, b, n0, m, ns, qs, a))

# Homes with an object
# --------------------
#
# That a home with an object is known is stated as one Bool. So a template can take it as an
# argument: Bend must find an example of each argument by itself when it writes a template for
# the kernel, and it finds one for a Bool that it can evaluate.

def known.by(-O: Data, -m: Maybe<&2, O>, -o: O, -b: Bool, e: {m == Some{o} : Maybe<&2, O>}, k: Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, m)), b))) -> Boo.True(b):
  %e : Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, _)), b))
  k

def known.or(-O: Data, m: Maybe<&2, O>, -b: Bool, f: @+o: O -> @e: {m == Some{o} : Maybe<&2, O>} -> Boo.True(b)) -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, O, m)), b)):
  match m:
    case Some{+o}:
      f(o, {==})
    case None{}:
      {==}
