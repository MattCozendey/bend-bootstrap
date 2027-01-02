# Build: one step of a walk
# =========================
#
# What a walk knows while it goes (Inv): each home that is there has its object, and is there
# for a home that names it; and each home that an object there names is there too, or is
# wanted, or has no object.

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../Build/impl.bend as Bd
import ../../../Build/program.bend as Bp
import ../../../Build/proofs/kit.bend as K
import ./walk_homes.bend as H
import ../impl.bend as Bui
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/split.bend as By

# What is there
# -------------

def Seen.obj(v: Bui.Seen) -> Ob.Obj:
  match v:
    case Bui.Seen{o, _, _}:
      o

def Seen.rank(v: Bui.Seen) -> Nat:
  match v:
    case Bui.Seen{_, k, _}:
      k

def Seen.for(v: Bui.Seen) -> Maybe<&2, Nt.Home>:
  match v:
    case Bui.Seen{_, _, p}:
      p

# p names h: the start (its homes ss), or a home of qs
def Named(-h: Nt.Home, p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>) -> Data:
  match p:
    case None{}:
      Boo.True(Bp.Homes.has(ss, h))
    case Some{g}:
      Sigma<&2, &2, Bui.Seen, v => K.P2({H.Items.find(qs, g) == Some{v} : Maybe<&2, Bui.Seen>}, Boo.True(Bp.Homes.has(Ob.Obj.homes(Seen.obj(v), Nil{}), h)))>

# obj: the object of each home, if it has one. An item was new when it came, and its rank is
# how many came before it
def Items.ok(qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, v}, rest}:
      H.P5({obj(Nt.Home.def{s, k}) == Some{Seen.obj(v)} : Maybe<&2, Ob.Obj>}, {H.Items.find(rest, Nt.Home.def{s, k}) == None{} : Maybe<&2, Bui.Seen>}, {Seen.rank(v) == List.length(&2, H.Item, rest) : Nat},
        Named(Nt.Home.def{s, k}, Seen.for(v), rest, ss), Items.ok(rest, ss, obj))

# What is wanted
# --------------

def Wants.has(js: List<&2, Bd.Want>, +h: Nt.Home) -> Bool:
  match js:
    case Nil{}:
      False{}
    case Con{Bd.Want{g, _}, rest}:
      Bool.or(Nt.Home.is_eq(g, h), Wants.has(rest, h))

def Wants.ok(js: List<&2, Bd.Want>, -qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{Bd.Want{h, p}, rest}:
      K.P2(Named(h, p, qs, ss), Wants.ok(rest, qs, ss))

# the home g is there, or it has no object (o)
def Done(+g: Nt.Home, qs: List<&2, H.Item>, o: Maybe<&2, Ob.Obj>) -> Bool:
  Bool.or(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, g)), Bool.not(Maybe.is_some(&2, Ob.Obj, o)))

# or it is wanted, now or in the next round
def Cov(+g: Nt.Home, js: List<&2, Bd.Want>, ns: List<&2, Bd.Want>, qs: List<&2, H.Item>, o: Maybe<&2, Ob.Obj>) -> Bool:
  Bool.or(Wants.has(js, g), Bool.or(Wants.has(ns, g), Done(g, qs, o)))

def Covers(gs: List<&2, Nt.Home>, -js: List<&2, Bd.Want>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{g, rest}:
      K.P2(Boo.True(Cov(g, js, ns, qs, obj(g))), Covers(rest, js, ns, qs, obj))

# the homes that the objects of the items name
def Closed(ms: List<&2, H.Item>, -js: List<&2, Bd.Want>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{H.Item{_, _, v}, rest}:
      K.P2(Covers(Ob.Obj.homes(Seen.obj(v), Nil{}), js, ns, qs, obj), Closed(rest, js, ns, qs, obj))

def Inv(-js: List<&2, Bd.Want>, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>) -> Data:
  H.P5(Items.ok(qs, ss, obj), Wants.ok(js, qs, ss), Wants.ok(ns, qs, ss), Covers(ss, js, ns, qs, obj), Closed(qs, js, ns, qs, obj))

# More items
# ----------

def more(new: List<&2, H.Item>, qs: List<&2, H.Item>) -> List<&2, H.Item>:
  List.append(&2, H.Item, new, qs)

# the items new are new for qs
def Fresh(new: List<&2, H.Item>, -qs: List<&2, H.Item>) -> Data:
  match new:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, _}, rest}:
      K.P2({H.Items.find(more(rest, qs), Nt.Home.def{s, k}) == None{} : Maybe<&2, Bui.Seen>}, Fresh(rest, qs))

def none.some(-G: Type, -x: Bui.Seen, e: {None{} == Some{x} : Maybe<&2, Bui.Seen>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Bui.Seen>, Bool, m => Maybe.is_some(&2, Bui.Seen, m), None{}, Some{x}, e))

# what is there stays
def find.keep(new: List<&2, H.Item>, +qs: List<&2, H.Item>, +g: Nt.Home, -v: Bui.Seen, f: Fresh(new, qs), +e: {H.Items.find(qs, g) == Some{v} : Maybe<&2, Bui.Seen>}) -> {H.Items.find(more(new, qs), g) == Some{v} : Maybe<&2, Bui.Seen>}:
  match new:
    case Nil{}:
      e
    case Con{H.Item{+s, +k, +u}, +rest}:
      (n, +f2) = f
      By.bool.of(Nt.Home.is_eq(Nt.Home.def{s, k}, g), hit => {H.Items.find.if(hit, u, x => H.Items.find(more(rest, qs), g)) == Some{v} : Maybe<&2, Bui.Seen>}, eq => none.some({Some{u} == Some{v} : Maybe<&2, Bui.Seen>}, v, Equal.trans(Maybe<&2, Bui.Seen>, None{}, H.Items.find(more(rest, qs), Nt.Home.def{s, k}), Some{v}, Equal.sym(Maybe<&2, Bui.Seen>, H.Items.find(more(rest, qs), Nt.Home.def{s, k}), None{}, n), (%Equal.sym(Nt.Home, Nt.Home.def{s, k}, g, H.home.eq(Nt.Home.def{s, k}, g, eq)) : {H.Items.find(more(rest, qs), _) == Some{v} : Maybe<&2, Bui.Seen>}; find.keep(rest, qs, g, v, f2, e)))), eq => find.keep(rest, qs, g, v, f2, e))

def has.keep(new: List<&2, H.Item>, +qs: List<&2, H.Item>, +g: Nt.Home, h: Boo.True(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, g)))) -> Boo.True(Maybe.is_some(&2, Bui.Seen, H.Items.find(more(new, qs), g))):
  match new:
    case Nil{}:
      h
    case Con{H.Item{+s, +k, +u}, +rest}:
      By.bool(Nt.Home.is_eq(Nt.Home.def{s, k}, g), hit => Boo.True(Maybe.is_some(&2, Bui.Seen, H.Items.find.if(hit, u, x => H.Items.find(more(rest, qs), g)))), {==}, has.keep(rest, qs, g, h))

def wants.keep(js: List<&2, Bd.Want>, +new: List<&2, H.Item>, +qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, +f: Fresh(new, qs), h: Wants.ok(js, qs, ss)) -> Wants.ok(js, more(new, qs), ss):
  match js:
    case Nil{}:
      Unit{}
    case Con{Bd.Want{+g, +p}, +rest}:
      (a, b) = h
      ({\{None: n2 => n2; \{Some: +g2 => \{Tuple: +v => \{Tuple: e => b2 => (v, (find.keep(new, qs, g2, v, f, e), b2)); \{}}; \{}}; \{}}} : @p2: Maybe<&2, Nt.Home> -> @n2: Named(g, p2, qs, ss) -> Named(g, p2, more(new, qs), ss)}(p, a), wants.keep(rest, new, qs, ss, f, b))

# the homes hs are wanted, and those of r stay so
def wants.in(hs: List<&2, Nt.Home>, +q: Maybe<&2, Nt.Home>, +r: List<&2, Bd.Want>, +g: Nt.Home, h: Boo.True(Bool.or(Bp.Homes.has(hs, g), Wants.has(r, g)))) -> Boo.True(Wants.has(Bd.Homes.wants(hs, q, r), g)):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      wants.in(rest, q, Con{Bd.Want{x, q}, r}, g, {\{True: \{True: h2 => {==}; \{False: h2 => {==}; \{}}}; \{False: \{True: h2 => {==}; \{False: h2 => h2; \{}}}; \{}}} : @e2: Bool -> @b2: Bool -> @h2: Boo.True(Bool.or(Bool.or(e2, b2), Wants.has(r, g))) -> Boo.True(Bool.or(b2, Bool.or(e2, Wants.has(r, g))))}(Nt.Home.is_eq(x, g), Bp.Homes.has(rest, g), h))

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
def wants.add(hs: List<&2, Nt.Home>, +h: Nt.Home, +v: Bui.Seen, +r: List<&2, Bd.Want>, -qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, +e: {H.Items.find(qs, h) == Some{v} : Maybe<&2, Bui.Seen>}, s: Sub(hs, Ob.Obj.homes(Seen.obj(v), Nil{})), k: Wants.ok(r, qs, ss)) ->
  Wants.ok(Bd.Homes.wants(hs, Some{h}, r), qs, ss):
  match hs:
    case Nil{}:
      k
    case Con{+x, +rest}:
      (a, b) = s
      wants.add(rest, h, v, Con{Bd.Want{x, Some{h}}, r}, qs, ss, e, b, ((v, (e, a)), k))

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

def covers.step(gs: List<&2, Nt.Home>, +h: Nt.Home, -p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +hs: List<&2, Nt.Home>, +q: Maybe<&2, Nt.Home>, +new: List<&2, H.Item>, +qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>,
  +d: Boo.True(Done(h, more(new, qs), obj(h))), c: Covers(gs, Con{Bd.Want{h, p}, js}, ns, qs, obj)) -> Covers(gs, js, Bd.Homes.wants(hs, q, ns), more(new, qs), obj):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      (a, b) = c
      (cov.if(Wants.has(js, g), Nt.Home.is_eq(h, g), Wants.has(ns, g), Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, g)), Bool.not(Maybe.is_some(&2, Ob.Obj, obj(g))), Wants.has(Bd.Homes.wants(hs, q, ns), g), Maybe.is_some(&2, Bui.Seen, H.Items.find(more(new, qs), g)), a, +x => (%H.home.eq(h, g, x) : Boo.True(Done(_, more(new, qs), obj(_))); d), y => wants.in(hs, q, ns, g, Boo.or.r(Bp.Homes.has(hs, g), Wants.has(ns, g), y)), z => has.keep(new, qs, g, z)), covers.step(rest, h, p, js, ns, hs, q, new, qs, obj, d, b))

def closed.step(ms: List<&2, H.Item>, +h: Nt.Home, -p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, +hs: List<&2, Nt.Home>, +q: Maybe<&2, Nt.Home>, +new: List<&2, H.Item>, +qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>,
  +d: Boo.True(Done(h, more(new, qs), obj(h))), c: Closed(ms, Con{Bd.Want{h, p}, js}, ns, qs, obj)) -> Closed(ms, js, Bd.Homes.wants(hs, q, ns), more(new, qs), obj):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{_, _, +v}, +rest}:
      (a, b) = c
      (covers.step(Ob.Obj.homes(Seen.obj(v), Nil{}), h, p, js, ns, hs, q, new, qs, obj, d, a), closed.step(rest, h, p, js, ns, hs, q, new, qs, obj, d, b))

# what the new object names is wanted
def covers.new(gs: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +q: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +ns: List<&2, Bd.Want>, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, s: Sub(gs, hs)) -> Covers(gs, js, Bd.Homes.wants(hs, q, ns), qs, obj):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      (a, b) = s
      (Boo.or.r(Wants.has(js, g), Bool.or(Wants.has(Bd.Homes.wants(hs, q, ns), g), Done(g, qs, obj(g))), Boo.or.l(Wants.has(Bd.Homes.wants(hs, q, ns), g), Done(g, qs, obj(g)), wants.in(hs, q, ns, g, Boo.or.l(Bp.Homes.has(hs, g), Wants.has(ns, g), a)))),
        covers.new(rest, hs, q, js, ns, qs, obj, b))

# The step
# --------

# since a round began with the wants n0 and m items: nothing came, or an item did
def Moved(-n0: List<&2, Bd.Want>, -m: Nat, -ns: List<&2, Bd.Want>, -qs: List<&2, H.Item>) -> Data:
  H.Alt(K.P2({ns == n0 : List<&2, Bd.Want>}, {List.length(&2, H.Item, qs) == m : Nat}), Boo.True(Nat.is_lt(m, List.length(&2, H.Item, qs))))

# the walk w, with the wants js of this round. I: what is known of its state and the items
def At(-S: Data, w: Bui.Walk<S>, -js: List<&2, Bd.Want>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: S -> List<&2, H.Item> -> Data, -n0: List<&2, Bd.Want>, -m: Nat) -> Data:
  match w:
    case Bui.Walk{ns, hs, k, ts, st}:
      Sigma<&2, &2, List<&2, H.Item>, qs => K.P2({hs == H.Items.table(qs) : Lk.Homes<Bui.Seen>}, H.P5({k == List.length(&2, H.Item, qs) : Nat}, {ts == H.Items.homes(qs) : List<&2, Nt.Home>}, I(st, qs), Inv(js, ns, qs, ss, obj), Moved(n0, m, ns, qs)))>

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

def moved.more(-n0: List<&2, Bd.Want>, +m: Nat, -ns: List<&2, Bd.Want>, -n2: List<&2, Bd.Want>, +i: H.Item, +qs: List<&2, H.Item>, h: Moved(n0, m, ns, qs)) -> Moved(n0, m, n2, Con{i, qs}):
  (b, a) = h
  (False{}, {\{True: \{Tuple: _ => e => (%e : Boo.True(Nat.is_lt(_, 1n+List.length(&2, H.Item, qs))); lt.succ(List.length(&2, H.Item, qs))); \{}}; \{False: h2 => lt.next(m, List.length(&2, H.Item, qs), h2); \{}}} : @b2: Bool -> @h2: H.Pick(b2, K.P2({ns == n0 : List<&2, Bd.Want>}, {List.length(&2, H.Item, qs) == m : Nat}), Boo.True(Nat.is_lt(m, List.length(&2, H.Item, qs)))) -> Boo.True(Nat.is_lt(m, 1n+List.length(&2, H.Item, qs)))}(b, a))

# Homes with an object
# --------------------
#
# That a home with an object is known is stated as one Bool. So a template can take it as an
# argument: Bend must find an example of each argument by itself when it writes a template for
# the kernel, and it finds one for a Bool that it can evaluate.

def known.by(-m: Maybe<&2, Ob.Obj>, -o: Ob.Obj, -b: Bool, e: {m == Some{o} : Maybe<&2, Ob.Obj>}, k: Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, m)), b))) -> Boo.True(b):
  %e : Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, _)), b))
  k

def known.or(m: Maybe<&2, Ob.Obj>, -b: Bool, f: @+o: Ob.Obj -> @e: {m == Some{o} : Maybe<&2, Ob.Obj>} -> Boo.True(b)) -> Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Ob.Obj, m)), b)):
  match m:
    case Some{+o}:
      f(o, {==})
    case None{}:
      {==}
