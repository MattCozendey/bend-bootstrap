# The engine: a walk finds the program
# ====================================
#
# For any walk whose homes get the objects of a fresh compile (La.Object). It ends with some
# items (Targets/Wasm/Build/proofs/walk_ok.bend), and their program is the one that laws.bend states.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/shared/proofs/walk_homes.bend as H
import ../../../Targets/shared/proofs/walk_step.bend as S
import ../../../Targets/shared/proofs/walk_ok.bend as O
import ../../../Targets/shared/proofs/walk_book.bend as Swb
import ../../../Targets/Wasm/Build/proofs/walk_obj.bend as Wo
import ../impl.bend as En
import ./prog_one.bend as Po
import ./ops.bend as Op
import ./laws.bend as La
import ./prog_tabs.bend as T
import ./prog_items.bend as I
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Shared/proofs/bools.bend as Boo
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu

# Objects
# -------

def no.obj(-TO: Data, -G: Type, -o: TO, e: {None{} == Some{o} : Maybe<&2, TO>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, TO>, Bool, m => Maybe.is_some(&2, TO, m), None{}, Some{o}, e))

def obj.inj(-TO: Data, -a: TO, -b: TO, e: {Some{a} == Some{b} : Maybe<&2, TO>}) -> {a == b : TO}:
  Equal.cong(Maybe<&2, TO>, TO, m => Maybe.default(&2, TO, m, a), Some{a}, Some{b}, e)

def seen.inj(-TO: Data, -a: Wk.Seen<TO>, -b: Wk.Seen<TO>, e: {Some{a} == Some{b} : Maybe<&2, Wk.Seen<TO>>}) -> {a == b : Wk.Seen<TO>}:
  Equal.cong(Maybe<&2, Wk.Seen<TO>>, Wk.Seen<TO>, m => Maybe.default(&2, Wk.Seen<TO>, m, a), Some{a}, Some{b}, e)

def out.case(u: Wk.Out<Ob.Obj>, -b: Bd.Book, +o: Ob.Obj, h: T.Full(Wo.Obj.tabs(Wk.Out.obj(Ob.Obj, u))), e: {La.Got.obj(Bd.Book, Wk.Got{Some{u}, b}) == Some{o} : Maybe<&2, Ob.Obj>}) -> T.Full(Wo.Obj.tabs(o)):
  match u:
    case Wk.Out{+ob, _, _}:
      %obj.inj(Ob.Obj, ob, o, e) : T.Full(Wo.Obj.tabs(_))
      h

def made.case(m: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, -b: Bd.Book, +o: Ob.Obj, e: {La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(m, kn, s), b}) == Some{o} : Maybe<&2, Ob.Obj>}) -> T.Full(Wo.Obj.tabs(o)):
  match m:
    case Some{+d}:
      out.case(Bui.Known.out(kn, s, d), b, o, T.out.full(kn, s, d), e)
    case None{}:
      no.obj(Ob.Obj, T.Full(Wo.Obj.tabs(o)), o, e)

def object.full(+f: Nat, +ds: List<&2, Bk.Def>, h: Nt.Home, +o: Ob.Obj, e: {La.Object(f, ds, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> T.Full(Wo.Obj.tabs(o)):
  match h:
    case Nt.Home.def{+s, +k}:
      made.case(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(f, ds), s, Op.Fresh.book(f, ds), o, e)
    case Nt.Home.rt{}:
      no.obj(Ob.Obj, T.Full(Wo.Obj.tabs(o)), o, e)

# an object of a fresh compile names each home that it lists
def object.names(+f: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +o: Ob.Obj, e: {La.Object(f, ds, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> T.Names(Ob.Obj.homes(o, Nil{}), o):
  T.obj.names(o, object.full(f, ds, h, o, e))

# Homes that are there
# --------------------

def there.if(m: Maybe<&2, Wk.Seen<Ob.Obj>>, ob: Maybe<&2, Ob.Obj>, a: Boo.True(Bool.or(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, m), Bool.not(Maybe.is_some(&2, Ob.Obj, ob))))) -> La.Unless(Maybe.is_some(&2, Ob.Obj, Wk.Seen.obj(Ob.Obj, m)), {ob == None{} : Maybe<&2, Ob.Obj>}):
  match m ob:
    case Some{Wk.Seen{_, _, _}} _:
      Unit{}
    case None{} Some{+o}:
      K.ff({Some{o} == None{} : Maybe<&2, Ob.Obj>}, a)
    case None{} None{}:
      {==}

def there.all(js: List<&2, Nt.Home>, +qs: List<&2, H.Item<Ob.Obj>>, +f: Nat, +ds: List<&2, Bk.Def>, c: S.Covers(Ob.Obj, js, Nil{}, Nil{}, qs, g => La.Object(f, ds, g))) -> La.There(js, I.Reg(qs), f, ds):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = c
      ((%Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, I.Reg(qs), j), Wk.Seen.obj(Ob.Obj, H.Items.find(Ob.Obj, qs, j)), I.get(qs, j)) : La.Unless(Maybe.is_some(&2, Ob.Obj, _), {La.Object(f, ds, j) == None{} : Maybe<&2, Ob.Obj>});
        there.if(H.Items.find(Ob.Obj, qs, j), La.Object(f, ds, j), a)), there.all(rest, qs, f, ds, b))

def only.if(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>) -> La.Unless(Bool.not(Maybe.is_some(&2, Wk.Seen<TO>, m)), {Maybe.is_some(&2, TO, Wk.Seen.obj(TO, m)) == True{} : Bool}):
  match m:
    case Some{Wk.Seen{_, _, _}}:
      {==}
    case None{}:
      Unit{}

def only.one(+qs: List<&2, H.Item<Ob.Obj>>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +h: Nt.Home, e: {hs == H.Items.table(Ob.Obj, qs) : Hm.Homes<Wk.Seen<Ob.Obj>>}) ->
  La.Unless(Bool.not(Wk.Homes.has(Wk.Seen<Ob.Obj>, h, hs)), {Maybe.is_some(&2, Ob.Obj, G.Get(Ob.Obj, I.Reg(qs), h)) == True{} : Bool}):
  %Equal.sym(Hm.Homes<Wk.Seen<Ob.Obj>>, hs, H.Items.table(Ob.Obj, qs), e) : La.Unless(Bool.not(Wk.Homes.has(Wk.Seen<Ob.Obj>, h, _)), {Maybe.is_some(&2, Ob.Obj, G.Get(Ob.Obj, I.Reg(qs), h)) == True{} : Bool})
  %Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, qs)), H.Items.find(Ob.Obj, qs, h), H.table.find(Ob.Obj, qs, h)) : La.Unless(Bool.not(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, _)), {Maybe.is_some(&2, Ob.Obj, G.Get(Ob.Obj, I.Reg(qs), h)) == True{} : Bool})
  %Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, I.Reg(qs), h), Wk.Seen.obj(Ob.Obj, H.Items.find(Ob.Obj, qs, h)), I.get(qs, h)) : La.Unless(Bool.not(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, H.Items.find(Ob.Obj, qs, h))), {Maybe.is_some(&2, Ob.Obj, _) == True{} : Bool})
  only.if(Ob.Obj, H.Items.find(Ob.Obj, qs, h))

def only.all(t: Nm.Trie<Wk.Seen<Ob.Obj>>, +s: Nt.Side, +qs: List<&2, H.Item<Ob.Obj>>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +e: {hs == H.Items.table(Ob.Obj, qs) : Hm.Homes<Wk.Seen<Ob.Obj>>}) -> La.Only(t, s, hs, I.Reg(qs)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (only.one(qs, hs, Nt.Home.def{s, k}, e), (only.all(lo, s, qs, hs, e), only.all(hi, s, qs, hs, e)))

def table.of(hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +qs: List<&2, H.Item<Ob.Obj>>, +e: {hs == H.Items.table(Ob.Obj, qs) : Hm.Homes<Wk.Seen<Ob.Obj>>}) -> La.Table(hs, I.Reg(qs)):
  match hs:
    case Hm.Homes{+cs, +vs, +ts}:
      (only.all(cs, Nt.Side.call{}, qs, Hm.Homes{cs, vs, ts}, e), (only.all(vs, Nt.Side.value{}, qs, Hm.Homes{cs, vs, ts}, e), only.all(ts, Nt.Side.tree{}, qs, Hm.Homes{cs, vs, ts}, e)))

# Items by their homes
# --------------------

def object.if(-TO: Data, hit: Bool, +i: Nt.Home, +h: Nt.Home, +u: Wk.Seen<TO>, +v: Wk.Seen<TO>, -m: Maybe<&2, Wk.Seen<TO>>, -obj: Nt.Home -> Maybe<&2, TO>, eh: {Nt.Home.is_eq(i, h) == hit : Bool}, a: {obj(i) == Some{S.Seen.obj(TO, u)} : Maybe<&2, TO>},
  e: {H.Items.find.if(TO, hit, u, x => m) == Some{v} : Maybe<&2, Wk.Seen<TO>>}, next: {m == Some{v} : Maybe<&2, Wk.Seen<TO>>} -> {obj(h) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}) -> {obj(h) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}:
  match hit:
    case True{}:
      %Same.home.eq(i, h, eh) : {obj(_) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}
      %seen.inj(TO, u, v, e) : {obj(i) == Some{S.Seen.obj(TO, _)} : Maybe<&2, TO>}
      a
    case False{}:
      next(e)

# the object of the home h, which came with v
def object.at(qs: List<&2, H.Item<Ob.Obj>>, +h: Nt.Home, +v: Wk.Seen<Ob.Obj>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, obj), e: {H.Items.find(Ob.Obj, qs, h) == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>}) -> {obj(h) == Some{S.Seen.obj(Ob.Obj, v)} : Maybe<&2, Ob.Obj>}:
  match qs:
    case Nil{}:
      S.none.some(Ob.Obj, {obj(h) == Some{S.Seen.obj(Ob.Obj, v)} : Maybe<&2, Ob.Obj>}, v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, (_, (_, (_, o)))) = ok
      object.if(Ob.Obj, Nt.Home.is_eq(Nt.Home.def{s, k}, h), Nt.Home.def{s, k}, h, u, v, H.Items.find(Ob.Obj, rest, h), obj, {==}, a, e, x => object.at(rest, h, v, ss, obj, o, x))

def closed.if(hit: Bool, +u: Wk.Seen<Ob.Obj>, +v: Wk.Seen<Ob.Obj>, -m: Maybe<&2, Wk.Seen<Ob.Obj>>, -qs: List<&2, H.Item<Ob.Obj>>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, a: S.Covers(Ob.Obj, Ob.Obj.homes(S.Seen.obj(Ob.Obj, u), Nil{}), Nil{}, Nil{}, qs, obj),
  e: {H.Items.find.if(Ob.Obj, hit, u, x => m) == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>}, next: {m == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>} -> S.Covers(Ob.Obj, Ob.Obj.homes(S.Seen.obj(Ob.Obj, v), Nil{}), Nil{}, Nil{}, qs, obj)) -> S.Covers(Ob.Obj, Ob.Obj.homes(S.Seen.obj(Ob.Obj, v), Nil{}), Nil{}, Nil{}, qs, obj):
  match hit:
    case True{}:
      %seen.inj(Ob.Obj, u, v, e) : S.Covers(Ob.Obj, Ob.Obj.homes(S.Seen.obj(Ob.Obj, _), Nil{}), Nil{}, Nil{}, qs, obj)
      a
    case False{}:
      next(e)

# the homes that its object names
def closed.at(ms: List<&2, H.Item<Ob.Obj>>, -qs: List<&2, H.Item<Ob.Obj>>, +h: Nt.Home, +v: Wk.Seen<Ob.Obj>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, c: S.Closed(Ob.Obj, Bui.Obj.homes, ms, Nil{}, Nil{}, qs, obj), e: {H.Items.find(Ob.Obj, ms, h) == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>}) ->
  S.Covers(Ob.Obj, Ob.Obj.homes(S.Seen.obj(Ob.Obj, v), Nil{}), Nil{}, Nil{}, qs, obj):
  match ms:
    case Nil{}:
      S.none.some(Ob.Obj, S.Covers(Ob.Obj, Ob.Obj.homes(S.Seen.obj(Ob.Obj, v), Nil{}), Nil{}, Nil{}, qs, obj), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, b) = c
      closed.if(Nt.Home.is_eq(Nt.Home.def{s, k}, h), u, v, H.Items.find(Ob.Obj, rest, h), qs, obj, a, e, x => closed.at(rest, qs, h, v, obj, b, x))

def rank.if(-TO: Data, hit: Bool, +u: Wk.Seen<TO>, +v: Wk.Seen<TO>, +n: Nat, -m: Maybe<&2, Wk.Seen<TO>>, r: {S.Seen.rank(TO, u) == n : Nat}, e: {H.Items.find.if(TO, hit, u, x => m) == Some{v} : Maybe<&2, Wk.Seen<TO>>},
  next: {m == Some{v} : Maybe<&2, Wk.Seen<TO>>} -> Boo.True(Nat.is_lt(S.Seen.rank(TO, v), n))) -> Boo.True(Nat.is_lt(S.Seen.rank(TO, v), 1n+n)):
  match hit:
    case True{}:
      %seen.inj(TO, u, v, e) : Boo.True(Nat.is_lt(S.Seen.rank(TO, _), 1n+n))
      %Equal.sym(Nat, S.Seen.rank(TO, u), n, r) : Boo.True(Nat.is_lt(_, 1n+n))
      S.lt.succ(n)
    case False{}:
      S.lt.next(S.Seen.rank(TO, v), n, next(e))

# its rank is less than the number of the items
def rank.at(qs: List<&2, H.Item<Ob.Obj>>, +h: Nt.Home, +v: Wk.Seen<Ob.Obj>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, obj), e: {H.Items.find(Ob.Obj, qs, h) == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>}) -> Boo.True(Nat.is_lt(S.Seen.rank(Ob.Obj, v), List.length(&2, H.Item<Ob.Obj>, qs))):
  match qs:
    case Nil{}:
      S.none.some(Ob.Obj, Boo.True(Nat.is_lt(S.Seen.rank(Ob.Obj, v), 0n)), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (_, (_, (r, (_, o)))) = ok
      rank.if(Ob.Obj, Nt.Home.is_eq(Nt.Home.def{s, k}, h), u, v, List.length(&2, H.Item<Ob.Obj>, rest), H.Items.find(Ob.Obj, rest, h), r, e, x => rank.at(rest, h, v, ss, obj, o, x))

# Why a home is there
# -------------------

# the home h, which came with v, is there for the start, or for a home of a smaller rank whose
# object names it
def Held(-h: Nt.Home, v: Wk.Seen<Ob.Obj>, -qs: List<&2, H.Item<Ob.Obj>>, -ss: List<&2, Nt.Home>) -> Data:
  match v:
    case Wk.Seen{_, k, Some{p}}:
      Sigma<&2, &2, Wk.Seen<Ob.Obj>, w => K.P2({H.Items.find(Ob.Obj, qs, p) == Some{w} : Maybe<&2, Wk.Seen<Ob.Obj>>}, K.P2(Boo.True(Bp.Homes.has(Ob.Obj.homes(S.Seen.obj(Ob.Obj, w), Nil{}), h)), Boo.True(Nat.is_lt(S.Seen.rank(Ob.Obj, w), k))))>
    case Wk.Seen{_, _, None{}}:
      Boo.True(Bp.Homes.has(ss, h))

def held.keep(-h: Nt.Home, v: Wk.Seen<Ob.Obj>, +i: H.Item<Ob.Obj>, +rest: List<&2, H.Item<Ob.Obj>>, -ss: List<&2, Nt.Home>, f: S.Fresh(Ob.Obj, [i], rest), x: Held(h, v, rest, ss)) -> Held(h, v, Con{i, rest}, ss):
  match v:
    case Wk.Seen{_, +k, Some{+p}}:
      (+w, (e, r)) = x
      (w, (S.find.keep(Ob.Obj, [i], rest, p, w, f, e), r))
    case Wk.Seen{_, _, None{}}:
      x

def held.new(-h: Nt.Home, u: Wk.Seen<Ob.Obj>, +i: H.Item<Ob.Obj>, +rest: List<&2, H.Item<Ob.Obj>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, f: S.Fresh(Ob.Obj, [i], rest), ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, rest, ss, obj), r: {S.Seen.rank(Ob.Obj, u) == List.length(&2, H.Item<Ob.Obj>, rest) : Nat},
  n: S.Named(Ob.Obj, Bui.Obj.homes, h, S.Seen.for(Ob.Obj, u), rest, ss)) -> Held(h, u, Con{i, rest}, ss):
  match u:
    case Wk.Seen{_, +k, Some{+p}}:
      (+w, (e, b)) = n
      +e0 = {e : {H.Items.find(Ob.Obj, rest, p) == Some{w} : Maybe<&2, Wk.Seen<Ob.Obj>>}}
      (w, (S.find.keep(Ob.Obj, [i], rest, p, w, f, e0), (b, (%Equal.sym(Nat, k, List.length(&2, H.Item<Ob.Obj>, rest), r) : Boo.True(Nat.is_lt(S.Seen.rank(Ob.Obj, w), _)); rank.at(rest, p, w, ss, obj, ok, e0)))))
    case Wk.Seen{_, _, None{}}:
      n

def held.if(hit: Bool, +h: Nt.Home, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Wk.Seen<Ob.Obj>, +v: Wk.Seen<Ob.Obj>, +rest: List<&2, H.Item<Ob.Obj>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, eh: {Nt.Home.is_eq(Nt.Home.def{s, k}, h) == hit : Bool},
  +f: S.Fresh(Ob.Obj, [H.Item{s, k, u}], rest), +ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, rest, ss, obj), r: {S.Seen.rank(Ob.Obj, u) == List.length(&2, H.Item<Ob.Obj>, rest) : Nat}, n: S.Named(Ob.Obj, Bui.Obj.homes, Nt.Home.def{s, k}, S.Seen.for(Ob.Obj, u), rest, ss), e: {H.Items.find.if(Ob.Obj, hit, u, x => H.Items.find(Ob.Obj, rest, h)) == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>},
  next: {H.Items.find(Ob.Obj, rest, h) == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>} -> Held(h, v, rest, ss)) -> Held(h, v, Con{H.Item{s, k, u}, rest}, ss):
  match hit:
    case True{}:
      %Same.home.eq(Nt.Home.def{s, k}, h, eh) : Held(_, v, Con{H.Item{s, k, u}, rest}, ss)
      %seen.inj(Ob.Obj, u, v, e) : Held(Nt.Home.def{s, k}, _, Con{H.Item{s, k, u}, rest}, ss)
      held.new(Nt.Home.def{s, k}, u, H.Item{s, k, u}, rest, ss, obj, f, ok, r, n)
    case False{}:
      held.keep(h, v, H.Item{s, k, u}, rest, ss, f, next(e))

def held.at(qs: List<&2, H.Item<Ob.Obj>>, +h: Nt.Home, +v: Wk.Seen<Ob.Obj>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, obj), e: {H.Items.find(Ob.Obj, qs, h) == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>}) -> Held(h, v, qs, ss):
  match qs:
    case Nil{}:
      S.none.some(Ob.Obj, Held(h, v, Nil{}, ss), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (_, (f, (r, (n, o)))) = ok
      +o0 = {o : S.Items.ok(Ob.Obj, Bui.Obj.homes, rest, ss, obj)}
      held.if(Nt.Home.is_eq(Nt.Home.def{s, k}, h), h, s, k, u, v, rest, ss, obj, {==}, (f, Unit{}), o0, r, n, e, x => held.at(rest, h, v, ss, obj, o0, x))

def in.if(hit: Bool, +g: Nt.Home, +h: Nt.Home, -rest: List<&2, Nt.Home>, eh: {Nt.Home.is_eq(g, h) == hit : Bool}, e: Boo.True(Bool.or(hit, Bp.Homes.has(rest, h))), next: Boo.True(Bp.Homes.has(rest, h)) -> Boo.True(En.Homes.are_in(rest, h))) ->
  Boo.True(Bool.or(Nt.Home.is_eq(g, h), En.Homes.are_in(rest, h))):
  match hit:
    case True{}:
      %Same.home.eq(g, h, eh) : Boo.True(Bool.or(Nt.Home.is_eq(g, _), En.Homes.are_in(rest, _)))
      Boo.or.l(Nt.Home.is_eq(g, g), En.Homes.are_in(rest, g), Same.home.refl(g))
    case False{}:
      Boo.or.r(Nt.Home.is_eq(g, h), En.Homes.are_in(rest, h), next(e))

def in.start(ss: List<&2, Nt.Home>, +h: Nt.Home, e: Boo.True(Bp.Homes.has(ss, h))) -> Boo.True(En.Homes.are_in(ss, h)):
  match ss:
    case Nil{}:
      e
    case Con{+g, +rest}:
      %Po.homes.or(g, rest, h) : Boo.True(_)
      in.if(Nt.Home.is_eq(g, h), g, h, rest, {==}, e, x => in.start(rest, h, x))

def over.of(w: Wk.Seen<Ob.Obj>, +h: Nt.Home, +k: Nat, n: Boo.True(En.Obj.names(S.Seen.obj(Ob.Obj, w), h)), l: Boo.True(Nat.is_lt(S.Seen.rank(Ob.Obj, w), k))) -> Boo.True(En.Seen.is_over(Some{w}, h, k)):
  match w:
    case Wk.Seen{+o, +j, _}:
      Boo.and.i(Nat.is_lt(j, k), En.Obj.names(o, h), l, n)

# the engine's test finds the same
def held.is(v: Wk.Seen<Ob.Obj>, +h: Nt.Home, +qs: List<&2, H.Item<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => La.Object(f, ds, g)), x: Held(h, v, qs, ss)) -> Boo.True(En.Seen.is_held(Some{v}, h, H.Items.table(Ob.Obj, qs), ss)):
  match v:
    case Wk.Seen{_, +k, Some{+p}}:
      (+w, (e, (b, l))) = x
      +e0 = {e : {H.Items.find(Ob.Obj, qs, p) == Some{w} : Maybe<&2, Wk.Seen<Ob.Obj>>}}
      %Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, p, H.Items.table(Ob.Obj, qs)), Some{w}, Equal.trans(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, p, H.Items.table(Ob.Obj, qs)), H.Items.find(Ob.Obj, qs, p), Some{w}, H.table.find(Ob.Obj, qs, p), e0)) : Boo.True(En.Seen.is_over(_, h, k))
      over.of(w, h, k, T.names.at(Ob.Obj.homes(S.Seen.obj(Ob.Obj, w), Nil{}), S.Seen.obj(Ob.Obj, w), h, object.names(f, ds, p, S.Seen.obj(Ob.Obj, w), object.at(qs, p, w, ss, g => La.Object(f, ds, g), ok, e0)), b), l)
    case Wk.Seen{_, _, None{}}:
      in.start(ss, h, x)

# Each home of the program
# ------------------------

def reached.one(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, +o: Ob.Obj, +qs: List<&2, H.Item<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => La.Object(f, ds, g)), cl: S.Closed(Ob.Obj, Bui.Obj.homes, qs, Nil{}, Nil{}, qs, g => La.Object(f, ds, g)),
  +em: {H.Items.find(Ob.Obj, qs, h) == m : Maybe<&2, Wk.Seen<Ob.Obj>>}, +eo: {Wk.Seen.obj(Ob.Obj, m) == Some{o} : Maybe<&2, Ob.Obj>}, +rest: G.Reg(Ob.Obj), more: La.Reached(rest, I.Reg(qs), H.Items.table(Ob.Obj, qs), ss, f, ds)) -> La.Reached(Con{Pt.Part{h, o}, rest}, I.Reg(qs), H.Items.table(Ob.Obj, qs), ss, f, ds):
  match m:
    case Some{+v}:
      +t = {Equal.trans(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, qs)), H.Items.find(Ob.Obj, qs, h), Some{v}, H.table.find(Ob.Obj, qs, h), em) : {Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, qs)) == Some{v} : Maybe<&2, Wk.Seen<Ob.Obj>>}}
      +vo = {obj.inj(Ob.Obj, S.Seen.obj(Ob.Obj, v), o, Equal.trans(Maybe<&2, Ob.Obj>, Some{S.Seen.obj(Ob.Obj, v)}, Wk.Seen.obj(Ob.Obj, Some{v}), Some{o}, I.obj.some(v), eo)) : {S.Seen.obj(Ob.Obj, v) == o : Ob.Obj}}
      ((%vo : {La.Object(f, ds, h) == Some{_} : Maybe<&2, Ob.Obj>}; object.at(qs, h, v, ss, g => La.Object(f, ds, g), ok, em)),
        ((%Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, qs)), Some{v}, t) : {Wk.Seen.obj(Ob.Obj, _) == Some{o} : Maybe<&2, Ob.Obj>}; eo),
          ((%Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, qs)), Some{v}, t) : {En.Seen.is_held(_, h, H.Items.table(Ob.Obj, qs), ss) == True{} : Bool}; held.is(v, h, qs, ss, f, ds, ok, held.at(qs, h, v, ss, g => La.Object(f, ds, g), ok, em))),
            ((%vo : La.There(Ob.Obj.homes(_, Nil{}), I.Reg(qs), f, ds); there.all(Ob.Obj.homes(S.Seen.obj(Ob.Obj, v), Nil{}), qs, f, ds, closed.at(qs, qs, h, v, g => La.Object(f, ds, g), cl, em))), more))))
    case None{}:
      no.obj(Ob.Obj, La.Reached(Con{Pt.Part{h, o}, rest}, I.Reg(qs), H.Items.table(Ob.Obj, qs), ss, f, ds), o, eo)

def reached.all(gs: G.Reg(Ob.Obj), +qs: List<&2, H.Item<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => La.Object(f, ds, g)), +cl: S.Closed(Ob.Obj, Bui.Obj.homes, qs, Nil{}, Nil{}, qs, g => La.Object(f, ds, g)), x: I.Gets(gs, I.Reg(qs))) ->
  La.Reached(gs, I.Reg(qs), H.Items.table(Ob.Obj, qs), ss, f, ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+h, +o}, +rest}:
      (a, b) = x
      reached.one(H.Items.find(Ob.Obj, qs, h), h, o, qs, ss, f, ds, ok, cl, {==}, Equal.trans(Maybe<&2, Ob.Obj>, Wk.Seen.obj(Ob.Obj, H.Items.find(Ob.Obj, qs, h)), G.Get(Ob.Obj, I.Reg(qs), h), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, I.Reg(qs), h), Wk.Seen.obj(Ob.Obj, H.Items.find(Ob.Obj, qs, h)), I.get(qs, h)), a),
        rest, reached.all(rest, qs, ss, f, ds, ok, cl, b))

# The program
# -----------

# the edits of the homes of the items, in their table
def edits.same(qs: List<&2, H.Item<Ob.Obj>>, +all: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Be.Edit<Ob.Obj>>, f: Swb.Found(Ob.Obj, qs, all)) -> {Be.Edits.new(Ob.Obj, H.Items.homes(Ob.Obj, qs), H.Items.table(Ob.Obj, all), r) == I.Items.edits(Ob.Obj, qs, r) : List<&2, Be.Edit<Ob.Obj>>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, Wk.Seen{+o, +j, +p}}, +rest}:
      (a, b) = f
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +e = {Equal.trans(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, all)), H.Items.find(Ob.Obj, all, h), Some{Wk.Seen{o, j, p}}, H.table.find(Ob.Obj, all, h), a) : {Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, all)) == Some{Wk.Seen{o, j, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}}
      %Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, all)), Some{Wk.Seen{o, j, p}}, e) :
        {Be.Edits.new(Ob.Obj, H.Items.homes(Ob.Obj, rest), H.Items.table(Ob.Obj, all), Con{Be.Edit{h, None{}, Wk.Seen.obj(Ob.Obj, _)}, r}) == I.Items.edits(Ob.Obj, rest, Con{Be.Edit{h, None{}, Some{o}}, r}) : List<&2, Be.Edit<Ob.Obj>>}
      edits.same(rest, all, Con{Be.Edit{h, None{}, Some{o}}, r}, b)

def edits.are(+ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +qs: List<&2, H.Item<Ob.Obj>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, obj), e1: {hs == H.Items.table(Ob.Obj, qs) : Hm.Homes<Wk.Seen<Ob.Obj>>}, e3: {ts == H.Items.homes(Ob.Obj, qs) : List<&2, Nt.Home>}) ->
  {Bui.Edits.new(ts, hs, Nil{}) == I.Items.edits(Ob.Obj, qs, Nil{}) : List<&2, Be.Edit<Ob.Obj>>}:
  %Equal.sym(Hm.Homes<Wk.Seen<Ob.Obj>>, hs, H.Items.table(Ob.Obj, qs), e1) : {Bui.Edits.new(ts, _, Nil{}) == I.Items.edits(Ob.Obj, qs, Nil{}) : List<&2, Be.Edit<Ob.Obj>>}
  %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(Ob.Obj, qs), e3) : {Bui.Edits.new(_, H.Items.table(Ob.Obj, qs), Nil{}) == I.Items.edits(Ob.Obj, qs, Nil{}) : List<&2, Be.Edit<Ob.Obj>>}
  edits.same(qs, qs, Nil{}, Swb.found.all(Ob.Obj, Bui.Obj.homes, qs, ss, obj, ok))

def found.of(+ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +qs: List<&2, H.Item<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ok: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => La.Object(f, ds, g)), cs: S.Covers(Ob.Obj, ss, Nil{}, Nil{}, qs, g => La.Object(f, ds, g)),
  cl: S.Closed(Ob.Obj, Bui.Obj.homes, qs, Nil{}, Nil{}, qs, g => La.Object(f, ds, g)), +e1: {hs == H.Items.table(Ob.Obj, qs) : Hm.Homes<Wk.Seen<Ob.Obj>>}, e3: {ts == H.Items.homes(Ob.Obj, qs) : List<&2, Nt.Home>}) ->
  K.P2(Tu.Fair(Ob.Obj, Bui.Edits.new(ts, hs, Nil{}), Nil{}), K.P2({G.Reg.edits(Ob.Obj, Bui.Edits.new(ts, hs, Nil{}), Nil{}) == I.Reg(qs) : G.Reg(Ob.Obj)}, La.Program(I.Reg(qs), hs, ss, f, ds))):
  %Equal.sym(List<&2, Be.Edit<Ob.Obj>>, Bui.Edits.new(ts, hs, Nil{}), I.Items.edits(Ob.Obj, qs, Nil{}), edits.are(ts, hs, qs, ss, g => La.Object(f, ds, g), ok, e1, e3)) :
    K.P2(Tu.Fair(Ob.Obj, _, Nil{}), K.P2({G.Reg.edits(Ob.Obj, _, Nil{}) == I.Reg(qs) : G.Reg(Ob.Obj)}, La.Program(I.Reg(qs), hs, ss, f, ds)))
  (I.fair(qs, ss, g => La.Object(f, ds, g), ok), (I.reg.edits(qs, Nil{}), (I.reg.is(qs), (table.of(hs, qs, e1), (there.all(ss, qs, f, ds, cs),
    (%Equal.sym(Hm.Homes<Wk.Seen<Ob.Obj>>, hs, H.Items.table(Ob.Obj, qs), e1) : La.Reached(I.Reg(qs), I.Reg(qs), _, ss, f, ds); reached.all(I.Reg(qs), qs, ss, f, ds, ok, cl, I.gets(qs))))))))

# FACT: the edits of a walk with the items qs are fair, they give the program of qs, and this
# is the program of the book ds
def found(-X: Data, w: Wk.Walk<X, Ob.Obj>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, -J: X -> List<&2, H.Item<Ob.Obj>> -> Data, +qs: List<&2, H.Item<Ob.Obj>>, h: O.Ended(Ob.Obj, Bui.Obj.homes, X, w, ss, g => La.Object(f, ds, g), J, qs)) ->
  K.P2(Tu.Fair(Ob.Obj, La.Walk.edits(X, w), Nil{}), K.P2({G.Reg.edits(Ob.Obj, La.Walk.edits(X, w), Nil{}) == I.Reg(qs) : G.Reg(Ob.Obj)}, La.Program(I.Reg(qs), La.Walk.table(Ob.Obj, X, w), ss, f, ds))):
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      (e1, (_, (e3, (_, (ok, (cs, cl)))))) = h
      found.of(ts, hs, qs, ss, f, ds, ok, cs, cl, e1, e3)
