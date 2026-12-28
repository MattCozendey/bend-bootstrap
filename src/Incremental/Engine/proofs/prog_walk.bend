# The engine: a walk finds the program
# ====================================
#
# For any walk whose homes get the objects of a fresh compile (La.Object). It ends with some
# items (Compiler/Wasm/Build/proofs/walk_ok.bend), and their program is the one that laws.bend states.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as Or
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Wasm/Build/proofs/walk_homes.bend as H
import ../../../Compiler/Wasm/Build/proofs/walk_step.bend as S
import ../../../Compiler/Wasm/Build/proofs/walk_ok.bend as O
import ../../../Compiler/Wasm/Build/proofs/walk_book.bend as Wb
import ../../../Compiler/Wasm/Build/proofs/walk_obj.bend as Wo
import ../impl.bend as En
import ./ops.bend as Op
import ./laws.bend as La
import ./prog_tabs.bend as T
import ./prog_items.bend as I
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/bools.bend as Boo

# Objects
# -------

def no.obj(-G: Type, -o: Ob.Obj, e: {None{} == Some{o} : Maybe<&2, Ob.Obj>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Ob.Obj>, Bool, m => Maybe.is_some(&2, Ob.Obj, m), None{}, Some{o}, e))

def obj.inj(-a: Ob.Obj, -b: Ob.Obj, e: {Some{a} == Some{b} : Maybe<&2, Ob.Obj>}) -> {a == b : Ob.Obj}:
  Equal.cong(Maybe<&2, Ob.Obj>, Ob.Obj, m => Maybe.default(&2, Ob.Obj, m, a), Some{a}, Some{b}, e)

def seen.inj(-a: Bui.Seen, -b: Bui.Seen, e: {Some{a} == Some{b} : Maybe<&2, Bui.Seen>}) -> {a == b : Bui.Seen}:
  Equal.cong(Maybe<&2, Bui.Seen>, Bui.Seen, m => Maybe.default(&2, Bui.Seen, m, a), Some{a}, Some{b}, e)

def out.case(u: Bui.Out, -b: Bd.Book, +o: Ob.Obj, h: T.Full(Wo.Obj.tabs(Bui.Out.obj(u))), e: {La.Got.obj(Bd.Book, Bui.Got{Some{u}, b}) == Some{o} : G.Obj()}) -> T.Full(Wo.Obj.tabs(o)):
  match u:
    case Bui.Out{+ob, _, _}:
      %obj.inj(ob, o, e) : T.Full(Wo.Obj.tabs(_))
      h

def made.case(m: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, -b: Bd.Book, +o: Ob.Obj, e: {La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(m, kn, s), b}) == Some{o} : G.Obj()}) -> T.Full(Wo.Obj.tabs(o)):
  match m:
    case Some{+d}:
      out.case(Bui.Known.out(kn, s, d), b, o, T.out.full(kn, s, d), e)
    case None{}:
      no.obj(T.Full(Wo.Obj.tabs(o)), o, e)

def object.full(+f: Nat, +ds: List<&2, Bk.Def>, h: Nt.Home, +o: Ob.Obj, e: {La.Object(f, ds, h) == Some{o} : G.Obj()}) -> T.Full(Wo.Obj.tabs(o)):
  match h:
    case Nt.Home.def{+s, +k}:
      made.case(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(f, ds), s, Op.Fresh.book(f, ds), o, e)
    case Nt.Home.rt{}:
      no.obj(T.Full(Wo.Obj.tabs(o)), o, e)

# an object of a fresh compile names each home that it lists
def object.names(+f: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +o: Ob.Obj, e: {La.Object(f, ds, h) == Some{o} : G.Obj()}) -> T.Names(Ob.Obj.homes(o, Nil{}), o):
  T.obj.names(o, object.full(f, ds, h, o, e))

# Homes that are there
# --------------------

def there.if(m: Maybe<&2, Bui.Seen>, ob: G.Obj(), a: Boo.True(Bool.or(Maybe.is_some(&2, Bui.Seen, m), Bool.not(Maybe.is_some(&2, Ob.Obj, ob))))) -> La.Unless(Maybe.is_some(&2, Ob.Obj, Bui.Seen.obj(m)), {ob == None{} : G.Obj()}):
  match m ob:
    case Some{Bui.Seen{_, _, _}} _:
      Unit{}
    case None{} Some{+o}:
      K.ff({Some{o} == None{} : G.Obj()}, a)
    case None{} None{}:
      {==}

def there.all(js: List<&2, Nt.Home>, +qs: List<&2, H.Item>, +f: Nat, +ds: List<&2, Bk.Def>, c: S.Covers(js, Nil{}, Nil{}, qs, g => La.Object(f, ds, g))) -> La.There(js, I.Reg(qs), f, ds):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = c
      ((%Equal.sym(G.Obj(), G.Get(I.Reg(qs), j), Bui.Seen.obj(H.Items.find(qs, j)), I.get(qs, j)) : La.Unless(Maybe.is_some(&2, Ob.Obj, _), {La.Object(f, ds, j) == None{} : G.Obj()});
        there.if(H.Items.find(qs, j), La.Object(f, ds, j), a)), there.all(rest, qs, f, ds, b))

def only.if(m: Maybe<&2, Bui.Seen>) -> La.Unless(Bool.not(Maybe.is_some(&2, Bui.Seen, m)), {Maybe.is_some(&2, Ob.Obj, Bui.Seen.obj(m)) == True{} : Bool}):
  match m:
    case Some{Bui.Seen{_, _, _}}:
      {==}
    case None{}:
      Unit{}

def only.one(+qs: List<&2, H.Item>, +hs: Lk.Homes<Bui.Seen>, +h: Nt.Home, e: {hs == H.Items.table(qs) : Lk.Homes<Bui.Seen>}) ->
  La.Unless(Bool.not(Bui.Homes.has(Bui.Seen, h, hs)), {Maybe.is_some(&2, Ob.Obj, G.Get(I.Reg(qs), h)) == True{} : Bool}):
  %Equal.sym(Lk.Homes<Bui.Seen>, hs, H.Items.table(qs), e) : La.Unless(Bool.not(Bui.Homes.has(Bui.Seen, h, _)), {Maybe.is_some(&2, Ob.Obj, G.Get(I.Reg(qs), h)) == True{} : Bool})
  %Equal.sym(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, h, H.Items.table(qs)), H.Items.find(qs, h), H.table.find(qs, h)) : La.Unless(Bool.not(Maybe.is_some(&2, Bui.Seen, _)), {Maybe.is_some(&2, Ob.Obj, G.Get(I.Reg(qs), h)) == True{} : Bool})
  %Equal.sym(G.Obj(), G.Get(I.Reg(qs), h), Bui.Seen.obj(H.Items.find(qs, h)), I.get(qs, h)) : La.Unless(Bool.not(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, h))), {Maybe.is_some(&2, Ob.Obj, _) == True{} : Bool})
  only.if(H.Items.find(qs, h))

def only.all(t: Nm.Trie<Bui.Seen>, +s: Nt.Side, +qs: List<&2, H.Item>, +hs: Lk.Homes<Bui.Seen>, +e: {hs == H.Items.table(qs) : Lk.Homes<Bui.Seen>}) -> La.Only(t, s, hs, I.Reg(qs)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (only.one(qs, hs, Nt.Home.def{s, k}, e), (only.all(lo, s, qs, hs, e), only.all(hi, s, qs, hs, e)))

def table.of(hs: Lk.Homes<Bui.Seen>, +qs: List<&2, H.Item>, +e: {hs == H.Items.table(qs) : Lk.Homes<Bui.Seen>}) -> La.Table(hs, I.Reg(qs)):
  match hs:
    case Lk.Homes{+cs, +vs, +ts}:
      (only.all(cs, Nt.Side.call{}, qs, Lk.Homes{cs, vs, ts}, e), (only.all(vs, Nt.Side.value{}, qs, Lk.Homes{cs, vs, ts}, e), only.all(ts, Nt.Side.tree{}, qs, Lk.Homes{cs, vs, ts}, e)))

# Items by their homes
# --------------------

def object.if(hit: Bool, +i: Nt.Home, +h: Nt.Home, +u: Bui.Seen, +v: Bui.Seen, -m: Maybe<&2, Bui.Seen>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, eh: {Nt.Home.is_eq(i, h) == hit : Bool}, a: {obj(i) == Some{S.Seen.obj(u)} : Maybe<&2, Ob.Obj>},
  e: {H.Items.find.if(hit, u, x => m) == Some{v} : Maybe<&2, Bui.Seen>}, next: {m == Some{v} : Maybe<&2, Bui.Seen>} -> {obj(h) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}) -> {obj(h) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}:
  match hit:
    case True{}:
      %H.home.eq(i, h, eh) : {obj(_) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}
      %seen.inj(u, v, e) : {obj(i) == Some{S.Seen.obj(_)} : Maybe<&2, Ob.Obj>}
      a
    case False{}:
      next(e)

# the object of the home h, which came with v
def object.at(qs: List<&2, H.Item>, +h: Nt.Home, +v: Bui.Seen, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(qs, ss, obj), e: {H.Items.find(qs, h) == Some{v} : Maybe<&2, Bui.Seen>}) -> {obj(h) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}:
  match qs:
    case Nil{}:
      S.none.some({obj(h) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}, v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, (_, (_, (_, o)))) = ok
      object.if(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Nt.Home.def{s, k}, h, u, v, H.Items.find(rest, h), obj, {==}, a, e, x => object.at(rest, h, v, ss, obj, o, x))

def closed.if(hit: Bool, +u: Bui.Seen, +v: Bui.Seen, -m: Maybe<&2, Bui.Seen>, -qs: List<&2, H.Item>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, a: S.Covers(Ob.Obj.homes(S.Seen.obj(u), Nil{}), Nil{}, Nil{}, qs, obj),
  e: {H.Items.find.if(hit, u, x => m) == Some{v} : Maybe<&2, Bui.Seen>}, next: {m == Some{v} : Maybe<&2, Bui.Seen>} -> S.Covers(Ob.Obj.homes(S.Seen.obj(v), Nil{}), Nil{}, Nil{}, qs, obj)) -> S.Covers(Ob.Obj.homes(S.Seen.obj(v), Nil{}), Nil{}, Nil{}, qs, obj):
  match hit:
    case True{}:
      %seen.inj(u, v, e) : S.Covers(Ob.Obj.homes(S.Seen.obj(_), Nil{}), Nil{}, Nil{}, qs, obj)
      a
    case False{}:
      next(e)

# the homes that its object names
def closed.at(ms: List<&2, H.Item>, -qs: List<&2, H.Item>, +h: Nt.Home, +v: Bui.Seen, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, c: S.Closed(ms, Nil{}, Nil{}, qs, obj), e: {H.Items.find(ms, h) == Some{v} : Maybe<&2, Bui.Seen>}) ->
  S.Covers(Ob.Obj.homes(S.Seen.obj(v), Nil{}), Nil{}, Nil{}, qs, obj):
  match ms:
    case Nil{}:
      S.none.some(S.Covers(Ob.Obj.homes(S.Seen.obj(v), Nil{}), Nil{}, Nil{}, qs, obj), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, b) = c
      closed.if(Nt.Home.is_eq(Nt.Home.def{s, k}, h), u, v, H.Items.find(rest, h), qs, obj, a, e, x => closed.at(rest, qs, h, v, obj, b, x))

def rank.if(hit: Bool, +u: Bui.Seen, +v: Bui.Seen, +n: Nat, -m: Maybe<&2, Bui.Seen>, r: {S.Seen.rank(u) == n : Nat}, e: {H.Items.find.if(hit, u, x => m) == Some{v} : Maybe<&2, Bui.Seen>},
  next: {m == Some{v} : Maybe<&2, Bui.Seen>} -> Boo.True(Nat.is_lt(S.Seen.rank(v), n))) -> Boo.True(Nat.is_lt(S.Seen.rank(v), 1n+n)):
  match hit:
    case True{}:
      %seen.inj(u, v, e) : Boo.True(Nat.is_lt(S.Seen.rank(_), 1n+n))
      %Equal.sym(Nat, S.Seen.rank(u), n, r) : Boo.True(Nat.is_lt(_, 1n+n))
      S.lt.succ(n)
    case False{}:
      S.lt.next(S.Seen.rank(v), n, next(e))

# its rank is less than the number of the items
def rank.at(qs: List<&2, H.Item>, +h: Nt.Home, +v: Bui.Seen, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(qs, ss, obj), e: {H.Items.find(qs, h) == Some{v} : Maybe<&2, Bui.Seen>}) -> Boo.True(Nat.is_lt(S.Seen.rank(v), List.length(&2, H.Item, qs))):
  match qs:
    case Nil{}:
      S.none.some(Boo.True(Nat.is_lt(S.Seen.rank(v), 0n)), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (_, (_, (r, (_, o)))) = ok
      rank.if(Nt.Home.is_eq(Nt.Home.def{s, k}, h), u, v, List.length(&2, H.Item, rest), H.Items.find(rest, h), r, e, x => rank.at(rest, h, v, ss, obj, o, x))

# Why a home is there
# -------------------

# the home h, which came with v, is there for the start, or for a home of a smaller rank whose
# object names it
def Held(-h: Nt.Home, v: Bui.Seen, -qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>) -> Data:
  match v:
    case Bui.Seen{_, k, Some{p}}:
      Sigma<&2, &2, Bui.Seen, w => K.P2({H.Items.find(qs, p) == Some{w} : Maybe<&2, Bui.Seen>}, K.P2(Boo.True(Bp.Homes.has(Ob.Obj.homes(S.Seen.obj(w), Nil{}), h)), Boo.True(Nat.is_lt(S.Seen.rank(w), k))))>
    case Bui.Seen{_, _, None{}}:
      Boo.True(Bp.Homes.has(ss, h))

def held.keep(-h: Nt.Home, v: Bui.Seen, +i: H.Item, +rest: List<&2, H.Item>, -ss: List<&2, Nt.Home>, f: S.Fresh([i], rest), x: Held(h, v, rest, ss)) -> Held(h, v, Con{i, rest}, ss):
  match v:
    case Bui.Seen{_, +k, Some{+p}}:
      (+w, (e, r)) = x
      (w, (S.find.keep([i], rest, p, w, f, e), r))
    case Bui.Seen{_, _, None{}}:
      x

def held.new(-h: Nt.Home, u: Bui.Seen, +i: H.Item, +rest: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, f: S.Fresh([i], rest), ok: S.Items.ok(rest, ss, obj), r: {S.Seen.rank(u) == List.length(&2, H.Item, rest) : Nat},
  n: S.Named(h, S.Seen.for(u), rest, ss)) -> Held(h, u, Con{i, rest}, ss):
  match u:
    case Bui.Seen{_, +k, Some{+p}}:
      (+w, (e, b)) = n
      +e0 = {e : {H.Items.find(rest, p) == Some{w} : Maybe<&2, Bui.Seen>}}
      (w, (S.find.keep([i], rest, p, w, f, e0), (b, (%Equal.sym(Nat, k, List.length(&2, H.Item, rest), r) : Boo.True(Nat.is_lt(S.Seen.rank(w), _)); rank.at(rest, p, w, ss, obj, ok, e0)))))
    case Bui.Seen{_, _, None{}}:
      n

def held.if(hit: Bool, +h: Nt.Home, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Bui.Seen, +v: Bui.Seen, +rest: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, eh: {Nt.Home.is_eq(Nt.Home.def{s, k}, h) == hit : Bool},
  +f: S.Fresh([H.Item{s, k, u}], rest), +ok: S.Items.ok(rest, ss, obj), r: {S.Seen.rank(u) == List.length(&2, H.Item, rest) : Nat}, n: S.Named(Nt.Home.def{s, k}, S.Seen.for(u), rest, ss), e: {H.Items.find.if(hit, u, x => H.Items.find(rest, h)) == Some{v} : Maybe<&2, Bui.Seen>},
  next: {H.Items.find(rest, h) == Some{v} : Maybe<&2, Bui.Seen>} -> Held(h, v, rest, ss)) -> Held(h, v, Con{H.Item{s, k, u}, rest}, ss):
  match hit:
    case True{}:
      %H.home.eq(Nt.Home.def{s, k}, h, eh) : Held(_, v, Con{H.Item{s, k, u}, rest}, ss)
      %seen.inj(u, v, e) : Held(Nt.Home.def{s, k}, _, Con{H.Item{s, k, u}, rest}, ss)
      held.new(Nt.Home.def{s, k}, u, H.Item{s, k, u}, rest, ss, obj, f, ok, r, n)
    case False{}:
      held.keep(h, v, H.Item{s, k, u}, rest, ss, f, next(e))

def held.at(qs: List<&2, H.Item>, +h: Nt.Home, +v: Bui.Seen, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(qs, ss, obj), e: {H.Items.find(qs, h) == Some{v} : Maybe<&2, Bui.Seen>}) -> Held(h, v, qs, ss):
  match qs:
    case Nil{}:
      S.none.some(Held(h, v, Nil{}, ss), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (_, (f, (r, (n, o)))) = ok
      +o0 = {o : S.Items.ok(rest, ss, obj)}
      held.if(Nt.Home.is_eq(Nt.Home.def{s, k}, h), h, s, k, u, v, rest, ss, obj, {==}, (f, Unit{}), o0, r, n, e, x => held.at(rest, h, v, ss, obj, o0, x))

def in.if(hit: Bool, +g: Nt.Home, +h: Nt.Home, -rest: List<&2, Nt.Home>, eh: {Nt.Home.is_eq(g, h) == hit : Bool}, e: Boo.True(Bool.or(hit, Bp.Homes.has(rest, h))), next: Boo.True(Bp.Homes.has(rest, h)) -> Boo.True(En.Homes.are_in(rest, h))) ->
  Boo.True(Bool.or(En.Home.is_eq(g, h), En.Homes.are_in(rest, h))):
  match hit:
    case True{}:
      %H.home.eq(g, h, eh) : Boo.True(Bool.or(En.Home.is_eq(g, _), En.Homes.are_in(rest, _)))
      Boo.or.l(En.Home.is_eq(g, g), En.Homes.are_in(rest, g), (%Equal.sym(Cmp, Lk.Home.cmp(g, g), EQ{}, Or.home.refl(g)) : Boo.True(Cmp.is_eq(_)); {==}))
    case False{}:
      Boo.or.r(En.Home.is_eq(g, h), En.Homes.are_in(rest, h), next(e))

def in.start(ss: List<&2, Nt.Home>, +h: Nt.Home, e: Boo.True(Bp.Homes.has(ss, h))) -> Boo.True(En.Homes.are_in(ss, h)):
  match ss:
    case Nil{}:
      e
    case Con{+g, +rest}:
      in.if(Nt.Home.is_eq(g, h), g, h, rest, {==}, e, x => in.start(rest, h, x))

def over.of(w: Bui.Seen, +h: Nt.Home, +k: Nat, n: Boo.True(En.Obj.names(S.Seen.obj(w), h)), l: Boo.True(Nat.is_lt(S.Seen.rank(w), k))) -> Boo.True(En.Seen.is_over(Some{w}, h, k)):
  match w:
    case Bui.Seen{+o, +j, _}:
      Boo.and.i(Nat.is_lt(j, k), En.Obj.names(o, h), l, n)

# the engine's test finds the same
def held.is(v: Bui.Seen, +h: Nt.Home, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, ok: S.Items.ok(qs, ss, g => La.Object(f, ds, g)), x: Held(h, v, qs, ss)) -> Boo.True(En.Seen.is_held(Some{v}, h, H.Items.table(qs), ss)):
  match v:
    case Bui.Seen{_, +k, Some{+p}}:
      (+w, (e, (b, l))) = x
      +e0 = {e : {H.Items.find(qs, p) == Some{w} : Maybe<&2, Bui.Seen>}}
      %Equal.sym(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, p, H.Items.table(qs)), Some{w}, Equal.trans(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, p, H.Items.table(qs)), H.Items.find(qs, p), Some{w}, H.table.find(qs, p), e0)) : Boo.True(En.Seen.is_over(_, h, k))
      over.of(w, h, k, T.names.at(Ob.Obj.homes(S.Seen.obj(w), Nil{}), S.Seen.obj(w), h, object.names(f, ds, p, S.Seen.obj(w), object.at(qs, p, w, ss, g => La.Object(f, ds, g), ok, e0)), b), l)
    case Bui.Seen{_, _, None{}}:
      in.start(ss, h, x)

# Each home of the program
# ------------------------

def reached.one(m: Maybe<&2, Bui.Seen>, +h: Nt.Home, +o: Ob.Obj, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ok: S.Items.ok(qs, ss, g => La.Object(f, ds, g)), cl: S.Closed(qs, Nil{}, Nil{}, qs, g => La.Object(f, ds, g)),
  +em: {H.Items.find(qs, h) == m : Maybe<&2, Bui.Seen>}, +eo: {Bui.Seen.obj(m) == Some{o} : G.Obj()}, +rest: G.Reg(), more: La.Reached(rest, I.Reg(qs), H.Items.table(qs), ss, f, ds)) -> La.Reached(Con{Nb.Part{h, o}, rest}, I.Reg(qs), H.Items.table(qs), ss, f, ds):
  match m:
    case Some{+v}:
      +t = {Equal.trans(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, h, H.Items.table(qs)), H.Items.find(qs, h), Some{v}, H.table.find(qs, h), em) : {Lk.Homes.get(Bui.Seen, h, H.Items.table(qs)) == Some{v} : Maybe<&2, Bui.Seen>}}
      +vo = {obj.inj(S.Seen.obj(v), o, Equal.trans(G.Obj(), Some{S.Seen.obj(v)}, Bui.Seen.obj(Some{v}), Some{o}, I.obj.some(v), eo)) : {S.Seen.obj(v) == o : Ob.Obj}}
      ((%vo : {La.Object(f, ds, h) == Some{_} : G.Obj()}; object.at(qs, h, v, ss, g => La.Object(f, ds, g), ok, em)),
        ((%Equal.sym(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, h, H.Items.table(qs)), Some{v}, t) : {Bui.Seen.obj(_) == Some{o} : G.Obj()}; eo),
          ((%Equal.sym(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, h, H.Items.table(qs)), Some{v}, t) : {En.Seen.is_held(_, h, H.Items.table(qs), ss) == True{} : Bool}; held.is(v, h, qs, ss, f, ds, ok, held.at(qs, h, v, ss, g => La.Object(f, ds, g), ok, em))),
            ((%vo : La.There(Ob.Obj.homes(_, Nil{}), I.Reg(qs), f, ds); there.all(Ob.Obj.homes(S.Seen.obj(v), Nil{}), qs, f, ds, closed.at(qs, qs, h, v, g => La.Object(f, ds, g), cl, em))), more))))
    case None{}:
      no.obj(La.Reached(Con{Nb.Part{h, o}, rest}, I.Reg(qs), H.Items.table(qs), ss, f, ds), o, eo)

def reached.all(gs: G.Reg(), +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ok: S.Items.ok(qs, ss, g => La.Object(f, ds, g)), +cl: S.Closed(qs, Nil{}, Nil{}, qs, g => La.Object(f, ds, g)), x: I.Gets(gs, I.Reg(qs))) ->
  La.Reached(gs, I.Reg(qs), H.Items.table(qs), ss, f, ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+h, +o}, +rest}:
      (a, b) = x
      reached.one(H.Items.find(qs, h), h, o, qs, ss, f, ds, ok, cl, {==}, Equal.trans(G.Obj(), Bui.Seen.obj(H.Items.find(qs, h)), G.Get(I.Reg(qs), h), Some{o}, Equal.sym(G.Obj(), G.Get(I.Reg(qs), h), Bui.Seen.obj(H.Items.find(qs, h)), I.get(qs, h)), a),
        rest, reached.all(rest, qs, ss, f, ds, ok, cl, b))

# The program
# -----------

def edits.are(+ts: List<&2, Nt.Home>, +hs: Lk.Homes<Bui.Seen>, +qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(qs, ss, obj), e1: {hs == H.Items.table(qs) : Lk.Homes<Bui.Seen>}, e3: {ts == H.Items.homes(qs) : List<&2, Nt.Home>}) ->
  {Bui.Edits.new(ts, hs, Nil{}) == Nb.Parts.edits(Wb.Items.parts(qs, Nil{})) : List<&2, Lk.Edit>}:
  %Equal.sym(Lk.Homes<Bui.Seen>, hs, H.Items.table(qs), e1) : {Bui.Edits.new(ts, _, Nil{}) == Nb.Parts.edits(Wb.Items.parts(qs, Nil{})) : List<&2, Lk.Edit>}
  %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(qs), e3) : {Bui.Edits.new(_, H.Items.table(qs), Nil{}) == Nb.Parts.edits(Wb.Items.parts(qs, Nil{})) : List<&2, Lk.Edit>}
  Wb.edits.all(qs, Wb.found.all(qs, ss, obj, ok))

def found.of(+ts: List<&2, Nt.Home>, +hs: Lk.Homes<Bui.Seen>, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ok: S.Items.ok(qs, ss, g => La.Object(f, ds, g)), cs: S.Covers(ss, Nil{}, Nil{}, qs, g => La.Object(f, ds, g)),
  cl: S.Closed(qs, Nil{}, Nil{}, qs, g => La.Object(f, ds, g)), +e1: {hs == H.Items.table(qs) : Lk.Homes<Bui.Seen>}, e3: {ts == H.Items.homes(qs) : List<&2, Nt.Home>}) ->
  K.P2(E.Fair(Bui.Edits.new(ts, hs, Nil{}), Nil{}), K.P2({G.Reg.edits(Bui.Edits.new(ts, hs, Nil{}), Nil{}) == I.Reg(qs) : G.Reg()}, La.Program(I.Reg(qs), hs, ss, f, ds))):
  %Equal.sym(List<&2, Lk.Edit>, Bui.Edits.new(ts, hs, Nil{}), Nb.Parts.edits(Wb.Items.parts(qs, Nil{})), edits.are(ts, hs, qs, ss, g => La.Object(f, ds, g), ok, e1, e3)) :
    K.P2(E.Fair(_, Nil{}), K.P2({G.Reg.edits(_, Nil{}) == I.Reg(qs) : G.Reg()}, La.Program(I.Reg(qs), hs, ss, f, ds)))
  (I.fair(qs, ss, g => La.Object(f, ds, g), ok), (I.reg.edits(qs, Nil{}), (I.reg.is(qs), (table.of(hs, qs, e1), (there.all(ss, qs, f, ds, cs),
    (%Equal.sym(Lk.Homes<Bui.Seen>, hs, H.Items.table(qs), e1) : La.Reached(I.Reg(qs), I.Reg(qs), _, ss, f, ds); reached.all(I.Reg(qs), qs, ss, f, ds, ok, cl, I.gets(qs))))))))

# FACT: the edits of a walk with the items qs are fair, they give the program of qs, and this
# is the program of the book ds
def found(-X: Data, w: Bui.Walk<X>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, -J: X -> List<&2, H.Item> -> Data, +qs: List<&2, H.Item>, h: O.Ended(X, w, ss, g => La.Object(f, ds, g), J, qs)) ->
  K.P2(E.Fair(La.Walk.edits(X, w), Nil{}), K.P2({G.Reg.edits(La.Walk.edits(X, w), Nil{}) == I.Reg(qs) : G.Reg()}, La.Program(I.Reg(qs), La.Walk.table(X, w), ss, f, ds))):
  match w:
    case Bui.Walk{+ns, +hs, +k, +ts, +st}:
      (e1, (_, (e3, (_, (ok, (cs, cl)))))) = h
      found.of(ts, hs, qs, ss, f, ds, ok, cs, cl, e1, e3)
