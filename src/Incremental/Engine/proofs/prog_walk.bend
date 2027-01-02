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
import ../../../Shared/proofs/split.bend as By

# Objects
# -------

def no.obj(-G: Type, -o: Ob.Obj, e: {None{} == Some{o} : Maybe<&2, Ob.Obj>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Ob.Obj>, Bool, m => Maybe.is_some(&2, Ob.Obj, m), None{}, Some{o}, e))

def obj.inj(-a: Ob.Obj, -b: Ob.Obj, e: {Some{a} == Some{b} : Maybe<&2, Ob.Obj>}) -> {a == b : Ob.Obj}:
  Equal.cong(Maybe<&2, Ob.Obj>, Ob.Obj, m => Maybe.default(&2, Ob.Obj, m, a), Some{a}, Some{b}, e)

def seen.inj(-a: Bui.Seen, -b: Bui.Seen, e: {Some{a} == Some{b} : Maybe<&2, Bui.Seen>}) -> {a == b : Bui.Seen}:
  Equal.cong(Maybe<&2, Bui.Seen>, Bui.Seen, m => Maybe.default(&2, Bui.Seen, m, a), Some{a}, Some{b}, e)

def there.all(js: List<&2, Nt.Home>, +qs: List<&2, H.Item>, +f: Nat, +ds: List<&2, Bk.Def>, c: S.Covers(js, Nil{}, Nil{}, qs, g => La.Object(f, ds, g))) -> La.There(js, I.Reg(qs), f, ds):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = c
      ((%Equal.sym(G.Obj(), G.Get(I.Reg(qs), j), Bui.Seen.obj(H.Items.find(qs, j)), I.get(qs, j)) : La.Unless(Maybe.is_some(&2, Ob.Obj, _), {La.Object(f, ds, j) == None{} : G.Obj()});
        {\{Some: \{Bui.Seen: _ => _ => _ => _ => a2 => Unit{}; \{}}; \{None: \{Some: +w3069 => a2 => K.ff({Some{w3069} == None{} : G.Obj()}, a2); \{None: a2 => {==}; \{}}}; \{}}} : @m2: Maybe<&2, Bui.Seen> -> @ob2: G.Obj() -> @a2: Boo.True(Bool.or(Maybe.is_some(&2, Bui.Seen, m2), Bool.not(Maybe.is_some(&2, Ob.Obj, ob2)))) -> La.Unless(Maybe.is_some(&2, Ob.Obj, Bui.Seen.obj(m2)), {ob2 == None{} : G.Obj()})}(H.Items.find(qs, j), La.Object(f, ds, j), a)), there.all(rest, qs, f, ds, b))

def only.all(t: Nm.Trie<Bui.Seen>, +s: Nt.Side, +qs: List<&2, H.Item>, +hs: Lk.Homes<Bui.Seen>, +e: {hs == H.Items.table(qs) : Lk.Homes<Bui.Seen>}) -> La.Only(t, s, hs, I.Reg(qs)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      ((%Equal.sym(Lk.Homes<Bui.Seen>, hs, H.Items.table(qs), e) : La.Unless(Bool.not(Bui.Homes.has(Bui.Seen, Nt.Home.def{s, k}, _)), {Maybe.is_some(&2, Ob.Obj, G.Get(I.Reg(qs), Nt.Home.def{s, k})) == True{} : Bool}); %Equal.sym(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, Nt.Home.def{s, k}, H.Items.table(qs)), H.Items.find(qs, Nt.Home.def{s, k}), H.table.find(qs, Nt.Home.def{s, k})) : La.Unless(Bool.not(Maybe.is_some(&2, Bui.Seen, _)), {Maybe.is_some(&2, Ob.Obj, G.Get(I.Reg(qs), Nt.Home.def{s, k})) == True{} : Bool}); %Equal.sym(G.Obj(), G.Get(I.Reg(qs), Nt.Home.def{s, k}), Bui.Seen.obj(H.Items.find(qs, Nt.Home.def{s, k})), I.get(qs, Nt.Home.def{s, k})) : La.Unless(Bool.not(Maybe.is_some(&2, Bui.Seen, H.Items.find(qs, Nt.Home.def{s, k}))), {Maybe.is_some(&2, Ob.Obj, _) == True{} : Bool}); {\{Some: \{Bui.Seen: _ => _ => _ => {==}; \{}}; \{None: Unit{}; \{}}} : @m2: Maybe<&2, Bui.Seen> -> La.Unless(Bool.not(Maybe.is_some(&2, Bui.Seen, m2)), {Maybe.is_some(&2, Ob.Obj, Bui.Seen.obj(m2)) == True{} : Bool})}(H.Items.find(qs, Nt.Home.def{s, k}))), (only.all(lo, s, qs, hs, e), only.all(hi, s, qs, hs, e)))

def table.of(hs: Lk.Homes<Bui.Seen>, +qs: List<&2, H.Item>, +e: {hs == H.Items.table(qs) : Lk.Homes<Bui.Seen>}) -> La.Table(hs, I.Reg(qs)):
  match hs:
    case Lk.Homes{+cs, +vs, +ts}:
      (only.all(cs, Nt.Side.call{}, qs, hs, e), (only.all(vs, Nt.Side.value{}, qs, hs, e), only.all(ts, Nt.Side.tree{}, qs, hs, e)))

# the object of the home h, which came with v
def object.at(qs: List<&2, H.Item>, +h: Nt.Home, +v: Bui.Seen, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(qs, ss, obj), e: {H.Items.find(qs, h) == Some{v} : Maybe<&2, Bui.Seen>}) -> {obj(h) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}:
  match qs:
    case Nil{}:
      S.none.some({obj(h) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}, v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, (_, (_, (_, o)))) = ok
      By.bool.of(Nt.Home.is_eq(Nt.Home.def{s, k}, h), hit => @e2: {H.Items.find.if(hit, u, x => H.Items.find(rest, h)) == Some{v} : Maybe<&2, Bui.Seen>} -> {obj(h) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}, eh => e2 => (%H.home.eq(Nt.Home.def{s, k}, h, eh) : {obj(_) == Some{S.Seen.obj(v)} : Maybe<&2, Ob.Obj>}; %seen.inj(u, v, e2) : {obj(Nt.Home.def{s, k}) == Some{S.Seen.obj(_)} : Maybe<&2, Ob.Obj>}; a), eh => e2 => object.at(rest, h, v, ss, obj, o, e2))(e)

# the homes that its object names
def closed.at(ms: List<&2, H.Item>, -qs: List<&2, H.Item>, +h: Nt.Home, +v: Bui.Seen, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, c: S.Closed(ms, Nil{}, Nil{}, qs, obj), e: {H.Items.find(ms, h) == Some{v} : Maybe<&2, Bui.Seen>}) ->
  S.Covers(Ob.Obj.homes(S.Seen.obj(v), Nil{}), Nil{}, Nil{}, qs, obj):
  match ms:
    case Nil{}:
      S.none.some(S.Covers(Ob.Obj.homes(S.Seen.obj(v), ms), ms, ms, qs, obj), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, b) = c
      By.bool(Nt.Home.is_eq(Nt.Home.def{s, k}, h), hit => @e2: {H.Items.find.if(hit, u, x => H.Items.find(rest, h)) == Some{v} : Maybe<&2, Bui.Seen>} -> S.Covers(Ob.Obj.homes(S.Seen.obj(v), Nil{}), Nil{}, Nil{}, qs, obj), e2 => (%seen.inj(u, v, e2) : S.Covers(Ob.Obj.homes(S.Seen.obj(_), Nil{}), Nil{}, Nil{}, qs, obj); a), e2 => closed.at(rest, qs, h, v, obj, b, e2))(e)

# its rank is less than the number of the items
def rank.at(qs: List<&2, H.Item>, +h: Nt.Home, +v: Bui.Seen, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(qs, ss, obj), e: {H.Items.find(qs, h) == Some{v} : Maybe<&2, Bui.Seen>}) -> Boo.True(Nat.is_lt(S.Seen.rank(v), List.length(&2, H.Item, qs))):
  match qs:
    case Nil{}:
      S.none.some(Boo.True(Nat.is_lt(S.Seen.rank(v), 0n)), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (_, (_, (r, (_, o)))) = ok
      By.bool(Nt.Home.is_eq(Nt.Home.def{s, k}, h), hit => @e2: {H.Items.find.if(hit, u, x => H.Items.find(rest, h)) == Some{v} : Maybe<&2, Bui.Seen>} -> Boo.True(Nat.is_lt(S.Seen.rank(v), 1n+List.length(&2, H.Item, rest))), e2 => (%seen.inj(u, v, e2) : Boo.True(Nat.is_lt(S.Seen.rank(_), 1n+List.length(&2, H.Item, rest))); %Equal.sym(Nat, S.Seen.rank(u), List.length(&2, H.Item, rest), r) : Boo.True(Nat.is_lt(_, 1n+List.length(&2, H.Item, rest))); S.lt.succ(List.length(&2, H.Item, rest))), e2 => S.lt.next(S.Seen.rank(v), List.length(&2, H.Item, rest), rank.at(rest, h, v, ss, obj, o, e2)))(e)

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

def held.new(-h: Nt.Home, u: Bui.Seen, +i: H.Item, +rest: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, f: S.Fresh([i], rest), ok: S.Items.ok(rest, ss, obj), r: {S.Seen.rank(u) == List.length(&2, H.Item, rest) : Nat},
  n: S.Named(h, S.Seen.for(u), rest, ss)) -> Held(h, u, Con{i, rest}, ss):
  match u:
    case Bui.Seen{_, +k, Some{+p}}:
      (+w, (e, b)) = n
      +e0 = {e : {H.Items.find(rest, p) == Some{w} : Maybe<&2, Bui.Seen>}}
      (w, (S.find.keep([i], rest, p, w, f, e0), (b, (%Equal.sym(Nat, k, List.length(&2, H.Item, rest), r) : Boo.True(Nat.is_lt(S.Seen.rank(w), _)); rank.at(rest, p, w, ss, obj, ok, e0)))))
    case Bui.Seen{_, _, None{}}:
      n

def held.at(qs: List<&2, H.Item>, +h: Nt.Home, +v: Bui.Seen, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, ok: S.Items.ok(qs, ss, obj), e: {H.Items.find(qs, h) == Some{v} : Maybe<&2, Bui.Seen>}) -> Held(h, v, qs, ss):
  match qs:
    case Nil{}:
      S.none.some(Held(h, v, qs, ss), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (_, (+f, (r, (n, o)))) = ok
      +o0 = {o : S.Items.ok(rest, ss, obj)}
      By.bool.of(Nt.Home.is_eq(Nt.Home.def{s, k}, h), hit => @e2: {H.Items.find.if(hit, u, x => H.Items.find(rest, h)) == Some{v} : Maybe<&2, Bui.Seen>} -> Held(h, v, Con{H.Item{s, k, u}, rest}, ss), eh => e2 => (%H.home.eq(Nt.Home.def{s, k}, h, eh) : Held(_, v, Con{H.Item{s, k, u}, rest}, ss); %seen.inj(u, v, e2) : Held(Nt.Home.def{s, k}, _, Con{H.Item{s, k, u}, rest}, ss); held.new(Nt.Home.def{s, k}, u, H.Item{s, k, u}, rest, ss, obj, (f, Unit{}), o0, r, n)), eh => e2 => {\{Bui.Seen: _ => _ => \{Some: +p => \{Tuple: +w => \{Tuple: e3 => r2 => (w, (S.find.keep([H.Item{s, k, u}], rest, p, w, (f, Unit{}), e3), r2)); \{}}; \{}}; \{None: x2 => x2; \{}}}; \{}} : @v2: Bui.Seen -> @x2: Held(h, v2, rest, ss) -> Held(h, v2, Con{H.Item{s, k, u}, rest}, ss)}(v, held.at(rest, h, v, ss, obj, o0, e2)))(e)

def in.start(ss: List<&2, Nt.Home>, +h: Nt.Home, e: Boo.True(Bp.Homes.has(ss, h))) -> Boo.True(En.Homes.are_in(ss, h)):
  match ss:
    case Nil{}:
      e
    case Con{+g, +rest}:
      By.bool.of(Nt.Home.is_eq(g, h), hit => @e2: Boo.True(Bool.or(hit, Bp.Homes.has(rest, h))) -> Boo.True(Bool.or(En.Home.is_eq(g, h), En.Homes.are_in(rest, h))), eh => e2 => (%H.home.eq(g, h, eh) : Boo.True(Bool.or(En.Home.is_eq(g, _), En.Homes.are_in(rest, _))); Boo.or.l(En.Home.is_eq(g, g), En.Homes.are_in(rest, g), (%Equal.sym(Cmp, Lk.Home.cmp(g, g), EQ{}, Or.home.refl(g)) : Boo.True(Cmp.is_eq(_)); {==}))), eh => e2 => Boo.or.r(En.Home.is_eq(g, h), En.Homes.are_in(rest, h), in.start(rest, h, e2)))(e)

# the engine's test finds the same
def held.is(v: Bui.Seen, +h: Nt.Home, +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, ok: S.Items.ok(qs, ss, g => La.Object(f, ds, g)), x: Held(h, v, qs, ss)) -> Boo.True(En.Seen.is_held(Some{v}, h, H.Items.table(qs), ss)):
  match v:
    case Bui.Seen{_, +k, Some{+p}}:
      (+w, (e, (b, l))) = x
      +e0 = {e : {H.Items.find(qs, p) == Some{w} : Maybe<&2, Bui.Seen>}}
      %Equal.sym(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, p, H.Items.table(qs)), Some{w}, Equal.trans(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, p, H.Items.table(qs)), H.Items.find(qs, p), Some{w}, H.table.find(qs, p), e0)) : Boo.True(En.Seen.is_over(_, h, k))
      {\{Bui.Seen: +o => +j => _ => n2 => l2 => Boo.and.i(Nat.is_lt(j, k), En.Obj.names(o, h), l2, n2); \{}} : @w2: Bui.Seen -> @n2: Boo.True(En.Obj.names(S.Seen.obj(w2), h)) -> @l2: Boo.True(Nat.is_lt(S.Seen.rank(w2), k)) -> Boo.True(En.Seen.is_over(Some{w2}, h, k))}(w, T.names.at(Ob.Obj.homes(S.Seen.obj(w), Nil{}), S.Seen.obj(w), h, T.obj.names(S.Seen.obj(w), {\{Nt.Home.def: +s => +k2 => e4 => By.maybe(Bk.Def, Nm.Trie.get(Bk.Def, k2, Bd.Defs.of(ds)), m => @e2: {La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(m, Op.Fresh(f, ds), s), Op.Fresh.book(f, ds)}) == Some{S.Seen.obj(w)} : G.Obj()} -> T.Full(Wo.Obj.tabs(S.Seen.obj(w))), e2 => no.obj(T.Full(Wo.Obj.tabs(S.Seen.obj(w))), S.Seen.obj(w), e2), +d => e2 => {\{Bui.Out: +ob => _ => _ => h2 => e3 => (%obj.inj(ob, S.Seen.obj(w), e3) : T.Full(Wo.Obj.tabs(_)); h2); \{}} : @u2: Bui.Out -> @h2: T.Full(Wo.Obj.tabs(Bui.Out.obj(u2))) -> @e3: {La.Got.obj(Bd.Book, Bui.Got{Some{u2}, Op.Fresh.book(f, ds)}) == Some{S.Seen.obj(w)} : G.Obj()} -> T.Full(Wo.Obj.tabs(S.Seen.obj(w)))}(Bui.Known.out(Op.Fresh(f, ds), s, d), T.out.full(Op.Fresh(f, ds), s, d), e2))(e4); \{Nt.Home.rt: e4 => no.obj(T.Full(Wo.Obj.tabs(S.Seen.obj(w))), S.Seen.obj(w), e4); \{}}} : @h3: Nt.Home -> @e4: {La.Object(f, ds, h3) == Some{S.Seen.obj(w)} : G.Obj()} -> T.Full(Wo.Obj.tabs(S.Seen.obj(w)))}(p, object.at(qs, p, w, ss, g => La.Object(f, ds, g), ok, e0))), b), l)
    case Bui.Seen{_, _, None{}}:
      in.start(ss, h, x)

def reached.all(gs: G.Reg(), +qs: List<&2, H.Item>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ok: S.Items.ok(qs, ss, g => La.Object(f, ds, g)), +cl: S.Closed(qs, Nil{}, Nil{}, qs, g => La.Object(f, ds, g)), x: I.Gets(gs, I.Reg(qs))) ->
  La.Reached(gs, I.Reg(qs), H.Items.table(qs), ss, f, ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+h, +o}, +rest}:
      (a, b) = x
      By.maybe.of(Bui.Seen, H.Items.find(qs, h), m => @+eo: {Bui.Seen.obj(m) == Some{o} : G.Obj()} -> La.Reached(Con{Nb.Part{h, o}, rest}, I.Reg(qs), H.Items.table(qs), ss, f, ds), +em => +eo => no.obj(La.Reached(Con{Nb.Part{h, o}, rest}, I.Reg(qs), H.Items.table(qs), ss, f, ds), o, eo), +v => +em => +eo => (+t = {Equal.trans(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, h, H.Items.table(qs)), H.Items.find(qs, h), Some{v}, H.table.find(qs, h), em) : {Lk.Homes.get(Bui.Seen, h, H.Items.table(qs)) == Some{v} : Maybe<&2, Bui.Seen>}}; +vo = {obj.inj(S.Seen.obj(v), o, Equal.trans(G.Obj(), Some{S.Seen.obj(v)}, Bui.Seen.obj(Some{v}), Some{o}, I.obj.some(v), eo)) : {S.Seen.obj(v) == o : Ob.Obj}}; ((%vo : {La.Object(f, ds, h) == Some{_} : G.Obj()}; object.at(qs, h, v, ss, g2 => La.Object(f, ds, g2), ok, em)), ((%Equal.sym(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, h, H.Items.table(qs)), Some{v}, t) : {Bui.Seen.obj(_) == Some{o} : G.Obj()}; eo), ((%Equal.sym(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, h, H.Items.table(qs)), Some{v}, t) : {En.Seen.is_held(_, h, H.Items.table(qs), ss) == True{} : Bool}; held.is(v, h, qs, ss, f, ds, ok, held.at(qs, h, v, ss, g2 => La.Object(f, ds, g2), ok, em))), ((%vo : La.There(Ob.Obj.homes(_, Nil{}), I.Reg(qs), f, ds); there.all(Ob.Obj.homes(S.Seen.obj(v), Nil{}), qs, f, ds, closed.at(qs, qs, h, v, g2 => La.Object(f, ds, g2), cl, em))), reached.all(rest, qs, ss, f, ds, ok, cl, b)))))))(Equal.trans(G.Obj(), Bui.Seen.obj(H.Items.find(qs, h)), G.Get(I.Reg(qs), h), Some{o}, Equal.sym(G.Obj(), G.Get(I.Reg(qs), h), Bui.Seen.obj(H.Items.find(qs, h)), I.get(qs, h)), a))

# FACT: the edits of a walk with the items qs are fair, they give the program of qs, and this
# is the program of the book ds
def found(-X: Data, w: Bui.Walk<X>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, -J: X -> List<&2, H.Item> -> Data, +qs: List<&2, H.Item>, h: O.Ended(X, w, ss, g => La.Object(f, ds, g), J, qs)) ->
  K.P2(E.Fair(La.Walk.edits(X, w), Nil{}), K.P2({G.Reg.edits(La.Walk.edits(X, w), Nil{}) == I.Reg(qs) : G.Reg()}, La.Program(I.Reg(qs), La.Walk.table(X, w), ss, f, ds))):
  match w:
    case Bui.Walk{_, +hs, _, +ts, _}:
      (+e1, (_, (e3, (_, (+ok, (cs, cl)))))) = h
      %Equal.sym(List<&2, Lk.Edit>, Bui.Edits.new(ts, hs, Nil{}), Nb.Parts.edits(Wb.Items.parts(qs, Nil{})), (%Equal.sym(Lk.Homes<Bui.Seen>, hs, H.Items.table(qs), e1) : {Bui.Edits.new(ts, _, Nil{}) == Nb.Parts.edits(Wb.Items.parts(qs, Nil{})) : List<&2, Lk.Edit>}; %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(qs), e3) : {Bui.Edits.new(_, H.Items.table(qs), Nil{}) == Nb.Parts.edits(Wb.Items.parts(qs, Nil{})) : List<&2, Lk.Edit>}; Wb.edits.all(qs, Wb.found.all(qs, ss, g2 => La.Object(f, ds, g2), ok)))) : K.P2(E.Fair(_, Nil{}), K.P2({G.Reg.edits(_, Nil{}) == I.Reg(qs) : G.Reg()}, La.Program(I.Reg(qs), hs, ss, f, ds)))
      (I.fair(qs, ss, g2 => La.Object(f, ds, g2), ok), (I.reg.edits(qs, Nil{}), (I.reg.is(qs), (table.of(hs, qs, e1), (there.all(ss, qs, f, ds, cs), (%Equal.sym(Lk.Homes<Bui.Seen>, hs, H.Items.table(qs), e1) : La.Reached(I.Reg(qs), I.Reg(qs), _, ss, f, ds); reached.all(I.Reg(qs), qs, ss, f, ds, ok, cl, I.gets(qs))))))))
