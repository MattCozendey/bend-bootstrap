# The engine: a walk finds the program
# ====================================
#
# For any walk whose homes get the objects of a fresh compile (La.Object). It ends with some
# items (Targets/shared/proofs/walk_ok.bend), and their program is the one that laws.bend states.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/shared/proofs/walk_homes.bend as H
import ../../../Targets/shared/proofs/walk_step.bend as S
import ../../../Targets/shared/proofs/walk_ok.bend as O
import ../../../Targets/shared/proofs/walk_book.bend as Swb
import ./prog_one.bend as Po
import ./ops.bend as Op
import ./laws.bend as La
import ./prog_items.bend as I
import ../../../Targets/shared/walk.bend as Wk
import ../../../Shared/proofs/bools.bend as Boo
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Compiler/shared.bend as Cfg
import ../core.bend as Co

# Objects
# -------

def no.obj(-TO: Data, -G: Type, -o: TO, e: {None{} == Some{o} : Maybe<&2, TO>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, TO>, Bool, m => Maybe.is_some(&2, TO, m), None{}, Some{o}, e))

def obj.inj(-TO: Data, -a: TO, -b: TO, e: {Some{a} == Some{b} : Maybe<&2, TO>}) -> {a == b : TO}:
  Equal.cong(Maybe<&2, TO>, TO, m => Maybe.default(&2, TO, m, a), Some{a}, Some{b}, e)

def seen.inj(-TO: Data, -a: Wk.Seen<TO>, -b: Wk.Seen<TO>, e: {Some{a} == Some{b} : Maybe<&2, Wk.Seen<TO>>}) -> {a == b : Wk.Seen<TO>}:
  Equal.cong(Maybe<&2, Wk.Seen<TO>>, Wk.Seen<TO>, m => Maybe.default(&2, Wk.Seen<TO>, m, a), Some{a}, Some{b}, e)

def out.case(-TO: Data, -P: TO -> Type, u: Wk.Out<TO>, -b: Bd.Book, -o: TO, h: P(Wk.Out.obj(TO, u)), e: {La.Got.obj(TO, Bd.Book, Wk.Got{Some{u}, b}) == Some{o} : Maybe<&2, TO>}) -> P(o):
  match u:
    case Wk.Out{+ob, _, _}:
      %obj.inj(TO, ob, o, e) : P(_)
      h

def opt.made(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, -P: TO -> Type, o: Dr.Opt, +ks: List<&2, List<&2, Word(8n)>>, go: @+fs: List<&2, Nt.Fun> -> P(mk(fs))) -> P(Wk.Out.obj(TO, Wk.Out.of(~lim, ~TO, ~mk, o, ks))):
  match o:
    case Dr.Opt{+bs, _}:
      go(Sl.Home.funs(~lim, bs))

def known.made(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, -P: TO -> Type, kn: Bd.Known, +s: Nt.Side, +d: Bk.Def, go: @+fs: List<&2, Nt.Fun> -> P(mk(fs))) -> P(Wk.Out.obj(TO, Wk.Known.out(~lim, ~TO, ~mk, kn, s, d))):
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      +r = Bd.Scope.of(~lim, Bd.Def.names(d), ifs)
      opt.made(~lim, ~TO, ~mk, P, Bd.Def.opt(~lim, s, n, fd, sg, r, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(r), go)

def made.case(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, -P: TO -> Type, m: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, -b: Bd.Book, -o: TO, e: {La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, m, kn, s), b}) == Some{o} : Maybe<&2, TO>}, go: @+fs: List<&2, Nt.Fun> -> P(mk(fs))) -> P(o):
  match m:
    case Some{+d}:
      out.case(TO, P, Wk.Known.out(~lim, ~TO, ~mk, kn, s, d), b, o, known.made(~lim, ~TO, ~mk, P, kn, s, d, go), e)
    case None{}:
      no.obj(TO, P(o), o, e)

# what holds of the object of any functions holds of an object of a fresh compile
def object.made(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, -P: TO -> Type, +f: Nat, +ds: List<&2, Bk.Def>, h: Nt.Home, -o: TO, e: {La.Object(~lim, ~TO, ~mk, f, ds, h) == Some{o} : Maybe<&2, TO>}, go: @+fs: List<&2, Nt.Fun> -> P(mk(fs))) -> P(o):
  match h:
    case Nt.Home.def{+s, +k}:
      made.case(~lim, ~TO, ~mk, P, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~lim, f, ds), s, Op.Fresh.book(~lim, f, ds), o, e, go)
    case Nt.Home.rt{}:
      no.obj(TO, P(o), o, e)

# an object of a fresh compile names each home that it lists
def object.names(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +f: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +o: TO, e: {La.Object(~lim, ~TO, ~mk, f, ds, h) == Some{o} : Maybe<&2, TO>}, +i: Nt.Home,
  a: {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), i) == True{} : Bool}) -> {nam(o, i) == True{} : Bool}:
  object.made(~lim, ~TO, ~mk, x => {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(x), i) == True{} : Bool} -> {nam(x, i) == True{} : Bool}, f, ds, h, o, e, +fs => b => namof(fs, i, b), a)

# Homes that are there
# --------------------

def there.if(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>, ob: Maybe<&2, TO>, a: Boo.True(Bool.or(Maybe.is_some(&2, Wk.Seen<TO>, m), Bool.not(Maybe.is_some(&2, TO, ob))))) -> La.Unless(Maybe.is_some(&2, TO, Wk.Seen.obj(TO, m)), {ob == None{} : Maybe<&2, TO>}):
  match m ob:
    case Some{Wk.Seen{_, _, _}} _:
      Unit{}
    case None{} Some{+o}:
      K.ff({Some{o} == None{} : Maybe<&2, TO>}, a)
    case None{} None{}:
      {==}

def there.all(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, js: List<&2, Nt.Home>, +qs: List<&2, H.Item<TO>>, +f: Nat, +ds: List<&2, Bk.Def>, c: S.Covers(TO, js, Nil{}, Nil{}, qs, g => La.Object(~lim, ~TO, ~mk, f, ds, g))) -> La.There(~lim, ~TO, ~mk, js, I.Reg(TO, qs), f, ds):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = c
      ((%Equal.sym(Maybe<&2, TO>, G.Get(TO, I.Reg(TO, qs), j), Wk.Seen.obj(TO, H.Items.find(TO, qs, j)), I.get(TO, qs, j)) : La.Unless(Maybe.is_some(&2, TO, _), {La.Object(~lim, ~TO, ~mk, f, ds, j) == None{} : Maybe<&2, TO>});
        there.if(TO, H.Items.find(TO, qs, j), La.Object(~lim, ~TO, ~mk, f, ds, j), a)), there.all(~lim, ~TO, ~mk, rest, qs, f, ds, b))

def only.if(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>) -> La.Unless(Bool.not(Maybe.is_some(&2, Wk.Seen<TO>, m)), {Maybe.is_some(&2, TO, Wk.Seen.obj(TO, m)) == True{} : Bool}):
  match m:
    case Some{Wk.Seen{_, _, _}}:
      {==}
    case None{}:
      Unit{}

def only.one(-TO: Data, +qs: List<&2, H.Item<TO>>, +hs: Hm.Homes<Wk.Seen<TO>>, +h: Nt.Home, e: {hs == H.Items.table(TO, qs) : Hm.Homes<Wk.Seen<TO>>}) ->
  La.Unless(Bool.not(Wk.Homes.has(Wk.Seen<TO>, h, hs)), {Maybe.is_some(&2, TO, G.Get(TO, I.Reg(TO, qs), h)) == True{} : Bool}):
  %Equal.sym(Hm.Homes<Wk.Seen<TO>>, hs, H.Items.table(TO, qs), e) : La.Unless(Bool.not(Wk.Homes.has(Wk.Seen<TO>, h, _)), {Maybe.is_some(&2, TO, G.Get(TO, I.Reg(TO, qs), h)) == True{} : Bool})
  %Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, h, H.Items.table(TO, qs)), H.Items.find(TO, qs, h), H.table.find(TO, qs, h)) : La.Unless(Bool.not(Maybe.is_some(&2, Wk.Seen<TO>, _)), {Maybe.is_some(&2, TO, G.Get(TO, I.Reg(TO, qs), h)) == True{} : Bool})
  %Equal.sym(Maybe<&2, TO>, G.Get(TO, I.Reg(TO, qs), h), Wk.Seen.obj(TO, H.Items.find(TO, qs, h)), I.get(TO, qs, h)) : La.Unless(Bool.not(Maybe.is_some(&2, Wk.Seen<TO>, H.Items.find(TO, qs, h))), {Maybe.is_some(&2, TO, _) == True{} : Bool})
  only.if(TO, H.Items.find(TO, qs, h))

def only.all(-TO: Data, t: Nm.Trie<Wk.Seen<TO>>, +s: Nt.Side, +qs: List<&2, H.Item<TO>>, +hs: Hm.Homes<Wk.Seen<TO>>, +e: {hs == H.Items.table(TO, qs) : Hm.Homes<Wk.Seen<TO>>}) -> La.Only(TO, t, s, hs, I.Reg(TO, qs)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (only.one(TO, qs, hs, Nt.Home.def{s, k}, e), (only.all(TO, lo, s, qs, hs, e), only.all(TO, hi, s, qs, hs, e)))

def table.of(-TO: Data, hs: Hm.Homes<Wk.Seen<TO>>, +qs: List<&2, H.Item<TO>>, +e: {hs == H.Items.table(TO, qs) : Hm.Homes<Wk.Seen<TO>>}) -> La.Table(TO, hs, I.Reg(TO, qs)):
  match hs:
    case Hm.Homes{+cs, +vs, +ts}:
      (only.all(TO, cs, Nt.Side.call{}, qs, Hm.Homes{cs, vs, ts}, e), (only.all(TO, vs, Nt.Side.value{}, qs, Hm.Homes{cs, vs, ts}, e), only.all(TO, ts, Nt.Side.tree{}, qs, Hm.Homes{cs, vs, ts}, e)))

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
def object.at(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, qs: List<&2, H.Item<TO>>, +h: Nt.Home, +v: Wk.Seen<TO>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, TO>, ok: S.Items.ok(TO, hom, qs, ss, obj), e: {H.Items.find(TO, qs, h) == Some{v} : Maybe<&2, Wk.Seen<TO>>}) -> {obj(h) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}:
  match qs:
    case Nil{}:
      S.none.some(TO, {obj(h) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}, v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, (_, (_, (_, o)))) = ok
      object.if(TO, Nt.Home.is_eq(Nt.Home.def{s, k}, h), Nt.Home.def{s, k}, h, u, v, H.Items.find(TO, rest, h), obj, {==}, a, e, x => object.at(~TO, ~hom, rest, h, v, ss, obj, o, x))

def closed.if(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, hit: Bool, +u: Wk.Seen<TO>, +v: Wk.Seen<TO>, -m: Maybe<&2, Wk.Seen<TO>>, -qs: List<&2, H.Item<TO>>, -obj: Nt.Home -> Maybe<&2, TO>, a: S.Covers(TO, hom(S.Seen.obj(TO, u)), Nil{}, Nil{}, qs, obj),
  e: {H.Items.find.if(TO, hit, u, x => m) == Some{v} : Maybe<&2, Wk.Seen<TO>>}, next: {m == Some{v} : Maybe<&2, Wk.Seen<TO>>} -> S.Covers(TO, hom(S.Seen.obj(TO, v)), Nil{}, Nil{}, qs, obj)) -> S.Covers(TO, hom(S.Seen.obj(TO, v)), Nil{}, Nil{}, qs, obj):
  match hit:
    case True{}:
      %seen.inj(TO, u, v, e) : S.Covers(TO, hom(S.Seen.obj(TO, _)), Nil{}, Nil{}, qs, obj)
      a
    case False{}:
      next(e)

# the homes that its object names
def closed.at(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, ms: List<&2, H.Item<TO>>, -qs: List<&2, H.Item<TO>>, +h: Nt.Home, +v: Wk.Seen<TO>, -obj: Nt.Home -> Maybe<&2, TO>, c: S.Closed(TO, hom, ms, Nil{}, Nil{}, qs, obj), e: {H.Items.find(TO, ms, h) == Some{v} : Maybe<&2, Wk.Seen<TO>>}) ->
  S.Covers(TO, hom(S.Seen.obj(TO, v)), Nil{}, Nil{}, qs, obj):
  match ms:
    case Nil{}:
      S.none.some(TO, S.Covers(TO, hom(S.Seen.obj(TO, v)), Nil{}, Nil{}, qs, obj), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, b) = c
      closed.if(~TO, ~hom, Nt.Home.is_eq(Nt.Home.def{s, k}, h), u, v, H.Items.find(TO, rest, h), qs, obj, a, e, x => closed.at(~TO, ~hom, rest, qs, h, v, obj, b, x))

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
def rank.at(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, qs: List<&2, H.Item<TO>>, +h: Nt.Home, +v: Wk.Seen<TO>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, TO>, ok: S.Items.ok(TO, hom, qs, ss, obj), e: {H.Items.find(TO, qs, h) == Some{v} : Maybe<&2, Wk.Seen<TO>>}) -> Boo.True(Nat.is_lt(S.Seen.rank(TO, v), List.length(&2, H.Item<TO>, qs))):
  match qs:
    case Nil{}:
      S.none.some(TO, Boo.True(Nat.is_lt(S.Seen.rank(TO, v), 0n)), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (_, (_, (r, (_, o)))) = ok
      rank.if(TO, Nt.Home.is_eq(Nt.Home.def{s, k}, h), u, v, List.length(&2, H.Item<TO>, rest), H.Items.find(TO, rest, h), r, e, x => rank.at(~TO, ~hom, rest, h, v, ss, obj, o, x))

# Why a home is there
# -------------------

# the home h, which came with v, is there for the start, or for a home of a smaller rank whose
# object names it
def Held(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, -h: Nt.Home, v: Wk.Seen<TO>, -qs: List<&2, H.Item<TO>>, -ss: List<&2, Nt.Home>) -> Data:
  match v:
    case Wk.Seen{_, k, Some{p}}:
      Sigma<&2, &2, Wk.Seen<TO>, w => K.P2({H.Items.find(TO, qs, p) == Some{w} : Maybe<&2, Wk.Seen<TO>>}, K.P2(Boo.True(Bp.Homes.has(hom(S.Seen.obj(TO, w)), h)), Boo.True(Nat.is_lt(S.Seen.rank(TO, w), k))))>
    case Wk.Seen{_, _, None{}}:
      Boo.True(Bp.Homes.has(ss, h))

def held.keep(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, -h: Nt.Home, v: Wk.Seen<TO>, +i: H.Item<TO>, +rest: List<&2, H.Item<TO>>, -ss: List<&2, Nt.Home>, f: S.Fresh(TO, [i], rest), x: Held(~TO, ~hom, h, v, rest, ss)) -> Held(~TO, ~hom, h, v, Con{i, rest}, ss):
  match v:
    case Wk.Seen{_, +k, Some{+p}}:
      (+w, (e, r)) = x
      (w, (S.find.keep(TO, [i], rest, p, w, f, e), r))
    case Wk.Seen{_, _, None{}}:
      x

def held.new(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, -h: Nt.Home, u: Wk.Seen<TO>, +i: H.Item<TO>, +rest: List<&2, H.Item<TO>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, TO>, f: S.Fresh(TO, [i], rest), ok: S.Items.ok(TO, hom, rest, ss, obj), r: {S.Seen.rank(TO, u) == List.length(&2, H.Item<TO>, rest) : Nat},
  n: S.Named(TO, hom, h, S.Seen.for(TO, u), rest, ss)) -> Held(~TO, ~hom, h, u, Con{i, rest}, ss):
  match u:
    case Wk.Seen{_, +k, Some{+p}}:
      (+w, (e, b)) = n
      +e0 = {e : {H.Items.find(TO, rest, p) == Some{w} : Maybe<&2, Wk.Seen<TO>>}}
      (w, (S.find.keep(TO, [i], rest, p, w, f, e0), (b, (%Equal.sym(Nat, k, List.length(&2, H.Item<TO>, rest), r) : Boo.True(Nat.is_lt(S.Seen.rank(TO, w), _)); rank.at(~TO, ~hom, rest, p, w, ss, obj, ok, e0)))))
    case Wk.Seen{_, _, None{}}:
      n

def held.if(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, hit: Bool, +h: Nt.Home, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Wk.Seen<TO>, +v: Wk.Seen<TO>, +rest: List<&2, H.Item<TO>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, TO>, eh: {Nt.Home.is_eq(Nt.Home.def{s, k}, h) == hit : Bool},
  +f: S.Fresh(TO, [H.Item{s, k, u}], rest), +ok: S.Items.ok(TO, hom, rest, ss, obj), r: {S.Seen.rank(TO, u) == List.length(&2, H.Item<TO>, rest) : Nat}, n: S.Named(TO, hom, Nt.Home.def{s, k}, S.Seen.for(TO, u), rest, ss), e: {H.Items.find.if(TO, hit, u, x => H.Items.find(TO, rest, h)) == Some{v} : Maybe<&2, Wk.Seen<TO>>},
  next: {H.Items.find(TO, rest, h) == Some{v} : Maybe<&2, Wk.Seen<TO>>} -> Held(~TO, ~hom, h, v, rest, ss)) -> Held(~TO, ~hom, h, v, Con{H.Item{s, k, u}, rest}, ss):
  match hit:
    case True{}:
      %Same.home.eq(Nt.Home.def{s, k}, h, eh) : Held(~TO, ~hom, _, v, Con{H.Item{s, k, u}, rest}, ss)
      %seen.inj(TO, u, v, e) : Held(~TO, ~hom, Nt.Home.def{s, k}, _, Con{H.Item{s, k, u}, rest}, ss)
      held.new(~TO, ~hom, Nt.Home.def{s, k}, u, H.Item{s, k, u}, rest, ss, obj, f, ok, r, n)
    case False{}:
      held.keep(~TO, ~hom, h, v, H.Item{s, k, u}, rest, ss, f, next(e))

def held.at(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, qs: List<&2, H.Item<TO>>, +h: Nt.Home, +v: Wk.Seen<TO>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, TO>, ok: S.Items.ok(TO, hom, qs, ss, obj), e: {H.Items.find(TO, qs, h) == Some{v} : Maybe<&2, Wk.Seen<TO>>}) -> Held(~TO, ~hom, h, v, qs, ss):
  match qs:
    case Nil{}:
      S.none.some(TO, Held(~TO, ~hom, h, v, Nil{}, ss), v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (_, (f, (r, (n, o)))) = ok
      +o0 = {o : S.Items.ok(TO, hom, rest, ss, obj)}
      held.if(~TO, ~hom, Nt.Home.is_eq(Nt.Home.def{s, k}, h), h, s, k, u, v, rest, ss, obj, {==}, (f, Unit{}), o0, r, n, e, x => held.at(~TO, ~hom, rest, h, v, ss, obj, o0, x))

def in.if(hit: Bool, +g: Nt.Home, +h: Nt.Home, -rest: List<&2, Nt.Home>, eh: {Nt.Home.is_eq(g, h) == hit : Bool}, e: Boo.True(Bool.or(hit, Bp.Homes.has(rest, h))), next: Boo.True(Bp.Homes.has(rest, h)) -> Boo.True(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h))) ->
  Boo.True(Bool.or(Nt.Home.is_eq(g, h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h))):
  match hit:
    case True{}:
      %Same.home.eq(g, h, eh) : Boo.True(Bool.or(Nt.Home.is_eq(g, _), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, _)))
      Boo.or.l(Nt.Home.is_eq(g, g), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, g), Same.home.refl(g))
    case False{}:
      Boo.or.r(Nt.Home.is_eq(g, h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h), next(e))

def in.start(ss: List<&2, Nt.Home>, +h: Nt.Home, e: Boo.True(Bp.Homes.has(ss, h))) -> Boo.True(Be.Homes.are_in.by(~Nt.Home.is_eq, ss, h)):
  match ss:
    case Nil{}:
      e
    case Con{+g, +rest}:
      %Po.homes.or(g, rest, h) : Boo.True(_)
      in.if(Nt.Home.is_eq(g, h), g, h, rest, {==}, e, x => in.start(rest, h, x))

def over.of(~TO: Data, ~nam: TO -> Nt.Home -> Bool, w: Wk.Seen<TO>, +h: Nt.Home, +k: Nat, n: Boo.True(nam(S.Seen.obj(TO, w), h)), l: Boo.True(Nat.is_lt(S.Seen.rank(TO, w), k))) -> Boo.True(Co.Seen.is_over(~TO, ~nam, Some{w}, h, k)):
  match w:
    case Wk.Seen{+o, +j, _}:
      Boo.and.i(Nat.is_lt(j, k), nam(o, h), l, n)

# the engine's test finds the same
def held.is(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, v: Wk.Seen<TO>, +h: Nt.Home, +qs: List<&2, H.Item<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, ok: S.Items.ok(TO, hom, qs, ss, g => La.Object(~lim, ~TO, ~mk, f, ds, g)), x: Held(~TO, ~hom, h, v, qs, ss)) -> Boo.True(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Some{v}, h, H.Items.table(TO, qs), ss)):
  match v:
    case Wk.Seen{_, +k, Some{+p}}:
      (+w, (e, (b, l))) = x
      +e0 = {e : {H.Items.find(TO, qs, p) == Some{w} : Maybe<&2, Wk.Seen<TO>>}}
      %Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, p, H.Items.table(TO, qs)), Some{w}, Equal.trans(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, p, H.Items.table(TO, qs)), H.Items.find(TO, qs, p), Some{w}, H.table.find(TO, qs, p), e0)) : Boo.True(Co.Seen.is_over(~TO, ~nam, _, h, k))
      over.of(~TO, ~nam, w, h, k, object.names(~lim, ~TO, ~mk, ~hom, ~nam, ~namof, f, ds, p, S.Seen.obj(TO, w), object.at(~TO, ~hom, qs, p, w, ss, g => La.Object(~lim, ~TO, ~mk, f, ds, g), ok, e0), h, in.start(hom(S.Seen.obj(TO, w)), h, b)), l)
    case Wk.Seen{_, _, None{}}:
      in.start(ss, h, x)

# Each home of the program
# ------------------------

def reached.one(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, m: Maybe<&2, Wk.Seen<TO>>, +h: Nt.Home, +o: TO, +qs: List<&2, H.Item<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ok: S.Items.ok(TO, hom, qs, ss, g => La.Object(~lim, ~TO, ~mk, f, ds, g)), cl: S.Closed(TO, hom, qs, Nil{}, Nil{}, qs, g => La.Object(~lim, ~TO, ~mk, f, ds, g)),
  +em: {H.Items.find(TO, qs, h) == m : Maybe<&2, Wk.Seen<TO>>}, +eo: {Wk.Seen.obj(TO, m) == Some{o} : Maybe<&2, TO>}, +rest: G.Reg(TO), more: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, rest, I.Reg(TO, qs), H.Items.table(TO, qs), ss, f, ds)) -> La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, Con{Pt.Part{h, o}, rest}, I.Reg(TO, qs), H.Items.table(TO, qs), ss, f, ds):
  match m:
    case Some{+v}:
      +t = {Equal.trans(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, h, H.Items.table(TO, qs)), H.Items.find(TO, qs, h), Some{v}, H.table.find(TO, qs, h), em) : {Hm.Homes.get(Wk.Seen<TO>, h, H.Items.table(TO, qs)) == Some{v} : Maybe<&2, Wk.Seen<TO>>}}
      +vo = {obj.inj(TO, S.Seen.obj(TO, v), o, Equal.trans(Maybe<&2, TO>, Some{S.Seen.obj(TO, v)}, Wk.Seen.obj(TO, Some{v}), Some{o}, I.obj.some(TO, v), eo)) : {S.Seen.obj(TO, v) == o : TO}}
      ((%vo : {La.Object(~lim, ~TO, ~mk, f, ds, h) == Some{_} : Maybe<&2, TO>}; object.at(~TO, ~hom, qs, h, v, ss, g => La.Object(~lim, ~TO, ~mk, f, ds, g), ok, em)),
        ((%Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, h, H.Items.table(TO, qs)), Some{v}, t) : {Wk.Seen.obj(TO, _) == Some{o} : Maybe<&2, TO>}; eo),
          ((%Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, h, H.Items.table(TO, qs)), Some{v}, t) : {Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, _, h, H.Items.table(TO, qs), ss) == True{} : Bool}; held.is(~lim, ~TO, ~mk, ~hom, ~nam, ~namof, v, h, qs, ss, f, ds, ok, held.at(~TO, ~hom, qs, h, v, ss, g => La.Object(~lim, ~TO, ~mk, f, ds, g), ok, em))),
            ((%vo : La.There(~lim, ~TO, ~mk, hom(_), I.Reg(TO, qs), f, ds); there.all(~lim, ~TO, ~mk, hom(S.Seen.obj(TO, v)), qs, f, ds, closed.at(~TO, ~hom, qs, qs, h, v, g => La.Object(~lim, ~TO, ~mk, f, ds, g), cl, em))), more))))
    case None{}:
      no.obj(TO, La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, Con{Pt.Part{h, o}, rest}, I.Reg(TO, qs), H.Items.table(TO, qs), ss, f, ds), o, eo)

def reached.all(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, gs: G.Reg(TO), +qs: List<&2, H.Item<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ok: S.Items.ok(TO, hom, qs, ss, g => La.Object(~lim, ~TO, ~mk, f, ds, g)), +cl: S.Closed(TO, hom, qs, Nil{}, Nil{}, qs, g => La.Object(~lim, ~TO, ~mk, f, ds, g)), x: I.Gets(TO, gs, I.Reg(TO, qs))) ->
  La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, gs, I.Reg(TO, qs), H.Items.table(TO, qs), ss, f, ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+h, +o}, +rest}:
      (a, b) = x
      reached.one(~lim, ~TO, ~mk, ~hom, ~nam, ~namof, H.Items.find(TO, qs, h), h, o, qs, ss, f, ds, ok, cl, {==}, Equal.trans(Maybe<&2, TO>, Wk.Seen.obj(TO, H.Items.find(TO, qs, h)), G.Get(TO, I.Reg(TO, qs), h), Some{o}, Equal.sym(Maybe<&2, TO>, G.Get(TO, I.Reg(TO, qs), h), Wk.Seen.obj(TO, H.Items.find(TO, qs, h)), I.get(TO, qs, h)), a), rest, reached.all(~lim, ~TO, ~mk, ~hom, ~nam, ~namof, rest, qs, ss, f, ds, ok, cl, b))

# The program
# -----------

# the edits of the homes of the items, in their table
def edits.same(-TO: Data, qs: List<&2, H.Item<TO>>, +all: List<&2, H.Item<TO>>, +r: List<&2, Be.Edit<TO>>, f: Swb.Found(TO, qs, all)) -> {Be.Edits.new(TO, H.Items.homes(TO, qs), H.Items.table(TO, all), r) == I.Items.edits(TO, qs, r) : List<&2, Be.Edit<TO>>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, Wk.Seen{+o, +j, +p}}, +rest}:
      (a, b) = f
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +e = {Equal.trans(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, h, H.Items.table(TO, all)), H.Items.find(TO, all, h), Some{Wk.Seen{o, j, p}}, H.table.find(TO, all, h), a) : {Hm.Homes.get(Wk.Seen<TO>, h, H.Items.table(TO, all)) == Some{Wk.Seen{o, j, p}} : Maybe<&2, Wk.Seen<TO>>}}
      %Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, h, H.Items.table(TO, all)), Some{Wk.Seen{o, j, p}}, e) :
        {Be.Edits.new(TO, H.Items.homes(TO, rest), H.Items.table(TO, all), Con{Be.Edit{h, None{}, Wk.Seen.obj(TO, _)}, r}) == I.Items.edits(TO, rest, Con{Be.Edit{h, None{}, Some{o}}, r}) : List<&2, Be.Edit<TO>>}
      edits.same(TO, rest, all, Con{Be.Edit{h, None{}, Some{o}}, r}, b)

def edits.are(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, +ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<TO>>, +qs: List<&2, H.Item<TO>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, TO>, ok: S.Items.ok(TO, hom, qs, ss, obj), e1: {hs == H.Items.table(TO, qs) : Hm.Homes<Wk.Seen<TO>>}, e3: {ts == H.Items.homes(TO, qs) : List<&2, Nt.Home>}) ->
  {Be.Edits.new(TO, ts, hs, Nil{}) == I.Items.edits(TO, qs, Nil{}) : List<&2, Be.Edit<TO>>}:
  %Equal.sym(Hm.Homes<Wk.Seen<TO>>, hs, H.Items.table(TO, qs), e1) : {Be.Edits.new(TO, ts, _, Nil{}) == I.Items.edits(TO, qs, Nil{}) : List<&2, Be.Edit<TO>>}
  %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(TO, qs), e3) : {Be.Edits.new(TO, _, H.Items.table(TO, qs), Nil{}) == I.Items.edits(TO, qs, Nil{}) : List<&2, Be.Edit<TO>>}
  edits.same(TO, qs, qs, Nil{}, Swb.found.all(TO, hom, qs, ss, obj, ok))

def found.of(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<TO>>, +qs: List<&2, H.Item<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ok: S.Items.ok(TO, hom, qs, ss, g => La.Object(~lim, ~TO, ~mk, f, ds, g)), cs: S.Covers(TO, ss, Nil{}, Nil{}, qs, g => La.Object(~lim, ~TO, ~mk, f, ds, g)),
  cl: S.Closed(TO, hom, qs, Nil{}, Nil{}, qs, g => La.Object(~lim, ~TO, ~mk, f, ds, g)), +e1: {hs == H.Items.table(TO, qs) : Hm.Homes<Wk.Seen<TO>>}, e3: {ts == H.Items.homes(TO, qs) : List<&2, Nt.Home>}) ->
  K.P2(Tu.Fair(TO, Be.Edits.new(TO, ts, hs, Nil{}), Nil{}), K.P2({G.Reg.edits(TO, Be.Edits.new(TO, ts, hs, Nil{}), Nil{}) == I.Reg(TO, qs) : G.Reg(TO)}, La.Program(~lim, ~TO, ~mk, ~hom, ~nam, I.Reg(TO, qs), hs, ss, f, ds))):
  %Equal.sym(List<&2, Be.Edit<TO>>, Be.Edits.new(TO, ts, hs, Nil{}), I.Items.edits(TO, qs, Nil{}), edits.are(~TO, ~hom, ts, hs, qs, ss, g => La.Object(~lim, ~TO, ~mk, f, ds, g), ok, e1, e3)) :
    K.P2(Tu.Fair(TO, _, Nil{}), K.P2({G.Reg.edits(TO, _, Nil{}) == I.Reg(TO, qs) : G.Reg(TO)}, La.Program(~lim, ~TO, ~mk, ~hom, ~nam, I.Reg(TO, qs), hs, ss, f, ds)))
  (I.fair(~TO, ~hom, qs, ss, g => La.Object(~lim, ~TO, ~mk, f, ds, g), ok), (I.reg.edits(TO, qs, Nil{}), (I.reg.is(TO, qs), (table.of(TO, hs, qs, e1), (there.all(~lim, ~TO, ~mk, ss, qs, f, ds, cs),
    (%Equal.sym(Hm.Homes<Wk.Seen<TO>>, hs, H.Items.table(TO, qs), e1) : La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, I.Reg(TO, qs), I.Reg(TO, qs), _, ss, f, ds); reached.all(~lim, ~TO, ~mk, ~hom, ~nam, ~namof, I.Reg(TO, qs), qs, ss, f, ds, ok, cl, I.gets(TO, qs))))))))

# FACT: the edits of a walk with the items qs are fair, they give the program of qs, and this
# is the program of the book ds
def found(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, -X: Data, w: Wk.Walk<X, TO>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, -J: X -> List<&2, H.Item<TO>> -> Data, +qs: List<&2, H.Item<TO>>, h: O.Ended(TO, hom, X, w, ss, g => La.Object(~lim, ~TO, ~mk, f, ds, g), J, qs)) ->
  K.P2(Tu.Fair(TO, La.Walk.edits(TO, X, w), Nil{}), K.P2({G.Reg.edits(TO, La.Walk.edits(TO, X, w), Nil{}) == I.Reg(TO, qs) : G.Reg(TO)}, La.Program(~lim, ~TO, ~mk, ~hom, ~nam, I.Reg(TO, qs), La.Walk.table(TO, X, w), ss, f, ds))):
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      (e1, (_, (e3, (_, (ok, (cs, cl)))))) = h
      found.of(~lim, ~TO, ~mk, ~hom, ~nam, ~namof, ts, hs, qs, ss, f, ds, ok, cs, cl, e1, e3)
