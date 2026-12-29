import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../rest.bend as Y
import ../users.bend as U
import ../shelf.bend as Sh
import ../solver_laws.bend as Sl
import ../../spec.bend as D
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./edit_left.bend as Lf
import ./edit_refs.bend as Er
import ./edit_users.bend as Eu
import ./solver_check.bend as Ck
import ./solver_loop.bend as Lp
import ./solver_names.bend as N
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_reach.bend as Re
import ./solver_rest.bend as R
import ./solver_shelf.bend as Sf

# What rests on a name
# ====================
#
# A name k of a def is in the part of the names js when one of js rests on k, and only then (meets).

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Marks() -> Data:
  Nm.Trie<Bool>

def Has(a: Names(), k: Name()) -> Data:
  {Th.Names.has(a, k) == True{} : Bool}

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

# Lists
# -----

def or_turn(a: Bool, -b: Bool, -c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def join_or(a: Names(), +b: Names(), +k: Name()) -> {Th.Names.has(Re.Join(a, b), k) == Bool.or(Th.Names.has(a, k), Th.Names.has(b, k)) : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Th.Names.has(Re.Join(rest, b), k), Bool.or(Th.Names.has(rest, k), Th.Names.has(b, k)), join_or(rest, b, k)) : {Bool.or(Sd.Name.is_eq(j, k), _) == Bool.or(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)), Th.Names.has(b, k)) : Bool}
      or_turn(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), Th.Names.has(b, k))

def apart_join(a: Names(), +b: Names(), +s: Marks(), ha: Er.Apart(a, s), hb: Er.Apart(b, s)) -> Er.Apart(Re.Join(a, b), s):
  match a ha:
    case Nil{} _:
      hb
    case Con{+j, +rest} Sp.And{h, more}:
      Sp.And{h, apart_join(rest, b, s, more, hb)}

def apart_left(a: Names(), +b: Names(), +s: Marks(), h: Er.Apart(Re.Join(a, b), s)) -> Er.Apart(a, s):
  match a h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Sp.And{h, more}:
      Sp.And{h, apart_left(rest, b, s, more)}

def meet_not(js: Names(), +s: Marks(), h: Er.Apart(js, s)) -> Not(Y.Names.meet(js, s)):
  match js h:
    case Nil{} _:
      {==}
    case Con{+j, +rest} Sp.And{h, more}:
      %Equal.sym(Bool, Y.Marks.has(j, s), False{}, h) : Not(Y.Or.then(_, u => Y.Names.meet(rest, s)))
      meet_not(rest, s, more)

def or_no(a: Bool, -b: Bool, h: Not(Bool.or(a, b))) -> Sp.And<Not(a), Not(b)>:
  match a:
    case True{}:
      K.ft(Sp.And<Not(True{}), Not(b)>, h)
    case False{}:
      Sp.And{{==}, h}

def not_meet_two(-j: Name(), -rest: Names(), -s: Marks(), h: Sp.And<Not(Y.Marks.has(j, s)), Not(Y.Names.meet(rest, s))>, go: Not(Y.Names.meet(rest, s)) -> Er.Apart(rest, s)) -> Er.Apart(Con{j, rest}, s):
  match h:
    case Sp.And{a, b}:
      Sp.And{a, go(b)}

# The part has no name that rests on k when js has none
# -----------------------------------------------------

def not_meet(js: Names(), +s: Marks(), h: Not(Y.Names.meet(js, s))) -> Er.Apart(js, s):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +h = h
      not_meet_two(j, rest, s, Sp.And{Ck.or_then_l(Y.Marks.has(j, s), u => Y.Names.meet(rest, s), h), Ck.or_then_r(Y.Marks.has(j, s), u => Y.Names.meet(rest, s), h)}, g => not_meet(rest, s, g))

def out_if(b: Bool, m: Re.Found(), +k: Name(), +more: Names(), +y: Y.Seen, +s: Marks(), ha: Not(Y.Marks.has(k, s)), hm: Er.Apart(more, s), hy: Er.Apart(Y.Seen.ks(y), s), hj: Er.Apart(Y.Refs.list(m), s), -G: Type,
  go: @+todo: Names() -> @+y2: Y.Seen -> {Y.Reach.if(b, m, k, more, y) == Y.Reach{todo, y2} : Y.Reach} -> Er.Apart(todo, s) -> Er.Apart(Y.Seen.ks(y2), s) -> G) -> G:
  match b m y:
    case False{} Some{+js} Y.Seen{+out, +t}:
      go(Re.Join(js, more), Y.Seen{Con{k, out}, Y.Marks.put(k, t)}, {==}, apart_join(js, more, s, hj, hm), Sp.And{ha, hy})
    case False{} None{} +y:
      go(more, y, {==}, hm, hy)
    case True{} Some{_} +y:
      go(more, y, {==}, hm, hy)
    case True{} None{} +y:
      go(more, y, {==}, hm, hy)

def seen_or(m: Maybe<&2, Y.Seen>) -> Y.Seen:
  match m:
    case Some{y}:
      y
    case None{}:
      Y.Seen{Nil{}, Nm.Trie.empty{}}

# s: what rests on k. No name to look at rests on it, so none that they name does
def some_seen(-a: Y.Seen, -b: Y.Seen, h: {Some{a} == Some{b} : Maybe<&2, Y.Seen>}) -> {a == b : Y.Seen}:
  (%h : {a == seen_or(_) : Y.Seen}; {==})

def go_out(n: Nat, todo: Names(), +y: Y.Seen, +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +k: Name(), +s: Marks(), +w: Eu.Walk<x, k, s>, +r: Y.Seen, e: {Y.Reach.go(n, Y.Reach{todo, y}, Eu.Rf(x)) == Some{r} : Maybe<&2, Y.Seen>}, ht: Er.Apart(todo, s), hy: Er.Apart(Y.Seen.ks(y), s)) -> Er.Apart(Y.Seen.ks(r), s):
  match n todo ht:
    case 0n Nil{} _:
      %some_seen(y, r, e) : Er.Apart(Y.Seen.ks(_), s)
      hy
    case 1n+_ Nil{} _:
      %some_seen(y, r, e) : Er.Apart(Y.Seen.ks(_), s)
      hy
    case 0n Con{_, _} _:
      K.ff(Er.Apart(Y.Seen.ks(r), s), Equal.cong(Maybe<&2, Y.Seen>, Bool, m => Maybe.is_some(&2, Y.Seen, m), None{}, Some{r}, e))
    case 1n+m Con{+j, +more} Sp.And{hj, hm}:
      +hj : Not(Y.Marks.has(j, s)) = hj
      +refs = Eu.Rf(x)
      +b = Y.Seen.has(y, j)
      +q = Nm.Trie.get(Names(), j, refs)
      out_if(b, q, j, more, y, s, hj, hm, hy, Eu.clean_refs(Y.Refs.list(q), x, ds, p, k, s, w, j, hj, O.in_self(Y.Refs.list(q))), Er.Apart(Y.Seen.ks(r), s),
        +t2 => +y2 => eq => h1 => h2 => go_out(m, t2, y2, x, ds, p, k, s, w, r, (%eq : {Y.Reach.go(m, _, refs) == Some{r} : Maybe<&2, Y.Seen>}; e), h1, h2))

# When js has a name that rests on k, the part has k
# --------------------------------------------------

# the part of js, and js: a name of js that no def has names nothing
def All(+ds: Defs(), +js: Names()) -> Names():
  Re.Join(js, R.Of(ds, js))

def or_two(a: Bool, -b: Bool, -G: Data, h: {Bool.or(a, b) == True{} : Bool}, x: {a == True{} : Bool} -> G, y: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      x({==})
    case False{}:
      y(h)

# a name of All that a def has is in the part
def all_part(+ds: Defs(), +js: Names(), +i: Name(), h: Has(All(ds, js), i), +hd: Has(Re.Ks(ds), i)) -> Has(R.Of(ds, js), i):
  or_two(Th.Names.has(js, i), Th.Names.has(R.Of(ds, js), i), Has(R.Of(ds, js), i), (%join_or(js, R.Of(ds, js), i) : {_ == True{} : Bool}; h), h => R.names_asked(ds, js, i, h, hd), h => h)

def refs_there(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +i: Name(), +k: Name(), +hr: Has(Eu.Refs(Eu.Rf(x), i), k)) -> Has(Y.Refs.list(Re.Spec(ds, i)), k):
  %Sf.serves(x, ds, p, i) : Has(Y.Refs.list(_), k)
  hr

def user_def(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +i: Name(), +k: Name(), +hr: Has(Eu.Refs(Eu.Rf(x), i), k)) -> Has(Re.Ks(ds), i):
  Eu.spec_there(Re.Spec(ds, i), ds, i, k, {==}, refs_there(x, ds, p, i, k, hr))

# i names the def k, and i is one of All. Then k is
def all_refs(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +i: Name(), +k: Name(), +hr: Has(Eu.Refs(Eu.Rf(x), i), k), +hk: Has(Re.Ks(ds), k), hi: Has(All(ds, js), i)) -> Has(All(ds, js), k):
  +r = R.Of(ds, js)
  +l = Y.Refs.list(Re.Spec(ds, i))
  Re.join_has_r(js, r, k, Re.two_in(k, l, r, Re.Ks(ds), hk, N.or.l(Th.Names.has(l, k), Bool.not(Th.Names.has(Re.Ks(ds), k)), refs_there(x, ds, p, i, k, hr)),
    Re.spec_cover(ds, i, r, ds, all_part(ds, js, i, hi, user_def(x, ds, p, i, k, hr)), R.names_closed(ds, js))))

# defs that are none of the names a
def Outs(ks: Names(), +a: Names(), +ds: Defs()) -> Data:
  Sp.Every(Name(), ks, k => Sp.And<Not(Th.Names.has(a, k)), Has(Re.Ks(ds), k)>)

def user_out(b: Bool, +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +i: Name(), +k: Name(), eb: {Th.Names.has(All(ds, js), i) == b : Bool}, +hr: Has(Eu.Refs(Eu.Rf(x), i), k), +hk: Has(Re.Ks(ds), k), hn: Not(Th.Names.has(All(ds, js), k))) -> Not(Th.Names.has(All(ds, js), i)):
  match b:
    case True{}:
      K.ft(Not(Th.Names.has(All(ds, js), i)), (%all_refs(x, ds, p, js, i, k, hr, hk, eb) : {_ == False{} : Bool}; hn))
    case False{}:
      eb

def near_if(b: Bool, +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +i: Name(), +k: Name(), -rest: Names(), +hr: {Th.Names.has(Eu.Refs(Eu.Rf(x), i), k) == b : Bool}, +hk: Has(Re.Ks(ds), k), hn: Not(Th.Names.has(All(ds, js), k)), h: Outs(rest, All(ds, js), ds)) -> Outs(U.Near.if(b, i, rest), All(ds, js), ds):
  match b:
    case True{}:
      Sp.And{Sp.And{user_out(Th.Names.has(All(ds, js), i), x, ds, p, js, i, k, {==}, hr, hk, hn), user_def(x, ds, p, i, k, hr)}, h}
    case False{}:
      h

def near_out(us: Names(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +k: Name(), +more: Names(), +hk: Has(Re.Ks(ds), k), +hn: Not(Th.Names.has(All(ds, js), k)), h: Outs(more, All(ds, js), ds)) -> Outs(Eu.Near(us, k, Eu.Rf(x), more), All(ds, js), ds):
  match us:
    case Nil{}:
      h
    case Con{+i, +rest}:
      near_if(Th.Names.has(Eu.Refs(Eu.Rf(x), i), k), x, ds, p, js, i, k, Eu.Near(rest, k, Eu.Rf(x), more), {==}, hk, hn, near_out(rest, x, ds, p, js, k, more, hk, hn, h))

def todo_out(b: Bool, +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +k: Name(), +by: Eu.Index(), +more: Names(), +hk: Has(Re.Ks(ds), k), +hn: Not(Th.Names.has(All(ds, js), k)), h: Outs(more, All(ds, js), ds)) -> Outs(Eu.Todo(b, k, by, Eu.Rf(x), more), All(ds, js), ds):
  match b:
    case True{}:
      h
    case False{}:
      near_out(U.Users.get(k, by), x, ds, p, js, k, more, hk, hn, h)

def go_all(n: Nat, todo: Names(), +t: Marks(), +by: Eu.Index(), +s: Marks(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), e: Eu.Going(n, todo, t, by, Eu.Rf(x), s), ha: Er.Apart(All(ds, js), t), h: Outs(todo, All(ds, js), ds)) -> Er.Apart(All(ds, js), s):
  match n todo h:
    case 0n Nil{} _:
      %Eu.some_is(t, s, e) : Er.Apart(All(ds, js), _)
      ha
    case 1n+_ Nil{} _:
      %Eu.some_is(t, s, e) : Er.Apart(All(ds, js), _)
      ha
    case 0n Con{_, _} _:
      K.ff(Er.Apart(All(ds, js), s), Equal.cong(Maybe<&2, Marks()>, Bool, m => Maybe.is_some(&2, Marks(), m), None{}, Some{s}, e))
    case 1n+m Con{+k, +more} Sp.And{Sp.And{hn, hk}, hm}:
      +hn : Not(Th.Names.has(All(ds, js), k)) = hn
      go_all(m, Eu.Todo(Y.Marks.has(k, t), k, by, Eu.Rf(x), more), Y.Marks.put(k, t), by, s, x, ds, p, js, e, Lf.apart_put(All(ds, js), k, t, ha, hn), todo_out(Y.Marks.has(k, t), x, ds, p, js, k, by, more, hk, hn, hm))

def walk_all(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +k: Name(), +s: Marks(), w: Eu.Walk<x, k, s>, hk: Has(Re.Ks(ds), k), hn: Not(Th.Names.has(All(ds, js), k))) -> Er.Apart(All(ds, js), s):
  match w:
    case Eu.Walk{+m, +by, _, e}:
      go_all(1n+m, [k], Nm.Trie.empty{}, by, s, x, ds, p, js, e, Lf.apart_empty(All(ds, js)), Sp.And{Sp.And{hn, hk}, Unit{}})

# Both
# ----

def not_all(b: Bool, +ds: Defs(), +js: Names(), +k: Name(), +hk: Has(Re.Ks(ds), k), eb: {Th.Names.has(All(ds, js), k) == b : Bool}, hn: Not(Th.Names.has(R.Of(ds, js), k))) -> Not(b):
  match b:
    case True{}:
      %all_part(ds, js, k, eb, hk) : {_ == False{} : Bool}
      hn
    case False{}:
      {==}

def not_of(b: Bool, +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +k: Name(), eb: {Th.Names.has(R.Of(ds, js), k) == b : Bool}, hn: Not(Th.Names.has(Pt.C(x, js), k))) -> Not(b):
  match b:
    case True{}:
      %O.has_in(R.Of(ds, js), Pt.C(x, js), k, Pt.more(x, ds, p, js), eb) : {_ == False{} : Bool}
      hn
    case False{}:
      {==}

def in_apart(ks: Names(), +k: Name(), +s: Marks(), a: Er.Apart(ks, s), h: Has(ks, k)) -> Not(Y.Marks.has(k, s)):
  Er.every_has(ks, k, i => Not(Y.Marks.has(i, s)), a, h)

def part_got(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +k: Name(), +s: Marks(), w: Eu.Walk<x, k, s>, hj: Er.Apart(js, s), g: Lp.Reached<ds, js, Y.Index.reach(Sh.Shelf.x(x), js)>) -> Er.Apart(Pt.C(x, js), s):
  match g:
    case Lp.Reached{+r, +e, _, _}:
      %Equal.sym(Maybe<&2, Y.Seen>, Y.Index.reach(Sh.Shelf.x(x), js), Some{Y.Seen{r, V.Marks.of(r)}}, e) : Er.Apart(Sp.Part.ks(V.Part.seen(_, u => V.Part.of(Y.Rest.names(Sh.Shelf.defs(x), V.Marks.of(js))))), s)
      go_out(Nat.add(Re.Len(js), Re.Ix.n(Sh.Shelf.x(x))), js, Y.Seen{Nil{}, Nm.Trie.empty{}}, x, ds, p, k, s, w, Y.Seen{r, V.Marks.of(r)}, (%Lp.reach_open(Sh.Shelf.x(x), js) : {_ == Some{Y.Seen{r, V.Marks.of(r)}} : Maybe<&2, Y.Seen>}; e), hj, Unit{})

def part_out(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +k: Name(), +s: Marks(), w: Eu.Walk<x, k, s>, hj: Er.Apart(js, s)) -> Er.Apart(Pt.C(x, js), s):
  part_got(x, ds, p, js, k, s, w, hj, Lp.reached(x, ds, p, js))

def yes(b: Bool, -q: Bool, eb: {q == b : Bool}, no: Not(q) -> Empty) -> {q == True{} : Bool}:
  match b:
    case True{}:
      eb
    case False{}:
      Empty.absurd({q == True{} : Bool}, no(eb))

# the part of js has the def k when one of js rests on it, and only then
def meets(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +k: Name(), +s: Marks(), +w: Eu.Walk<x, k, s>, +hk: Has(Re.Ks(ds), k)) -> {Y.Names.meet(js, s) == Th.Names.has(Pt.C(x, js), k) : Bool}:
  Re.same_if(Y.Names.meet(js, s), Th.Names.has(Pt.C(x, js), k),
    h => yes(Th.Names.has(Pt.C(x, js), k), Th.Names.has(Pt.C(x, js), k), {==}, no => K.ft(Empty, (%h : {_ == False{} : Bool};
      meet_not(js, s, apart_left(js, R.Of(ds, js), s, walk_all(x, ds, p, js, k, s, w, hk, (not_all(Th.Names.has(All(ds, js), k), ds, js, k, hk, {==}, not_of(Th.Names.has(R.Of(ds, js), k), x, ds, p, js, k, {==}, no))))))))),
    h => yes(Y.Names.meet(js, s), Y.Names.meet(js, s), {==}, no => K.ft(Empty, (%Eu.gone_n(x, k, s, w, Eu.Rf(x), {==}) : {_ == False{} : Bool};
      in_apart(Pt.C(x, js), k, s, part_out(x, ds, p, js, k, s, w, not_meet(js, s, no)), h)))))

# What is known of a name
# -----------------------

def meet_none(js: Names()) -> Not(Y.Names.meet(js, Nm.Trie.empty{})):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Y.Marks.has(j, Nm.Trie.empty{}), False{}, Ck.marks_empty(j)) : Not(Y.Or.then(_, u => Y.Names.meet(rest, Nm.Trie.empty{})))
      meet_none(rest)

def no_def(b: Bool, +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +k: Name(), eb: {Th.Names.has(Pt.C(x, js), k) == b : Bool}, hn: Not(Th.Names.has(Re.Ks(ds), k))) -> Not(Th.Names.has(Pt.C(x, js), k)):
  match b:
    case True{}:
      K.ft(Not(Th.Names.has(Pt.C(x, js), k)), (%O.has_in(Pt.C(x, js), Re.Ks(ds), k, Pt.known(x, ds, p, js), eb) : {_ == False{} : Bool}; hn))
    case False{}:
      eb

# m: what the defs k name, if there is one
def near_if_there(m: Re.Found(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +k: Name(), +s: Marks(), +em: {Re.Spec(ds, k) == m : Re.Found()}, e: {V.Near.of(Maybe.is_some(&2, Names(), m), x, k) == Some{s} : Maybe<&2, Marks()>}) -> {Y.Names.meet(js, s) == Th.Names.has(Pt.C(x, js), k) : Bool}:
  match m:
    case Some{+l}:
      meets(x, ds, p, js, k, s, Eu.walk(x, k, s, e), Re.spec_some(ds, k, l, em))
    case None{}:
      %Eu.some_is(Nm.Trie.empty{}, s, e) : {Y.Names.meet(js, _) == Th.Names.has(Pt.C(x, js), k) : Bool}
      Equal.trans(Bool, Y.Names.meet(js, Nm.Trie.empty{}), False{}, Th.Names.has(Pt.C(x, js), k), meet_none(js), Equal.sym(Bool, Th.Names.has(Pt.C(x, js), k), False{}, no_def(Th.Names.has(Pt.C(x, js), k), x, ds, p, js, k, {==}, Re.spec_none(ds, k, em))))

def has_is(x: Y.Index, +k: Name()) -> {V.Index.has(x, k) == Maybe.is_some(&2, Names(), Sf.At2(x, k)) : Bool}:
  match x:
    case Y.Index{_, _}:
      {==}

def near_is(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +k: Name(), +s: Marks(), e: {V.Near.of(V.Index.has(Sh.Shelf.x(x), k), x, k) == Some{s} : Maybe<&2, Marks()>}) -> {Y.Names.meet(js, s) == Th.Names.has(Pt.C(x, js), k) : Bool}:
  near_if_there(Re.Spec(ds, k), x, ds, p, js, k, s, {==},
    (%Sf.serves(x, ds, p, k) : {V.Near.of(Maybe.is_some(&2, Names(), _), x, k) == Some{s} : Maybe<&2, Marks()>}; %has_is(Sh.Shelf.x(x), k) : {V.Near.of(_, x, k) == Some{s} : Maybe<&2, Marks()>}; e))

# What the names say
# ------------------

def Nears() -> Data:
  List<&2, V.Near>

# the first name, and the others
type Split<-k: Name(), -m: Maybe<&2, Marks()>, -r: Maybe<&2, Nears()>, -ns: Nears()> is Data:
  Split{s: Marks(), rest: Nears(), em: {m == Some{s} : Maybe<&2, Marks()>}, er: {r == Some{rest} : Maybe<&2, Nears()>}, e: {ns == Con{V.Near{k, s}, rest} : Nears()}}

def nears_or(m: Maybe<&2, Nears()>) -> Nears():
  match m:
    case Some{ns}:
      ns
    case None{}:
      Nil{}

def no_nears(-G: Data, -ns: Nears(), h: {None{} == Some{ns} : Maybe<&2, Nears()>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Nears()>, Bool, m => Maybe.is_some(&2, Nears(), m), None{}, Some{ns}, h))

def split(+k: Name(), m: Maybe<&2, Marks()>, r: Maybe<&2, Nears()>, +ns: Nears(), h: {V.Near.put(k, m, r) == Some{ns} : Maybe<&2, Nears()>}) -> Split<k, m, r, ns>:
  match m r:
    case Some{+s} Some{+rest}:
      Split{s, rest, {==}, {==}, (%h : {nears_or(_) == Con{V.Near{k, s}, rest} : Nears()}; {==})}
    case Some{+s} None{}:
      no_nears(Split<k, Some{s}, None{}, ns>, ns, h)
    case None{} Some{+r}:
      no_nears(Split<k, None{}, Some{r}, ns>, ns, h)
    case None{} None{}:
      no_nears(Split<k, None{}, None{}, ns>, ns, h)

def and_no(a: Bool, -b: Bool, h: {False{} == b : Bool}) -> {Bool.and(a, b) == b : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def at_if(a: Bool, b: Bool, +k: Name(), +i: Name(), +rest: Names(), r: Bool, +eb: {Sd.Name.is_eq(k, i) == b : Bool}, +c: Names(), ea: {a == Th.Names.has(c, k) : Bool}, ih: {Th.Names.has(rest, i) == Bool.and(r, Th.Names.has(c, i)) : Bool}) ->
  {Th.Names.has(V.Names.known.if(a, k, rest), i) == Bool.and(Bool.or(b, r), Th.Names.has(c, i)) : Bool}:
  match a b:
    case True{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, i), True{}, eb) : {Bool.or(_, Th.Names.has(rest, i)) == Th.Names.has(c, i) : Bool}
      %Np.name.eq(k, i, eb) : {True{} == Th.Names.has(c, _) : Bool}
      ea
    case True{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, i), False{}, eb) : {Bool.or(_, Th.Names.has(rest, i)) == Bool.and(r, Th.Names.has(c, i)) : Bool}
      ih
    case False{} True{}:
      Equal.trans(Bool, Th.Names.has(rest, i), Bool.and(r, Th.Names.has(c, i)), Th.Names.has(c, i), ih, and_no(r, Th.Names.has(c, i), (%Np.name.eq(k, i, eb) : {False{} == Th.Names.has(c, _) : Bool}; ea)))
    case False{} False{}:
      ih

def nears_two(+k: Name(), +rest: Names(), +ns: Nears(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +i: Name(), h: Split<k, V.Near.of(V.Index.has(Sh.Shelf.x(x), k), x, k), V.Nears.of(rest, x), ns>,
  go: @+more: Nears() -> {V.Nears.of(rest, x) == Some{more} : Maybe<&2, Nears()>} -> {Th.Names.has(V.Nears.at(more, js), i) == Bool.and(Th.Names.has(rest, i), Th.Names.has(Pt.C(x, js), i)) : Bool}) -> {Th.Names.has(V.Nears.at(ns, js), i) == Bool.and(Th.Names.has(Con{k, rest}, i), Th.Names.has(Pt.C(x, js), i)) : Bool}:
  match h:
    case Split{+s, +more, em, er, e}:
      %Equal.sym(Nears(), ns, Con{V.Near{k, s}, more}, e) : {Th.Names.has(V.Nears.at(_, js), i) == Bool.and(Th.Names.has(Con{k, rest}, i), Th.Names.has(Pt.C(x, js), i)) : Bool}
      at_if(Y.Names.meet(js, s), Sd.Name.is_eq(k, i), k, i, V.Nears.at(more, js), Th.Names.has(rest, i), {==}, Pt.C(x, js), near_is(x, ds, p, js, k, s, em), go(more, er))

# of the names ks, the ones that the part of js has
def nears_at(ks: Names(), +ns: Nears(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +i: Name(), e: {V.Nears.of(ks, x) == Some{ns} : Maybe<&2, Nears()>}) -> {Th.Names.has(V.Nears.at(ns, js), i) == Bool.and(Th.Names.has(ks, i), Th.Names.has(Pt.C(x, js), i)) : Bool}:
  match ks:
    case Nil{}:
      (%e : {Th.Names.has(V.Nears.at(nears_or(_), js), i) == False{} : Bool}; {==})
    case Con{+k, +rest}:
      nears_two(k, rest, ns, x, ds, p, js, i, split(k, V.Near.of(V.Index.has(Sh.Shelf.x(x), k), x, k), V.Nears.of(rest, x), ns, e), +more => e => nears_at(rest, more, x, ds, p, js, i, e))

# The sets of two parts say the same of the names l
# -------------------------------------------------

def Alike(l: Names(), +a: Marks(), +b: Marks()) -> Data:
  Sp.Every(Name(), l, k => {Y.Marks.has(k, a) == Y.Marks.has(k, b) : Bool})

def At(+ns: Nears(), +js: Names()) -> Marks():
  V.Marks.of(V.Nears.at(ns, js))

def alike_one(+ks: Names(), +ns: Nears(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +i: Name(), e: {V.Nears.of(ks, x) == Some{ns} : Maybe<&2, Nears()>}, hi: Has(ks, i)) -> {Y.Marks.has(i, At(ns, js)) == Y.Marks.has(i, V.Marks.of(Pt.C(x, js))) : Bool}:
  %Equal.sym(Bool, Y.Marks.has(i, At(ns, js)), Th.Names.has(V.Nears.at(ns, js), i), Ck.marks(V.Nears.at(ns, js), i)) : {_ == Y.Marks.has(i, V.Marks.of(Pt.C(x, js))) : Bool}
  %Equal.sym(Bool, Y.Marks.has(i, V.Marks.of(Pt.C(x, js))), Th.Names.has(Pt.C(x, js), i), Ck.marks(Pt.C(x, js), i)) : {Th.Names.has(V.Nears.at(ns, js), i) == _ : Bool}
  (%hi : {Th.Names.has(V.Nears.at(ns, js), i) == Bool.and(_, Th.Names.has(Pt.C(x, js), i)) : Bool}; nears_at(ks, ns, x, ds, p, js, i, e))

def alike(l: Names(), +ks: Names(), +ns: Nears(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +js: Names(), +e: {V.Nears.of(ks, x) == Some{ns} : Maybe<&2, Nears()>}, +h: O.In(l, ks)) -> Alike(l, At(ns, js), V.Marks.of(Pt.C(x, js))):
  match l:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      Sp.And{alike_one(ks, ns, x, ds, p, js, i, e, K.and.l(Th.Names.has(ks, i), Th.Names.within(rest, ks), h)), alike(rest, ks, ns, x, ds, p, js, e, K.and.r(Th.Names.has(ks, i), Th.Names.within(rest, ks), h))}

# Two such sets tell the same of a question
# -----------------------------------------

def Fs() -> Data:
  List<&2, V.Failed>

def Hs() -> Data:
  List<&2, Sl.Hint>

def Failed.names(f: V.Failed) -> Names():
  match f:
    case V.Failed{_, why, _}:
      V.Whys.names(why, Nil{})

def Same(fs: Fs(), +open: Names(), +bad: Hs(), +a: Marks(), +b: Marks()) -> Data:
  Sp.And<Sp.Every(V.Failed, fs, f => Alike(Failed.names(f), a, b)), Sp.And<Alike(open, a, b), Alike(V.Hints.names(bad), a, b)>>

def alike_put(-k: Name(), -a1: Names(), -r: Names(), -a: Marks(), -b: Marks(), e: {Y.Marks.has(k, a) == Y.Marks.has(k, b) : Bool}, h: Sp.And<Alike(a1, a, b), Alike(r, a, b)>) -> Sp.And<Alike(Con{k, a1}, a, b), Alike(r, a, b)>:
  match h:
    case Sp.And{x, y}:
      Sp.And{Sp.And{e, x}, y}

def alike_two(+k: Name(), -l: Names(), -a1: Names(), -r: Names(), -a: Marks(), -b: Marks(), h: Alike(Con{k, l}, a, b), go: Alike(l, a, b) -> Sp.And<Alike(a1, a, b), Alike(r, a, b)>) -> Sp.And<Alike(Con{k, a1}, a, b), Alike(r, a, b)>:
  match h:
    case Sp.And{e, more}:
      alike_put(k, a1, r, a, b, e, go(more))

def alike_join(l: Names(), +r: Names(), +a: Marks(), +b: Marks(), h: Alike(List.append(&2, Name(), l, r), a, b)) -> Sp.And<Alike(l, a, b), Alike(r, a, b)>:
  match l:
    case Nil{}:
      Sp.And{Unit{}, h}
    case Con{+k, +rest}:
      alike_two(k, List.append(&2, Name(), rest, r), rest, r, a, b, h, g => alike_join(rest, r, a, b, g))

def alike_whys(why: List<&2, V.Why>, +r: Names(), +a: Marks(), +b: Marks(), h: Alike(V.Whys.names(why, r), a, b)) -> Sp.And<Alike(V.Whys.names(why, Nil{}), a, b), Alike(r, a, b)>:
  match why:
    case Nil{}:
      Sp.And{Unit{}, h}
    case Con{V.Why{_, +k, _}, +rest}:
      alike_two(k, V.Whys.names(rest, r), V.Whys.names(rest, Nil{}), r, a, b, h, g => alike_whys(rest, r, a, b, g))

def told_put(-why: List<&2, V.Why>, -rest: Fs(), -open: Names(), -bad: Hs(), -a: Marks(), -b: Marks(), -j: V.Job, -sure: Bool, e: Alike(V.Whys.names(why, Nil{}), a, b), h: Same(rest, open, bad, a, b)) -> Same(Con{V.Failed{j, why, sure}, rest}, open, bad, a, b):
  match h:
    case Sp.And{hf, more}:
      Sp.And{Sp.And{e, hf}, more}

def told_two(-why: List<&2, V.Why>, -rest: Fs(), -open: Names(), -bad: Hs(), -a: Marks(), -b: Marks(), -j: V.Job, -sure: Bool, h: Sp.And<Alike(V.Whys.names(why, Nil{}), a, b), Alike(V.Told.names(rest, open, bad), a, b)>,
  go: Alike(V.Told.names(rest, open, bad), a, b) -> Same(rest, open, bad, a, b)) -> Same(Con{V.Failed{j, why, sure}, rest}, open, bad, a, b):
  match h:
    case Sp.And{e, more}:
      told_put(why, rest, open, bad, a, b, j, sure, e, go(more))

def told_same(fs: Fs(), +open: Names(), +bad: Hs(), +a: Marks(), +b: Marks(), h: Alike(V.Told.names(fs, open, bad), a, b)) -> Same(fs, open, bad, a, b):
  match fs:
    case Nil{}:
      Sp.And{Unit{}, alike_join(open, V.Hints.names(bad), a, b, h)}
    case Con{V.Failed{j, +why, sure}, +rest}:
      told_two(why, rest, open, bad, a, b, j, sure, alike_whys(why, V.Told.names(rest, open, bad), a, b, h), g => told_same(rest, open, bad, a, b, g))

def meet_alike(l: Names(), +a: Marks(), +b: Marks(), h: Alike(l, a, b)) -> {Y.Names.meet(l, a) == Y.Names.meet(l, b) : Bool}:
  match l h:
    case Nil{} _:
      {==}
    case Con{+k, +rest} Sp.And{e, more}:
      %e : {Y.Or.then(Y.Marks.has(k, a), u => Y.Names.meet(rest, a)) == Y.Or.then(_, u => Y.Names.meet(rest, b)) : Bool}
      Ck.or_then_cong(Y.Marks.has(k, a), u => Y.Names.meet(rest, a), u => Y.Names.meet(rest, b), meet_alike(rest, a, b, more))

def whys_alike(why: List<&2, V.Why>, +a: Marks(), +b: Marks(), h: Alike(V.Whys.names(why, Nil{}), a, b)) -> {V.Whys.meet(why, a) == V.Whys.meet(why, b) : Bool}:
  match why h:
    case Nil{} _:
      {==}
    case Con{V.Why{_, +k, _}, +rest} Sp.And{e, more}:
      %e : {Bool.or(Y.Marks.has(k, a), V.Whys.meet(rest, a)) == Bool.or(_, V.Whys.meet(rest, b)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.or(Y.Marks.has(k, a), z), V.Whys.meet(rest, a), V.Whys.meet(rest, b), whys_alike(rest, a, b, more))

def hints_alike(why: List<&2, V.Why>, +cs: List<&2, Sl.Choice>, +a: Marks(), +b: Marks(), +r: Hs(), h: Alike(V.Whys.names(why, Nil{}), a, b)) -> {V.Whys.hints(why, cs, a, r) == V.Whys.hints(why, cs, b, r) : Hs()}:
  match why h:
    case Nil{} _:
      {==}
    case Con{V.Why{_, +k, +v}, +rest} Sp.And{e, more}:
      %e : {V.Whys.hints(rest, cs, a, V.Why.put.hint(Y.Marks.has(k, a), cs, k, v, r)) == V.Whys.hints(rest, cs, b, V.Why.put.hint(_, cs, k, v, r)) : Hs()}
      hints_alike(rest, cs, a, b, V.Why.put.hint(Y.Marks.has(k, a), cs, k, v, r), more)

def within_alike(bad: Hs(), +a: Marks(), +b: Marks(), h: Alike(V.Hints.names(bad), a, b)) -> {V.Hints.within(bad, a) == V.Hints.within(bad, b) : Hs()}:
  match bad h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} Sp.And{e, more}:
      %e : {V.Hint.put(Bool.not(Y.Marks.has(V.Hint.name(t), a)), t, V.Hints.within(rest, a)) == V.Hint.put(Bool.not(_), t, V.Hints.within(rest, b)) : Hs()}
      Equal.cong(Hs(), Hs(), z => V.Hint.put(Bool.not(Y.Marks.has(V.Hint.name(t), a)), t, z), V.Hints.within(rest, a), V.Hints.within(rest, b), within_alike(rest, a, b, more))

def serves_alike(j: V.Job, +ks: Names(), +open: Names(), +ca: Names(), +cb: Names(), h: Alike(open, V.Marks.of(ca), V.Marks.of(cb))) -> {V.Job.serves(j, ks, V.Part.of(ca), open) == V.Job.serves(j, ks, V.Part.of(cb), open) : Bool}:
  match j:
    case V.Job{+asked, +p, _, _, +cs, +fit}:
      Equal.cong(Bool, Bool, z => Bool.or(V.Names.same(asked, ks), Bool.and(fit, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.or(Bool.not(V.Choices.any(cs)), z)))),
        Y.Names.meet(open, V.Marks.of(ca)), Y.Names.meet(open, V.Marks.of(cb)), meet_alike(open, V.Marks.of(ca), V.Marks.of(cb), h))

def told_alike(fs: Fs(), +ks: Names(), +open: Names(), +ca: Names(), +cb: Names(), +h: Alike(open, V.Marks.of(ca), V.Marks.of(cb))) -> {V.Fails.told(fs, ks, V.Part.of(ca), open) == V.Fails.told(fs, ks, V.Part.of(cb), open) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %serves_alike(V.Failed.j(f), ks, open, ca, cb, h) : {Bool.or(V.Job.serves(V.Failed.j(f), ks, V.Part.of(ca), open), V.Fails.told(rest, ks, V.Part.of(ca), open)) == Bool.or(_, V.Fails.told(rest, ks, V.Part.of(cb), open)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.or(V.Job.serves(V.Failed.j(f), ks, V.Part.of(ca), open), z), V.Fails.told(rest, ks, V.Part.of(ca), open), V.Fails.told(rest, ks, V.Part.of(cb), open), told_alike(rest, ks, open, ca, cb, h))

def clears_alike(f: V.Failed, +ks: Names(), +ca: Names(), +cb: Names(), h: Alike(Failed.names(f), V.Marks.of(ca), V.Marks.of(cb))) -> {V.Failed.clears(f, ks, V.Part.of(ca)) == V.Failed.clears(f, ks, V.Part.of(cb)) : Bool}:
  match f:
    case V.Failed{V.Job{_, +p, _, _, _, _}, +why, +sure}:
      Equal.cong(Bool, Bool, z => Bool.and(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(z))), V.Whys.meet(why, V.Marks.of(ca)), V.Whys.meet(why, V.Marks.of(cb)), whys_alike(why, V.Marks.of(ca), V.Marks.of(cb), h))

def clear_alike(fs: Fs(), +ks: Names(), +ca: Names(), +cb: Names(), h: Sp.Every(V.Failed, fs, f => Alike(Failed.names(f), V.Marks.of(ca), V.Marks.of(cb)))) -> {V.Fails.clear(fs, ks, V.Part.of(ca)) == V.Fails.clear(fs, ks, V.Part.of(cb)) : Bool}:
  match fs h:
    case Nil{} _:
      {==}
    case Con{+f, +rest} Sp.And{one, more}:
      %clears_alike(f, ks, ca, cb, one) : {Bool.or(V.Failed.clears(f, ks, V.Part.of(ca)), V.Fails.clear(rest, ks, V.Part.of(ca))) == Bool.or(_, V.Fails.clear(rest, ks, V.Part.of(cb))) : Bool}
      Equal.cong(Bool, Bool, z => Bool.or(V.Failed.clears(f, ks, V.Part.of(ca)), z), V.Fails.clear(rest, ks, V.Part.of(ca)), V.Fails.clear(rest, ks, V.Part.of(cb)), clear_alike(rest, ks, ca, cb, more))

def said_if(ok: Bool, +cs: List<&2, Sl.Choice>, +why: List<&2, V.Why>, +ca: Names(), +cb: Names(), h: Alike(V.Whys.names(why, Nil{}), V.Marks.of(ca), V.Marks.of(cb))) -> {V.Failed.hints.if(ok, cs, why, V.Part.of(ca)) == V.Failed.hints.if(ok, cs, why, V.Part.of(cb)) : Hs()}:
  match ok:
    case True{}:
      hints_alike(why, cs, V.Marks.of(ca), V.Marks.of(cb), Nil{}, h)
    case False{}:
      {==}

def one_alike(f: V.Failed, +ks: Names(), +open: Names(), +ca: Names(), +cb: Names(), ho: Alike(open, V.Marks.of(ca), V.Marks.of(cb)), h: Alike(Failed.names(f), V.Marks.of(ca), V.Marks.of(cb))) -> {V.Failed.hints(f, ks, V.Part.of(ca), open) == V.Failed.hints(f, ks, V.Part.of(cb), open) : Hs()}:
  match f:
    case V.Failed{V.Job{+asked, +p, +old, +step, +cs, +fit}, +why, _}:
      +j : V.Job = V.Job{asked, p, old, step, cs, fit}
      +ok = Bool.or(fit, Bool.not(V.Choices.any(cs)))
      %serves_alike(j, ks, open, ca, cb, ho) : {V.Failed.hints.if(Bool.and(ok, V.Job.serves(j, ks, V.Part.of(ca), open)), cs, why, V.Part.of(ca)) == V.Failed.hints.if(Bool.and(ok, _), cs, why, V.Part.of(cb)) : Hs()}
      said_if(Bool.and(ok, V.Job.serves(j, ks, V.Part.of(ca), open)), cs, why, ca, cb, h)

def said_alike(fs: Fs(), +ks: Names(), +open: Names(), +ca: Names(), +cb: Names(), +ho: Alike(open, V.Marks.of(ca), V.Marks.of(cb)), h: Sp.Every(V.Failed, fs, f => Alike(Failed.names(f), V.Marks.of(ca), V.Marks.of(cb)))) -> {V.Fails.said(fs, ks, V.Part.of(ca), open) == V.Fails.said(fs, ks, V.Part.of(cb), open) : Hs()}:
  match fs h:
    case Nil{} _:
      {==}
    case Con{+f, +rest} Sp.And{one, more}:
      %one_alike(f, ks, open, ca, cb, ho, one) : {List.append(&2, Sl.Hint, V.Failed.hints(f, ks, V.Part.of(ca), open), V.Fails.said(rest, ks, V.Part.of(ca), open)) == List.append(&2, Sl.Hint, _, V.Fails.said(rest, ks, V.Part.of(cb), open)) : Hs()}
      Equal.cong(Hs(), Hs(), z => List.append(&2, Sl.Hint, V.Failed.hints(f, ks, V.Part.of(ca), open), z), V.Fails.said(rest, ks, V.Part.of(ca), open), V.Fails.said(rest, ks, V.Part.of(cb), open), said_alike(rest, ks, open, ca, cb, ho, more))

def names_alike(+ks: Names(), +names: Marks(), +bad: Hs(), +fs: Fs(), +open: Names(), +ca: Names(), +cb: Names(), h: Same(fs, open, bad, V.Marks.of(ca), V.Marks.of(cb))) -> {V.Names.hints(ks, names, bad, fs, V.Part.of(ca), open) == V.Names.hints(ks, names, bad, fs, V.Part.of(cb), open) : Hs()}:
  match h:
    case Sp.And{hf, Sp.And{ho, hb}}:
      %within_alike(bad, V.Marks.of(ca), V.Marks.of(cb), hb) : {V.Names.hints(ks, names, bad, fs, V.Part.of(ca), open) == V.Twice.put(V.Names.twice(ks, names), List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, V.Part.of(cb), open), _)) : Hs()}
      %said_alike(fs, ks, open, ca, cb, ho, hf) : {V.Names.hints(ks, names, bad, fs, V.Part.of(ca), open) == V.Twice.put(V.Names.twice(ks, names), List.append(&2, Sl.Hint, V.Hints.once(_, Nm.Trie.empty{}), V.Hints.within(bad, V.Marks.of(ca)))) : Hs()}
      {==}

# The look
# --------

def same_open(-fs: Fs(), -open: Names(), -bad: Hs(), -a: Marks(), -b: Marks(), h: Same(fs, open, bad, a, b)) -> Alike(open, a, b):
  match h:
    case Sp.And{_, Sp.And{ho, _}}:
      ho

def same_fails(-fs: Fs(), -open: Names(), -bad: Hs(), -a: Marks(), -b: Marks(), h: Same(fs, open, bad, a, b)) -> Sp.Every(V.Failed, fs, f => Alike(Failed.names(f), a, b)):
  match h:
    case Sp.And{hf, _}:
      hf

def fuel_limit(told: Bool, hs: Hs(), -l: Unit -> Hs(), -a: Unit -> Sl.Hint, h: {told == True{} : Bool}) -> {V.Limit.if(hs, l) == V.Fuel.if(told, hs, l, a) : Hs()}:
  match told hs:
    case True{} Nil{}:
      {==}
    case True{} Con{_, _}:
      {==}
    case False{} hs:
      K.ff({V.Limit.if(hs, l) == V.Fuel.if(False{}, hs, l, a) : Hs()}, h)

def look_if(clear: Bool, -ks: Names(), told: Bool, hs: Hs(), -l: Unit -> Hs(), -a: Unit -> Sl.Hint, h: {told == True{} : Bool}) -> {V.Glance.if(clear, ks, u => V.Limit.if(hs, l)) == V.Glance.if(clear, ks, u => V.Fuel.if(told, hs, l, a)) : V.Glance}:
  match clear:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Hs(), V.Glance, z => V.Glance{ks, False{}, z}, V.Limit.if(hs, l), V.Fuel.if(told, hs, l, a), fuel_limit(told, hs, l, a, h))

# of a question of which a run told something, the look needs no fuel hint
def look_told(t: V.Tried, +open: Names(), +names: Marks(), +bad: Hs(), +ks: Names(), h: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open) == True{} : Bool}) -> {V.Glance.told(t, open, names, bad, ks, V.Names.part(ks, V.Tried.x(t))) == V.Glance.of(t, open, names, bad, ks) : V.Glance}:
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +runs, +gs}:
      +c = V.Names.part(ks, x)
      look_if(V.Fails.clear(fs, ks, c), ks, V.Fails.told(fs, ks, c, open), V.Names.hints(ks, names, bad, fs, c, open), u => V.Limit.hints(V.Part.book(c, x), open),
        u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(runs, 0n, ks, c, open, U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, os, c)))))}, h)

def look_alike(+t: V.Tried, +open: Names(), +names: Marks(), +bad: Hs(), +ks: Names(), +ca: Names(), +cb: Names(), +h: Same(V.Tried.fails(t), open, bad, V.Marks.of(ca), V.Marks.of(cb))) -> {V.Glance.told(t, open, names, bad, ks, V.Part.of(ca)) == V.Glance.told(t, open, names, bad, ks, V.Part.of(cb)) : V.Glance}:
  +x = V.Tried.x(t)
  +fs = V.Tried.fails(t)
  %clear_alike(fs, ks, ca, cb, same_fails(fs, open, bad, V.Marks.of(ca), V.Marks.of(cb), h)) : {V.Glance.told(t, open, names, bad, ks, V.Part.of(ca)) == V.Glance.if(_, ks, u => V.Limit.if(V.Names.hints(ks, names, bad, fs, V.Part.of(cb), open), v => V.Limit.hints(V.Part.book(V.Names.part(ks, x), x), open))) : V.Glance}
  %names_alike(ks, names, bad, fs, open, ca, cb, h) : {V.Glance.told(t, open, names, bad, ks, V.Part.of(ca)) == V.Glance.if(V.Fails.clear(fs, ks, V.Part.of(ca)), ks, u => V.Limit.if(_, v => V.Limit.hints(V.Part.book(V.Names.part(ks, x), x), open))) : V.Glance}
  {==}

def Near() -> Data:
  Maybe<&2, Nears()>

# What is known of the names is known for the book of the shelf x
type Good<-near: Maybe<&2, Nears()>, -x: Sh.Shelf, -fs: Fs(), -open: Names(), -bad: Hs()> is Data:
  Good.none{e: {near == None{} : Maybe<&2, Nears()>}}
  Good.some{ns: Nears(), e: {near == Some{ns} : Maybe<&2, Nears()>}, of: {V.Nears.of(V.Told.names(fs, open, bad), Sh.Shelf.users(x)) == Some{ns} : Maybe<&2, Nears()>}}

def part_users(+ks: Names(), x: Sh.Shelf) -> {V.Names.part(ks, Sh.Shelf.users(x)) == V.Names.part(ks, x) : V.Part}:
  match x:
    case Sh.Shelf{_, _, _, _}:
      {==}

def same_near(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Names(), +fs: Fs(), +open: Names(), +bad: Hs(), +ns: Nears(), +of: {V.Nears.of(V.Told.names(fs, open, bad), Sh.Shelf.users(x)) == Some{ns} : Maybe<&2, Nears()>}) -> Same(fs, open, bad, At(ns, ks), V.Marks.of(Pt.C(x, ks))):
  %part_users(ks, x) : Same(fs, open, bad, At(ns, ks), V.Marks.of(Sp.Part.ks(_)))
  told_same(fs, open, bad, At(ns, ks), V.Marks.of(Pt.C(Sh.Shelf.users(x), ks)),
    alike(V.Told.names(fs, open, bad), V.Told.names(fs, open, bad), ns, Sh.Shelf.users(x), ds, Sp.For.users{x, p, {==}}, ks, of, O.in_self(V.Told.names(fs, open, bad))))

def put_look(told: Bool, +t: V.Tried, +ks: Names(), -a: V.Glance, -b: V.Glance, h: {told == True{} : Bool} -> {a == b : V.Glance}) -> {V.Tried.glance.put(told, u => a, t, ks) == V.Tried.glance.put(told, u => b, t, ks) : V.Tried}:
  match told:
    case True{}:
      Equal.cong(V.Glance, V.Tried, z => V.Tried.glance.put(True{}, u => z, t, ks), a, b, h({==}))
    case False{}:
      {==}

# the look when a set of names stands for the part
def Look(told: Bool, +t: V.Tried, +open: Names(), +names: Marks(), +bad: Hs(), +ks: Names()) -> V.Tried:
  V.Tried.glance.put(told, u => V.Glance.of(t, open, names, bad, ks), t, ks)

def Told(+t: V.Tried, +open: Names(), +ks: Names()) -> Bool:
  V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open)

def new_part(+t: V.Tried, +open: Names(), +names: Marks(), +bad: Hs(), +ks: Names()) -> {V.Tried.glance.new(False{}, t, open, names, bad, None{}, ks) == Look(Told(t, open, ks), t, open, names, bad, ks) : V.Tried}:
  put_look(Told(t, open, ks), t, ks, V.Glance.told(t, open, names, bad, ks, V.Names.part(ks, V.Tried.x(t))), V.Glance.of(t, open, names, bad, ks), h => look_told(t, open, names, bad, ks, h))

def new_near(+t: V.Tried, +ds: Defs(), +p: Sp.Shelf.For<V.Tried.x(t), ds>, +open: Names(), +names: Marks(), +bad: Hs(), +ks: Names(), +ns: Nears(), of: {V.Nears.of(V.Told.names(V.Tried.fails(t), open, bad), Sh.Shelf.users(V.Tried.x(t))) == Some{ns} : Maybe<&2, Nears()>}) ->
  {V.Tried.glance.new(False{}, t, open, names, bad, Some{ns}, ks) == Look(Told(t, open, ks), t, open, names, bad, ks) : V.Tried}:
  +x = V.Tried.x(t)
  +fs = V.Tried.fails(t)
  +ca = V.Nears.at(ns, ks)
  +cb = Pt.C(x, ks)
  +h = same_near(x, ds, p, ks, fs, open, bad, ns, of)
  Equal.trans(V.Tried, V.Tried.glance.new(False{}, t, open, names, bad, Some{ns}, ks), V.Tried.glance.new(False{}, t, open, names, bad, None{}, ks), Look(Told(t, open, ks), t, open, names, bad, ks),
    (%Equal.sym(V.Part, V.Names.part(ks, x), V.Part.of(cb), Pt.part_is(x, ds, p, ks)) :
       {V.Tried.glance.put(V.Fails.told(fs, ks, V.Part.of(ca), open), u => V.Glance.told(t, open, names, bad, ks, V.Part.of(ca)), t, ks) == V.Tried.glance.put(V.Fails.told(fs, ks, _, open), u => V.Glance.told(t, open, names, bad, ks, _), t, ks) : V.Tried};
     %look_alike(t, open, names, bad, ks, ca, cb, h) :
       {V.Tried.glance.put(V.Fails.told(fs, ks, V.Part.of(ca), open), u => V.Glance.told(t, open, names, bad, ks, V.Part.of(ca)), t, ks) == V.Tried.glance.put(V.Fails.told(fs, ks, V.Part.of(cb), open), u => _, t, ks) : V.Tried};
     Equal.cong(Bool, V.Tried, z => V.Tried.glance.put(z, u => V.Glance.told(t, open, names, bad, ks, V.Part.of(ca)), t, ks), V.Fails.told(fs, ks, V.Part.of(ca), open), V.Fails.told(fs, ks, V.Part.of(cb), open),
       told_alike(fs, ks, open, ca, cb, same_open(fs, open, bad, V.Marks.of(ca), V.Marks.of(cb), h)))),
    new_part(t, open, names, bad, ks))

# the look is the one that takes all that the names rest on
def new_is(-near: Maybe<&2, Nears()>, +t: V.Tried, +ds: Defs(), +p: Sp.Shelf.For<V.Tried.x(t), ds>, +open: Names(), +names: Marks(), +bad: Hs(), +ks: Names(), g: Good<near, V.Tried.x(t), V.Tried.fails(t), open, bad>) ->
  {V.Tried.glance.new(False{}, t, open, names, bad, near, ks) == Look(Told(t, open, ks), t, open, names, bad, ks) : V.Tried}:
  match g:
    case Good.none{e}:
      %Equal.sym(Maybe<&2, Nears()>, near, None{}, e) : {V.Tried.glance.new(False{}, t, open, names, bad, _, ks) == Look(Told(t, open, ks), t, open, names, bad, ks) : V.Tried}
      new_part(t, open, names, bad, ks)
    case Good.some{+ns, e, of}:
      %Equal.sym(Maybe<&2, Nears()>, near, Some{ns}, e) : {V.Tried.glance.new(False{}, t, open, names, bad, _, ks) == Look(Told(t, open, ks), t, open, names, bad, ks) : V.Tried}
      new_near(t, ds, p, open, names, bad, ks, ns, of)

def good_some(m: Maybe<&2, Nears()>, -x: Sh.Shelf, -fs: Fs(), -open: Names(), -bad: Hs(), e: {V.Nears.of(V.Told.names(fs, open, bad), Sh.Shelf.users(x)) == m : Maybe<&2, Nears()>}) -> Good<m, x, fs, open, bad>:
  match m:
    case Some{+ns}:
      Good.some{ns, {==}, e}
    case None{}:
      Good.none{{==}}

def good_if(many: Bool, +x: Sh.Shelf, +fs: Fs(), +open: Names(), +bad: Hs()) -> Good<V.Nears.if(many, V.Told.names(fs, open, bad), x), x, fs, open, bad>:
  match many:
    case True{}:
      good_some(V.Nears.of(V.Told.names(fs, open, bad), Sh.Shelf.users(x)), x, fs, open, bad, {==})
    case False{}:
      Good.none{{==}}

def good(+m: Nat, +qs: List<&2, D.Question>, +t: V.Tried, +open: Names(), +names: Marks(), +bad: Hs()) -> Good<V.Tried.near(m, qs, t, open, names, bad), V.Tried.x(t), V.Tried.fails(t), open, bad>:
  +n = List.length(&2, Name(), V.Told.names(V.Tried.fails(t), open, bad))
  good_if(V.Nears.are_few(Nat.is_le(n, V.NEAR()), u => V.Asks.are_new(m, qs, Nat.add(8n, n), t, names)), V.Tried.x(t), V.Tried.fails(t), open, bad)

# for one question nothing is found of the names
def near_one(few: Bool, is_new: Bool, p: Nat, +ks: Names(), +x: Sh.Shelf, +n: Nat, +t: V.Tried, +names: Marks()) -> {V.Nears.if(V.Nears.are_few(few, u => V.Asks.are_new.if(is_new, 1n+n, left => V.Asks.are_new(p, Nil{}, left, t, names))), ks, x) == None{} : Near()}:
  match few is_new p:
    case False{} _ _:
      {==}
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n+_:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n+_:
      {==}
