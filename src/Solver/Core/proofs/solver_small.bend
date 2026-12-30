import Base
import ./ones_known.bend as Ok
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../impl.bend as C
import ../laws.bend as L
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../ones.bend as One
import ../small.bend as Q
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./edit_left.bend as Lf
import ./ones_put.bend as Op
import ./run_clear.bend as Rc
import ./small_book.bend as Sb
import ./small_fair.bend as Sf
import ./solver_check.bend as Ck
import ./solver_out.bend as O
import ./solver_run.bend as Ru
import ./solver_whole.bend as Wh
import ./ctx.bend as Ctx

# The 1s of small books
# =====================
#
# What the solver keeps after a small book (Ones.small of ../solver.bend) stands. The guess of the real bodies takes no
# part in this.

def Real() -> Data:
  Nm.Trie<Bool>

def no_yes(-G: Type, -b: Bool, n: {b == False{} : Bool}, y: Ctx.Is(b)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, y), n))

# How many defs have the name
# ---------------------------

def keep_step(b: Bool, c: Bool, +d: Bk.Def, -a: Ctx.Defs(), -r: Ctx.Defs(), +k: Ctx.Name(), +ec: {Sd.Name.is_eq(L.Def.name(d), k) == c : Bool}, hc: Ctx.Is(c) -> Ctx.Is(b), ih: {Sl.Defs.count(a, k) == Sl.Defs.count(r, k) : Nat}) -> {Sl.Defs.count(D.Defs.keep.if(b, d, a), k) == Sl.Defs.count(Con{d, r}, k) : Nat}:
  match b c:
    case True{} _: Equal.cong(Nat, Nat, x => Sl.Defs.count.if(Sd.Name.is_eq(Sl.Def.name(d), k), x), Sl.Defs.count(a, k), Sl.Defs.count(r, k), ih)
    case False{} True{}: K.ff({Sl.Defs.count(a, k) == Sl.Defs.count(Con{d, r}, k) : Nat}, hc({==}))
    case False{} False{}:
      match d:
        case Bk.Def{+n, T, v, o}: %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, ec) : {Sl.Defs.count(a, k) == Sl.Defs.count.if(_, Sl.Defs.count(r, k)) : Nat}; ih

def same_has(+n: Ctx.Name(), +k: Ctx.Name(), +ks: Ctx.Names(), hk: Ctx.Is(Th.Names.has(ks, k)), e: Ctx.Is(Sd.Name.is_eq(n, k))) -> Ctx.Is(Th.Names.has(ks, n)):
  %Equal.sym(Ctx.Name(), n, k, Np.name.eq(n, k, e)) : Ctx.Is(Th.Names.has(ks, _))
  hk

def count_keep(ds: Ctx.Defs(), +ks: Ctx.Names(), +k: Ctx.Name(), +hk: Ctx.Is(Th.Names.has(ks, k))) -> {Sl.Defs.count(D.Defs.keep(ds, ks), k) == Sl.Defs.count(ds, k) : Nat}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}: keep_step(Th.Names.has(ks, n), Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, D.Defs.keep(r, ks), r, k, {==}, e => same_has(n, k, ks, hk, e), count_keep(r, ks, k, hk))

def head_count(b: Bool, +plain: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -a: Ctx.Defs(), -r: Ctx.Defs(), +k: Ctx.Name(), ih: {Sl.Defs.count(a, k) == Sl.Defs.count(r, k) : Nat}) -> {Sl.Defs.count(Con{Sl.Def.headed(b, plain, n, T, v, o), a}, k) == Sl.Defs.count(Con{Bk.Def{n, T, v, o}, r}, k) : Nat}:
  match b:
    case True{}: Equal.cong(Nat, Nat, x => Sl.Defs.count.if(Sd.Name.is_eq(n, k), x), Sl.Defs.count(a, k), Sl.Defs.count(r, k), ih)
    case False{}: Equal.cong(Nat, Nat, x => Sl.Defs.count.if(Sd.Name.is_eq(n, k), x), Sl.Defs.count(a, k), Sl.Defs.count(r, k), ih)

def count_small(ds: Ctx.Defs(), +real: Real(), +plain: Bool, +k: Ctx.Name()) -> {Sl.Defs.count(Q.Defs.small(ds, real, plain), k) == Sl.Defs.count(ds, k) : Nat}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}: head_count(Bool.not(Y.Marks.has(n, real)), plain, n, T, v, o, Q.Defs.small(r, real, plain), r, k, count_small(r, real, plain, k))

def len_step(b: Bool, c: Bool, -d: Bk.Def, -a: Ctx.Defs(), -m: Nat, e: {b == c : Bool}, ih: {List.length(&2, Bk.Def, a) == m : Nat}) -> {List.length(&2, Bk.Def, D.Defs.keep.if(b, d, a)) == Sl.Defs.count.if(c, m) : Nat}:
  match b c:
    case True{} True{}: Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Bk.Def, a), m, ih)
    case False{} False{}: ih
    case True{} False{}: K.ft({1n+List.length(&2, Bk.Def, a) == m : Nat}, e)
    case False{} True{}: K.ff({List.length(&2, Bk.Def, a) == 1n+m : Nat}, e)

def turn_if(b: Bool, +a: Ctx.Name(), +c: Ctx.Name(), e: {Sd.Name.is_eq(a, c) == b : Bool}) -> {b == Sd.Name.is_eq(c, a) : Bool}:
  match b:
    case True{}: %Np.name.eq(a, c, e) : {True{} == Sd.Name.is_eq(_, a) : Bool}; Equal.sym(Bool, Sd.Name.is_eq(a, a), True{}, Np.name.refl(a))
    case False{}: Equal.sym(Bool, Sd.Name.is_eq(c, a), False{}, Np.name.sym(a, c, e))

def or_no(b: Bool, -c: Bool, e: {b == c : Bool}) -> {Bool.or(b, False{}) == c : Bool}:
  match b:
    case True{}: e
    case False{}: e

def len_count(ds: Ctx.Defs(), +k: Ctx.Name()) -> {List.length(&2, Bk.Def, D.Defs.keep(ds, [k])) == Sl.Defs.count(ds, k) : Nat}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}: len_step(Th.Names.has([k], n), Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, D.Defs.keep(r, [k]), Sl.Defs.count(r, k), or_no(Sd.Name.is_eq(k, n), Sd.Name.is_eq(n, k), turn_if(Sd.Name.is_eq(k, n), k, n, {==})), len_count(r, k))

def one_len(ds: Ctx.Defs(), h: Ctx.Is(V.Defs.is_one(ds))) -> {List.length(&2, Bk.Def, ds) == 1n : Nat}:
  match ds:
    case Nil{}: K.ff({0n == 1n : Nat}, h)
    case Con{_, Nil{}}: {==}
    case Con{_, Con{a, b}}: K.ff({1n+(1n+List.length(&2, Bk.Def, b)) == 1n : Nat}, h)

# the solver looks at the shelf to see that one def has the name
def once(+x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +k: Ctx.Name(), h: Ctx.Is(V.Defs.is_one(Q.Shelf.names(x, [k])))) -> {Sl.Defs.count(ds, k) == 1n : Nat}:
  Equal.trans(Nat, Sl.Defs.count(ds, k), List.length(&2, Bk.Def, D.Defs.keep(ds, [k])), 1n, Equal.sym(Nat, List.length(&2, Bk.Def, D.Defs.keep(ds, [k])), Sl.Defs.count(ds, k), len_count(ds, k)), one_len(D.Defs.keep(ds, [k]), (%Sb.taken(x, ds, p, [k]) : Ctx.Is(V.Defs.is_one(_)); h)))

# Where the def is
# ----------------

type There<-ds: Ctx.Defs(), -k: Ctx.Name()> is Data:
  There{j: Nat, at: {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>}}

def there_more(+r: Ctx.Defs(), -n: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +k: Ctx.Name(), eb: {Sd.Name.is_eq(n, k) == False{} : Bool}, x: There<r, k>) -> There<Con{Bk.Def{n, T, v, o}, r}, k>:
  match x:
    case There{+j, at}:
      There{1n+j, (%Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, eb) : {Lv.Book.index.if(_, Lv.Book.index(r, k)) == Some{1n+j} : Maybe<&2, Nat>};
        %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(r, k), Some{j}, at) : {Lv.Book.index.if(False{}, _) == Some{1n+j} : Maybe<&2, Nat>}; {==})}

def there_if(b: Bool, +r: Ctx.Defs(), -n: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +k: Ctx.Name(), +eb: {Sd.Name.is_eq(n, k) == b : Bool}, h: Ctx.Is(Nat.is_lt(0n, Sl.Defs.count.if(b, Sl.Defs.count(r, k)))), go: Ctx.Is(Nat.is_lt(0n, Sl.Defs.count(r, k))) -> There<r, k>) -> There<Con{Bk.Def{n, T, v, o}, r}, k>:
  match b:
    case True{}: There{0n, (%Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, eb) : {Lv.Book.index.if(_, Lv.Book.index(r, k)) == Some{0n} : Maybe<&2, Nat>}; {==})}
    case False{}: there_more(r, n, T, v, o, k, eb, go(h))

def there(ds: Ctx.Defs(), +k: Ctx.Name(), h: Ctx.Is(Nat.is_lt(0n, Sl.Defs.count(ds, k)))) -> There<ds, k>:
  match ds:
    case Nil{}: K.ff(There<Nil{}, k>, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +r}: there_if(Sd.Name.is_eq(n, k), r, n, T, v, o, k, {==}, h, y => there(r, k, y))

def small_there(+x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +js: Ctx.Names(), +real: Real(), +k: Ctx.Name(), +hk: Ctx.Is(Th.Names.has(js, k)), c: {Sl.Defs.count(ds, k) == 1n : Nat}) -> There<Q.Small.book(js, real, x), k>:
  +ns = D.Defs.keep(ds, js)
  +S = Q.Small.book(js, real, x)
  +o = Q.Defs.is_open(ns, real)
  there(S, k, (%Equal.sym(Ctx.Defs(), S, Q.Defs.made(ns, real), Sb.book_is(x, ds, p, js, real)) : Ctx.Is(Nat.is_lt(0n, Sl.Defs.count(_, k))); %Equal.sym(Nat, Sl.Defs.count(Q.Defs.small(ns, real, o), k), 1n, Equal.trans(Nat, Sl.Defs.count(Q.Defs.small(ns, real, o), k), Sl.Defs.count(ns, k), 1n, count_small(ns, real, o, k), Equal.trans(Nat, Sl.Defs.count(ns, k), Sl.Defs.count(ds, k), 1n, count_keep(ds, js, k, hk), c))) : Ctx.Is(Nat.is_lt(0n, _)); {==}))

def get_lt(ds: Ctx.Defs(), j: Nat, -d: Bk.Def, h: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}) -> Ctx.Is(Nat.is_lt(j, List.length(&2, Bk.Def, ds))):
  match ds j:
    case Nil{} j: K.none.some(Bk.Def, Ctx.Is(Nat.is_lt(j, 0n)), d, h)
    case Con{_, _} 0n: {==}
    case Con{_, r} 1n+i: get_lt(r, i, d, h)

# What a small run accepts
# ------------------------

def why_marked(b: Bool, +n: Ctx.Name(), +rest: Rc.Whys(), +k: Ctx.Name(), e: {Sd.Name.is_eq(n, k) == b : Bool}, h: Ctx.Is(Bool.or(b, Ru.Whys.has(rest, k))), go: Ctx.Is(Ru.Whys.has(rest, k)) -> Ctx.Is(Y.Marks.has(k, V.Whys.marks(rest)))) -> Ctx.Is(Y.Marks.has(k, Y.Marks.put(n, V.Whys.marks(rest)))):
  match b:
    case True{}: %Equal.sym(Bool, Y.Marks.has(k, Y.Marks.put(n, V.Whys.marks(rest))), Bool.or(Sd.Name.is_eq(n, k), Y.Marks.has(k, V.Whys.marks(rest))), Lf.put_is(n, V.Whys.marks(rest), k)) : Ctx.Is(_); %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, e) : Ctx.Is(Bool.or(_, Y.Marks.has(k, V.Whys.marks(rest)))); {==}
    case False{}: Lf.in_put(n, V.Whys.marks(rest), k, go(h))

def whys_marked(why: Rc.Whys(), +k: Ctx.Name(), h: Ctx.Is(Ru.Whys.has(why, k))) -> Ctx.Is(Y.Marks.has(k, V.Whys.marks(why))):
  match why:
    case Nil{}: K.ff(Ctx.Is(Y.Marks.has(k, Nm.Trie.empty{})), h)
    case Con{V.Why{_, +n, _}, +rest}: why_marked(Sd.Name.is_eq(n, k), n, rest, k, {==}, h, y => whys_marked(rest, k, y))

def left_here(b: Bool, +j: Ctx.Name(), -r: Ctx.Names(), +k: Ctx.Name(), +s: Real(), ej: {Y.Marks.has(j, s) == False{} : Bool}, eb: {Sd.Name.is_eq(j, k) == b : Bool}, h: Ctx.Is(Bool.or(b, Th.Names.has(r, k))), go: Ctx.Is(Th.Names.has(r, k)) -> {Y.Marks.has(k, s) == False{} : Bool}) -> {Y.Marks.has(k, s) == False{} : Bool}:
  match b:
    case True{}: %Np.name.eq(j, k, eb) : {Y.Marks.has(_, s) == False{} : Bool}; ej
    case False{}: go(h)

def left_if(b: Bool, +j: Ctx.Name(), +r: Ctx.Names(), +k: Ctx.Name(), +s: Real(), +eb: {Y.Marks.has(j, s) == b : Bool}, h: Ctx.Is(Th.Names.has(V.Names.left.if(b, j, r), k)), go: Ctx.Is(Th.Names.has(r, k)) -> {Y.Marks.has(k, s) == False{} : Bool}) -> {Y.Marks.has(k, s) == False{} : Bool}:
  match b:
    case True{}: go(h)
    case False{}: left_here(Sd.Name.is_eq(j, k), j, r, k, s, eb, {==}, h, go)

# what is left out is not in s
def out_not(js: Ctx.Names(), +s: Real(), +k: Ctx.Name(), h: Ctx.Is(Th.Names.has(V.Names.out(js, s), k))) -> {Y.Marks.has(k, s) == False{} : Bool}:
  match js:
    case Nil{}: K.ff({Y.Marks.has(k, s) == False{} : Bool}, h)
    case Con{+j, +rest}: left_if(Y.Marks.has(j, s), j, V.Names.out(rest, s), k, s, {==}, h, y => out_not(rest, s, k, y))

def at_name(-S: Ctx.Defs(), -j: Nat, +k: Ctx.Name(), -a: Bk.Def, x: Sp.Def.At<S, j, k>, get: {List.get(&2, Bk.Def, S, j) == Some{a} : Maybe<&2, Bk.Def>}) -> {L.Def.name(a) == k : Ctx.Name()}:
  match x:
    case Sp.Def.At{d, g, nm}: Equal.trans(Ctx.Name(), L.Def.name(a), L.Def.name(d), k, Equal.cong(Maybe<&2, Bk.Def>, Ctx.Name(), m => Rc.name_of(m), Some{a}, Some{d}, Equal.trans(Maybe<&2, Bk.Def>, Some{a}, List.get(&2, Bk.Def, S, j), Some{d}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, S, j), Some{a}, get), g)), nm)

def found_of(+S: Ctx.Defs(), +js: Ctx.Names(), +asked: Ctx.Names(), +why: Rc.Whys(), +k: Ctx.Name(), -j: Nat, +hk: Ctx.Is(Th.Names.has(asked, k)), +hb: {Y.Marks.has(k, V.Whys.marks(why)) == False{} : Bool}, +at: Sp.Def.At<S, j, k>, x: Ru.Judged<S, V.Marks.of(V.Names.out(js, V.Marks.of(asked))), why, j>) -> L.Found<S, j>:
  match x:
    case Ru.Judged.one{f}: f
    case Ru.Judged.held{+a, get, h}:
      +o = V.Names.out(js, V.Marks.of(asked))
      no_yes(L.Found<S, j>, Y.Marks.has(k, V.Marks.of(asked)), out_not(js, V.Marks.of(asked), k, (%Ck.marks(o, k) : Ctx.Is(_); (%at_name(S, j, k, a, at, get) : Ctx.Is(Y.Marks.has(_, V.Marks.of(o))); h))), (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(asked)), Th.Names.has(asked, k), Ck.marks(asked, k)) : Ctx.Is(_); hk))
    case Ru.Judged.no{+a, get, h}: no_yes(L.Found<S, j>, Y.Marks.has(k, V.Whys.marks(why)), hb, whys_marked(why, k, (%at_name(S, j, k, a, at, get) : Ctx.Is(Ru.Whys.has(why, _)); h)))

def at_lt(+S: Ctx.Defs(), +j: Nat, -k: Ctx.Name(), x: Sp.Def.At<S, j, k>) -> Ctx.Is(Nat.is_lt(j, List.length(&2, Bk.Def, S))):
  match x:
    case Sp.Def.At{d, g, _}: get_lt(S, j, d, g)

# The run of the small book of the names js, for the defs asked
type Try<-x: Sh.Shelf, -ds: Ctx.Defs(), -asked: Ctx.Names(), -real: Real(), -js: Ctx.Names(), -why: Rc.Whys()> is Data:
  Try{
    p: Sp.Shelf.For<x, ds>, ek: {Q.Small.names(asked, real, x) == Some{js} : Maybe<&2, Ctx.Names()>}, all: O.In(asked, js),
    ec: Ru.AllJudged(Q.Small.book(js, real, x), V.Marks.of(V.Names.out(js, V.Marks.of(asked))), why, List.length(&2, Bk.Def, Q.Small.book(js, real, x))),
    sealed: Bool, fr: Sf.Fairs<sealed, ds, asked, real>}

def stands_at(+x: Sh.Shelf, +ds: Ctx.Defs(), +asked: Ctx.Names(), +real: Real(), +js: Ctx.Names(), +why: Rc.Whys(), +k: Ctx.Name(), +ks: Ctx.Names(), +c: {Sl.Defs.count(ds, k) == 1n : Nat}, +p: Sp.Shelf.For<x, ds>, +ek: {Q.Small.names(asked, real, x) == Some{js} : Maybe<&2, Ctx.Names()>}, ec: Ru.AllJudged(Q.Small.book(js, real, x), V.Marks.of(V.Names.out(js, V.Marks.of(asked))), why, List.length(&2, Bk.Def, Q.Small.book(js, real, x))), fr: Sb.Fair<ds, real, k>, hk: Ctx.Is(Th.Names.has(asked, k)), hb: {Y.Marks.has(k, V.Whys.marks(why)) == False{} : Bool}, ej: {Q.Small.names([k], real, x) == Some{ks} : Maybe<&2, Ctx.Names()>}, t: There<Q.Small.book(js, real, x), k>) -> Sp.Stood<ds, k, Q.Small.marks(ks, real)>:
  match t:
    case There{+j, +at}:
      +S = Q.Small.book(js, real, x)
      +a : Sp.Def.At<S, j, k> = Sb.index_at(S, j, k, at)
      Sb.law_own()(x, ds, p, asked, real, js, ek, k, ks, ej, j, found_of(S, js, asked, why, k, j, hk, hb, a, Rc.judged_at(List.length(&2, Bk.Def, S), S, V.Marks.of(V.Names.out(js, V.Marks.of(asked))), why, ec, j, at_lt(S, j, k, a))), at, c, fr)

def keep_ok(m: Maybe<&2, Ctx.Names()>, +x: Sh.Shelf, +ds: Ctx.Defs(), +asked: Ctx.Names(), +real: Real(), +js: Ctx.Names(), +why: Rc.Whys(), +k: Ctx.Name(), +ones: Nm.Trie<One.One>, t: Try<x, ds, asked, real, js, why>, hk: Ctx.Is(Th.Names.has(asked, k)), hb: {Y.Marks.has(k, V.Whys.marks(why)) == False{} : Bool}, h1: Ctx.Is(V.Defs.is_one(Q.Shelf.names(x, [k]))), ej: {Q.Small.names([k], real, x) == m : Maybe<&2, Ctx.Names()>}, +ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.One.keep(m, k, real, ones)):
  match m t:
    case None{} _: ok
    case Some{+ks} Try{+p, ek, +all, ec, sealed, fr}:
      +c = once(x, ds, p, k, h1)
      +hk = hk
      Op.set_ok(ones, ds, k, Some{One.One.stand(Nm.Trie.get(One.One, k, ones), Q.Small.marks(ks, real))}, Op.stand_ok(Nm.Trie.get(One.One, k, ones), ds, k, Q.Small.marks(ks, real), Ok.get_ok(ones, ds, k, ok), stands_at(x, ds, asked, real, js, why, k, ks, c, p, ek, ec, Sf.fair_of(sealed, ds, asked, real, k, hk, fr), hk, hb, ej, small_there(x, ds, p, js, real, k, O.has_in(asked, js, k, all, hk), c))), ok)

def take_if(a: Bool, b: Bool, +x: Sh.Shelf, +ds: Ctx.Defs(), +asked: Ctx.Names(), +real: Real(), +js: Ctx.Names(), +why: Rc.Whys(), +k: Ctx.Name(), +ones: Nm.Trie<One.One>, t: Try<x, ds, asked, real, js, why>, hk: Ctx.Is(Th.Names.has(asked, k)), ea: {Y.Marks.has(k, V.Whys.marks(why)) == a : Bool}, +eb: {V.Defs.is_one(Q.Shelf.names(x, [k])) == b : Bool}, ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.One.take.if(a, k, real, x, ones)):
  match a b:
    case False{} True{}: %Equal.sym(Bool, V.Defs.is_one(Q.Shelf.names(x, [k])), True{}, eb) : Sp.Ones.Ok(ds, V.One.take(_, k, real, x, ones)); keep_ok(Q.Small.names([k], real, x), x, ds, asked, real, js, why, k, ones, t, hk, ea, eb, {==}, ok)
    case False{} False{}: %Equal.sym(Bool, V.Defs.is_one(Q.Shelf.names(x, [k])), False{}, eb) : Sp.Ones.Ok(ds, V.One.take(_, k, real, x, ones)); ok
    case True{} _: ok

def take_ok(ks: Ctx.Names(), +x: Sh.Shelf, +ds: Ctx.Defs(), +asked: Ctx.Names(), +real: Real(), +js: Ctx.Names(), +why: Rc.Whys(), +ones: Nm.Trie<One.One>, +t: Try<x, ds, asked, real, js, why>, h: O.In(ks, asked), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.take(ks, V.Whys.marks(why), real, x, ones)):
  match ks:
    case Nil{}: ok
    case Con{+k, +rest}:
      +h = h
      take_if(Y.Marks.has(k, V.Whys.marks(why)), V.Defs.is_one(Q.Shelf.names(x, [k])), x, ds, asked, real, js, why, k, V.Ones.take(rest, V.Whys.marks(why), real, x, ones), t, K.and.l(Th.Names.has(asked, k), Th.Names.within(rest, asked), h), {==}, {==}, take_ok(rest, x, ds, asked, real, js, why, ones, t, K.and.r(Th.Names.has(asked, k), Th.Names.within(rest, asked), h), ok))

# What was read takes no part in the letters
# ------------------------------------------

def Ran.bs(x: V.Ran) -> Ctx.Name():
  match x:
    case V.Ran{bs, _}: bs

def Told.h(x: V.Told) -> V.Heard:
  match x:
    case V.Told{h, _}: h

# the letters of x are bs
type Tells<-x: V.Ran, -bs: Ctx.Name()> is Data:
  Tells{shown: List<&2, V.Shown>, e: {x == V.Ran{bs, shown} : V.Ran}}

def put_bs(b: Maybe<&2, Word(8n)>, -x: V.Ran, -bs: Ctx.Name(), t: Tells<x, bs>) -> Tells<V.Ran.put(b, x), V.Letters.put(b, bs)>:
  match b t:
    case Some{+b} Tells{+shown, e}: Tells{shown, (%Equal.sym(V.Ran, x, V.Ran{bs, shown}, e) : {V.Ran.put(Some{b}, _) == V.Ran{Con{b, bs}, shown} : V.Ran}; {==})}
    case None{} Tells{+shown, e}: Tells{shown, (%Equal.sym(V.Ran, x, V.Ran{bs, shown}, e) : {V.Ran.put(None{}, _) == V.Ran{Nil{}, shown} : V.Ran}; {==})}

def next_bs(r: Maybe<&2, Word(8n)> & C.Core, +k: Ctx.Name(), +skip: Real(), -f: Real() -> C.Core -> V.Ran, -g: C.Core -> Ctx.Name(), e: @+s: Real() -> @c: C.Core -> Tells<f(s, c), g(c)>) -> Tells<V.Ran.next(r, k, skip, f), V.Letters.next(r, g)>:
  match r:
    case (+b, c): put_bs(b, f(V.Skip.put(b, k, skip), c), g(c), e(V.Skip.put(b, k, skip), c))

def each_bs(ds: Ctx.Defs(), +small: Bool, +all: Ctx.Defs(), +old: Real(), +skip: Real(), +j: U32, c: C.Core) -> Tells<V.Ran.each(ds, small, all, old, skip, j, c), V.Core.each(ds, old, j, c)>:
  match ds:
    case Nil{}: Tells{V.Core.shown(all, Bool.pick(Real(), small, old, skip), V.Tells.of(small, all), 0, c), {==}}
    case Con{+d, +rest}:
      +k = L.Def.name(d)
      next_bs(V.Core.next(Y.Marks.has(k, old), j, c), k, skip, s => c => V.Ran.each(rest, small, all, old, s, U32.add(j, 1), c), c => V.Core.each(rest, old, U32.add(j, 1), c), +s => c => each_bs(rest, small, all, old, s, U32.add(j, 1), c))

def all_bs(r: C.Reply, +small: Bool, +ds: Ctx.Defs()) -> Tells<V.Ran.all(r, small, ds), V.Bytes.drop(12n, L.Reply.bytes(r))>:
  match r:
    case C.Reply{+bs, c}:
      +more = V.Bytes.drop(12n, bs)
      Tells{V.Core.shown(ds, V.Ran.skip(small, ds, more), V.Tells.of(small, ds), 0, c), {==}}

def tells_bs(-x: V.Ran, -bs: Ctx.Name(), t: Tells<x, bs>) -> {Ran.bs(x) == bs : Ctx.Name()}:
  match t:
    case Tells{shown, e}: Equal.cong(V.Ran, Ctx.Name(), y => Ran.bs(y), x, V.Ran{bs, shown}, e)

def ran_bs(+small: Bool, +n: Sl.Sizes, +ds: Ctx.Defs(), old: V.Part) -> {Ran.bs(V.Part.ran(small, n, ds, old)) == V.Part.letters(n, ds, old) : Ctx.Name()}:
  match old:
    case V.Part{Nil{}, s}: tells_bs(V.Part.ran(small, n, ds, V.Part{Nil{}, s}), V.Part.letters(n, ds, V.Part{Nil{}, s}), all_bs(C.Core.run(L.Command.ask(0, V.Defs.count(ds)), V.Core.book(n, ds, C.Core.first())), small, ds))
    case V.Part{Con{+k, +ks}, +s}: tells_bs(V.Part.ran(small, n, ds, V.Part{Con{k, ks}, s}), V.Part.letters(n, ds, V.Part{Con{k, ks}, s}), each_bs(ds, small, ds, s, s, 0, V.Core.book(n, ds, C.Core.first())))

def told_ran(x: V.Ran, -ds: Ctx.Defs()) -> {Told.h(V.Told.ran(x, ds)) == V.Heard.of(ds, Ran.bs(x), 0n, Nil{}, True{}) : V.Heard}:
  match x:
    case V.Ran{bs, shown}: {==}

def part_told(+small: Bool, +n: Sl.Sizes, +ds: Ctx.Defs(), +old: V.Part) -> {Told.h(V.Told.ran(V.Part.ran(small, n, ds, old), ds)) == V.Part.heard(n, ds, old) : V.Heard}:
  %ran_bs(small, n, ds, old) : {Told.h(V.Told.ran(V.Part.ran(small, n, ds, old), ds)) == V.Heard.of(ds, _, 0n, Nil{}, True{}) : V.Heard}
  told_ran(V.Part.ran(small, n, ds, old), ds)

def told_if(all: Bool, +p: V.Part, +old: V.Part, +step: Nat, +x: Sh.Shelf) -> {Told.h(V.Job.told.if(all, p, old, step, x)) == V.Job.heard.if(all, p, old, step, x) : V.Heard}:
  match all:
    case True{}: {==}
    case False{}:
      +part = V.Part.book(p, x)
      part_told(False{}, V.Sizes.of(step, part), part, old)

def job_told(j: V.Job, +x: Sh.Shelf) -> {Told.h(V.Job.told(j, x)) == V.Job.heard(j, x) : V.Heard}:
  match j:
    case V.Job{_, +p, +old, +step, _, _}: told_if(Y.Names.in(V.Part.ks(p), V.Part.s(old)), p, old, step, x)

# All small books
# ---------------

def reads_ok(xs: List<&2, V.Shown>, +ones: Nm.Trie<One.One>, -ds: Ctx.Defs(), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.read(xs, ones)):
  match xs:
    case Nil{}: ok
    case Con{V.Shown{False{}, _, _}, rest}: reads_ok(rest, ones, ds, ok)
    case Con{V.Shown{True{}, +k, +ks}, rest}:
      +ok = ok
      reads_ok(rest, One.Ones.read(ones, k, ks), ds, Op.read_ok(ones, ds, k, ks, ok))

def heard_ok(h: V.Heard, +x: Sh.Shelf, +ds: Ctx.Defs(), +asked: Ctx.Names(), +real: Real(), +js: Ctx.Names(), +ones: Nm.Trie<One.One>, p: Sp.Shelf.For<x, ds>, ek: {Q.Small.names(asked, real, x) == Some{js} : Maybe<&2, Ctx.Names()>}, all: O.In(asked, js), +sealed: Bool, fr: Sf.Fairs<sealed, ds, asked, real>, o: Ru.Heard.Ok(Q.Small.book(js, real, x), V.Marks.of(V.Names.out(js, V.Marks.of(asked))), h), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.heard(h, asked, real, x, ones)):
  match h o:
    case V.Heard{+why, True{}} Ru.Heard.Of{_, ec}: take_ok(asked, x, ds, asked, real, js, why, ones, Try{p, ek, all, ec, sealed, fr}, O.in_self(asked), ok)
    case V.Heard{_, False{}} _: ok

def told_ok(y: V.Told, +x: Sh.Shelf, +ds: Ctx.Defs(), +asked: Ctx.Names(), +real: Real(), +js: Ctx.Names(), +ones: Nm.Trie<One.One>, p: Sp.Shelf.For<x, ds>, ek: {Q.Small.names(asked, real, x) == Some{js} : Maybe<&2, Ctx.Names()>}, all: O.In(asked, js), +sealed: Bool, fr: Sf.Fairs<sealed, ds, asked, real>, o: Ru.Heard.Ok(Q.Small.book(js, real, x), V.Marks.of(V.Names.out(js, V.Marks.of(asked))), Told.h(y)), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.told(y, asked, real, x, ones)):
  match y:
    case V.Told{+h, shown}: reads_ok(shown, V.Ones.heard(h, asked, real, x, ones), ds, heard_ok(h, x, ds, asked, real, js, ones, p, ek, all, sealed, fr, o, ok))

def fact_all(-l: Ctx.Names(), -ds: Ctx.Defs(), -real: Real(), -js: Ctx.Names(), f: Sb.Fact<l, ds, real, js>) -> O.In(l, js):
  match f:
    case Sb.Fact{_, all}: all

def one_ok(m: Maybe<&2, Ctx.Names()>, +x: Sh.Shelf, +ds: Ctx.Defs(), +asked: Ctx.Names(), +real: Real(), +ones: Nm.Trie<One.One>, +p: Sp.Shelf.For<x, ds>, ek: {Q.Small.names(asked, real, x) == m : Maybe<&2, Ctx.Names()>}, +sealed: Bool, fr: Sf.Fairs<sealed, ds, asked, real>, ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.told(V.Small.told(m, asked, real, x), asked, real, x, ones)):
  match m:
    case None{}: ok
    case Some{+js}:
      +ek = ek
      +S = Q.Small.book(js, real, x)
      +n = V.Small.sizes(S)
      +o = V.Part.of(V.Names.out(js, V.Marks.of(asked)))
      told_ok(V.Told.ran(V.Part.ran(True{}, n, S, o), S), x, ds, asked, real, js, ones, p, ek, fact_all(asked, ds, real, js, Sb.names_fact(x, ds, p, asked, real, js, ek)), sealed, fr, (%Equal.sym(V.Heard, Told.h(V.Told.ran(V.Part.ran(True{}, n, S, o), S)), V.Part.heard(n, S, o), part_told(True{}, n, S, o)) : Ru.Heard.Ok(S, V.Marks.of(V.Names.out(js, V.Marks.of(asked))), _); Ru.part_heard(n, S, o, Wh.whole_read(n, S))), ok)

def try_ok(n: Nat, ks: Ctx.Names(), +sealed: Bool, +real: Real(), +x: Sh.Shelf, +ds: Ctx.Defs(), +ones: Nm.Trie<One.One>, +p: Sp.Shelf.For<x, ds>, +fr: Sf.Fairs<sealed, ds, ks, real>, ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.try(n, ks, sealed, real, x, ones)):
  match n ks fr:
    case 1n+m Con{+k, +rest} +fr:
      +ks : Ctx.Names() = Con{k, rest}
      +y = V.Small.told(Q.Small.names(ks, real, x), ks, real, x)
      +miss = V.Told.miss(y, sealed, real, x)
      try_ok(m, V.Miss.ks(miss), sealed, V.Miss.real(miss), x, ds, V.Ones.told(y, ks, real, x, ones), p, Sf.next_fair(y, sealed, ks, real, x, ds, p, h => Sf.told_shows(Q.Small.names(ks, real, x), ks, real, x, ds, p, h), fr), one_ok(Q.Small.names(ks, real, x), x, ds, ks, real, ones, p, {==}, sealed, fr, ok))
    case 1n+m Nil{} _: ok
    case 0n _ _: ok

def group_ok(+ks: Ctx.Names(), +sealed: Bool, +x: Sh.Shelf, +ds: Ctx.Defs(), +ones: Nm.Trie<One.One>, +p: Sp.Shelf.For<x, ds>, hs: Ctx.Is(Sf.Kinds(sealed, ds, ks)), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.group(ks, sealed, x, ones)):
  +real = V.Real.types(V.Names.unread(ks, ones), x, V.Real.of(ks, x, ones, Nm.Trie.empty{}))
  try_ok(V.TRIES(), ks, sealed, V.Real.open(sealed, real, x), x, ds, ones, p, Sf.group_fair(sealed, ks, real, x, ds, p, hs), ok)

def small_ok(n: Nat, ks: Ctx.Names(), +sealed: Bool, +x: Sh.Shelf, +ds: Ctx.Defs(), +ones: Nm.Trie<One.One>, +p: Sp.Shelf.For<x, ds>, hs: Ctx.Is(Sf.Kinds(sealed, ds, ks)), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.small(n, ks, sealed, x, ones)):
  match n ks hs:
    case 1n+m Con{+k, +rest} +hs:
      +ks : Ctx.Names() = Con{k, rest}
      small_ok(m, V.Names.after(V.GROUP(), ks), sealed, x, ds, V.Ones.group(V.Names.first(V.GROUP(), ks), sealed, x, ones), p, Sf.after_kinds(sealed, V.GROUP(), ks, ds, hs), group_ok(V.Names.first(V.GROUP(), ks), sealed, x, ds, ones, p, Sf.first_kinds(sealed, V.GROUP(), ks, ds, hs), ok))
    case 1n+m Nil{} _: ok
    case 0n _ _: ok

def part_ok(+as: Ctx.Defs(), +sealed: Bool, +x: Sh.Shelf, +ds: Ctx.Defs(), +ones: Nm.Trie<One.One>, +p: Sp.Shelf.For<x, ds>, +js: Ctx.Names(), ea: {as == D.Defs.keep(ds, js) : Ctx.Defs()}, ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.part(as, sealed, x, ones)):
  +ks = V.Defs.part(as, sealed)
  small_ok(List.length(&2, Ctx.Name(), ks), ks, sealed, x, ds, ones, p, Sf.part_kinds(sealed, as, ds, js, ea), ok)
