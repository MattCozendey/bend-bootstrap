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
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# The 1s of small books
# =====================
#
# What the solver keeps after a small book (Ones.small of ../solver.bend) stands. The guess of the real bodies takes no
# part in this.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Real() -> Data:
  Nm.Trie<Bool>


def no_yes(-G: Type, -b: Bool, n: K.No(b), y: K.Yes(b)) -> G:
  K.ft(G, (%y : {_ == False{} : Bool}; n))

# How many defs have the name
# ---------------------------

def keep_step(b: Bool, c: Bool, +d: Bk.Def, -a: Defs(), -r: Defs(), +k: Name(), +ec: {Sd.Name.is_eq(L.Def.name(d), k) == c : Bool}, hc: K.Yes(c) -> K.Yes(b), ih: {Sl.Defs.count(a, k) == Sl.Defs.count(r, k) : Nat}) ->
  {Sl.Defs.count(D.Defs.keep.if(b, d, a), k) == Sl.Defs.count(Con{d, r}, k) : Nat}:
  match b c:
    case True{} _:
      Equal.cong(Nat, Nat, x => Sl.Defs.count.if(Sd.Name.is_eq(Sl.Def.name(d), k), x), Sl.Defs.count(a, k), Sl.Defs.count(r, k), ih)
    case False{} True{}:
      K.ff({Sl.Defs.count(a, k) == Sl.Defs.count(Con{d, r}, k) : Nat}, hc({==}))
    case False{} False{}:
      match d:
        case Bk.Def{+n, T, _, _}:
          %Equal.sym(Bool, Sd.Name.is_eq(n, k), b, ec) : {Sl.Defs.count(a, k) == Sl.Defs.count.if(_, Sl.Defs.count(r, k)) : Nat}
          ih

def count_keep(ds: Defs(), +ks: Names(), +k: Name(), +hk: K.Yes(Th.Names.has(ks, k))) -> {Sl.Defs.count(D.Defs.keep(ds, ks), k) == Sl.Defs.count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      keep_step(Th.Names.has(ks, n), Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, D.Defs.keep(r, ks), r, k, {==}, e => (%Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : K.Yes(Th.Names.has(ks, _)); hk), count_keep(r, ks, k, hk))

def count_small(ds: Defs(), +real: Real(), +plain: Bool, +k: Name()) -> {Sl.Defs.count(Q.Defs.small(ds, real, plain), k) == Sl.Defs.count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      -t1 = Q.Defs.small(r, real, plain)
      By.bool(Bool.not(Y.Marks.has(n, real)), b => {Sl.Defs.count(Con{Sl.Def.headed(b, plain, n, T, v, o), t1}, k) == Sl.Defs.count(Con{Bk.Def{n, T, v, o}, r}, k) : Nat}, Equal.cong(Nat, Nat, x => Sl.Defs.count.if(Sd.Name.is_eq(n, k), x), Sl.Defs.count(t1, k), Sl.Defs.count(r, k), count_small(r, real, plain, k)), Equal.cong(Nat, Nat, x => Sl.Defs.count.if(Sd.Name.is_eq(n, k), x), Sl.Defs.count(t1, k), Sl.Defs.count(r, k), count_small(r, real, plain, k)))

def len_count(ds: Defs(), +k: Name()) -> {List.length(&2, Bk.Def, D.Defs.keep(ds, [k])) == Sl.Defs.count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      +t2 = Sd.Name.is_eq(n, k)
      -t1 = List.length(&2, Bk.Def, D.Defs.keep(r, [k]))
      {\{True: \{True: e3 => (%len_count(r, k) : {1n+t1 == 1n+_ : Nat}; {==}); \{False: e3 => K.ft({1n+t1 == Sl.Defs.count(r, k) : Nat}, e3); \{}}}; \{False: \{False: e3 => len_count(r, k); \{True: e3 => K.ff({t1 == 1n+Sl.Defs.count(r, k) : Nat}, e3); \{}}}; \{}}} : @b3: Bool -> @c2: Bool -> @e3: {b3 == c2 : Bool} -> {List.length(&2, Bk.Def, D.Defs.keep.if(b3, Bk.Def{n, T, v, o}, D.Defs.keep(r, [k]))) == Te.if.count(c2, r, k) : Nat}}(Th.Names.has([k], n), t2, By.bool(Sd.Name.is_eq(k, n), b2 => @e2: {b2 == t2 : Bool} -> {Bool.or(b2, False{}) == t2 : Bool}, e2 => e2, e2 => e2)(By.bool.of(Sd.Name.is_eq(k, n), b => {b == t2 : Bool}, e => (%Np.name.eq(k, n, e) : {True{} == Sd.Name.is_eq(_, k) : Bool}; Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k))), e => Equal.sym(Bool, t2, False{}, Np.name.sym(k, n, e)))))

# Where the def is
# ----------------

type There<-ds: Defs(), -k: Name()> is Data:
  There{j: Nat, at: {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>}}

def there(ds: Defs(), +k: Name(), h: K.Yes(Nat.is_lt(0n, Sl.Defs.count(ds, k)))) -> There<ds, k>:
  match ds:
    case Nil{}:
      K.ff(There<ds, k>, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      By.bool.of(Sd.Name.is_eq(n, k), b => @h2: K.Yes(Nat.is_lt(0n, Te.if.count(b, r, k))) -> There<Con{Bk.Def{n, T, v, o}, r}, k>, +eb => h2 => There{0n, (%Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, eb) : {Lv.Book.index.if(_, Lv.Book.index(r, k)) == Some{0n} : Maybe<&2, Nat>}; {==})}, eb => h2 => {\{There: +j => at => There{1n+j, (%Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, eb) : {Lv.Book.index.if(_, Lv.Book.index(r, k)) == Some{1n+j} : Maybe<&2, Nat>}; %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(r, k), Some{j}, at) : {Lv.Book.index.if(False{}, _) == Some{1n+j} : Maybe<&2, Nat>}; {==})}; \{}} : @x2: There<r, k> -> There<Con{Bk.Def{n, T, v, o}, r}, k>}(there(r, k, h2)))(h)

def get_lt(ds: Defs(), j: Nat, -d: Bk.Def, h: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}) -> K.Yes(Nat.is_lt(j, List.length(&2, Bk.Def, ds))):
  match ds j:
    case Nil{} j:
      K.none.some(Bk.Def, K.Yes(Nat.is_lt(j, 0n)), d, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, r} 1n+i:
      get_lt(r, i, d, h)

def whys_marked(why: Rc.Whys(), +k: Name(), h: K.Yes(Ru.Whys.has(why, k))) -> K.Yes(Y.Marks.has(k, V.Whys.marks(why))):
  match why:
    case Nil{}:
      K.ff(K.Yes(Y.Marks.has(k, Nm.Trie.empty{})), h)
    case Con{V.Why{_, +n, _}, +rest}:
      +t1 = V.Whys.marks(rest)
      By.bool.of(Sd.Name.is_eq(n, k), b => @h2: K.Yes(Bool.or(b, Ru.Whys.has(rest, k))) -> K.Yes(Y.Marks.has(k, Y.Marks.put(n, t1))), e => h2 => (%Equal.sym(Bool, Y.Marks.has(k, Y.Marks.put(n, t1)), Bool.or(Sd.Name.is_eq(n, k), Y.Marks.has(k, t1)), Lf.put_is(n, t1, k)) : K.Yes(_); %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, e) : K.Yes(Bool.or(_, Y.Marks.has(k, t1))); {==}), e => h2 => Lf.in_put(n, t1, k, whys_marked(rest, k, h2)))(h)

# what is left out is not in s
def out_not(js: Names(), +s: Real(), +k: Name(), h: K.Yes(Th.Names.has(V.Names.out(js, s), k))) -> K.No(Y.Marks.has(k, s)):
  match js:
    case Nil{}:
      K.ff(K.No(Y.Marks.has(k, s)), h)
    case Con{+j, +rest}:
      By.bool.of(Y.Marks.has(j, s), b => @h3: K.Yes(Th.Names.has(V.Names.left.if(b, j, V.Names.out(rest, s)), k)) -> K.No(Y.Marks.has(k, s)), +eb => h3 => out_not(rest, s, k, h3), eb => h3 => By.bool.of(Sd.Name.is_eq(j, k), b2 => @h2: K.Yes(Bool.or(b2, Th.Names.has(V.Names.out(rest, s), k))) -> K.No(Y.Marks.has(k, s)), eb2 => h2 => (%Np.name.eq(j, k, eb2) : K.No(Y.Marks.has(_, s)); eb), eb2 => h2 => out_not(rest, s, k, h2))(h3))(h)

def at_name(-S: Defs(), -j: Nat, +k: Name(), -a: Bk.Def, x: Sp.Def.At<S, j, k>, get: {List.get(&2, Bk.Def, S, j) == Some{a} : Maybe<&2, Bk.Def>}) -> {L.Def.name(a) == k : Name()}:
  match x:
    case Sp.Def.At{d, g, nm}:
      %nm : {L.Def.name(a) == _ : Name()}
      %g : {Rc.name_of(Some{a}) == Rc.name_of(_) : Name()}
      %Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, S, j), Some{a}, get) : {Rc.name_of(Some{a}) == Rc.name_of(_) : Name()}
      {==}

# The run of the small book of the names js, for the defs asked
type Try<-x: Sh.Shelf, -ds: Defs(), -asked: Names(), -real: Real(), -js: Names(), -why: Rc.Whys()> is Data:
  Try{
    p: Sp.Shelf.For<x, ds>, ek: {Q.Small.names(asked, real, x) == Some{js} : Maybe<&2, Names()>}, all: O.In(asked, js),
    ec: Ru.AllJudged(Q.Small.book(js, real, x), V.Marks.of(V.Names.out(js, V.Marks.of(asked))), why, List.length(&2, Bk.Def, Q.Small.book(js, real, x))),
    sealed: Bool, fr: Sf.Fairs<sealed, ds, asked, real>}

def take_if(a: Bool, b: Bool, +x: Sh.Shelf, +ds: Defs(), +asked: Names(), +real: Real(), +js: Names(), +why: Rc.Whys(), +k: Name(), +ones: Nm.Trie<One.One>, t: Try<x, ds, asked, real, js, why>, hk: K.Yes(Th.Names.has(asked, k)),
  ea: {Y.Marks.has(k, V.Whys.marks(why)) == a : Bool}, eb: {V.Defs.is_one(Q.Shelf.names(x, [k])) == b : Bool}, +ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.One.take(Bool.and(Bool.not(a), b), k, real, x, ones)):
  match a b:
    case False{} True{}:
      -t7 = List.length(&2, Bk.Def, D.Defs.keep(ds, [k]))
      +t6 = Q.Small.book(js, real, x)
      +t1 = V.Marks.of(asked)
      {\{None: _ => ej2 => ok; \{Some: +ks => (+t5 = Q.Small.marks(ks, real); \{Try: +p => ek => all => ec => sealed => fr => ej2 => (+c = Equal.trans(Nat, Sl.Defs.count(ds, k), t7, 1n, Equal.sym(Nat, t7, Sl.Defs.count(ds, k), len_count(ds, k)), {\{Nil: h2 => K.ff({0n == 1n : Nat}, h2); \{Con: _ => \{Nil: h2 => {==}; \{Con: _ => b2 => h2 => K.ff({1n+(1n+List.length(&2, Bk.Def, b2)) == 1n : Nat}, h2); \{}}}; \{}}} : @ds2: Defs() -> @h2: K.Yes(V.Defs.is_one(ds2)) -> {List.length(&2, Bk.Def, ds2) == 1n : Nat}}(D.Defs.keep(ds, [k]), (%Sb.taken(x, ds, p, [k]) : K.Yes(V.Defs.is_one(_)); eb))); +hk2 = hk; Op.set_ok(ones, ds, k, Some{One.One.stand(Nm.Trie.get(One.One, k, ones), t5)}, Op.stand_ok(Nm.Trie.get(One.One, k, ones), ds, k, t5, Ok.get_ok(ones, ds, k, ok), {\{There: +j => +at => (+S = t6; +a3 : Sp.Def.At<S, j, k> = Sb.index_at(S, j, k, at); Sb.law_own()(x, ds, p, asked, real, js, ek, k, ks, ej2, j, {\{Ru.Judged.one: f => f; \{Ru.Judged.held: a2 => get => h => (+o2 = V.Names.out(js, t1); no_yes(L.Found<S, j>, Y.Marks.has(k, t1), out_not(js, t1, k, (%Ck.marks(o2, k) : K.Yes(_); (%at_name(S, j, k, a2, a3, get) : K.Yes(Y.Marks.has(_, V.Marks.of(o2))); h))), (%Equal.sym(Bool, Y.Marks.has(k, t1), Th.Names.has(asked, k), Ck.marks(asked, k)) : K.Yes(_); hk2))); \{Ru.Judged.no: a2 => get => h => no_yes(L.Found<S, j>, Y.Marks.has(k, V.Whys.marks(why)), ea, whys_marked(why, k, (%at_name(S, j, k, a2, a3, get) : K.Yes(Ru.Whys.has(why, _)); h))); \{}}}} : @x2: Ru.Judged<S, V.Marks.of(V.Names.out(js, t1)), why, j> -> L.Found<S, j>}(Rc.judged_at(List.length(&2, Bk.Def, S), S, V.Marks.of(V.Names.out(js, t1)), why, ec, j, {\{Sp.Def.At: d => g => _ => get_lt(S, j, d, g); \{}} : @x3: Sp.Def.At<S, j, k> -> K.Yes(Nat.is_lt(j, List.length(&2, Bk.Def, S)))}(a3))), at, c, Sf.fair_of(sealed, ds, asked, real, k, hk2, fr))); \{}} : @t2: There<t6, k> -> Sp.Stood<ds, k, t5>}((+ns = D.Defs.keep(ds, js); +S = t6; +o = Q.Defs.is_open(ns, real); -t4 = Q.Defs.small(ns, real, o); there(S, k, (%Equal.sym(Defs(), S, Q.Defs.made(ns, real), Sb.book_is(x, ds, p, js, real)) : K.Yes(Nat.is_lt(0n, Sl.Defs.count(_, k))); %Equal.sym(Nat, Sl.Defs.count(t4, k), 1n, (%c : {Sl.Defs.count(t4, k) == _ : Nat}; %count_keep(ds, js, k, O.has_in(asked, js, k, all, hk2)) : {Sl.Defs.count(t4, k) == _ : Nat}; count_small(ns, real, o, k))) : K.Yes(Nat.is_lt(0n, _)); {==}))))), ok)); \{}}); \{}}} : @m2: Maybe<&2, Names()> -> @t3: Try<x, ds, asked, real, js, why> -> @ej2: {Q.Small.names([k], real, x) == m2 : Maybe<&2, Names()>} -> Sp.Ones.Ok(ds, V.One.keep(m2, k, real, ones))}(Q.Small.names([k], real, x), t, {==})
    case False{} False{}:
      ok
    case True{} _:
      ok

def take_ok(ks: Names(), +x: Sh.Shelf, +ds: Defs(), +asked: Names(), +real: Real(), +js: Names(), +why: Rc.Whys(), +ones: Nm.Trie<One.One>, +t: Try<x, ds, asked, real, js, why>, h: O.In(ks, asked), ok: Sp.Ones.Ok(ds, ones)) ->
  Sp.Ones.Ok(ds, V.Ones.take(ks, V.Whys.marks(why), real, x, ones)):
  match ks:
    case Nil{}:
      ok
    case Con{+k, +rest}:
      +h = h
      take_if(Y.Marks.has(k, V.Whys.marks(why)), V.Defs.is_one(Q.Shelf.names(x, [k])), x, ds, asked, real, js, why, k, V.Ones.take(rest, V.Whys.marks(why), real, x, ones), t, K.and.l(Th.Names.has(asked, k), Th.Names.within(rest, asked), h), {==}, {==},
        take_ok(rest, x, ds, asked, real, js, why, ones, t, K.and.r(Th.Names.has(asked, k), Th.Names.within(rest, asked), h), ok))

# What was read takes no part in the letters
# ------------------------------------------

def Bytes() -> Data:
  List<&2, Word(8n)>

def Ran.bs(x: V.Ran) -> Bytes():
  match x:
    case V.Ran{bs, _}:
      bs

def Told.h(x: V.Told) -> V.Heard:
  match x:
    case V.Told{h, _}:
      h

# the letters of x are bs
type Tells<-x: V.Ran, -bs: Bytes()> is Data:
  Tells{shown: List<&2, V.Shown>, e: {x == V.Ran{bs, shown} : V.Ran}}

def put_bs(b: Maybe<&2, Word(8n)>, -x: V.Ran, -bs: Bytes(), t: Tells<x, bs>) -> Tells<V.Ran.put(b, x), V.Letters.put(b, bs)>:
  match b t:
    case Some{+b} Tells{+shown, e}:
      Tells{shown, (%Equal.sym(V.Ran, x, V.Ran{bs, shown}, e) : {V.Ran.put(Some{b}, _) == V.Ran{Con{b, bs}, shown} : V.Ran}; {==})}
    case None{} Tells{+shown, e}:
      Tells{shown, (%Equal.sym(V.Ran, x, V.Ran{bs, shown}, e) : {V.Ran.put(b, _) == V.Ran{Nil{}, shown} : V.Ran}; {==})}

def each_bs(ds: Defs(), +small: Bool, +all: Defs(), +old: Real(), +skip: Real(), +j: U32, c: C.Core) -> Tells<V.Ran.each(ds, small, all, old, skip, j, c), V.Core.each(ds, old, j, c)>:
  match ds:
    case Nil{}:
      Tells{V.Core.shown(all, Bool.pick(Real(), small, old, skip), V.Tells.of(small, all), 0, c), {==}}
    case Con{+d, +rest}:
      +k = L.Def.name(d)
      {\{Tuple: +b => c2 => put_bs(b, V.Ran.each(rest, small, all, old, V.Skip.put(b, k, skip), U32.add(j, 1), c2), V.Core.each(rest, old, U32.add(j, 1), c2), each_bs(rest, small, all, old, V.Skip.put(b, k, skip), U32.add(j, 1), c2)); \{}} : @r2: Maybe<&2, Word(8n)> & C.Core -> Tells<V.Ran.next(r2, k, skip, s => c => V.Ran.each(rest, small, all, old, s, U32.add(j, 1), c)), V.Letters.next(r2, c => V.Core.each(rest, old, U32.add(j, 1), c))>}(V.Core.next(Y.Marks.has(k, old), j, c))

def tells_bs(-x: V.Ran, -bs: Bytes(), t: Tells<x, bs>) -> {Ran.bs(x) == bs : Bytes()}:
  match t:
    case Tells{shown, e}:
      %e : {Ran.bs(x) == Ran.bs(_) : Bytes()}
      {==}

def part_told(+small: Bool, +n: Sl.Sizes, +ds: Defs(), +old: V.Part) -> {Told.h(V.Told.ran(V.Part.ran(small, n, ds, old), ds)) == V.Part.heard(n, ds, old) : V.Heard}:
  %{\{V.Part: \{Nil: +w2911 => tells_bs(V.Part.ran(small, n, ds, V.Part{Nil{}, w2911}), V.Part.letters(n, ds, V.Part{Nil{}, w2911}), {\{C.Reply: bs => c => (+more = V.Bytes.drop(12n, bs); Tells{V.Core.shown(ds, Bool.pick(Real(), small, Nm.Trie.empty{}, V.Skip.of(ds, more, Nm.Trie.empty{})), V.Tells.of(small, ds), 0, c), {==}}); \{}} : @r2: C.Reply -> Tells<V.Ran.all(r2, small, ds), V.Bytes.drop(12n, L.Reply.bytes(r2))>}(C.Core.run(L.Command.ask(0, V.Defs.count(ds)), V.Core.book(n, ds, C.Core.first())))); \{Con: +k => +ks => +s => tells_bs(V.Part.ran(small, n, ds, V.Part{Con{k, ks}, s}), V.Part.letters(n, ds, V.Part{Con{k, ks}, s}), each_bs(ds, small, ds, s, s, 0, V.Core.book(n, ds, C.Core.first()))); \{}}}; \{}} : @old2: V.Part -> {Ran.bs(V.Part.ran(small, n, ds, old2)) == V.Part.letters(n, ds, old2) : Bytes()}}(old) : {Told.h(V.Told.ran(V.Part.ran(small, n, ds, old), ds)) == V.Heard.of(ds, _, 0n, Nil{}, True{}) : V.Heard}
  {\{V.Ran: _ => _ => {==}; \{}} : @x2: V.Ran -> {Told.h(V.Told.ran(x2, ds)) == V.Heard.of(ds, Ran.bs(x2), 0n, Nil{}, True{}) : V.Heard}}(V.Part.ran(small, n, ds, old))

def job_told(j: V.Job, +x: Sh.Shelf) -> {Told.h(V.Job.told(j, x)) == V.Job.heard(j, x) : V.Heard}:
  match j:
    case V.Job{_, +p, +old, +step, _, _}:
      By.bool(Y.Names.in(V.Part.ks(p), V.Part.s(old)), all => {Told.h(V.Job.told.if(all, p, old, step, x)) == V.Job.heard.if(all, p, old, step, x) : V.Heard}, {==}, (+part = V.Part.book(p, x); part_told(False{}, V.Sizes.of(step, part), part, old)))

# All small books
# ---------------

def reads_ok(xs: List<&2, V.Shown>, +ones: Nm.Trie<One.One>, -ds: Defs(), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.read(xs, ones)):
  match xs:
    case Nil{}:
      ok
    case Con{V.Shown{False{}, _, _}, rest}:
      reads_ok(rest, ones, ds, ok)
    case Con{V.Shown{True{}, +k, +ks}, rest}:
      +ok = ok
      reads_ok(rest, One.Ones.read(ones, k, ks), ds, Op.set_ok(ones, ds, k, Some{One.One.read(Nm.Trie.get(One.One, k, ones), ks)}, {\{None: x2 => Unit{}; \{Some: \{One.One: _ => _ => \{True: x2 => x2; \{False: x2 => Unit{}; \{}}}; \{One.One.kept: x2 => x2; \{}}}; \{}}} : @o2: Maybe<&2, One.One> -> @x2: Sp.One.Ok(ds, k, o2) -> Sp.One.Ok(ds, k, Some{One.One.read(o2, ks)})}(Nm.Trie.get(One.One, k, ones), Ok.get_ok(ones, ds, k, ok)), ok))

def heard_ok(h: V.Heard, +x: Sh.Shelf, +ds: Defs(), +asked: Names(), +real: Real(), +js: Names(), +ones: Nm.Trie<One.One>, p: Sp.Shelf.For<x, ds>, ek: {Q.Small.names(asked, real, x) == Some{js} : Maybe<&2, Names()>}, all: O.In(asked, js), +sealed: Bool, fr: Sf.Fairs<sealed, ds, asked, real>,
  o: Ru.Heard.Ok(Q.Small.book(js, real, x), V.Marks.of(V.Names.out(js, V.Marks.of(asked))), h), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.heard(h, asked, real, x, ones)):
  match h o:
    case V.Heard{+why, True{}} Ru.Heard.Of{_, ec}:
      take_ok(asked, x, ds, asked, real, js, why, ones, Try{p, ek, all, ec, sealed, fr}, O.in_self(asked), ok)
    case V.Heard{_, False{}} _:
      ok

def told_ok(y: V.Told, +x: Sh.Shelf, +ds: Defs(), +asked: Names(), +real: Real(), +js: Names(), +ones: Nm.Trie<One.One>, p: Sp.Shelf.For<x, ds>, ek: {Q.Small.names(asked, real, x) == Some{js} : Maybe<&2, Names()>}, all: O.In(asked, js), +sealed: Bool, fr: Sf.Fairs<sealed, ds, asked, real>,
  o: Ru.Heard.Ok(Q.Small.book(js, real, x), V.Marks.of(V.Names.out(js, V.Marks.of(asked))), Told.h(y)), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.told(y, asked, real, x, ones)):
  match y:
    case V.Told{+h, shown}:
      reads_ok(shown, V.Ones.heard(h, asked, real, x, ones), ds, heard_ok(h, x, ds, asked, real, js, ones, p, ek, all, sealed, fr, o, ok))

def fact_all(-l: Names(), -ds: Defs(), -real: Real(), -js: Names(), f: Sb.Fact<l, ds, real, js>) -> O.In(l, js):
  match f:
    case Sb.Fact{_, all}:
      all

def one_ok(m: Maybe<&2, Names()>, +x: Sh.Shelf, +ds: Defs(), +asked: Names(), +real: Real(), +ones: Nm.Trie<One.One>, +p: Sp.Shelf.For<x, ds>, ek: {Q.Small.names(asked, real, x) == m : Maybe<&2, Names()>}, +sealed: Bool, fr: Sf.Fairs<sealed, ds, asked, real>, ok: Sp.Ones.Ok(ds, ones)) ->
  Sp.Ones.Ok(ds, V.Ones.told(V.Small.told(m, asked, real, x), asked, real, x, ones)):
  match m:
    case None{}:
      ok
    case Some{+js}:
      +ek = ek
      +S = Q.Small.book(js, real, x)
      +n = V.Small.sizes(S)
      +o = V.Part.of(V.Names.out(js, V.Marks.of(asked)))
      +t1 = V.Told.ran(V.Part.ran(True{}, n, S, o), S)
      told_ok(t1, x, ds, asked, real, js, ones, p, ek, fact_all(asked, ds, real, js, Sb.names_fact(x, ds, p, asked, real, js, ek)), sealed, fr,
        (%Equal.sym(V.Heard, Told.h(t1), V.Part.heard(n, S, o), part_told(True{}, n, S, o)) : Ru.Heard.Ok(S, V.Marks.of(V.Names.out(js, V.Marks.of(asked))), _); Ru.part_heard(n, S, o, Wh.whole_read(n, S))), ok)

def try_ok(n: Nat, ks: Names(), +sealed: Bool, +real: Real(), +x: Sh.Shelf, +ds: Defs(), +ones: Nm.Trie<One.One>, +p: Sp.Shelf.For<x, ds>, +fr: Sf.Fairs<sealed, ds, ks, real>, ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.try(n, ks, sealed, real, x, ones)):
  match n ks fr:
    case 1n+m Con{+k, +rest} +fr:
      +ks : Names() = ks
      +t1 = Q.Small.names(ks, real, x)
      +y = V.Small.told(t1, ks, real, x)
      +miss = V.Told.miss(y, sealed, real, x)
      try_ok(m, V.Miss.ks(miss), sealed, V.Miss.real(miss), x, ds, V.Ones.told(y, ks, real, x, ones), p, Sf.next_fair(y, sealed, ks, real, x, ds, p, h => Sf.told_shows(t1, ks, real, x, ds, p, h), fr),
        one_ok(t1, x, ds, ks, real, ones, p, {==}, sealed, fr, ok))
    case 1n+m Nil{} _:
      ok
    case 0n _ _:
      ok

def small_ok(n: Nat, ks: Names(), +sealed: Bool, +x: Sh.Shelf, +ds: Defs(), +ones: Nm.Trie<One.One>, +p: Sp.Shelf.For<x, ds>, hs: K.Yes(Sf.Kinds(sealed, ds, ks)), ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.small(n, ks, sealed, x, ones)):
  match n ks hs:
    case 1n+m Con{+k, +rest} +hs:
      +ks : Names() = ks
      +t1 = V.Names.first(V.GROUP(), ks)
      small_ok(m, V.Names.after(V.GROUP(), ks), sealed, x, ds, V.Ones.group(t1, sealed, x, ones), p, Sf.after_kinds(sealed, V.GROUP(), ks, ds, hs),
        (+real = V.Real.types(V.Names.unread(t1, ones), x, V.Real.of(t1, x, ones, Nm.Trie.empty{})); try_ok(V.TRIES(), t1, sealed, V.Real.open(sealed, real, x), x, ds, ones, p, Sf.group_fair(sealed, t1, real, x, ds, p, Sf.first_kinds(sealed, V.GROUP(), ks, ds, hs)), ok)))
    case 1n+m Nil{} _:
      ok
    case 0n _ _:
      ok

def part_ok(+as: Defs(), +sealed: Bool, +x: Sh.Shelf, +ds: Defs(), +ones: Nm.Trie<One.One>, +p: Sp.Shelf.For<x, ds>, +js: Names(), ea: {as == D.Defs.keep(ds, js) : Defs()}, ok: Sp.Ones.Ok(ds, ones)) -> Sp.Ones.Ok(ds, V.Ones.part(as, sealed, x, ones)):
  +ks = V.Defs.part(as, sealed)
  small_ok(List.length(&2, Name(), ks), ks, sealed, x, ds, ones, p, Sf.part_kinds(sealed, as, ds, js, ea), ok)
