import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../../spec.bend as D
import ../impl.bend as C
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../ones.bend as O
import ../rest.bend as Y
import ./solver_check.bend as Ck
import ./solver_whole.bend as Wh
import ./solver_shelf.bend as Sf
import ./after.bend as Af
import ./solver_letters.bend as Lt
import ./top_law.bend as Tl
import ./solver_named.bend as Nd
import ./ones_put.bend as Op
import ./solver_run.bend as R
import ./names_once.bend as No
import ./part_known.bend as Pk
import ./sealed.bend as Se
import ./solver_closed.bend as Cl
import ./run_clear.bend as Rc
import ./solver_part.bend as Pt
import ./solver_out.bend as Ou
import ./solver_reach.bend as Re
import ../../../Theory/proofs/weak_good.bend as Wg
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/swaps.bend as Sw
import ./refs.bend as Rf
import ../../../Shared/proofs/double.bend as Do
import ../../../Shared/proofs/u32.bend as U3
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te
import ../../../Compiler/Spirv/Link/proofs/terms.bend as Te2

# The core that stays
# ===================

def Defs() -> Data:
  List<&2, Bk.Def>

def Bytes() -> Data:
  List<&2, Word(8n)>


# The core that stays has the book
# --------------------------------

# the core c got the book ds, and after that it was only asked
type After<-ds: Defs(), -c: C.Core> is Data:
  After{cs: List<&2, Bytes()>, read: Af.Reads(ds, cs), ec: Af.Is.after(c, cs)}

def after_stay(-c: C.Core, -at: Nm.Trie<U32>, -ds: Defs(), a: After<ds, c>, ea: {at == V.At.of(ds, 0) : Nm.Trie<U32>}) -> Sp.Stay.Ok(V.Stay.kept{c, at}, ds):
  match a:
    case After{cs, read, ec}:
      Tuple{cs, Tuple{read, Tuple{ec, ea}}}

def keep_nil(ds: Defs()) -> {D.Defs.keep(ds, Nil{}) == Nil{} : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, _, _}, +rest}:
      keep_nil(rest)

# The index of a name
# -------------------

# each index of the book ds is one that a command can name
def Fit(ds: Defs()) -> Data:
  K.Yes(V.Index.fits(List.length(&2, Bk.Def, ds)))

def index_back(+n: Nat, h: K.Yes(V.Index.fits(n))) -> K.Yes(Nu.fits(32n, n)):
  +e0 : {U32.add(0, U32.from_nat(n)) == U32.from_nat(n) : U32} = Lt.add_none(U32.from_nat(n))
  %Equal.sym(Nat, n, U32.to_nat(U32.from_nat(n)), K.eq.nat(n, U32.to_nat(U32.from_nat(n)), (%e0 : K.Yes(Nat.is_eq(n, U32.to_nat(_))); h))) : K.Yes(Nu.fits(32n, _))
  Do.fits.u32(U32.from_nat(n))

def fit_at(+ds: Defs(), +n: Nat, -d: Bk.Def, get: {List.get(&2, Bk.Def, ds, n) == Some{d} : Maybe<&2, Bk.Def>}, f: Fit(ds)) -> K.Yes(V.Index.fits(n)):
  +l = List.length(&2, Bk.Def, ds)
  Lt.index_fits(n, Nu.fits.le(32n, n, l, K.lt.weak(n, l, K.get.lt(Bk.Def, ds, n, d, get)), index_back(l, f)))

# the index m of the name k, in a trie of the defs ds from the index j on
type At.Of<-ds: Defs(), -k: Bytes(), -m: U32, -j: Nat> is Data:
  At.Of{n: Nat, at: Sp.Def.At<ds, n, k>, e: {m == U32.from_nat(Nat.add(n, j)) : U32}}

def at_next(+d: Bk.Def, -rest: Defs(), -k: Bytes(), -m: U32, +j: Nat, x: At.Of<rest, k, m, 1n+j>) -> At.Of<Con{d, rest}, k, m, j>:
  match x:
    case At.Of{+n, Sp.Def.At{e, get, name}, e2}:
      +es : {Nat.add(n, 1n+j) == 1n+Nat.add(n, j) : Nat} = K.add.succ(n, j)
      At.Of{1n+n, Sp.Def.At{e, get, name}, (%es : {m == U32.from_nat(_) : U32}; e2)}

def at_name(b: Bool, +k: Bytes(), +n: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +j: Nat, +m: U32, eb: {Sd.Name.is_eq(k, n) == b : Bool},
  h: {Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, V.At.of(rest, U32.add(U32.from_nat(j), 1)))) == Some{m} : Maybe<&2, U32>},
  go: {Nm.Trie.get(U32, k, V.At.of(rest, U32.from_nat(1n+j))) == Some{m} : Maybe<&2, U32>} -> At.Of<rest, k, m, 1n+j>) -> At.Of<Con{Bk.Def{n, T, v, o}, rest}, k, m, j>:
  match b:
    case True{}:
      +ek : {k == n : Bytes()} = Np.name.eq(k, n, eb)
      +t = V.At.of(rest, U32.add(U32.from_nat(j), 1))
      -t1 = Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)
      -t2 = Nm.Trie.get(U32, n, t1)
      +h2 : {t2 == Some{m} : Maybe<&2, U32>} = (%ek : {Nm.Trie.get(U32, _, t1) == Some{m} : Maybe<&2, U32>}; h)
      +e = Equal.trans(Maybe<&2, U32>, Some{U32.from_nat(j)}, t2, Some{m}, Equal.sym(Maybe<&2, U32>, t2, Some{U32.from_nat(j)}, Np.get.same(U32, n, Some{U32.from_nat(j)}, t)), h2)
      At.Of{0n, Sp.Def.At{Bk.Def{n, T, v, o}, {==}, Equal.sym(Bytes(), k, n, ek)}, Equal.sym(U32, U32.from_nat(j), m, Equal.cong(Maybe<&2, U32>, U32, x => By.maybe(U32, x, m2 => U32, U32.from_nat(j), x2 => x2), Some{U32.from_nat(j)}, Some{m}, e))}
    case False{}:
      +t = V.At.of(rest, U32.add(U32.from_nat(j), 1))
      -t3 = Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t))
      +h2 = Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, k, t), t3, Some{m}, Equal.sym(Maybe<&2, U32>, t3, Nm.Trie.get(U32, k, t), Np.get.other(U32, k, n, Some{U32.from_nat(j)}, t, eb)), h)
      +e1 : {U32.add(U32.from_nat(j), 1) == U32.inc(U32.from_nat(j)) : U32} = U3.add.one(U32.from_nat(j))
      at_next(Bk.Def{n, T, v, o}, rest, k, m, j, go((%e1 : {Nm.Trie.get(U32, k, V.At.of(rest, _)) == Some{m} : Maybe<&2, U32>}; h2)))

def at_of(ds: Defs(), +j: Nat, +k: Bytes(), +m: U32, h: {Nm.Trie.get(U32, k, V.At.of(ds, U32.from_nat(j))) == Some{m} : Maybe<&2, U32>}) -> At.Of<ds, k, m, j>:
  match ds:
    case Nil{}:
      K.ff(At.Of<ds, k, m, j>, (%h : {Maybe.is_some(&2, U32, None{}) == Maybe.is_some(&2, U32, _) : Bool}; {==}))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      at_name(Sd.Name.is_eq(k, n), k, n, T, v, o, rest, j, m, {==}, h, h2 => at_of(rest, 1n+j, k, m, h2))

# A def asked in the core that stays
# ----------------------------------

def Letter() -> Data:
  Maybe<&2, Word(8n)>

# the letter b of the def k. known: the core accepted it before, so it was not asked
def Letter.Ok(known: Bool, -ds: Defs(), -k: Bytes(), b: Letter()) -> Data:
  match b:
    case None{}:
      Unit
    case Some{b}:
      Sp.Said.if(known, ds, k, b)

# r: the letter b that the core said of the def k, and the core c after it, which still has the book ds
type Next.Is<known: Bool, -ds: Defs(), -k: Bytes(), -r: Letter() & C.Core> is Type:
  Next.Is{b: Letter(), c: C.Core, e: {r == (b, c) : Letter() & C.Core}, said: Letter.Ok(known, ds, k, b), a: After<ds, c>}

def said(r: C.Reply, +ds: Defs(), +k: Bytes(), +m: U32, +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), x: At.Of<ds, k, m, 0n>, fit: Fit(ds),
  +er: {C.Core.run(L.Command.ask(m, 1), Te.after.first(cs)) == r : C.Reply}) -> Next.Is<False{}, ds, k, V.Reply.next(r)>:
  match r:
    case C.Reply{+bs, c2}:
      +a = L.Command.ask(m, 1)
      -t1 = C.Core.run(a, Te.after.first(cs))
      +ec : {L.Reply.core(t1) == c2 : C.Core} = Equal.cong(C.Reply, C.Core, r => L.Reply.core(r), t1, C.Reply{bs, c2}, er)
      Next.Is{L.Bytes.at(bs, 12n), c2, {==},
        {\{None: _ => said2 => Unit{}; \{Some: _ => \{At.Of: +n => \{Sp.Def.At: +d => +get => name => e => said2 => Sp.Said.At{n, Sp.Def.At{d, get, name}, Sl.Told{cs, m, 1, 0n, read, (%Equal.sym(U32, m, U32.from_nat(Nat.add(n, 0n)), e) : {n == U32.to_nat(U32.add(_, U32.from_nat(0n))) : Nat}; %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {n == U32.to_nat(U32.add(U32.from_nat(_), U32.from_nat(0n))) : Nat}; +ec : {U32.add(0, U32.from_nat(n)) == U32.add(U32.from_nat(n), 0) : U32} = U32.add_comm(0, U32.from_nat(n)); %ec : {n == U32.to_nat(_) : Nat}; K.eq.nat(n, U32.to_nat(U32.add(0, U32.from_nat(n))), fit_at(ds, n, d, get, fit))), said2}}; \{}}; \{}}; \{}}} : @b2: Letter() -> @x2: At.Of<ds, k, m, 0n> -> @said2: {L.Bytes.at(L.Reply.bytes(C.Core.run(L.Command.ask(m, 1), Te.after.first(cs))), 12n) == b2 : Letter()} -> Letter.Ok(False{}, ds, k, b2)}(L.Bytes.at(bs, 12n), x, Equal.cong(C.Reply, Letter(), r => L.Bytes.at(L.Reply.bytes(r), 12n), t1, C.Reply{bs, c2}, er)),
        After{List.append(&2, Bytes(), cs, [a]), Af.reads_snoc(ds, cs, m, 1, read),
          (%ec : Af.Is.after(_, List.append(&2, Bytes(), cs, [a]));
           Af.after_next(cs, a, Te.after.first(cs), {==}))}}

# the def k at the index m is asked
def asked(+ds: Defs(), +k: Bytes(), +m: U32, -c: C.Core, hm: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == Some{m} : Maybe<&2, U32>}, a: After<ds, c>, fit: Fit(ds)) ->
  Next.Is<False{}, ds, k, V.Reply.next(C.Core.run(L.Command.ask(m, 1), c))>:
  match a:
    case After{+cs, +read, ec}:
      %Equal.sym(C.Core, c, Te.after.first(cs), ec) : Next.Is<False{}, ds, k, V.Reply.next(C.Core.run(L.Command.ask(m, 1), _))>
      said(C.Core.run(L.Command.ask(m, 1), Te.after.first(cs)), ds, k, m, cs, read, at_of(ds, 0n, k, m, hm), fit, {==})

# All defs of a part
# ------------------

# A job of the core that stays
# ----------------------------

# the core that stays got the book ds, and at has the index of each of its names
type Kept.Is<-ds: Defs(), -c: C.Core, -at: Nm.Trie<U32>> is Data:
  Kept.Is{a: After<ds, c>, ea: {at == V.At.of(ds, 0) : Nm.Trie<U32>}}

def stay_kept(-c: C.Core, -at: Nm.Trie<U32>, -ds: Defs(), h: Sp.Stay.Ok(V.Stay.kept{c, at}, ds)) -> Kept.Is<ds, c, at>:
  match h:
    case Tuple{+cs, Tuple{read, Tuple{ec, ea}}}:
      Kept.Is{After{cs, read, ec}, ea}

def Kept.Is.ea(-ds: Defs(), -c: C.Core, -at: Nm.Trie<U32>, k: Kept.Is<ds, c, at>) -> {at == V.At.of(ds, 0) : Nm.Trie<U32>}:
  match k:
    case Kept.Is{_, ea}:
      ea

def fill_length(ds: Defs(), +open: List<&2, Bytes()>, +world: List<&2, Bk.Term>) -> {List.length(&2, Bk.Def, D.Defs.fill(ds, open, world)) == List.length(&2, Bk.Def, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, _, _}, +rest}:
      %fill_length(rest, open, world) : {1n+List.length(&2, Bk.Def, D.Defs.fill(rest, open, world)) == 1n+_ : Nat}
      {==}

# an instance that fits has fewer than 2^32 defs
def fits_fit(i: D.Instance, hf: Sp.Fits(i)) -> Fit(Sp.Stay.book(i)):
  match i:
    case D.Instance{+ds, +open}:
      +names = Sp.Names.marked(i)
      +t1 = V.Names.are_once(Sl.Defs.names(ds), names)
      +bad = V.Hints.bad(ds, names)
      +l = List.length(&2, Bk.Def, ds)
      +h = K.and.r(Bool.and(V.Hints.none(bad), V.Names.none(open)), Bool.and(t1, V.Index.fits(l)), hf)
      %Equal.sym(Nat, List.length(&2, Bk.Def, D.Defs.fill(ds, open, V.World.given(open, ds))), l, fill_length(ds, open, V.World.given(open, ds))) : K.Yes(V.Index.fits(_))
      K.and.r(t1, V.Index.fits(l), h)

def fill_given(+i: D.Instance, +t: V.Tried, ew: {V.Tried.world(t) == Te.given.open(i) : List<&2, Bk.Term>}) -> {D.Instance.fill(i, V.Tried.world(t)) == Sp.Stay.book(i) : Defs()}:
  %ew : {D.Instance.fill(i, V.Tried.world(t)) == D.Instance.fill(i, _) : Defs()}
  {==}

# The core that stays is there only when the instance fits
# --------------------------------------------------------

def Stay.Fits(+i: D.Instance, st: V.Stay) -> Data:
  Sp.Stay.Fits(i, st)

# r: the core that stays or a new one, st, which has a closed part of the book and is there only when the instance fits
type Or.Is<-i: D.Instance, -r: V.Stay> is Type:
  Or.Is{st: V.Stay, e: {r == st : V.Stay}, hs: Sp.Stay.Part<st, i>, sf: Stay.Fits(i, st)}

def or_is(fits: Unit -> Bool, st: V.Stay, +x: Sh.Shelf, ks: Unit -> List<&2, Bytes()>, +i: D.Instance, hx: K.Yes(fits(Unit{})) -> Sp.Stay.Part<V.Stay.of(V.Part.book(V.Names.part(ks(Unit{}), x), x)), i>,
  h: Sp.Stay.Part<st, i>, hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}, sf: Stay.Fits(i, st)) ->
  Or.Is<i, V.Stay.or(fits, st, x, ks)>:
  match st:
    case V.Stay.none{}:
      -t1 = V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)))
      {\{True: hx2 => hf2 => Or.Is{V.Stay.of(V.Part.book(V.Names.part(ks(Unit{}), x), x)), {==}, hx2({==}), Equal.sym(Bool, True{}, t1, hf2)}; \{False: hx2 => hf2 => Or.Is{V.Stay.none{}, {==}, Sp.Stay.Part{Nil{}, (%Equal.sym(Defs(), D.Defs.keep(Sp.Stay.book(i), Nil{}), Nil{}, keep_nil(Sp.Stay.book(i))) : K.Yes(Sl.Defs.within(_, Nil{})); {==}), Unit{}, Unit{}}, Unit{}}; \{}}} : @b2: Bool -> @hx2: (K.Yes(b2) -> Sp.Stay.Part<V.Stay.of(V.Part.book(V.Names.part(ks(Unit{}), x), x)), i>) -> @hf2: {b2 == t1 : Bool} -> Or.Is<i, V.Stay.new(b2, x, ks)>}(fits(Unit{}), hx, hf)
    case V.Stay.kept{_, +at}:
      Or.Is{st, {==}, h, sf}

# A book that fits
# ----------------

def Names() -> Data:
  List<&2, Bytes()>

def Bad() -> Data:
  Maybe<&2, V.Misnamed>

def no_bad(-A: Type, -m: V.Misnamed, h: {Some{m} == None{} : Bad()}) -> A:
  K.ff(A, Equal.cong(Bad(), Bool, x => Bool.not(Maybe.is_some(&2, V.Misnamed, x)), Some{m}, None{}, h))

# the term names only names of ks, and nothing was misnamed before it
def Clean(-t: Bk.Term, +ks: Names(), -rest: Bad()) -> Data:
  Sp.And<K.Yes(Sl.Term.within(t, ks)), {rest == None{} : Bad()}>

def both(wa: Bool, -wb: Bool, -m: Bad(), -rest: Bad(), x: Sp.And<K.Yes(wa), {m == None{} : Bad()}>, go: {m == None{} : Bad()} -> Sp.And<K.Yes(wb), {rest == None{} : Bad()}>) -> Sp.And<K.Yes(Bool.and(wa, wb)), {rest == None{} : Bad()}>:
  match x:
    case Sp.And{ha, em}:
      {\{Sp.And: hb => er => Sp.And{K.and.i(wa, wb, ha, hb), er}; \{}} : @y2: Sp.And<K.Yes(wb), {rest == None{} : Bad()}> -> Sp.And<K.Yes(Bool.and(wa, wb)), {rest == None{} : Bad()}>}(go(em))

# a term that names nothing misnamed names only defs of the book (bad_within.bend has the same, but it imports this file)
def cleans_one(+ks: Names(), +k: List<&2, Word(8n)>, +more: Names(), -rest: Bad(), hk: K.Yes(Th.Names.has(ks, k)), x: Sp.And<K.Yes(Rf.Test.all(Rf.Test.list{ks}, more)), {rest == None{} : Bad()}>) -> Sp.And<K.Yes(Rf.Test.all(Rf.Test.list{ks}, Con{k, more})), {rest == None{} : Bad()}>:
  match x:
    case Sp.And{a, b}:
      Sp.And{K.and.i(Th.Names.has(ks, k), Rf.Test.all(Rf.Test.list{ks}, more), hk, a), b}

def clean_term(+t: Bk.Term, +ks: Names(), -rest: Bad(), x: Sp.And<K.Yes(Rf.Test.all(Rf.Test.list{ks}, Sw.Term.refs(t, Nil{}))), {rest == None{} : Bad()}>) -> Clean(t, ks, rest):
  match x:
    case Sp.And{a, b}:
      Sp.And{Rf.head(t, Rf.Test.list{ks}, Nil{}, a), b}

def cleans(ns: Names(), +ks: Names(), +rest: Bad(), h: {Rf.Bads(ns, V.Names.of(ks), rest) == None{} : Bad()}) -> Sp.And<K.Yes(Rf.Test.all(Rf.Test.list{ks}, ns)), {rest == None{} : Bad()}>:
  match ns:
    case Nil{}:
      Sp.And{{==}, h}
    case Con{+k, +more}:
      -t1 = K.Yes(Rf.Test.all(Rf.Test.list{ks}, Con{k, more}))
      +mid = Rf.Bads(more, V.Names.of(ks), rest)
      {\{Some: \{False: em2 => h2 => cleans_one(ks, k, more, rest, (%Nd.named(ks, k) : {_ == True{} : Bool}; %em2 : {Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, V.Names.of(ks))) == Maybe.is_some(&2, Bool, _) : Bool}; {==}), cleans(more, ks, rest, h2));
        \{True: em2 => h2 => no_bad(Sp.And<t1, {rest == None{} : Bad()}>, V.Misnamed{True{}, k}, h2); \{}}}; \{None: em2 => h2 => no_bad(Sp.And<t1, {rest == None{} : Bad()}>, V.Misnamed{False{}, k}, h2); \{}}} : @m2: Maybe<&2, Bool> -> @em2: {Nm.Trie.get(Bool, k, V.Names.of(ks)) == m2 : Maybe<&2, Bool>} -> @h2: {V.Name.bad(m2, k, mid) == None{} : Bad()} -> Sp.And<t1, {rest == None{} : Bad()}>}(Nm.Trie.get(Bool, k, V.Names.of(ks)), {==}, h)

def term_clean(+t: Bk.Term, +ks: Names(), +rest: Bad(), h: {V.Term.bad(t, V.Names.of(ks), rest) == None{} : Bad()}) -> Clean(t, ks, rest):
  clean_term(t, ks, rest, cleans(Sw.Term.refs(t, Nil{}), ks, rest, (%Rf.bad_is(t, V.Names.of(ks), rest) : {_ == None{} : Bad()}; h)))

# a book with no misnamed name names only its own defs
def defs_clean(ds: Defs(), +ks: Names(), h: K.Yes(V.Hints.none(V.Hints.bad(ds, V.Names.of(ks))))) -> K.Yes(Sl.Defs.within(ds, ks)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, o}, +rest}:
      +t2 = V.Names.of(ks)
      -t1 = K.Yes(Sl.Defs.within(Con{Bk.Def{k, T, v, o}, rest}, ks))
      +n = t2
      {\{None: em2 => h2 => (+n2 = t2; +w = Te.and.within(T, ks, v); K.and.i(w, Sl.Defs.within(rest, ks), {\{Sp.And: ha => _ => ha; \{}} : @x2: Sp.And<K.Yes(w), {None{} == None{} : Bad()}> -> K.Yes(w)}(both(Sl.Term.within(T, ks), Sl.Term.within(v, ks), V.Term.bad(v, n2, None{}), None{}, term_clean(T, ks, V.Term.bad(v, n2, None{}), em2), e2 => term_clean(v, ks, None{}, e2))), defs_clean(rest, ks, h2))); \{Some: _ => em2 => h2 => K.ff(t1, h2); \{}}} : @m2: Bad() -> @em2: {V.Term.bad(T, t2, V.Term.bad(v, t2, None{})) == m2 : Bad()} -> @h2: K.Yes(V.Hints.none(V.Hint.cons(V.Hint.bad(m2, k), V.Hints.bad(rest, t2)))) -> t1}(V.Term.bad(T, n, V.Term.bad(v, n, None{})), {==}, h)

# an opaque def of the name k makes k opaque in the book
def opaque_at(ds: Defs(), +j: Nat, +k: Bytes(), -T: Bk.Term, -v: Bk.Term, +g: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, True{}}} : Maybe<&2, Bk.Def>}) -> K.Yes(Sl.Defs.is_opaque(ds, k)):
  match ds j:
    case Nil{} _:
      K.none.some(Bk.Def, K.Yes(False{}), Bk.Def{k, T, v, True{}}, g)
    case Con{Bk.Def{+n, T0, v0, +o}, +r} 0n:
      -t1 = Sl.Defs.is_opaque(r, k)
      +en : {n == k : Bytes()} = Equal.cong(Maybe<&2, Bk.Def>, Bytes(), m => {\{Some: \{Bk.Def: k2 => _ => _ => _ => k2; \{}}; \{None: Nil{}; \{}}} : @m2: Maybe<&2, Bk.Def> -> Bytes()}(m), Some{Bk.Def{n, T0, v0, o}}, Some{Bk.Def{k, T, v, True{}}}, g)
      +eo : K.Yes(o) = Equal.cong(Maybe<&2, Bk.Def>, Bool, m => {\{Some: \{Bk.Def: _ => _ => _ => o2 => o2; \{}}; \{None: False{}; \{}}} : @m3: Maybe<&2, Bk.Def> -> Bool}(m), Some{Bk.Def{n, T0, v0, o}}, Some{Bk.Def{k, T, v, True{}}}, g)
      %Equal.sym(Bool, o, True{}, eo) : K.Yes(Bool.or(Bool.and(Th.Names.has([k], n), _), t1))
      %Equal.sym(Bytes(), n, k, en) : K.Yes(Bool.or(Bool.and(Th.Names.has([k], _), True{}), t1))
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : K.Yes(Bool.or(Bool.and(Bool.or(_, False{}), True{}), t1))
      {==}
    case Con{Bk.Def{+n, T0, _, +o}, +r} 1n+p:
      Bo.or.r(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(r, k), opaque_at(r, p, k, T, v, g))

def kept_seal(o: Bool, +ds: Defs(), +j: Nat, +k: Bytes(), +T: Bk.Term, +v: Bk.Term, +X: Defs(), ex: {ds == X : Defs()}, g: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) ->
  Se.Seal<ds, j, X, X, Sl.Defs.is_opaque(X, k)>:
  match o:
    case True{}:
      Se.Seal.opaque{(%ex : K.Yes(Sl.Defs.is_opaque(_, k)); opaque_at(ds, j, k, T, v, g))}
    case False{}:
      Se.Seal.both{(%Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, j), Some{Bk.Def{k, T, v, o}}, g) : {Se.Got.flag(_) == o : Bool}; {==}), Pk.heads_refl(Se.Sealed(X))}

# the core that stays got the part of ds of the closed names ks, and said 1 of its def k
def kept_at(+i: D.Instance, +world: List<&2, Bk.Term>, +hf: Sp.Fits(i), +ks: List<&2, Bytes()>, +k: Bytes(), +b: Word(8n), sa: Sp.Said.At<Te.keep.fill(i, world, ks), k, b>, one: K.Yes(V.Byte.is_one(b)),
  closed: K.Yes(Sl.Defs.within(Te.keep.fill(i, world, ks), ks))) -> Sp.Kept.At<D.Instance.fill(i, world), k>:
  match sa:
    case Sp.Said.At{+n, Sp.Def.At{Bk.Def{+dk, +T, +v, +o}, +g, +nm}, told}:
      +ds = D.Instance.fill(i, world)
      +p = D.Defs.keep(ds, ks)
      +ek : {D.Defs.keep(p, ks) == p : Defs()} = Wg.keep_in(ds, ks, ks, Pb.within_self(ks))
      +g2 : {List.get(&2, Bk.Def, p, n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>} = (%nm : {List.get(&2, Bk.Def, p, n) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; g)
      +at : Sp.Def.At<p, n, k> = Sp.Def.At{Bk.Def{dk, T, v, o}, g, nm}
      +hp : K.Yes(Te.has.names(p, k)) = (%nm : K.Yes(Th.Names.has(Sl.Defs.names(p), _)); No.has_at(p, n, Bk.Def{dk, T, v, o}, g))
      Sp.Kept.At{p, n, ks, R.found_of(p, n, b, one, told), at, Ou.has_in(Sl.Defs.names(p), ks, k, Pt.keep_names(ds, ks), hp), ek,
        (%Equal.sym(Defs(), D.Defs.keep(p, ks), p, ek) : K.Yes(Sl.Defs.within(_, ks)); closed),
        No.once_count(ds, k, No.fill_once(i, world, hf), Ou.has_in(Sl.Defs.names(p), Sl.Defs.names(ds), k, Rc.names_in(ds, ks), hp)),
        (%Equal.sym(Defs(), D.Defs.keep(p, ks), p, ek) : Se.Seal<p, n, _, p, Sl.Defs.is_opaque(p, k)>; kept_seal(o, p, n, k, T, v, p, {==}, g2))}

def fill_nil(ds: Defs(), +w: List<&2, Bk.Term>) -> {D.Defs.fill(ds, Nil{}, w) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, v, o}, r}, D.Defs.fill(rest, Nil{}, w), rest, fill_nil(rest, w))

def fits_closed(i: D.Instance, +hf: Sp.Fits(i)) -> K.Yes(Sl.Defs.within(Sp.Stay.book(i), Sl.Defs.names(Sp.Stay.book(i)))):
  match i:
    case D.Instance{+ds, +open}:
      +names = Sp.Names.marked(i)
      +bad = V.Hints.bad(ds, names)
      +a = K.and.l(Bool.and(V.Hints.none(bad), V.Names.none(open)), Bool.and(V.Names.are_once(Sl.Defs.names(ds), names), V.Index.fits(List.length(&2, Bk.Def, ds))), hf)
      %Equal.sym(Defs(), Sp.Stay.book(i), ds, {\{D.Instance: +ds2 => +open3 => hf2 => (+names2 = Sp.Names.marked(D.Instance{ds2, open3}); +bad2 = V.Hints.bad(ds2, names2); +a2 = K.and.l(Bool.and(V.Hints.none(bad2), V.Names.none(open3)), Bool.and(V.Names.are_once(Sl.Defs.names(ds2), names2), V.Index.fits(List.length(&2, Bk.Def, ds2))), hf2); +eo = {\{Nil: h2 => {==}; \{Con: w3179 => w3180 => h2 => K.ff({Con{w3179, w3180} == Nil{} : Names()}, h2); \{}}} : @open2: Names() -> @h2: K.Yes(V.Names.none(open2)) -> {open2 == Nil{} : Names()}}(open3, K.and.r(V.Hints.none(bad2), V.Names.none(open3), a2)); %Equal.sym(Names(), open3, Nil{}, eo) : {D.Defs.fill(ds2, _, V.World.given(_, ds2)) == ds2 : Defs()}; fill_nil(ds2, Nil{})); \{}} : @i2: D.Instance -> @hf2: Sp.Fits(i2) -> {Sp.Stay.book(i2) == Sl.Instance.book(i2) : Defs()}}(i, hf)) : K.Yes(Sl.Defs.within(_, Sl.Defs.names(_)))
      defs_clean(ds, Sl.Defs.names(ds), K.and.l(V.Hints.none(bad), V.Names.none(open), a))

def within_keep(ds: Defs(), +ks: List<&2, Bytes()>, +ns: List<&2, Bytes()>, +w: K.Yes(Sl.Defs.within(ds, ns)), hc: K.Yes(Cl.Defs.closed(D.Defs.keep(ds, ks), V.Marks.of(ks), V.Names.of(ns)))) ->
  K.Yes(Te.within.keep(ds, ks)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      -t3 = Sl.Defs.within(rest, ns)
      By.bool(Th.Names.has(ks, k), b => @+hc2: K.Yes(Cl.Defs.closed(Te.if.Def(b, k, T, v, o, rest, ks), V.Marks.of(ks), V.Names.of(ns))) -> K.Yes(Sl.Defs.within(Te.if.Def(b, k, T, v, o, rest, ks), ks)), +hc2 => (+ms = V.Marks.of(ks); +nn = V.Names.of(ns); +t2 = Cl.Term.closed(v, ms, nn); +t1 = Cl.Defs.closed(D.Defs.keep(rest, ks), ms, nn); +wtv = Te.and.within(T, ns, v); +htv = K.and.l(wtv, t3, w); +cr = Bool.and(t2, t1); +hr = K.and.r(Cl.Term.closed(T, ms, nn), cr, hc2); K.and.i(Te.and.within(T, ks, v), Te.within.keep(rest, ks), K.and.i(Sl.Term.within(T, ks), Sl.Term.within(v, ks), Rc.both_within(T, ks, ns, K.and.l(Sl.Term.within(T, ns), Sl.Term.within(v, ns), htv), K.and.l(Cl.Term.closed(T, ms, nn), cr, hc2)), Rc.both_within(v, ks, ns, K.and.r(Sl.Term.within(T, ns), Sl.Term.within(v, ns), htv), K.and.l(t2, t1, hr))), within_keep(rest, ks, ns, K.and.r(wtv, t3, w), K.and.r(t2, t1, hr)))), hc2 => within_keep(rest, ks, ns, K.and.r(Te.and.within(T, ns, v), t3, w), hc2))(hc)

# the new core that stays gets the part of the book that the names ks rest on, which names nothing else
def fresh_part(+x: Sh.Shelf, +ks: List<&2, Bytes()>, +i: D.Instance, +sf: Sp.Shelf.For<x, Sp.Stay.book(i)>, +hf: Sp.Fits(i)) -> Sp.Stay.Part<V.Stay.of(V.Part.book(V.Names.part(ks, x), x)), i>:
  +ds = Sp.Stay.book(i)
  +cs = Pt.C(x, ks)
  +t1 = D.Defs.keep(ds, cs)
  %Equal.sym(Defs(), V.Part.book(V.Names.part(ks, x), x), t1, Pt.book_is(x, ds, sf, ks)) : Sp.Stay.Part<V.Stay.of(_), i>
  Sp.Stay.Part{cs, within_keep(ds, cs, Sl.Defs.names(ds), fits_closed(i, hf), Pt.closed(x, ds, sf, ks)), (+n = V.Sizes.of(0n, t1); Tuple{Sl.Commands.whole(n, t1), Tuple{Wh.whole_read(n, t1), Tuple{Equal.sym(C.Core, L.Core.after(Sl.Commands.whole(n, t1), C.Core.first()), V.Core.book(n, t1, C.Core.first()), Ck.book_sent(n, t1, C.Core.first())), {==}}}}), hf}

# each def that the core that stays said 1 of, and that it was asked for, has a Kept.At
def ones_kept(rest: Defs(), bs: Bytes(), +old: Nm.Trie<Bool>, +ones: Nm.Trie<O.One>, +i: D.Instance, +world: List<&2, Bk.Term>, +ks: List<&2, Bytes()>, said: Sp.Said.all(Te.keep.fill(i, world, ks), rest, old, bs),
  +os: Sp.Ones.Ok(D.Instance.fill(i, world), ones), +hf: Sp.Fits(i), +closed: K.Yes(Sl.Defs.within(Te.keep.fill(i, world, ks), ks))) ->
  Sp.Ones.Ok(D.Instance.fill(i, world), V.Ones.kept(rest, bs, old, ones)):
  match rest bs said:
    case Con{Bk.Def{+k, T, _, _}, +more} Con{+b, +bs2} Sp.And{sb, sa}:
      +c = Te.and.has2(b, k, old)
      ones_kept(more, bs2, old, V.One.kept.put(c, k, ones), i, world, ks, sa, By.bool(c, c2 => @+ec: {Te.and.has2(b, k, old) == c2 : Bool} -> Sp.Ones.Ok(D.Instance.fill(i, world), V.One.kept.put(c2, k, ones)), +ec => (+n = Bool.not(Y.Marks.has(k, old)); +p = Te.keep.fill(i, world, ks); Op.set_ok(ones, D.Instance.fill(i, world), k, Some{O.One.kept{}}, kept_at(i, world, hf, ks, k, b, By.bool(Y.Marks.has(k, old), h => @eh: K.Yes(Bool.not(h)) -> @sb2: Sp.Said.if(h, p, k, b) -> Sp.Said.At<p, k, b>, eh => sb2 => K.ff(Sp.Said.At<p, k, b>, eh), eh => sb2 => sb2)(K.and.r(V.Byte.is_one(b), n, ec))(sb), K.and.l(V.Byte.is_one(b), n, ec), closed), os)), ec => os)({==}), hf, closed)
    case Nil{} _ _:
      os
    case Con{_, _} Nil{} _:
      os

def fails_add(fs: List<&2, V.Failed>, -f: V.Failed, -P: V.Failed -> Data, e: Sp.Every(V.Failed, fs, P), p: P(f)) -> Sp.Every(V.Failed, V.Fails.add(fs, f), P):
  match fs e:
    case Nil{} _:
      Sp.And{p, Unit{}}
    case Con{_, rest} Sp.And{px, e}:
      Sp.And{px, fails_add(rest, f, P, e, p)}

# a run of the core that stays, which got the closed part of the book of the names ks, keeps all that the world holds
def kept_of_ok(+bs: Bytes(), +j: V.Job, t: V.Tried, +i: D.Instance, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t), +hf: Sp.Fits(i), +hst: K.Yes(V.Job.stays(j)),
  ew: {V.Tried.world(t) == Te.given.open(i) : List<&2, Bk.Term>}, +ks: List<&2, Bytes()>, closed: K.Yes(Sl.Defs.within(D.Defs.keep(Sp.Stay.book(i), ks), ks)),
  said: Sp.Said.all(D.Defs.keep(Sp.Stay.book(i), ks), V.Kept.book(V.Job.asked(j), V.Tried.x(t)), V.Part.s(V.Job.old(j)), bs)) -> Sp.Tried.Ok(i, V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t)):
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} Sp.Tried.Of{en, ex, ps, os, fs, rs, gs}:
      +ds = D.Instance.fill(i, world)
      +book = V.Kept.book(V.Job.asked(j), x)
      +old = V.Part.s(V.Job.old(j))
      +ed : {Sp.Stay.book(i) == ds : Defs()} = Equal.sym(Defs(), ds, Sp.Stay.book(i), fill_given(i, t, ew))
      +said2 : Sp.Said.all(D.Defs.keep(ds, ks), book, old, bs) = (%ed : Sp.Said.all(D.Defs.keep(_, ks), book, old, bs); said)
      +closed2 : K.Yes(Te.within.keep(ds, ks)) = (%ed : K.Yes(Sl.Defs.within(D.Defs.keep(_, ks), ks)); closed)
      {\{V.Heard: \{Nil: _ => ey2 => h2 => h2; \{Con: w => ws => s => ey2 => \{Sp.Tried.Of: en2 => ex2 => ps2 => os2 => fs2 => rs2 => _ => Sp.Tried.Of{en2, ex2, ps2, os2, fails_add(fails, V.Failed{j, Con{w, ws}, False{}}, f => Sp.Failed.Ok(i, world, x, f), fs2, Sp.And{hj, Sp.Heard.kept{bs, hf, hst, (%ey2 : {V.Heard{Sp.Heard.why(Te.of.book(j, x, bs)), False{}} == V.Heard{Sp.Heard.why(_), False{}} : V.Heard}; {==}), ks, closed2, said2}}), rs2, Unit{}}; \{}}; \{}}}; \{}} : @y2: V.Heard -> @ey2: {Te.of.book(j, x, bs) == y2 : V.Heard} -> @h3: Sp.Tried.Of<i, world, x, parts, V.Ones.kept(book, bs, old, ones), fails, runs, glances> -> Sp.Tried.Ok(i, V.Tried.kept.heard(y2, j, V.Tried{world, x, parts, V.Ones.kept(book, bs, old, ones), fails, runs, glances}))}(V.Heard.of(book, bs, 0n, Nil{}, True{}), {==}, Sp.Tried.Of{en, ex, ps, ones_kept(book, bs, old, ones, i, world, ks, said2, os, hf, closed2), fs, rs, gs})
def drop_some(n: Nat, bs: Bytes(), -p: Nat, h: {List.length(&2, Word(8n), V.Bytes.drop(n, bs)) == 1n+p : Nat}) -> K.Yes(Maybe.is_some(&2, Word(8n), L.Bytes.at(bs, n))):
  match n bs:
    case +v0 Nil{}:
      K.zero.succ(K.Yes(Maybe.is_some(&2, Word(8n), L.Bytes.at(bs, v0))), p, h)
    case 0n Con{_, _}:
      {==}
    case 1n+m Con{_, rest}:
      drop_some(m, rest, p, h)

# the name k of ds has an index in At.of
def at_some(ds: Defs(), +j: U32, +k: Bytes(), hk: K.Yes(Te.has.names(ds, k))) -> K.Yes(Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, V.At.of(ds, j)))):
  match ds:
    case Nil{}:
      K.ff(K.Yes(Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, V.At.of(ds, j)))), hk)
    case Con{Bk.Def{+n, T, _, _}, +rest}:
      +t1 = V.At.of(rest, U32.add(j, 1))
      By.bool.of(Sd.Name.is_eq(n, k), b => @hk2: K.Yes(Bool.or(b, Te.has.names(rest, k))) -> K.Yes(Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{j}, t1)))), eb => hk2 => (+t = t1; +ek : {n == k : Bytes()} = Np.name.eq(n, k, eb); %ek : K.Yes(Maybe.is_some(&2, U32, Nm.Trie.get(U32, _, Te2.set.of2(n, j, t)))); %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, n, Te2.set.of2(n, j, t)), Some{j}, Np.get.same(U32, n, Some{j}, t)) : K.Yes(Maybe.is_some(&2, U32, _)); {==}), eb => hk2 => (+t = t1; %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, Te2.set.of2(n, j, t)), Nm.Trie.get(U32, k, t), Np.get.other(U32, k, n, Some{j}, t, Np.name.sym(n, k, eb))) : K.Yes(Maybe.is_some(&2, U32, _)); at_some(rest, U32.add(j, 1), k, hk2)))(hk)

# r: the letter b that the core said of the def k, and the core c after it, which still has the book ds
type Next.Full<known: Bool, -ds: Defs(), -k: Bytes(), -r: Letter() & C.Core> is Type:
  Next.Full{b: Word(8n), c: C.Core, e: {r == (Some{b}, c) : Letter() & C.Core}, said: Letter.Ok(known, ds, k, Some{b}), a: After<ds, c>}

# r: the letters bs, one for each def of rest, that said all of them, and the core c after them, which still has the book ds
type Each.Full<-ds: Defs(), -rest: Defs(), -old: Nm.Trie<Bool>, -r: Bytes() & C.Core> is Type:
  Each.Full{bs: Bytes(), c: C.Core, e: {r == (bs, c) : Bytes() & C.Core}, said: Sp.Said.all(ds, rest, old, bs), el: {List.length(&2, Word(8n), bs) == List.length(&2, Bk.Def, rest) : Nat}, a: After<ds, c>}

def put_full(+b: Word(8n), -ds: Defs(), +k: Bytes(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -rest: Defs(), +old: Nm.Trie<Bool>, -r: Bytes() & C.Core, sb: Letter.Ok(Y.Marks.has(k, old), ds, k, Some{b}), h: Each.Full<ds, rest, old, r>) ->
  Each.Full<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.put(Some{b}, r)>:
  match h:
    case Each.Full{+bs, c, e, sa, el, a}:
      %Equal.sym(Bytes() & C.Core, r, (bs, c), e) : Each.Full<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.put(Some{b}, _)>
      Each.Full{Con{b, bs}, c, {==}, Sp.And{sb, sa}, (%el : {1n+List.length(&2, Word(8n), bs) == 1n+_ : Nat}; {==}), a}

# as kept_each, with one letter for each def, when each def of rest is one of ds
def each_full(rest: Defs(), +ds: Defs(), +old: Nm.Trie<Bool>, c: C.Core, +a: After<ds, c>, +fit: Fit(ds), +hin: K.Yes(Te.within.names2(rest, ds))) ->
  Each.Full<ds, rest, old, V.Kept.each(rest, old, V.At.of(ds, 0), c)>:
  match rest:
    case Nil{}:
      Each.Full{rest, c, {==}, Unit{}, {==}, a}
    case Con{Bk.Def{+k, +T, +v, +o}, +more}:
      +t2 = Y.Marks.has(k, old)
      +at = V.At.of(ds, 0)
      -t1 = V.Kept.next(t2, Nm.Trie.get(U32, k, at), c)
      +ns = Sl.Defs.names(ds)
      {\{Next.Full: +b4 => c3 => e2 => sb => a4 => (%Equal.sym(Letter() & C.Core, t1, (Some{b4}, c3), e2) : Each.Full<ds, Con{Bk.Def{k, T, v, o}, more}, old, V.Kept.went(_, c3 => V.Kept.each(more, old, at, c3))>; put_full(b4, ds, k, T, v, o, more, old, V.Kept.each(more, old, at, c3), sb, each_full(more, ds, old, c3, a4, fit, K.and.r(Th.Names.has(ns, k), Te.within.names(more, ns), hin)))); \{}} : @hr2: Next.Full<t2, ds, k, t1> -> Each.Full<ds, Con{Bk.Def{k, T, v, o}, more}, old, V.Kept.went(t1, c4 => V.Kept.each(more, old, at, c4))>}({\{Next.Is: +b => c22 => +e => said => a3 => (%Equal.sym(Letter() & C.Core, t1, (b, c22), e) : Next.Full<t2, ds, k, _>; {\{Some: b2 => hs2 => said2 => Next.Full{b2, c22, {==}, said2, a3}; \{None: hs2 => said2 => K.ff(Next.Full<t2, ds, k, (None{}, c22)>, hs2); \{}}} : @b3: Letter() -> @hs2: K.Yes(Maybe.is_some(&2, Word(8n), b3)) -> @said2: Letter.Ok(t2, ds, k, b3) -> Next.Full<t2, ds, k, (b3, c22)>}(b, (%e : K.Yes(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, _))); {\{True: _ => hm3 => a22 => {==}; \{False: \{None: hm3 => a22 => K.ff(K.Yes(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, V.Kept.next(False{}, None{}, c)))), (%hm3 : K.Yes(Maybe.is_some(&2, U32, _)); at_some(ds, 0, k, K.and.l(Th.Names.has(ns, k), Te.within.names(more, ns), hin)))); \{Some: +m4 => hm3 => \{After: +cs => _ => ec => (-t4 = C.Core.freeze(Te.after.first(cs)); (-t3 = L.Commands.book(cs, Nil{}); (%Equal.sym(C.Core, c, Te.after.first(cs), ec) : K.Yes(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, V.Kept.next(False{}, Some{m4}, _)))); {\{C.Reply: bs => _ => er2 => drop_some(12n, bs, 0n, (%er2 : {List.length(&2, Word(8n), V.Bytes.drop(12n, L.Reply.bytes(_))) == 1n : Nat}; (%Equal.sym(C.Reply, C.Core.run(L.Command.ask(m4, 1), Te.after.first(cs)), Lt.Said(m4, 1, Te.after.first(cs)), Lt.ask_is(m4, 1, Te.after.first(cs))) : {List.length(&2, Word(8n), V.Bytes.drop(12n, L.Reply.bytes(_))) == U32.to_nat(1) : Nat}; +ez : {Nat.add(U32.to_nat(1), 0n) == U32.to_nat(1) : Nat} = K.add.zero(U32.to_nat(1)); %ez : {List.length(&2, Word(8n), V.Bytes.drop(12n, L.Reply.bytes(Lt.Said(m4, 1, Te.after.first(cs))))) == _ : Nat}; Lt.long_end(t3, C.Core.check(U32.to_nat(1), m4, C.Reply{Nil{}, C.Core.era(U32.is_eq(1, 1), t4)}), Nat.add(U32.to_nat(1), 0n), Lt.long_all(U32.to_nat(1), t3, m4, Nil{}, C.Core.era(U32.is_eq(1, 1), t4), Tl.ask_era(t3, U32.is_eq(1, 1), t4, Tl.freeze(t3, Te.after.first(cs), Tl.after(cs, Nil{}, C.Core.first(), Tl.first())))))))); \{}} : @r2: C.Reply -> @er2: {C.Core.run(L.Command.ask(m4, 1), Te.after.first(cs)) == r2 : C.Reply} -> K.Yes(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, V.Reply.next(r2))))}(C.Core.run(L.Command.ask(m4, 1), Te.after.first(cs)), {==})))); \{}}; \{}}}; \{}}} : @+known3: Bool -> @+m5: Maybe<&2, U32> -> @hm3: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == m5 : Maybe<&2, U32>} -> @a22: After<ds, c> -> K.Yes(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, V.Kept.next(known3, m5, c))))}(t2, Nm.Trie.get(U32, k, at), {==}, a)), said)); \{}} : @x2: Next.Is<t2, ds, k, t1> -> Next.Full<t2, ds, k, t1>}({\{True: _ => hm2 => Next.Is{Some{Sd.Byte.from_u32(49)}, c, {==}, {==}, a}; \{False: \{None: hm2 => Next.Is{None{}, c, {==}, Unit{}, a}; \{Some: m2 => hm2 => asked(ds, k, m2, c, hm2, a, fit); \{}}}; \{}}} : @known2: Bool -> @m3: Maybe<&2, U32> -> @hm2: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == m3 : Maybe<&2, U32>} -> Next.Is<known2, ds, k, V.Kept.next(known2, m3, c)>}(t2, Nm.Trie.get(U32, k, at), {==})))

def drop_drop(+a: Nat, b: Nat, bs: Bytes()) -> {V.Bytes.drop(a, V.Bytes.drop(b, bs)) == V.Bytes.drop(Nat.add(b, a), bs) : Bytes()}:
  match b bs:
    case 0n _:
      {==}
    case 1n+p Nil{}:
      By.nat(a, a2 => {V.Bytes.drop(a2, Nil{}) == Nil{} : Bytes()}, {==}, _ => {==})
    case 1n+p Con{_, +r}:
      drop_drop(a, p, r)

def nil_con(-A: Type, -b: Word(8n), -more: Bytes(), h: {Nil{} == Con{b, more} : Bytes()}) -> A:
  K.zero.succ(A, List.length(&2, Word(8n), more), Equal.cong(Bytes(), Nat, l => List.length(&2, Word(8n), l), Nil{}, Con{b, more}, h))

# the letter that a drop starts with is the one at that place
def at_drop(k: Nat, bs: Bytes(), -b: Word(8n), -more: Bytes(), h: {V.Bytes.drop(k, bs) == Con{b, more} : Bytes()}) -> {L.Bytes.at(bs, k) == Some{b} : Letter()}:
  match k bs:
    case 0n _:
      %h : {L.Bytes.at(bs, 0n) == L.Bytes.at(_, 0n) : Letter()}
      {==}
    case 1n+p Nil{}:
      nil_con({L.Bytes.at(bs, 1n+p) == Some{b} : Letter()}, b, more, h)
    case 1n+p Con{_, +r}:
      at_drop(p, r, b, more, h)

def drop_next(k: Nat, bs: Bytes(), -b: Word(8n), -more: Bytes(), h: {V.Bytes.drop(k, bs) == Con{b, more} : Bytes()}) -> {V.Bytes.drop(1n+k, bs) == more : Bytes()}:
  match k bs:
    case 0n _:
      %h : {V.Bytes.drop(1n, bs) == V.Bytes.drop(1n, _) : Bytes()}
      {==}
    case 1n+p Nil{}:
      nil_con({V.Bytes.drop(1n+(1n+p), bs) == more : Bytes()}, b, more, h)
    case 1n+p Con{_, +r}:
      drop_next(p, r, b, more, h)

def Asked(+m: Nat, +cs: List<&2, Bytes()>) -> C.Reply:
  C.Core.run(L.Command.ask(0, U32.from_nat(m)), Te.after.first(cs))

# the letter at the index n of the reply to the ask for all defs below m, of the def k at the index n0 = n
def drop_full(
  +k: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +more: Defs(), +bs: Bytes(), +i: Nat, +ds: Defs(), +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), +m: Nat, +B: Bytes(), c2: C.Core,
  +eb: {bs == V.Bytes.drop(Nat.add(12n, i), B) : Bytes()}, +er: {Asked(m, cs) == C.Reply{B, c2} : C.Reply}, +a2: After<ds, c2>, +fit: Fit(ds),
  +hin: K.Yes(Th.Names.within(Sl.Defs.names(Con{Bk.Def{k, T, v, o}, more}), Sl.Defs.names(ds))),
  ok: Bool, bs2: Bytes(), +n: Nat, +n0: Nat, +en: {n == n0 : Nat}, +d: Bk.Def, +g: {List.get(&2, Bk.Def, ds, n0) == Some{d} : Maybe<&2, Bk.Def>}, +nm: {L.Def.name(d) == k : Bytes()},
  +eok: {Nat.is_le(i, n) == ok : Bool}, +ebs: {V.Bytes.drop(Nat.sub(n, i), bs) == bs2 : Bytes()},
  rec: @n2: Nat -> @b2: Bytes() -> @c3: C.Core -> {b2 == V.Bytes.drop(Nat.add(12n, n2), B) : Bytes()} -> {Asked(m, cs) == C.Reply{B, c3} : C.Reply} -> After<ds, c3> -> Each.Full<ds, more, Nm.Trie.empty{}, V.Kept.walk(more, b2, n2, V.At.of(ds, 0), c3)>) ->
  Each.Full<ds, Con{Bk.Def{k, T, v, o}, more}, Nm.Trie.empty{}, V.Kept.drop(ok, bs2, n, c2, n2 => b2 => c => V.Kept.walk(more, b2, n2, V.At.of(ds, 0), c), c => V.Kept.each(Con{Bk.Def{k, T, v, o}, more}, Nm.Trie.empty{}, V.At.of(ds, 0), c))>:
  match ok bs2:
    case True{} Con{+b, +rest2}:
      +es : {Nat.add(i, Nat.sub(n, i)) == n : Nat} = K.le.sub(i, n, eok)
      +ed : {V.Bytes.drop(Nat.sub(n, i), V.Bytes.drop(Nat.add(12n, i), B)) == V.Bytes.drop(Nat.add(Nat.add(12n, i), Nat.sub(n, i)), B) : Bytes()} = drop_drop(Nat.sub(n, i), Nat.add(12n, i), B)
      +e1 : {V.Bytes.drop(Nat.add(12n, n), B) == bs2 : Bytes()} =
        (%es : {V.Bytes.drop(Nat.add(12n, _), B) == bs2 : Bytes()};
         (%ed : {_ == bs2 : Bytes()};
          (%eb : {V.Bytes.drop(Nat.sub(n, i), _) == bs2 : Bytes()}; ebs)))
      +one : {L.Bytes.at(L.Reply.bytes(Asked(m, cs)), Nat.add(12n, n0)) == Some{b} : Letter()} =
        (%Equal.sym(C.Reply, Asked(m, cs), C.Reply{B, c2}, er) : {L.Bytes.at(L.Reply.bytes(_), Nat.add(12n, n0)) == Some{b} : Letter()}; (%en : {L.Bytes.at(B, Nat.add(12n, _)) == Some{b} : Letter()}; at_drop(Nat.add(12n, n), B, b, rest2, e1)))
      +told : Sl.Told<ds, n0, b> = Sl.Told{cs, 0, U32.from_nat(m), n0, read, K.eq.nat(n0, U32.to_nat(U32.add(0, U32.from_nat(n0))), fit_at(ds, n0, d, g, fit)), one}
      put_full(b, ds, k, T, v, o, more, Nm.Trie.empty{}, V.Kept.walk(more, rest2, 1n+n, V.At.of(ds, 0), c2), Sp.Said.At{n0, Sp.Def.At{d, g, nm}, told},
        rec(1n+n, rest2, c2, Equal.sym(Bytes(), V.Bytes.drop(1n+Nat.add(12n, n), B), rest2, drop_next(Nat.add(12n, n), B, b, rest2, e1)), er, a2))
    case True{} Nil{}:
      each_full(Con{Bk.Def{k, T, v, o}, more}, ds, Nm.Trie.empty{}, c2, a2, fit, hin)
    case False{} _:
      each_full(Con{Bk.Def{k, T, v, o}, more}, ds, Nm.Trie.empty{}, c2, a2, fit, hin)

def step_at(
  +k: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +more: Defs(), +bs: Bytes(), +i: Nat, +ds: Defs(), +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), +m: Nat, +B: Bytes(), c2: C.Core,
  +eb: {bs == V.Bytes.drop(Nat.add(12n, i), B) : Bytes()}, +er: {Asked(m, cs) == C.Reply{B, c2} : C.Reply}, +a2: After<ds, c2>, +fit: Fit(ds),
  +hin: K.Yes(Th.Names.within(Sl.Defs.names(Con{Bk.Def{k, T, v, o}, more}), Sl.Defs.names(ds))),
  +jj: U32, x: At.Of<ds, k, jj, 0n>,
  rec: @n2: Nat -> @b2: Bytes() -> @c3: C.Core -> {b2 == V.Bytes.drop(Nat.add(12n, n2), B) : Bytes()} -> {Asked(m, cs) == C.Reply{B, c3} : C.Reply} -> After<ds, c3> -> Each.Full<ds, more, Nm.Trie.empty{}, V.Kept.walk(more, b2, n2, V.At.of(ds, 0), c3)>) ->
  Each.Full<ds, Con{Bk.Def{k, T, v, o}, more}, Nm.Trie.empty{}, V.Kept.step(Some{jj}, i, bs, c2, n2 => b2 => c => V.Kept.walk(more, b2, n2, V.At.of(ds, 0), c), c => V.Kept.each(Con{Bk.Def{k, T, v, o}, more}, Nm.Trie.empty{}, V.At.of(ds, 0), c))>:
  match x:
    case At.Of{+n0, Sp.Def.At{+d, +g, +nm}, +e}:
      +f = fit_at(ds, n0, d, g, fit)
      +ea : {n0 == U32.to_nat(U32.add(0, U32.from_nat(n0))) : Nat} = K.eq.nat(n0, U32.to_nat(U32.add(0, U32.from_nat(n0))), f)
      +ez : {Nat.add(n0, 0n) == n0 : Nat} = K.add.zero(n0)
      +e0 : {U32.add(0, U32.from_nat(n0)) == U32.from_nat(n0) : U32} = Lt.add_none(U32.from_nat(n0))
      +en : {U32.to_nat(jj) == n0 : Nat} =
        (%Equal.sym(U32, jj, U32.from_nat(Nat.add(n0, 0n)), e) : {U32.to_nat(_) == n0 : Nat}; (%Equal.sym(Nat, Nat.add(n0, 0n), n0, ez) : {U32.to_nat(U32.from_nat(_)) == n0 : Nat}; (%e0 : {U32.to_nat(_) == n0 : Nat}; Equal.sym(Nat, n0, U32.to_nat(U32.add(0, U32.from_nat(n0))), ea))))
      +n = U32.to_nat(jj)
      drop_full(k, T, v, o, more, bs, i, ds, cs, read, m, B, c2, eb, er, a2, fit, hin, Nat.is_le(i, n), V.Bytes.drop(Nat.sub(n, i), bs), n, n0, en, d, g, nm, {==}, {==}, rec)

# the letters that the walk reads from the reply bs to the ask for all defs below m, from the index i on
def walk_full(rest: Defs(), +bs: Bytes(), +i: Nat, +ds: Defs(), +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), +m: Nat, +B: Bytes(), c2: C.Core,
  +eb: {bs == V.Bytes.drop(Nat.add(12n, i), B) : Bytes()}, +er: {Asked(m, cs) == C.Reply{B, c2} : C.Reply}, +a2: After<ds, c2>, +fit: Fit(ds),
  +hin: K.Yes(Te.within.names2(rest, ds))) ->
  Each.Full<ds, rest, Nm.Trie.empty{}, V.Kept.walk(rest, bs, i, V.At.of(ds, 0), c2)>:
  match rest:
    case Nil{}:
      Each.Full{rest, c2, {==}, Unit{}, {==}, a2}
    case Con{Bk.Def{+k, +T, +v, +o}, +more}:
      +ns = Sl.Defs.names(ds)
      {\{None: em2 => each_full(Con{Bk.Def{k, T, v, o}, more}, ds, Nm.Trie.empty{}, c2, a2, fit, hin); \{Some: +jj => em2 => step_at(k, T, v, o, more, bs, i, ds, cs, read, m, B, c2, eb, er, a2, fit, hin, jj, at_of(ds, 0n, k, jj, em2), n2 => b2 => c3 => e2 => er3 => a3 => walk_full(more, b2, n2, ds, cs, read, m, B, c3, e2, er3, a3, fit, K.and.r(Th.Names.has(ns, k), Te.within.names(more, ns), hin))); \{}}} : @mm2: Maybe<&2, U32> -> @em2: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == mm2 : Maybe<&2, U32>} -> Each.Full<ds, Con{Bk.Def{k, T, v, o}, more}, Nm.Trie.empty{}, V.Kept.step(mm2, i, bs, c2, n23 => b23 => c => V.Kept.walk(more, b23, n23, V.At.of(ds, 0), c), c => V.Kept.each(Con{Bk.Def{k, T, v, o}, more}, Nm.Trie.empty{}, V.At.of(ds, 0), c))>}(Nm.Trie.get(U32, k, V.At.of(ds, 0)), {==})

def read_full(r: C.Reply, +ds: Defs(), +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), +m: Nat, +bk: Defs(), +er: {Asked(m, cs) == r : C.Reply}, +fit: Fit(ds),
  +hin: K.Yes(Te.within.names2(bk, ds))) -> Each.Full<ds, bk, Nm.Trie.empty{}, V.Kept.read(r, bk, V.At.of(ds, 0))>:
  match r:
    case C.Reply{+B, c2}:
      +a = L.Command.ask(0, U32.from_nat(m))
      +ec : {L.Reply.core(C.Core.run(a, Te.after.first(cs))) == c2 : C.Core} = Equal.cong(C.Reply, C.Core, r => L.Reply.core(r), C.Core.run(a, Te.after.first(cs)), C.Reply{B, c2}, er)
      walk_full(bk, V.Bytes.drop(12n, B), 0n, ds, cs, read, m, B, c2, {==}, er,
        After{List.append(&2, Bytes(), cs, [a]), Af.reads_snoc(ds, cs, 0, U32.from_nat(m), read),
          (%ec : Af.Is.after(_, List.append(&2, Bytes(), cs, [a])); Af.after_next(cs, a, Te.after.first(cs), {==}))}, fit, hin)

# a part with no names marks no name
def empty_s(old: V.Part, mo: Sp.Part.Marked(old), h: K.Yes(V.Part.is_empty(old))) -> {V.Part.s(old) == Nm.Trie.empty{} : Nm.Trie<Bool>}:
  match old:
    case V.Part{Nil{}, _}:
      mo
    case V.Part{Con{_, _}, s}:
      K.ff({s == Nm.Trie.empty{} : Nm.Trie<Bool>}, h)

def ask_read(+m: Nat, +bk: Defs(), +ds: Defs(), c: C.Core, a: After<ds, c>, +fit: Fit(ds), +hin: K.Yes(Te.within.names2(bk, ds))) ->
  Each.Full<ds, bk, Nm.Trie.empty{}, V.Kept.read(C.Core.run(L.Command.ask(0, U32.from_nat(m)), c), bk, V.At.of(ds, 0))>:
  match a:
    case After{+cs, +read, ec}:
      %Equal.sym(C.Core, c, Te.after.first(cs), ec) : Each.Full<ds, bk, Nm.Trie.empty{}, V.Kept.read(C.Core.run(L.Command.ask(0, U32.from_nat(m)), _), bk, V.At.of(ds, 0))>
      read_full(Asked(m, cs), ds, cs, read, m, bk, {==}, fit, hin)

# the letters of the core that stays for a job, one for each asked def: what it said of each
def kept_job_full(j: V.Job, +x: Sh.Shelf, +ds: Defs(), c: C.Core, +at: Nm.Trie<U32>, ka: Kept.Is<ds, c, at>, +fit: Fit(ds), +hin: K.Yes(Th.Names.within(Sl.Defs.names(V.Kept.book(V.Job.asked(j), x)), Sl.Defs.names(ds))),
  mo: Sp.Part.Marked(V.Job.old(j))) -> Each.Full<ds, V.Kept.book(V.Job.asked(j), x), V.Part.s(V.Job.old(j)), V.Kept.job(j, x, at, c)>:
  match j ka:
    case V.Job{+asked, _, +old, _, _, _} Kept.Is{a, ea}:
      +t1 = V.Part.is_empty(old)
      +bk = V.Kept.book(asked, x)
      +at0 = V.At.of(ds, 0)
      +m = V.Kept.top(bk, at0, 0n)
      +n = List.length(&2, Bk.Def, bk)
      +rest = Bool.and(Nat.is_lt(0n, m), Nat.is_le(m, Nat.add(n, n)))
      %Equal.sym(Nm.Trie<U32>, at, at0, ea) : Each.Full<ds, bk, V.Part.s(old), V.Kept.ask(Bool.and(t1, Bool.and(Nat.is_lt(0n, V.Kept.top(bk, _, 0n)), Nat.is_le(V.Kept.top(bk, _, 0n), Nat.add(n, n)))), V.Kept.top(bk, _, 0n), bk, V.Part.s(old), _, c)>
      {\{False: he2 => each_full(bk, ds, V.Part.s(old), c, a, fit, hin); \{True: he2 => (+es : {V.Part.s(old) == Nm.Trie.empty{} : Nm.Trie<Bool>} = empty_s(old, mo, he2({==})); %Equal.sym(Nm.Trie<Bool>, V.Part.s(old), Nm.Trie.empty{}, es) : Each.Full<ds, bk, _, V.Kept.ask(True{}, m, bk, _, V.At.of(ds, 0), c)>; ask_read(m, bk, ds, c, a, fit, hin)); \{}}} : @all2: Bool -> @he2: (K.Yes(all2) -> K.Yes(t1)) -> Each.Full<ds, bk, V.Part.s(old), V.Kept.ask(all2, m, bk, V.Part.s(old), V.At.of(ds, 0), c)>}(Bool.and(t1, rest), u => K.and.l(t1, rest, u))

def keep_len(ds: Defs(), +ks: List<&2, Bytes()>) -> K.Yes(Nat.is_le(Te.length.of2(ds, ks), List.length(&2, Bk.Def, ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      By.bool(Th.Names.has(ks, k), b => K.Yes(Nat.is_le(List.length(&2, Bk.Def, Te.if.Def(b, k, T, v, o, rest, ks)), 1n+List.length(&2, Bk.Def, rest))), keep_len(rest, ks), K.le.succ(Te.length.of2(rest, ks), List.length(&2, Bk.Def, rest), keep_len(rest, ks)))

# each index of a part of a book that fits is one that a command can name
def fit_keep(+ds: Defs(), +ks: List<&2, Bytes()>, f: Fit(ds)) -> Fit(D.Defs.keep(ds, ks)):
  +n = Te.length.of2(ds, ks)
  +l = List.length(&2, Bk.Def, ds)
  Lt.index_fits(n, Nu.fits.le(32n, n, l, keep_len(ds, ks), index_back(l, f)))

def at_has(+ds: Defs(), -k: Bytes(), -m: U32, x: At.Of<ds, k, m, 0n>) -> K.Yes(Te.has.names(ds, k)):
  match x:
    case At.Of{+n, Sp.Def.At{+d, +g, nm}, _}:
      %nm : K.Yes(Th.Names.has(Sl.Defs.names(ds), _))
      No.has_at(ds, n, d, g)

# each name that has an index in the core that stays is a name of its book
def held_in(ks: List<&2, Bytes()>, +ds: Defs(), +h: K.Yes(V.Names.held(ks, V.At.of(ds, 0)))) -> K.Yes(Te.within.names3(ks, ds)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +at = V.At.of(ds, 0)
      +a = Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, at))
      K.and.i(Te.has.names(ds, k), Te.within.names3(rest, ds), {\{None: em2 => h2 => K.ff(K.Yes(Te.has.names(ds, k)), h2); \{Some: +m2 => em2 => h2 => at_has(ds, k, m2, at_of(ds, 0n, k, m2, em2)); \{}}} : @m3: Maybe<&2, U32> -> @em2: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == m3 : Maybe<&2, U32>} -> @h2: K.Yes(Maybe.is_some(&2, U32, m3)) -> K.Yes(Te.has.names(ds, k))}(Nm.Trie.get(U32, k, at), {==}, K.and.l(a, V.Names.held(rest, at), h)),
        held_in(rest, ds, K.and.r(a, V.Names.held(rest, at), h)))

# the asked defs of a run whose names all have an index in the core that stays, which got the part p, are defs of p
def held_book_in(+asked: List<&2, Bytes()>, +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +p: Defs(), h: K.Yes(V.Names.held(asked, V.At.of(p, 0)))) ->
  K.Yes(Th.Names.within(Sl.Defs.names(V.Kept.book(asked, x)), Sl.Defs.names(p))):
  %Equal.sym(Defs(), V.Kept.book(asked, x), D.Defs.keep(ds, asked), Sf.take(x, ds, sf, asked)) : K.Yes(Th.Names.within(Sl.Defs.names(_), Sl.Defs.names(p)))
  Re.in_two(Sl.Defs.names(D.Defs.keep(ds, asked)), asked, Sl.Defs.names(p), Pt.keep_names(ds, asked), held_in(asked, p, h))
