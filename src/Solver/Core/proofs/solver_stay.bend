import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
import ../../spec.bend as D
import ../impl.bend as C
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../ones.bend as O
import ../rest.bend as Y
import ./laws.bend as Lp
import ./solver_check.bend as Ck
import ./solver_whole.bend as Wh
import ./solver_shelf.bend as Sf
import ./after.bend as Af
import ./conv_open.bend as Co
import ./solver_letters.bend as Lt
import ./store_grow.bend as Gr
import ./top_law.bend as Tl
import ./solver_named.bend as Nd
import ./ones_put.bend as Op
import ./solver_run.bend as R
import ./names_once.bend as No
import ./ones_known.bend as Ok
import ./part_known.bend as Pk
import ./sealed.bend as Se
import ./solver_names.bend as Ns
import ./solver_closed.bend as Cl
import ./run_clear.bend as Rc
import ./solver_part.bend as Pt
import ./solver_out.bend as Ou
import ./solver_reach.bend as Re
import ../../../Theory/proofs/weak_good.bend as Wg
import ../../../Theory/proofs/part_book.bend as Pb

# The core that stays
# ===================

def Defs() -> Data:
  List<&2, Bk.Def>

def Bytes() -> Data:
  List<&2, Word(8n)>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# The core that stays has the book
# --------------------------------

# the core c got the book ds, and after that it was only asked
type After<-ds: Defs(), -c: C.Core> is Data:
  After{cs: List<&2, Bytes()>, read: Af.Reads(ds, cs), ec: Af.Is.after(c, cs)}

def stay_after(-c: C.Core, -at: Nm.Trie<U32>, -ds: Defs(), h: Sp.Stay.Ok(V.Stay.kept{c, at}, ds)) -> After<ds, c>:
  match h:
    case Tuple{+cs, Tuple{read, Tuple{ec, _}}}:
      After{cs, read, ec}

def stay_at(-c: C.Core, -at: Nm.Trie<U32>, -ds: Defs(), h: Sp.Stay.Ok(V.Stay.kept{c, at}, ds)) -> {at == V.At.of(ds, 0) : Nm.Trie<U32>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, ea}}}:
      ea

def after_stay(-c: C.Core, -at: Nm.Trie<U32>, -ds: Defs(), a: After<ds, c>, ea: {at == V.At.of(ds, 0) : Nm.Trie<U32>}) -> Sp.Stay.Ok(V.Stay.kept{c, at}, ds):
  match a:
    case After{cs, read, ec}:
      Tuple{cs, Tuple{read, Tuple{ec, ea}}}

# the new core that gets the book ds
def stay_of(+ds: Defs()) -> Sp.Stay.Ok(V.Stay.of(ds), ds):
  +n = V.Sizes.of(0n, ds)
  Tuple{Sl.Commands.whole(n, ds), Tuple{Wh.whole_read(n, ds), Tuple{Equal.sym(C.Core, L.Core.after(Sl.Commands.whole(n, ds), C.Core.first()), V.Core.book(n, ds, C.Core.first()), Ck.book_sent(n, ds, C.Core.first())), {==}}}}

def keep_nil(ds: Defs()) -> {D.Defs.keep(ds, Nil{}) == Nil{} : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, _, _}, +rest}:
      keep_nil(rest)

# no core stays: its part is empty
def none_part(+i: D.Instance) -> Sp.Stay.Part<V.Stay.none{}, i>:
  Sp.Stay.Part{Nil{}, (%Equal.sym(Defs(), D.Defs.keep(Sp.Stay.book(i), Nil{}), Nil{}, keep_nil(Sp.Stay.book(i))) : Is(Sl.Defs.within(_, Nil{})); {==}), Unit{}, Unit{}}

def new_part(b: Bool, +x: Sh.Shelf, -ks: Unit -> List<&2, Bytes()>, +i: D.Instance, hx: Is(b) -> Sp.Stay.Part<V.Stay.of(V.Part.book(V.Names.part(ks(Unit{}), x), x)), i>) -> Sp.Stay.Part<V.Stay.new(b, x, ks), i>:
  match b:
    case True{}:
      hx({==})
    case False{}:
      none_part(i)

# the core that stays, or a new one for the part of the book that the names ks rest on, when that new one has a part
def stay_or(fits: Unit -> Bool, st: V.Stay, +x: Sh.Shelf, -ks: Unit -> List<&2, Bytes()>, +i: D.Instance, hx: Is(fits(Unit{})) -> Sp.Stay.Part<V.Stay.of(V.Part.book(V.Names.part(ks(Unit{}), x), x)), i>,
  h: Sp.Stay.Part<st, i>) -> Sp.Stay.Part<V.Stay.or(fits, st, x, ks), i>:
  match st:
    case V.Stay.none{}:
      new_part(fits(Unit{}), x, ks, i, hx)
    case V.Stay.kept{c, at}:
      h

def compiled_stay(+c: V.Compiled, +i: D.Instance, r: Sp.Represents(c, i)) -> Sp.Stay.Part<V.Compiled.stay(c), i>:
  none_part(i)

# The index of a name
# -------------------

# each index of the book ds is one that a command can name
def Fit(ds: Defs()) -> Data:
  Is(V.Index.fits(List.length(&2, Bk.Def, ds)))

def index_back(+n: Nat, h: Is(V.Index.fits(n))) -> {Nu.fits(32n, n) == True{} : Bool}:
  +e0 : {U32.add(0, U32.from_nat(n)) == U32.from_nat(n) : U32} = Lt.add_none(U32.from_nat(n))
  %Equal.sym(Nat, n, U32.to_nat(U32.from_nat(n)), K.eq.nat(n, U32.to_nat(U32.from_nat(n)), (%e0 : {Nat.is_eq(n, U32.to_nat(_)) == True{} : Bool}; h))) : {Nu.fits(32n, _) == True{} : Bool}
  Gr.nat_ok(U32.from_nat(n))

def fit_at(+ds: Defs(), +n: Nat, -d: Bk.Def, get: {List.get(&2, Bk.Def, ds, n) == Some{d} : Maybe<&2, Bk.Def>}, f: Fit(ds)) -> Is(V.Index.fits(n)):
  +l = List.length(&2, Bk.Def, ds)
  Lt.index_fits(n, Nu.fits.le(32n, n, l, K.lt.weak(n, l, Lp.get_lt(Bk.Def, ds, n, d, get)), index_back(l, f)))

# the index m of the name k, in a trie of the defs ds from the index j on
type At.Of<-ds: Defs(), -k: Bytes(), -m: U32, -j: Nat> is Data:
  At.Of{n: Nat, at: Sp.Def.At<ds, n, k>, e: {m == U32.from_nat(Nat.add(n, j)) : U32}}

def no_some(-A: Type, -m: U32, h: {None{} == Some{m} : Maybe<&2, U32>}) -> A:
  K.ff(A, Equal.cong(Maybe<&2, U32>, Bool, x => Maybe.is_some(&2, U32, x), None{}, Some{m}, h))

def or_u32(m: Maybe<&2, U32>, d: U32) -> U32:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def some_eq(-a: U32, -b: U32, h: {Some{a} == Some{b} : Maybe<&2, U32>}) -> {b == a : U32}:
  Equal.sym(U32, a, b, Equal.cong(Maybe<&2, U32>, U32, x => or_u32(x, a), Some{a}, Some{b}, h))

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
      +h2 : {Nm.Trie.get(U32, n, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)) == Some{m} : Maybe<&2, U32>} = (%ek : {Nm.Trie.get(U32, _, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)) == Some{m} : Maybe<&2, U32>}; h)
      +e = Equal.trans(Maybe<&2, U32>, Some{U32.from_nat(j)}, Nm.Trie.get(U32, n, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Some{m}, Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, n, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Some{U32.from_nat(j)}, Np.get.same(U32, n, Some{U32.from_nat(j)}, t)), h2)
      At.Of{0n, Sp.Def.At{Bk.Def{n, T, v, o}, {==}, Equal.sym(Bytes(), k, n, ek)}, some_eq(U32.from_nat(j), m, e)}
    case False{}:
      +t = V.At.of(rest, U32.add(U32.from_nat(j), 1))
      +h2 = Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, k, t), Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Some{m}, Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Nm.Trie.get(U32, k, t), Np.get.other(U32, k, n, Some{U32.from_nat(j)}, t, eb)), h)
      +e1 : {U32.add(U32.from_nat(j), 1) == U32.inc(U32.from_nat(j)) : U32} = Co.add_one(U32.from_nat(j))
      at_next(Bk.Def{n, T, v, o}, rest, k, m, j, go((%e1 : {Nm.Trie.get(U32, k, V.At.of(rest, _)) == Some{m} : Maybe<&2, U32>}; h2)))

def at_of(ds: Defs(), +j: Nat, +k: Bytes(), +m: U32, h: {Nm.Trie.get(U32, k, V.At.of(ds, U32.from_nat(j))) == Some{m} : Maybe<&2, U32>}) -> At.Of<ds, k, m, j>:
  match ds:
    case Nil{}:
      no_some(At.Of<Nil{}, k, m, j>, m, h)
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

def index_is(+n: Nat, +m: U32, e: {m == U32.from_nat(Nat.add(n, 0n)) : U32}, f: Is(V.Index.fits(n))) -> {n == U32.to_nat(U32.add(m, U32.from_nat(0n))) : Nat}:
  %Equal.sym(U32, m, U32.from_nat(Nat.add(n, 0n)), e) : {n == U32.to_nat(U32.add(_, U32.from_nat(0n))) : Nat}
  %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {n == U32.to_nat(U32.add(U32.from_nat(_), U32.from_nat(0n))) : Nat}
  +ec : {U32.add(0, U32.from_nat(n)) == U32.add(U32.from_nat(n), 0) : U32} = U32.add_comm(0, U32.from_nat(n))
  %ec : {n == U32.to_nat(_) : Nat}
  K.eq.nat(n, U32.to_nat(U32.add(0, U32.from_nat(n))), f)

def letter(b: Letter(), +ds: Defs(), +k: Bytes(), +m: U32, +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), x: At.Of<ds, k, m, 0n>, fit: Fit(ds),
  said: {L.Bytes.at(L.Reply.bytes(C.Core.run(L.Command.ask(m, 1), L.Core.after(cs, C.Core.first()))), 12n) == b : Letter()}) -> Letter.Ok(False{}, ds, k, b):
  match b x:
    case None{} _:
      Unit{}
    case Some{+b} At.Of{+n, Sp.Def.At{+d, +get, name}, e}:
      Sp.Said.At{n, Sp.Def.At{d, get, name}, Sl.Told{cs, m, 1, 0n, read, index_is(n, m, e, fit_at(ds, n, d, get, fit)), said}}

def said(r: C.Reply, +ds: Defs(), +k: Bytes(), +m: U32, +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), x: At.Of<ds, k, m, 0n>, fit: Fit(ds),
  +er: {C.Core.run(L.Command.ask(m, 1), L.Core.after(cs, C.Core.first())) == r : C.Reply}) -> Next.Is<False{}, ds, k, V.Reply.next(r)>:
  match r:
    case C.Reply{+bs, c2}:
      +a = L.Command.ask(m, 1)
      +ec : {L.Reply.core(C.Core.run(a, L.Core.after(cs, C.Core.first()))) == c2 : C.Core} = Equal.cong(C.Reply, C.Core, r => L.Reply.core(r), C.Core.run(a, L.Core.after(cs, C.Core.first())), C.Reply{bs, c2}, er)
      Next.Is{L.Bytes.at(bs, 12n), c2, {==},
        letter(L.Bytes.at(bs, 12n), ds, k, m, cs, read, x, fit, Equal.cong(C.Reply, Letter(), r => L.Bytes.at(L.Reply.bytes(r), 12n), C.Core.run(a, L.Core.after(cs, C.Core.first())), C.Reply{bs, c2}, er)),
        After{List.append(&2, Bytes(), cs, [a]), Af.reads_snoc(ds, cs, m, 1, read),
          (%ec : Af.Is.after(_, List.append(&2, Bytes(), cs, [a]));
           Af.after_next(cs, a, L.Core.after(cs, C.Core.first()), {==}))}}

# the def k at the index m is asked
def asked(+ds: Defs(), +k: Bytes(), +m: U32, -c: C.Core, hm: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == Some{m} : Maybe<&2, U32>}, a: After<ds, c>, fit: Fit(ds)) ->
  Next.Is<False{}, ds, k, V.Reply.next(C.Core.run(L.Command.ask(m, 1), c))>:
  match a:
    case After{+cs, +read, ec}:
      %Equal.sym(C.Core, c, L.Core.after(cs, C.Core.first()), ec) : Next.Is<False{}, ds, k, V.Reply.next(C.Core.run(L.Command.ask(m, 1), _))>
      said(C.Core.run(L.Command.ask(m, 1), L.Core.after(cs, C.Core.first())), ds, k, m, cs, read, at_of(ds, 0n, k, m, hm), fit, {==})

# the letter of the def k in the core that stays, which got the book ds
def next_ok(known: Bool, +ds: Defs(), +k: Bytes(), m: Maybe<&2, U32>, c: C.Core, hm: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == m : Maybe<&2, U32>}, a: After<ds, c>, fit: Fit(ds)) ->
  Next.Is<known, ds, k, V.Kept.next(known, m, c)>:
  match known m:
    case True{} _:
      Next.Is{Some{Sd.Byte.from_u32(49)}, c, {==}, {==}, a}
    case False{} None{}:
      Next.Is{None{}, c, {==}, Unit{}, a}
    case False{} Some{+m}:
      asked(ds, k, m, c, hm, a, fit)

# All defs of a part
# ------------------

# r: the letters bs that said all of the defs rest, and the core c after them, which still has the book ds
type Each.Is<-ds: Defs(), -rest: Defs(), -old: Nm.Trie<Bool>, -r: Bytes() & C.Core> is Type:
  Each.Is{bs: Bytes(), c: C.Core, e: {r == (bs, c) : Bytes() & C.Core}, said: Sp.Said.all(ds, rest, old, bs), a: After<ds, c>}

def put_ok(b: Letter(), -ds: Defs(), +k: Bytes(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -rest: Defs(), +old: Nm.Trie<Bool>, -r: Bytes() & C.Core, sb: Letter.Ok(Y.Marks.has(k, old), ds, k, b), h: Each.Is<ds, rest, old, r>) ->
  Each.Is<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.put(b, r)>:
  match b h:
    case Some{b} Each.Is{bs, c, e, sa, a}:
      %Equal.sym(Bytes() & C.Core, r, (bs, c), e) : Each.Is<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.put(Some{b}, _)>
      Each.Is{Con{b, bs}, c, {==}, Sp.And{sb, sa}, a}
    case None{} Each.Is{bs, c, e, _, a}:
      %Equal.sym(Bytes() & C.Core, r, (bs, c), e) : Each.Is<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.put(None{}, _)>
      Each.Is{Nil{}, c, {==}, Unit{}, a}

def went_ok(-r: Letter() & C.Core, -ds: Defs(), +k: Bytes(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +rest: Defs(), +old: Nm.Trie<Bool>, +at: Nm.Trie<U32>, hr: Next.Is<Y.Marks.has(k, old), ds, k, r>,
  rec: @c: C.Core -> After<ds, c> -> Each.Is<ds, rest, old, V.Kept.each(rest, old, at, c)>) -> Each.Is<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.went(r, c => V.Kept.each(rest, old, at, c))>:
  match hr:
    case Next.Is{b, c, e, sb, a}:
      %Equal.sym(Letter() & C.Core, r, (b, c), e) : Each.Is<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.went(_, c => V.Kept.each(rest, old, at, c))>
      put_ok(b, ds, k, T, v, o, rest, old, V.Kept.each(rest, old, at, c), sb, rec(c, a))

# each letter that the core that stays, which got the book ds, gives for the defs rest is one it said of the def
def kept_each(rest: Defs(), +ds: Defs(), +old: Nm.Trie<Bool>, c: C.Core, a: After<ds, c>, +fit: Fit(ds)) -> Each.Is<ds, rest, old, V.Kept.each(rest, old, V.At.of(ds, 0), c)>:
  match rest:
    case Nil{}:
      Each.Is{Nil{}, c, {==}, Unit{}, a}
    case Con{Bk.Def{+k, +T, +v, +o}, +more}:
      +at = V.At.of(ds, 0)
      went_ok(V.Kept.next(Y.Marks.has(k, old), Nm.Trie.get(U32, k, at), c), ds, k, T, v, o, more, old, at, next_ok(Y.Marks.has(k, old), ds, k, Nm.Trie.get(U32, k, at), c, {==}, a, fit),
        c2 => a2 => kept_each(more, ds, old, c2, a2, fit))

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
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bk.Def, D.Defs.fill(rest, open, world)), List.length(&2, Bk.Def, rest), fill_length(rest, open, world))

# an instance that fits has fewer than 2^32 defs
def fits_fit(i: D.Instance, hf: Sp.Fits(i)) -> Fit(Sp.Stay.book(i)):
  match i:
    case D.Instance{+ds, +open}:
      +names = Sp.Names.marked(D.Instance{ds, open})
      +bad = V.Hints.bad(ds, names)
      +l = List.length(&2, Bk.Def, ds)
      +h = K.and.r(Bool.and(V.Hints.none(bad), V.Names.none(open)), Bool.and(V.Names.are_once(Sl.Defs.names(ds), names), V.Index.fits(l)), hf)
      %Equal.sym(Nat, List.length(&2, Bk.Def, D.Defs.fill(ds, open, V.World.given(open, ds))), l, fill_length(ds, open, V.World.given(open, ds))) : Is(V.Index.fits(_))
      K.and.r(V.Names.are_once(Sl.Defs.names(ds), names), V.Index.fits(l), h)

def fill_given(+i: D.Instance, +t: V.Tried, ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}) -> {D.Instance.fill(i, V.Tried.world(t)) == Sp.Stay.book(i) : Defs()}:
  Equal.cong(List<&2, Bk.Term>, Defs(), w => D.Instance.fill(i, w), V.Tried.world(t), V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)), ew)

# The core that stays is there only when the instance fits
# --------------------------------------------------------

def Stay.Fits(+i: D.Instance, st: V.Stay) -> Data:
  Sp.Stay.Fits(i, st)

def new_fits(b: Bool, -x: Sh.Shelf, -ks: Unit -> List<&2, Bytes()>, +i: D.Instance, hf: {b == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}) ->
  Stay.Fits(i, V.Stay.new(b, x, ks)):
  match b:
    case True{}:
      Equal.sym(Bool, True{}, V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))), hf)
    case False{}:
      Unit{}

# a new core is there only when the instance fits, and a kept one was there before
def or_fits(fits: Unit -> Bool, st: V.Stay, -x: Sh.Shelf, -ks: Unit -> List<&2, Bytes()>, +i: D.Instance, hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  sf: Stay.Fits(i, st)) -> Stay.Fits(i, V.Stay.or(fits, st, x, ks)):
  match st:
    case V.Stay.none{}:
      new_fits(fits(Unit{}), x, ks, i, hf)
    case V.Stay.kept{_, _}:
      sf

# r: the core that stays or a new one, st, which has a closed part of the book and is there only when the instance fits
type Or.Is<-i: D.Instance, -r: V.Stay> is Type:
  Or.Is{st: V.Stay, e: {r == st : V.Stay}, hs: Sp.Stay.Part<st, i>, sf: Stay.Fits(i, st)}

def or_new(b: Bool, +x: Sh.Shelf, ks: Unit -> List<&2, Bytes()>, +i: D.Instance, hx: Is(b) -> Sp.Stay.Part<V.Stay.of(V.Part.book(V.Names.part(ks(Unit{}), x), x)), i>,
  hf: {b == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}) -> Or.Is<i, V.Stay.new(b, x, ks)>:
  match b:
    case True{}:
      Or.Is{V.Stay.of(V.Part.book(V.Names.part(ks(Unit{}), x), x)), {==}, hx({==}), Equal.sym(Bool, True{}, V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))), hf)}
    case False{}:
      Or.Is{V.Stay.none{}, {==}, none_part(i), Unit{}}

def or_is(fits: Unit -> Bool, st: V.Stay, +x: Sh.Shelf, ks: Unit -> List<&2, Bytes()>, +i: D.Instance, hx: Is(fits(Unit{})) -> Sp.Stay.Part<V.Stay.of(V.Part.book(V.Names.part(ks(Unit{}), x), x)), i>,
  h: Sp.Stay.Part<st, i>, hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}, sf: Stay.Fits(i, st)) ->
  Or.Is<i, V.Stay.or(fits, st, x, ks)>:
  match st:
    case V.Stay.none{}:
      or_new(fits(Unit{}), x, ks, i, hx, hf)
    case V.Stay.kept{c, +at}:
      Or.Is{V.Stay.kept{c, at}, {==}, h, sf}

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
  Sp.And<Is(Sl.Term.within(t, ks)), {rest == None{} : Bad()}>

def ref_clean(m: Maybe<&2, Bool>, +k: Bytes(), +ks: Names(), -rest: Bad(), em: {Nm.Trie.get(Bool, k, V.Names.of(ks)) == m : Maybe<&2, Bool>}, h: {V.Name.bad(m, k, rest) == None{} : Bad()}) ->
  Sp.And<Is(Th.Names.has(ks, k)), {rest == None{} : Bad()}>:
  match m:
    case Some{False{}}:
      Sp.And{Equal.trans(Bool, Th.Names.has(ks, k), Y.Marks.has(k, V.Names.of(ks)), True{}, Equal.sym(Bool, Y.Marks.has(k, V.Names.of(ks)), Th.Names.has(ks, k), Nd.named(ks, k)),
        Equal.cong(Maybe<&2, Bool>, Bool, x => Maybe.is_some(&2, Bool, x), Nm.Trie.get(Bool, k, V.Names.of(ks)), Some{False{}}, em)), h}
    case Some{True{}}:
      no_bad(Sp.And<Is(Th.Names.has(ks, k)), {rest == None{} : Bad()}>, V.Misnamed{True{}, k}, h)
    case None{}:
      no_bad(Sp.And<Is(Th.Names.has(ks, k)), {rest == None{} : Bad()}>, V.Misnamed{False{}, k}, h)

def both_of(wa: Bool, -wb: Bool, -rest: Bad(), ha: Is(wa), y: Sp.And<Is(wb), {rest == None{} : Bad()}>) -> Sp.And<Is(Bool.and(wa, wb)), {rest == None{} : Bad()}>:
  match y:
    case Sp.And{hb, er}:
      Sp.And{K.and.i(wa, wb, ha, hb), er}

def both(wa: Bool, -wb: Bool, -m: Bad(), -rest: Bad(), x: Sp.And<Is(wa), {m == None{} : Bad()}>, go: {m == None{} : Bad()} -> Sp.And<Is(wb), {rest == None{} : Bad()}>) -> Sp.And<Is(Bool.and(wa, wb)), {rest == None{} : Bad()}>:
  match x:
    case Sp.And{ha, em}:
      both_of(wa, wb, rest, ha, go(em))

# a term that names nothing misnamed names only defs of the book (bad_within.bend has the same, but it imports this file)
def term_clean(t: Bk.Term, +ks: Names(), +rest: Bad(), h: {V.Term.bad(t, V.Names.of(ks), rest) == None{} : Bad()}) -> Clean(t, ks, rest):
  match t:
    case Bk.Term.Ref{+k}:
      ref_clean(Nm.Trie.get(Bool, k, V.Names.of(ks)), k, ks, rest, {==}, h)
    case Bk.Term.Ann{+x, +T}:
      both(Sl.Term.within(x, ks), Sl.Term.within(T, ks), V.Term.bad(T, V.Names.of(ks), rest), rest, term_clean(x, ks, V.Term.bad(T, V.Names.of(ks), rest), h), e => term_clean(T, ks, rest, e))
    case Bk.Term.Let{_, +v, +f}:
      both(Sl.Term.within(v, ks), Sl.Term.within(f, ks), V.Term.bad(f, V.Names.of(ks), rest), rest, term_clean(v, ks, V.Term.bad(f, V.Names.of(ks), rest), h), e => term_clean(f, ks, rest, e))
    case Bk.Term.Typ{+q}:
      term_clean(q, ks, rest, h)
    case Bk.Term.Min{+a, +b}:
      both(Sl.Term.within(a, ks), Sl.Term.within(b, ks), V.Term.bad(b, V.Names.of(ks), rest), rest, term_clean(a, ks, V.Term.bad(b, V.Names.of(ks), rest), h), e => term_clean(b, ks, rest, e))
    case Bk.Term.All{_, +A, +B}:
      both(Sl.Term.within(A, ks), Sl.Term.within(B, ks), V.Term.bad(B, V.Names.of(ks), rest), rest, term_clean(A, ks, V.Term.bad(B, V.Names.of(ks), rest), h), e => term_clean(B, ks, rest, e))
    case Bk.Term.Lam{_, +f}:
      term_clean(f, ks, rest, h)
    case Bk.Term.App{_, +f, +x}:
      both(Sl.Term.within(f, ks), Sl.Term.within(x, ks), V.Term.bad(x, V.Names.of(ks), rest), rest, term_clean(f, ks, V.Term.bad(x, V.Names.of(ks), rest), h), e => term_clean(x, ks, rest, e))
    case Bk.Term.Sig{_, +A, +B}:
      both(Sl.Term.within(A, ks), Sl.Term.within(B, ks), V.Term.bad(B, V.Names.of(ks), rest), rest, term_clean(A, ks, V.Term.bad(B, V.Names.of(ks), rest), h), e => term_clean(B, ks, rest, e))
    case Bk.Term.Tup{_, +a, +b}:
      both(Sl.Term.within(a, ks), Sl.Term.within(b, ks), V.Term.bad(b, V.Names.of(ks), rest), rest, term_clean(a, ks, V.Term.bad(b, V.Names.of(ks), rest), h), e => term_clean(b, ks, rest, e))
    case Bk.Term.Prj{+x}:
      term_clean(x, ks, rest, h)
    case Bk.Term.Mat{_, +x, +m}:
      both(Sl.Term.within(x, ks), Sl.Term.within(m, ks), V.Term.bad(m, V.Names.of(ks), rest), rest, term_clean(x, ks, V.Term.bad(m, V.Names.of(ks), rest), h), e => term_clean(m, ks, rest, e))
    case Bk.Term.Eql{+a, +b, +T}:
      both(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), V.Term.bad(T, V.Names.of(ks), rest), rest,
        both(Sl.Term.within(a, ks), Sl.Term.within(b, ks), V.Term.bad(b, V.Names.of(ks), V.Term.bad(T, V.Names.of(ks), rest)), V.Term.bad(T, V.Names.of(ks), rest), term_clean(a, ks, V.Term.bad(b, V.Names.of(ks), V.Term.bad(T, V.Names.of(ks), rest)), h), e => term_clean(b, ks, V.Term.bad(T, V.Names.of(ks), rest), e)), e2 => term_clean(T, ks, rest, e2))
    case Bk.Term.Rwt{+a, +P, +f}:
      both(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(P, ks)), Sl.Term.within(f, ks), V.Term.bad(f, V.Names.of(ks), rest), rest,
        both(Sl.Term.within(a, ks), Sl.Term.within(P, ks), V.Term.bad(P, V.Names.of(ks), V.Term.bad(f, V.Names.of(ks), rest)), V.Term.bad(f, V.Names.of(ks), rest), term_clean(a, ks, V.Term.bad(P, V.Names.of(ks), V.Term.bad(f, V.Names.of(ks), rest)), h), e => term_clean(P, ks, V.Term.bad(f, V.Names.of(ks), rest), e)), e2 => term_clean(f, ks, rest, e2))
    case Bk.Term.Var{_}:
      Sp.And{{==}, h}
    case Bk.Term.Enu{_}:
      Sp.And{{==}, h}
    case Bk.Term.Lab{_}:
      Sp.And{{==}, h}
    case Bk.Term.Efq{}:
      Sp.And{{==}, h}
    case Bk.Term.Rfl{}:
      Sp.And{{==}, h}

def first_of(-a: Bool, -rest: Bad(), x: Sp.And<Is(a), {rest == None{} : Bad()}>) -> Is(a):
  match x:
    case Sp.And{ha, _}:
      ha

def defs_clean_step(m: Bad(), +k: Bytes(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +ks: Names(), +rest: Defs(), em: {V.Term.bad(T, V.Names.of(ks), V.Term.bad(v, V.Names.of(ks), None{})) == m : Bad()},
  h: Is(V.Hints.none(V.Hint.cons(V.Hint.bad(m, k), V.Hints.bad(rest, V.Names.of(ks))))), go: Is(V.Hints.none(V.Hints.bad(rest, V.Names.of(ks)))) -> Is(Sl.Defs.within(rest, ks))) ->
  Is(Sl.Defs.within(Con{Bk.Def{k, T, v, o}, rest}, ks)):
  match m:
    case None{}:
      +n = V.Names.of(ks)
      +w = Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks))
      K.and.i(w, Sl.Defs.within(rest, ks),
        first_of(w, None{}, both(Sl.Term.within(T, ks), Sl.Term.within(v, ks), V.Term.bad(v, n, None{}), None{}, term_clean(T, ks, V.Term.bad(v, n, None{}), em), e2 => term_clean(v, ks, None{}, e2))), go(h))
    case Some{x}:
      K.ff(Is(Sl.Defs.within(Con{Bk.Def{k, T, v, o}, rest}, ks)), h)

# a book with no misnamed name names only its own defs
def defs_clean(ds: Defs(), +ks: Names(), h: Is(V.Hints.none(V.Hints.bad(ds, V.Names.of(ks))))) -> Is(Sl.Defs.within(ds, ks)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, o}, +rest}:
      +n = V.Names.of(ks)
      defs_clean_step(V.Term.bad(T, n, V.Term.bad(v, n, None{})), k, T, v, o, ks, rest, {==}, h, hr => defs_clean(rest, ks, hr))

# the core that stays said 1 of the def k of a book that fits
def def_name(m: Maybe<&2, Bk.Def>) -> Bytes():
  match m:
    case Some{Bk.Def{k, _, _, _}}:
      k
    case None{}:
      Nil{}

def def_flag(m: Maybe<&2, Bk.Def>) -> Bool:
  match m:
    case Some{Bk.Def{_, _, _, o}}:
      o
    case None{}:
      False{}

def opaque_head(+n: Bytes(), -T: Bk.Term, -v: Bk.Term, +o: Bool, +r: Defs(), +k: Bytes(), -T2: Bk.Term, -v2: Bk.Term, +g: {Some{Bk.Def{n, T, v, o}} == Some{Bk.Def{k, T2, v2, True{}}} : Maybe<&2, Bk.Def>}) ->
  Is(Sl.Defs.is_opaque(Con{Bk.Def{n, T, v, o}, r}, k)):
  +en : {n == k : Bytes()} = Equal.cong(Maybe<&2, Bk.Def>, Bytes(), m => def_name(m), Some{Bk.Def{n, T, v, o}}, Some{Bk.Def{k, T2, v2, True{}}}, g)
  +eo : {o == True{} : Bool} = Equal.cong(Maybe<&2, Bk.Def>, Bool, m => def_flag(m), Some{Bk.Def{n, T, v, o}}, Some{Bk.Def{k, T2, v2, True{}}}, g)
  %Equal.sym(Bool, o, True{}, eo) : Is(Bool.or(Bool.and(Th.Names.has([k], n), _), Sl.Defs.is_opaque(r, k)))
  %Equal.sym(Bytes(), n, k, en) : Is(Bool.or(Bool.and(Th.Names.has([k], _), True{}), Sl.Defs.is_opaque(r, k)))
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : Is(Bool.or(Bool.and(Bool.or(_, False{}), True{}), Sl.Defs.is_opaque(r, k)))
  {==}

# an opaque def of the name k makes k opaque in the book
def opaque_at(ds: Defs(), +j: Nat, +k: Bytes(), -T: Bk.Term, -v: Bk.Term, g: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, True{}}} : Maybe<&2, Bk.Def>}) -> Is(Sl.Defs.is_opaque(ds, k)):
  match ds j:
    case Nil{} _:
      K.none.some(Bk.Def, Is(False{}), Bk.Def{k, T, v, True{}}, g)
    case Con{Bk.Def{+n, T0, v0, +o}, +r} 0n:
      opaque_head(n, T0, v0, o, r, k, T, v, g)
    case Con{Bk.Def{+n, T0, v0, +o}, +r} 1n+p:
      Ns.or.r(Bool.and(Th.Names.has([k], n), o), Sl.Defs.is_opaque(r, k), opaque_at(r, p, k, T, v, g))

def kept_seal(o: Bool, +ds: Defs(), +j: Nat, +k: Bytes(), +T: Bk.Term, +v: Bk.Term, +X: Defs(), ex: {ds == X : Defs()}, g: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) ->
  Se.Seal<ds, j, X, X, Sl.Defs.is_opaque(X, k)>:
  match o:
    case True{}:
      Se.Seal.opaque{(%ex : Is(Sl.Defs.is_opaque(_, k)); opaque_at(ds, j, k, T, v, g))}
    case False{}:
      Se.Seal.both{(%Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, j), Some{Bk.Def{k, T, v, False{}}}, g) : {Se.Got.flag(_) == False{} : Bool}; {==}), Pk.heads_refl(Se.Sealed(X))}

# the core that stays got the part of ds of the closed names ks, and said 1 of its def k
def kept_at(+i: D.Instance, +world: List<&2, Bk.Term>, +hf: Sp.Fits(i), +ks: List<&2, Bytes()>, +k: Bytes(), +b: Word(8n), sa: Sp.Said.At<D.Defs.keep(D.Instance.fill(i, world), ks), k, b>, one: {V.Byte.is_one(b) == True{} : Bool},
  closed: Is(Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, world), ks), ks))) -> Sp.Kept.At<D.Instance.fill(i, world), k>:
  match sa:
    case Sp.Said.At{+n, Sp.Def.At{Bk.Def{+dk, +T, +v, +o}, +g, +nm}, told}:
      +ds = D.Instance.fill(i, world)
      +p = D.Defs.keep(ds, ks)
      +ek : {D.Defs.keep(p, ks) == p : Defs()} = Wg.keep_in(ds, ks, ks, Pb.within_self(ks))
      +g2 : {List.get(&2, Bk.Def, p, n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>} = (%nm : {List.get(&2, Bk.Def, p, n) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; g)
      +at : Sp.Def.At<p, n, k> = Sp.Def.At{Bk.Def{dk, T, v, o}, g, nm}
      +hp : Is(Th.Names.has(Sl.Defs.names(p), k)) = (%nm : Is(Th.Names.has(Sl.Defs.names(p), _)); No.has_at(p, n, Bk.Def{dk, T, v, o}, g))
      Sp.Kept.At{p, n, ks, R.found_of(p, n, b, one, told), at, Ou.has_in(Sl.Defs.names(p), ks, k, Pt.keep_names(ds, ks), hp), ek,
        (%Equal.sym(Defs(), D.Defs.keep(p, ks), p, ek) : Is(Sl.Defs.within(_, ks)); closed),
        No.once_count(ds, k, No.fill_once(i, world, hf), Ou.has_in(Sl.Defs.names(p), Sl.Defs.names(ds), k, Rc.names_in(ds, ks), hp)),
        (%Equal.sym(Defs(), D.Defs.keep(p, ks), p, ek) : Se.Seal<p, n, _, p, Sl.Defs.is_opaque(p, k)>; kept_seal(o, p, n, k, T, v, p, {==}, g2))}

# A book that fits has no hole
# ----------------------------

def open_nil(open: Names(), h: Is(V.Names.none(open))) -> {open == Nil{} : Names()}:
  match open:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      K.ff({Con{a, r} == Nil{} : Names()}, h)

def fill_nil(ds: Defs(), +w: List<&2, Bk.Term>) -> {D.Defs.fill(ds, Nil{}, w) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, v, o}, r}, D.Defs.fill(rest, Nil{}, w), rest, fill_nil(rest, w))

# the book that the core that stays gets is the book of the instance
def fits_book(i: D.Instance, hf: Sp.Fits(i)) -> {Sp.Stay.book(i) == Sl.Instance.book(i) : Defs()}:
  match i:
    case D.Instance{+ds, +open}:
      +names = Sp.Names.marked(D.Instance{ds, open})
      +bad = V.Hints.bad(ds, names)
      +a = K.and.l(Bool.and(V.Hints.none(bad), V.Names.none(open)), Bool.and(V.Names.are_once(Sl.Defs.names(ds), names), V.Index.fits(List.length(&2, Bk.Def, ds))), hf)
      +eo = open_nil(open, K.and.r(V.Hints.none(bad), V.Names.none(open), a))
      %Equal.sym(Names(), open, Nil{}, eo) : {D.Defs.fill(ds, _, V.World.given(_, ds)) == ds : Defs()}
      fill_nil(ds, Nil{})

def fits_closed(i: D.Instance, +hf: Sp.Fits(i)) -> Is(Sl.Defs.within(Sp.Stay.book(i), Sl.Defs.names(Sp.Stay.book(i)))):
  match i:
    case D.Instance{+ds, +open}:
      +names = Sp.Names.marked(D.Instance{ds, open})
      +bad = V.Hints.bad(ds, names)
      +a = K.and.l(Bool.and(V.Hints.none(bad), V.Names.none(open)), Bool.and(V.Names.are_once(Sl.Defs.names(ds), names), V.Index.fits(List.length(&2, Bk.Def, ds))), hf)
      %Equal.sym(Defs(), Sp.Stay.book(D.Instance{ds, open}), ds, fits_book(D.Instance{ds, open}, hf)) : Is(Sl.Defs.within(_, Sl.Defs.names(_)))
      defs_clean(ds, Sl.Defs.names(ds), K.and.l(V.Hints.none(bad), V.Names.none(open), a))

# the defs of ds of the names ks, which name only names of ns and none of ns outside ks, name only names of ks
def within_if(b: Bool, +k: Bytes(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Defs(), +ks: List<&2, Bytes()>, +ns: List<&2, Bytes()>, +w: Is(Sl.Defs.within(Con{Bk.Def{k, T, v, o}, rest}, ns)),
  +hc: Is(Cl.Defs.closed(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks)), V.Marks.of(ks), V.Names.of(ns))),
  go: Is(Sl.Defs.within(rest, ns)) -> Is(Cl.Defs.closed(D.Defs.keep(rest, ks), V.Marks.of(ks), V.Names.of(ns))) -> Is(Sl.Defs.within(D.Defs.keep(rest, ks), ks))) ->
  Is(Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks)), ks)):
  match b:
    case True{}:
      +ms = V.Marks.of(ks)
      +nn = V.Names.of(ns)
      +wtv = Bool.and(Sl.Term.within(T, ns), Sl.Term.within(v, ns))
      +htv = K.and.l(wtv, Sl.Defs.within(rest, ns), w)
      +cr = Bool.and(Cl.Term.closed(v, ms, nn), Cl.Defs.closed(D.Defs.keep(rest, ks), ms, nn))
      +hr = K.and.r(Cl.Term.closed(T, ms, nn), cr, hc)
      K.and.i(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(D.Defs.keep(rest, ks), ks),
        K.and.i(Sl.Term.within(T, ks), Sl.Term.within(v, ks),
          Rc.both_within(T, ks, ns, K.and.l(Sl.Term.within(T, ns), Sl.Term.within(v, ns), htv), K.and.l(Cl.Term.closed(T, ms, nn), cr, hc)),
          Rc.both_within(v, ks, ns, K.and.r(Sl.Term.within(T, ns), Sl.Term.within(v, ns), htv), K.and.l(Cl.Term.closed(v, ms, nn), Cl.Defs.closed(D.Defs.keep(rest, ks), ms, nn), hr))),
        go(K.and.r(wtv, Sl.Defs.within(rest, ns), w), K.and.r(Cl.Term.closed(v, ms, nn), Cl.Defs.closed(D.Defs.keep(rest, ks), ms, nn), hr)))
    case False{}:
      go(K.and.r(Bool.and(Sl.Term.within(T, ns), Sl.Term.within(v, ns)), Sl.Defs.within(rest, ns), w), hc)

def within_keep(ds: Defs(), +ks: List<&2, Bytes()>, +ns: List<&2, Bytes()>, w: Is(Sl.Defs.within(ds, ns)), hc: Is(Cl.Defs.closed(D.Defs.keep(ds, ks), V.Marks.of(ks), V.Names.of(ns)))) ->
  Is(Sl.Defs.within(D.Defs.keep(ds, ks), ks)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, o}, +rest}:
      within_if(Th.Names.has(ks, k), k, T, v, o, rest, ks, ns, w, hc, w2 => c2 => within_keep(rest, ks, ns, w2, c2))

# the new core that stays gets the part of the book that the names ks rest on, which names nothing else
def fresh_part(+x: Sh.Shelf, +ks: List<&2, Bytes()>, +i: D.Instance, +sf: Sp.Shelf.For<x, Sp.Stay.book(i)>, +hf: Sp.Fits(i)) -> Sp.Stay.Part<V.Stay.of(V.Part.book(V.Names.part(ks, x), x)), i>:
  +ds = Sp.Stay.book(i)
  +cs = Pt.C(x, ks)
  %Equal.sym(Defs(), V.Part.book(V.Names.part(ks, x), x), D.Defs.keep(ds, cs), Pt.book_is(x, ds, sf, ks)) : Sp.Stay.Part<V.Stay.of(_), i>
  Sp.Stay.Part{cs, within_keep(ds, cs, Sl.Defs.names(ds), fits_closed(i, hf), Pt.closed(x, ds, sf, ks)), stay_of(D.Defs.keep(ds, cs)), hf}

# What a run of the core that stays told
# --------------------------------------

def said_false(h: Bool, -ds: Defs(), -k: Bytes(), -b: Word(8n), eh: Is(Bool.not(h)), sb: Sp.Said.if(h, ds, k, b)) -> Sp.Said.At<ds, k, b>:
  match h:
    case True{}:
      K.ff(Sp.Said.At<ds, k, b>, eh)
    case False{}:
      sb

def one_put(c: Bool, +k: Bytes(), +b: Word(8n), +old: Nm.Trie<Bool>, +ones: Nm.Trie<O.One>, +i: D.Instance, +world: List<&2, Bk.Term>, +ks: List<&2, Bytes()>, +ec: {Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(k, old))) == c : Bool},
  sb: Sp.Said.if(Y.Marks.has(k, old), D.Defs.keep(D.Instance.fill(i, world), ks), k, b), os: Sp.Ones.Ok(D.Instance.fill(i, world), ones), +hf: Sp.Fits(i), +closed: Is(Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, world), ks), ks))) ->
  Sp.Ones.Ok(D.Instance.fill(i, world), V.One.kept.put(c, k, ones)):
  match c:
    case True{}:
      +n = Bool.not(Y.Marks.has(k, old))
      +p = D.Defs.keep(D.Instance.fill(i, world), ks)
      Op.set_ok(ones, D.Instance.fill(i, world), k, Some{O.One.kept{}}, kept_at(i, world, hf, ks, k, b, said_false(Y.Marks.has(k, old), p, k, b, K.and.r(V.Byte.is_one(b), n, ec), sb), K.and.l(V.Byte.is_one(b), n, ec), closed), os)
    case False{}:
      os

# each def that the core that stays said 1 of, and that it was asked for, has a Kept.At
def ones_kept(rest: Defs(), bs: Bytes(), +old: Nm.Trie<Bool>, +ones: Nm.Trie<O.One>, +i: D.Instance, +world: List<&2, Bk.Term>, +ks: List<&2, Bytes()>, said: Sp.Said.all(D.Defs.keep(D.Instance.fill(i, world), ks), rest, old, bs),
  os: Sp.Ones.Ok(D.Instance.fill(i, world), ones), +hf: Sp.Fits(i), +closed: Is(Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, world), ks), ks))) ->
  Sp.Ones.Ok(D.Instance.fill(i, world), V.Ones.kept(rest, bs, old, ones)):
  match rest bs said:
    case Con{Bk.Def{+k, T, v, o}, +more} Con{+b, +bs2} Sp.And{sb, sa}:
      +c = Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(k, old)))
      ones_kept(more, bs2, old, V.One.kept.put(c, k, ones), i, world, ks, sa, one_put(c, k, b, old, ones, i, world, ks, {==}, sb, os, hf, closed), hf, closed)
    case Nil{} _ _:
      os
    case Con{_, _} Nil{} _:
      os

def fails_add(fs: List<&2, V.Failed>, -f: V.Failed, -P: V.Failed -> Data, e: Sp.Every(V.Failed, fs, P), p: P(f)) -> Sp.Every(V.Failed, V.Fails.add(fs, f), P):
  match fs e:
    case Nil{} _:
      Sp.And{p, Unit{}}
    case Con{x, rest} Sp.And{px, e}:
      Sp.And{px, fails_add(rest, f, P, e, p)}

# the defs that the core that stays did not accept are a failure that it heard
def kept_heard(y: V.Heard, +bs: Bytes(), +j: V.Job, +i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +runs: List<&2, V.Run>, +glances: Nm.Trie<V.Glance>,
  ey: {V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{}) == y : V.Heard}, +hj: Sp.Job.Ok(i, world, x, j), +hf: Sp.Fits(i), +hst: {V.Job.stays(j) == True{} : Bool},
  +ks: List<&2, Bytes()>, closed: Is(Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, world), ks), ks)),
  said: Sp.Said.all(D.Defs.keep(D.Instance.fill(i, world), ks), V.Kept.book(V.Job.asked(j), x), V.Part.s(V.Job.old(j)), bs), h: Sp.Tried.Of<i, world, x, parts, ones, fails, runs, glances>) ->
  Sp.Tried.Ok(i, V.Tried.kept.heard(y, j, V.Tried{world, x, parts, ones, fails, runs, glances})):
  match y h:
    case V.Heard{Nil{}, _} h:
      h
    case V.Heard{Con{+w, +ws}, +s} Sp.Tried.Of{en, ex, ps, os, fs, rs, _}:
      Sp.Tried.Of{en, ex, ps, os,
        fails_add(fails, V.Failed{j, Con{w, ws}, False{}}, f => Sp.Failed.Ok(i, world, x, f), fs,
          Sp.And{hj, Sp.Heard.kept{bs, hf, hst, Equal.cong(V.Heard, V.Heard, h => V.Heard{Sp.Heard.why(h), False{}}, V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{}), V.Heard{Con{w, ws}, s}, ey), ks, closed, said}}),
        rs, Unit{}}

# a run of the core that stays, which got the closed part of the book of the names ks, keeps all that the world holds
def kept_of_ok(+bs: Bytes(), +j: V.Job, t: V.Tried, +i: D.Instance, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t), +hf: Sp.Fits(i), +hst: {V.Job.stays(j) == True{} : Bool},
  ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +ks: List<&2, Bytes()>, closed: Is(Sl.Defs.within(D.Defs.keep(Sp.Stay.book(i), ks), ks)),
  said: Sp.Said.all(D.Defs.keep(Sp.Stay.book(i), ks), V.Kept.book(V.Job.asked(j), V.Tried.x(t)), V.Part.s(V.Job.old(j)), bs)) -> Sp.Tried.Ok(i, V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t)):
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} Sp.Tried.Of{en, ex, ps, os, fs, rs, gs}:
      +ds = D.Instance.fill(i, world)
      +book = V.Kept.book(V.Job.asked(j), x)
      +old = V.Part.s(V.Job.old(j))
      +ed : {Sp.Stay.book(i) == ds : Defs()} = Equal.sym(Defs(), ds, Sp.Stay.book(i), fill_given(i, V.Tried{world, x, parts, ones, fails, runs, glances}, ew))
      +said2 : Sp.Said.all(D.Defs.keep(ds, ks), book, old, bs) = (%ed : Sp.Said.all(D.Defs.keep(_, ks), book, old, bs); said)
      +closed2 : Is(Sl.Defs.within(D.Defs.keep(ds, ks), ks)) = (%ed : Is(Sl.Defs.within(D.Defs.keep(_, ks), ks)); closed)
      kept_heard(V.Heard.of(book, bs, 0n, Nil{}, True{}), bs, j, i, world, x, parts, V.Ones.kept(book, bs, old, ones), fails, runs, glances, {==}, hj, hf, hst, ks, closed2, said2,
        Sp.Tried.Of{en, ex, ps, ones_kept(book, bs, old, ones, i, world, ks, said2, os, hf, closed2), fs, rs, gs})

# One letter for each def
# -----------------------

# the reply to an ask for one def after any commands has a letter at its byte 12
def ask_is_one(+cs: List<&2, Bytes()>, +m: U32) -> {List.length(&2, Word(8n), V.Bytes.drop(12n, L.Reply.bytes(C.Core.run(L.Command.ask(m, 1), L.Core.after(cs, C.Core.first()))))) == U32.to_nat(1) : Nat}:
  %Equal.sym(C.Reply, C.Core.run(L.Command.ask(m, 1), L.Core.after(cs, C.Core.first())), Lt.Said(m, 1, L.Core.after(cs, C.Core.first())), Lt.ask_is(m, 1, L.Core.after(cs, C.Core.first()))) :
    {List.length(&2, Word(8n), V.Bytes.drop(12n, L.Reply.bytes(_))) == U32.to_nat(1) : Nat}
  +ez : {Nat.add(U32.to_nat(1), 0n) == U32.to_nat(1) : Nat} = K.add.zero(U32.to_nat(1))
  %ez : {List.length(&2, Word(8n), V.Bytes.drop(12n, L.Reply.bytes(Lt.Said(m, 1, L.Core.after(cs, C.Core.first()))))) == _ : Nat}
  Lt.long_end(L.Commands.book(cs, Nil{}), C.Core.check(U32.to_nat(1), m, C.Reply{Nil{}, C.Core.era(U32.is_eq(1, 1), C.Core.freeze(L.Core.after(cs, C.Core.first())))}), Nat.add(U32.to_nat(1), 0n),
    Lt.long_all(U32.to_nat(1), L.Commands.book(cs, Nil{}), m, Nil{}, C.Core.era(U32.is_eq(1, 1), C.Core.freeze(L.Core.after(cs, C.Core.first()))),
      Tl.ask_era(L.Commands.book(cs, Nil{}), U32.is_eq(1, 1), C.Core.freeze(L.Core.after(cs, C.Core.first())),
        Tl.freeze(L.Commands.book(cs, Nil{}), L.Core.after(cs, C.Core.first()), Tl.after(cs, Nil{}, C.Core.first(), Tl.first())))))

def nat_ne(-A: Type, -p: Nat, h: {0n == 1n+p : Nat}) -> A:
  K.ft(A, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+p, h))

def drop_some(n: Nat, bs: Bytes(), -p: Nat, h: {List.length(&2, Word(8n), V.Bytes.drop(n, bs)) == 1n+p : Nat}) -> Is(Maybe.is_some(&2, Word(8n), L.Bytes.at(bs, n))):
  match n bs:
    case 0n Nil{}:
      nat_ne(Is(Maybe.is_some(&2, Word(8n), L.Bytes.at(Nil{}, 0n))), p, h)
    case 0n Con{_, _}:
      {==}
    case 1n+m Nil{}:
      nat_ne(Is(Maybe.is_some(&2, Word(8n), L.Bytes.at(Nil{}, 1n+m))), p, h)
    case 1n+m Con{_, rest}:
      drop_some(m, rest, p, h)

def reply_some(r: C.Reply, +cs: List<&2, Bytes()>, +m: U32, er: {C.Core.run(L.Command.ask(m, 1), L.Core.after(cs, C.Core.first())) == r : C.Reply}) ->
  Is(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, V.Reply.next(r)))):
  match r:
    case C.Reply{+bs, c2}:
      drop_some(12n, bs, 0n, (%er : {List.length(&2, Word(8n), V.Bytes.drop(12n, L.Reply.bytes(_))) == 1n : Nat}; ask_is_one(cs, m)))

def at_step(b: Bool, +n: Bytes(), +k: Bytes(), +j: U32, +rest: Defs(), eb: {Sd.Name.is_eq(n, k) == b : Bool}, hk: Is(Bool.or(b, Th.Names.has(Sl.Defs.names(rest), k))),
  go: Is(Th.Names.has(Sl.Defs.names(rest), k)) -> Is(Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, V.At.of(rest, U32.add(j, 1)))))) ->
  Is(Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{j}, V.At.of(rest, U32.add(j, 1)))))):
  match b:
    case True{}:
      +t = V.At.of(rest, U32.add(j, 1))
      +ek : {n == k : Bytes()} = Np.name.eq(n, k, eb)
      %ek : Is(Maybe.is_some(&2, U32, Nm.Trie.get(U32, _, Nm.Trie.set(U32, n, Some{j}, t))))
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, n, Nm.Trie.set(U32, n, Some{j}, t)), Some{j}, Np.get.same(U32, n, Some{j}, t)) : Is(Maybe.is_some(&2, U32, _))
      {==}
    case False{}:
      +t = V.At.of(rest, U32.add(j, 1))
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{j}, t)), Nm.Trie.get(U32, k, t), Np.get.other(U32, k, n, Some{j}, t, Np.name.sym(n, k, eb))) : Is(Maybe.is_some(&2, U32, _))
      go(hk)

# the name k of ds has an index in At.of
def at_some(ds: Defs(), +j: U32, +k: Bytes(), hk: Is(Th.Names.has(Sl.Defs.names(ds), k))) -> Is(Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, V.At.of(ds, j)))):
  match ds:
    case Nil{}:
      K.ff(Is(Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, V.At.of(Nil{}, j)))), hk)
    case Con{Bk.Def{+n, T, v, o}, +rest}:
      at_step(Sd.Name.is_eq(n, k), n, k, j, rest, {==}, hk, h => at_some(rest, U32.add(j, 1), k, h))

# an asked def of ds gets a letter
def next_some(+known: Bool, +ds: Defs(), +k: Bytes(), +m: Maybe<&2, U32>, -c: C.Core, hm: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == m : Maybe<&2, U32>}, a: After<ds, c>, hk: Is(Th.Names.has(Sl.Defs.names(ds), k))) ->
  Is(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, V.Kept.next(known, m, c)))):
  match known m:
    case True{} _:
      {==}
    case False{} None{}:
      K.ff(Is(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, V.Kept.next(False{}, None{}, c)))), (%hm : Is(Maybe.is_some(&2, U32, _)); at_some(ds, 0, k, hk)))
    case False{} Some{+m}:
      match a:
        case After{+cs, _, ec}:
          %Equal.sym(C.Core, c, L.Core.after(cs, C.Core.first()), ec) : Is(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, V.Kept.next(False{}, Some{m}, _))))
          reply_some(C.Core.run(L.Command.ask(m, 1), L.Core.after(cs, C.Core.first())), cs, m, {==})

# r: the letter b that the core said of the def k, and the core c after it, which still has the book ds
type Next.Full<known: Bool, -ds: Defs(), -k: Bytes(), -r: Letter() & C.Core> is Type:
  Next.Full{b: Word(8n), c: C.Core, e: {r == (Some{b}, c) : Letter() & C.Core}, said: Letter.Ok(known, ds, k, Some{b}), a: After<ds, c>}

def full_b(b: Letter(), c: C.Core, known: Bool, -ds: Defs(), -k: Bytes(), hs: Is(Maybe.is_some(&2, Word(8n), b)), said: Letter.Ok(known, ds, k, b), a: After<ds, c>) -> Next.Full<known, ds, k, (b, c)>:
  match b:
    case Some{b}:
      Next.Full{b, c, {==}, said, a}
    case None{}:
      K.ff(Next.Full<known, ds, k, (None{}, c)>, hs)

def full_of(-r: Letter() & C.Core, known: Bool, -ds: Defs(), -k: Bytes(), x: Next.Is<known, ds, k, r>, hs: Is(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, r)))) -> Next.Full<known, ds, k, r>:
  match x:
    case Next.Is{+b, c, +e, said, a}:
      %Equal.sym(Letter() & C.Core, r, (b, c), e) : Next.Full<known, ds, k, _>
      full_b(b, c, known, ds, k, (%e : Is(Maybe.is_some(&2, Word(8n), Pair.fst(Letter(), C.Core, _))); hs), said, a)

def next_full(+known: Bool, +ds: Defs(), +k: Bytes(), +m: Maybe<&2, U32>, c: C.Core, +hm: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == m : Maybe<&2, U32>}, +a: After<ds, c>, +fit: Fit(ds), +hk: Is(Th.Names.has(Sl.Defs.names(ds), k))) ->
  Next.Full<known, ds, k, V.Kept.next(known, m, c)>:
  full_of(V.Kept.next(known, m, c), known, ds, k, next_ok(known, ds, k, m, c, hm, a, fit), next_some(known, ds, k, m, c, hm, a, hk))

# r: the letters bs, one for each def of rest, that said all of them, and the core c after them, which still has the book ds
type Each.Full<-ds: Defs(), -rest: Defs(), -old: Nm.Trie<Bool>, -r: Bytes() & C.Core> is Type:
  Each.Full{bs: Bytes(), c: C.Core, e: {r == (bs, c) : Bytes() & C.Core}, said: Sp.Said.all(ds, rest, old, bs), el: {List.length(&2, Word(8n), bs) == List.length(&2, Bk.Def, rest) : Nat}, a: After<ds, c>}

def put_full(+b: Word(8n), -ds: Defs(), +k: Bytes(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -rest: Defs(), +old: Nm.Trie<Bool>, -r: Bytes() & C.Core, sb: Letter.Ok(Y.Marks.has(k, old), ds, k, Some{b}), h: Each.Full<ds, rest, old, r>) ->
  Each.Full<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.put(Some{b}, r)>:
  match h:
    case Each.Full{+bs, c, e, sa, el, a}:
      %Equal.sym(Bytes() & C.Core, r, (bs, c), e) : Each.Full<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.put(Some{b}, _)>
      Each.Full{Con{b, bs}, c, {==}, Sp.And{sb, sa}, Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Word(8n), bs), List.length(&2, Bk.Def, rest), el), a}

def went_full(-r: Letter() & C.Core, -ds: Defs(), +k: Bytes(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +rest: Defs(), +old: Nm.Trie<Bool>, +at: Nm.Trie<U32>, hr: Next.Full<Y.Marks.has(k, old), ds, k, r>,
  rec: @c: C.Core -> After<ds, c> -> Each.Full<ds, rest, old, V.Kept.each(rest, old, at, c)>) -> Each.Full<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.went(r, c => V.Kept.each(rest, old, at, c))>:
  match hr:
    case Next.Full{+b, c, e, sb, a}:
      %Equal.sym(Letter() & C.Core, r, (Some{b}, c), e) : Each.Full<ds, Con{Bk.Def{k, T, v, o}, rest}, old, V.Kept.went(_, c => V.Kept.each(rest, old, at, c))>
      put_full(b, ds, k, T, v, o, rest, old, V.Kept.each(rest, old, at, c), sb, rec(c, a))

# as kept_each, with one letter for each def, when each def of rest is one of ds
def each_full(rest: Defs(), +ds: Defs(), +old: Nm.Trie<Bool>, c: C.Core, +a: After<ds, c>, +fit: Fit(ds), +hin: Is(Th.Names.within(Sl.Defs.names(rest), Sl.Defs.names(ds)))) ->
  Each.Full<ds, rest, old, V.Kept.each(rest, old, V.At.of(ds, 0), c)>:
  match rest:
    case Nil{}:
      Each.Full{Nil{}, c, {==}, Unit{}, {==}, a}
    case Con{Bk.Def{+k, +T, +v, +o}, +more}:
      +at = V.At.of(ds, 0)
      +ns = Sl.Defs.names(ds)
      went_full(V.Kept.next(Y.Marks.has(k, old), Nm.Trie.get(U32, k, at), c), ds, k, T, v, o, more, old, at,
        next_full(Y.Marks.has(k, old), ds, k, Nm.Trie.get(U32, k, at), c, {==}, a, fit, K.and.l(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(more), ns), hin)),
        c2 => a2 => each_full(more, ds, old, c2, a2, fit, K.and.r(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(more), ns), hin)))

# One command for all defs
# ------------------------

def drop_nil(a: Nat) -> {V.Bytes.drop(a, Nil{}) == Nil{} : Bytes()}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def drop_drop(+a: Nat, b: Nat, bs: Bytes()) -> {V.Bytes.drop(a, V.Bytes.drop(b, bs)) == V.Bytes.drop(Nat.add(b, a), bs) : Bytes()}:
  match b bs:
    case 0n _:
      {==}
    case 1n+p Nil{}:
      drop_nil(a)
    case 1n+p Con{_, +r}:
      drop_drop(a, p, r)

def nil_con(-A: Type, -b: Word(8n), -more: Bytes(), h: {Nil{} == Con{b, more} : Bytes()}) -> A:
  nat_ne(A, List.length(&2, Word(8n), more), Equal.cong(Bytes(), Nat, l => List.length(&2, Word(8n), l), Nil{}, Con{b, more}, h))

# the letter that a drop starts with is the one at that place
def at_drop(k: Nat, bs: Bytes(), -b: Word(8n), -more: Bytes(), h: {V.Bytes.drop(k, bs) == Con{b, more} : Bytes()}) -> {L.Bytes.at(bs, k) == Some{b} : Letter()}:
  match k bs:
    case 0n _:
      Equal.cong(Bytes(), Letter(), l => L.Bytes.at(l, 0n), bs, Con{b, more}, h)
    case 1n+p Nil{}:
      nil_con({L.Bytes.at(Nil{}, 1n+p) == Some{b} : Letter()}, b, more, h)
    case 1n+p Con{_, +r}:
      at_drop(p, r, b, more, h)

def drop_next(k: Nat, bs: Bytes(), -b: Word(8n), -more: Bytes(), h: {V.Bytes.drop(k, bs) == Con{b, more} : Bytes()}) -> {V.Bytes.drop(1n+k, bs) == more : Bytes()}:
  match k bs:
    case 0n _:
      Equal.cong(Bytes(), Bytes(), l => V.Bytes.drop(1n, l), bs, Con{b, more}, h)
    case 1n+p Nil{}:
      nil_con({V.Bytes.drop(1n+(1n+p), Nil{}) == more : Bytes()}, b, more, h)
    case 1n+p Con{_, +r}:
      drop_next(p, r, b, more, h)

def Asked(+m: Nat, +cs: List<&2, Bytes()>) -> C.Reply:
  C.Core.run(L.Command.ask(0, U32.from_nat(m)), L.Core.after(cs, C.Core.first()))

# the letter at the index n of the reply to the ask for all defs below m, of the def k at the index n0 = n
def drop_full(
  +k: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +more: Defs(), +bs: Bytes(), +i: Nat, +ds: Defs(), +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), +m: Nat, +B: Bytes(), c2: C.Core,
  +eb: {bs == V.Bytes.drop(Nat.add(12n, i), B) : Bytes()}, +er: {Asked(m, cs) == C.Reply{B, c2} : C.Reply}, +a2: After<ds, c2>, +fit: Fit(ds),
  +hin: Is(Th.Names.within(Sl.Defs.names(Con{Bk.Def{k, T, v, o}, more}), Sl.Defs.names(ds))),
  ok: Bool, bs2: Bytes(), +n: Nat, +n0: Nat, +en: {n == n0 : Nat}, +d: Bk.Def, +g: {List.get(&2, Bk.Def, ds, n0) == Some{d} : Maybe<&2, Bk.Def>}, +nm: {L.Def.name(d) == k : Bytes()},
  +eok: {Nat.is_le(i, n) == ok : Bool}, +ebs: {V.Bytes.drop(Nat.sub(n, i), bs) == bs2 : Bytes()},
  rec: @n2: Nat -> @b2: Bytes() -> @c3: C.Core -> {b2 == V.Bytes.drop(Nat.add(12n, n2), B) : Bytes()} -> {Asked(m, cs) == C.Reply{B, c3} : C.Reply} -> After<ds, c3> -> Each.Full<ds, more, Nm.Trie.empty{}, V.Kept.walk(more, b2, n2, V.At.of(ds, 0), c3)>) ->
  Each.Full<ds, Con{Bk.Def{k, T, v, o}, more}, Nm.Trie.empty{}, V.Kept.drop(ok, bs2, n, c2, n2 => b2 => c => V.Kept.walk(more, b2, n2, V.At.of(ds, 0), c), c => V.Kept.each(Con{Bk.Def{k, T, v, o}, more}, Nm.Trie.empty{}, V.At.of(ds, 0), c))>:
  match ok bs2:
    case True{} Con{+b, +rest2}:
      +es : {Nat.add(i, Nat.sub(n, i)) == n : Nat} = K.le.sub(i, n, eok)
      +ed : {V.Bytes.drop(Nat.sub(n, i), V.Bytes.drop(Nat.add(12n, i), B)) == V.Bytes.drop(Nat.add(Nat.add(12n, i), Nat.sub(n, i)), B) : Bytes()} = drop_drop(Nat.sub(n, i), Nat.add(12n, i), B)
      +e1 : {V.Bytes.drop(Nat.add(12n, n), B) == Con{b, rest2} : Bytes()} =
        (%es : {V.Bytes.drop(Nat.add(12n, _), B) == Con{b, rest2} : Bytes()};
         (%ed : {_ == Con{b, rest2} : Bytes()};
          (%eb : {V.Bytes.drop(Nat.sub(n, i), _) == Con{b, rest2} : Bytes()}; ebs)))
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
  +hin: Is(Th.Names.within(Sl.Defs.names(Con{Bk.Def{k, T, v, o}, more}), Sl.Defs.names(ds))),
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

def step_full(
  +k: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +more: Defs(), +bs: Bytes(), +i: Nat, +ds: Defs(), +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), +m: Nat, +B: Bytes(), c2: C.Core,
  +eb: {bs == V.Bytes.drop(Nat.add(12n, i), B) : Bytes()}, +er: {Asked(m, cs) == C.Reply{B, c2} : C.Reply}, +a2: After<ds, c2>, +fit: Fit(ds),
  +hin: Is(Th.Names.within(Sl.Defs.names(Con{Bk.Def{k, T, v, o}, more}), Sl.Defs.names(ds))),
  mm: Maybe<&2, U32>, em: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == mm : Maybe<&2, U32>},
  rec: @n2: Nat -> @b2: Bytes() -> @c3: C.Core -> {b2 == V.Bytes.drop(Nat.add(12n, n2), B) : Bytes()} -> {Asked(m, cs) == C.Reply{B, c3} : C.Reply} -> After<ds, c3> -> Each.Full<ds, more, Nm.Trie.empty{}, V.Kept.walk(more, b2, n2, V.At.of(ds, 0), c3)>) ->
  Each.Full<ds, Con{Bk.Def{k, T, v, o}, more}, Nm.Trie.empty{}, V.Kept.step(mm, i, bs, c2, n2 => b2 => c => V.Kept.walk(more, b2, n2, V.At.of(ds, 0), c), c => V.Kept.each(Con{Bk.Def{k, T, v, o}, more}, Nm.Trie.empty{}, V.At.of(ds, 0), c))>:
  match mm:
    case None{}:
      each_full(Con{Bk.Def{k, T, v, o}, more}, ds, Nm.Trie.empty{}, c2, a2, fit, hin)
    case Some{+jj}:
      step_at(k, T, v, o, more, bs, i, ds, cs, read, m, B, c2, eb, er, a2, fit, hin, jj, at_of(ds, 0n, k, jj, em), rec)

# the letters that the walk reads from the reply bs to the ask for all defs below m, from the index i on
def walk_full(rest: Defs(), +bs: Bytes(), +i: Nat, +ds: Defs(), +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), +m: Nat, +B: Bytes(), c2: C.Core,
  +eb: {bs == V.Bytes.drop(Nat.add(12n, i), B) : Bytes()}, +er: {Asked(m, cs) == C.Reply{B, c2} : C.Reply}, +a2: After<ds, c2>, +fit: Fit(ds),
  +hin: Is(Th.Names.within(Sl.Defs.names(rest), Sl.Defs.names(ds)))) ->
  Each.Full<ds, rest, Nm.Trie.empty{}, V.Kept.walk(rest, bs, i, V.At.of(ds, 0), c2)>:
  match rest:
    case Nil{}:
      Each.Full{Nil{}, c2, {==}, Unit{}, {==}, a2}
    case Con{Bk.Def{+k, +T, +v, +o}, +more}:
      +ns = Sl.Defs.names(ds)
      step_full(k, T, v, o, more, bs, i, ds, cs, read, m, B, c2, eb, er, a2, fit, hin, Nm.Trie.get(U32, k, V.At.of(ds, 0)), {==},
        n2 => b2 => c3 => e2 => er3 => a3 => walk_full(more, b2, n2, ds, cs, read, m, B, c3, e2, er3, a3, fit, K.and.r(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(more), ns), hin)))

def read_full(r: C.Reply, +ds: Defs(), +cs: List<&2, Bytes()>, +read: Af.Reads(ds, cs), +m: Nat, +bk: Defs(), +er: {Asked(m, cs) == r : C.Reply}, +fit: Fit(ds),
  +hin: Is(Th.Names.within(Sl.Defs.names(bk), Sl.Defs.names(ds)))) -> Each.Full<ds, bk, Nm.Trie.empty{}, V.Kept.read(r, bk, V.At.of(ds, 0))>:
  match r:
    case C.Reply{+B, c2}:
      +a = L.Command.ask(0, U32.from_nat(m))
      +ec : {L.Reply.core(C.Core.run(a, L.Core.after(cs, C.Core.first()))) == c2 : C.Core} = Equal.cong(C.Reply, C.Core, r => L.Reply.core(r), C.Core.run(a, L.Core.after(cs, C.Core.first())), C.Reply{B, c2}, er)
      walk_full(bk, V.Bytes.drop(12n, B), 0n, ds, cs, read, m, B, c2, {==}, er,
        After{List.append(&2, Bytes(), cs, [a]), Af.reads_snoc(ds, cs, 0, U32.from_nat(m), read),
          (%ec : Af.Is.after(_, List.append(&2, Bytes(), cs, [a])); Af.after_next(cs, a, L.Core.after(cs, C.Core.first()), {==}))}, fit, hin)

# a part with no names marks no name
def empty_s(old: V.Part, mo: Sp.Part.Marked(old), h: Is(V.Part.is_empty(old))) -> {V.Part.s(old) == Nm.Trie.empty{} : Nm.Trie<Bool>}:
  match old:
    case V.Part{Nil{}, _}:
      mo
    case V.Part{Con{_, _}, s}:
      K.ff({s == Nm.Trie.empty{} : Nm.Trie<Bool>}, h)

def ask_read(+m: Nat, +bk: Defs(), +ds: Defs(), c: C.Core, a: After<ds, c>, +fit: Fit(ds), +hin: Is(Th.Names.within(Sl.Defs.names(bk), Sl.Defs.names(ds)))) ->
  Each.Full<ds, bk, Nm.Trie.empty{}, V.Kept.read(C.Core.run(L.Command.ask(0, U32.from_nat(m)), c), bk, V.At.of(ds, 0))>:
  match a:
    case After{+cs, +read, ec}:
      %Equal.sym(C.Core, c, L.Core.after(cs, C.Core.first()), ec) : Each.Full<ds, bk, Nm.Trie.empty{}, V.Kept.read(C.Core.run(L.Command.ask(0, U32.from_nat(m)), _), bk, V.At.of(ds, 0))>
      read_full(Asked(m, cs), ds, cs, read, m, bk, {==}, fit, hin)

def ask_full(all: Bool, +old: V.Part, he: Is(all) -> Is(V.Part.is_empty(old)), mo: Sp.Part.Marked(old), +m: Nat, +bk: Defs(), +ds: Defs(), c: C.Core, a: After<ds, c>, +fit: Fit(ds),
  +hin: Is(Th.Names.within(Sl.Defs.names(bk), Sl.Defs.names(ds)))) -> Each.Full<ds, bk, V.Part.s(old), V.Kept.ask(all, m, bk, V.Part.s(old), V.At.of(ds, 0), c)>:
  match all:
    case False{}:
      each_full(bk, ds, V.Part.s(old), c, a, fit, hin)
    case True{}:
      +es : {V.Part.s(old) == Nm.Trie.empty{} : Nm.Trie<Bool>} = empty_s(old, mo, he({==}))
      %Equal.sym(Nm.Trie<Bool>, V.Part.s(old), Nm.Trie.empty{}, es) : Each.Full<ds, bk, _, V.Kept.ask(True{}, m, bk, _, V.At.of(ds, 0), c)>
      ask_read(m, bk, ds, c, a, fit, hin)

# the letters of the core that stays for a job, one for each asked def: what it said of each
def kept_job_full(j: V.Job, +x: Sh.Shelf, +ds: Defs(), c: C.Core, +at: Nm.Trie<U32>, ka: Kept.Is<ds, c, at>, +fit: Fit(ds), +hin: Is(Th.Names.within(Sl.Defs.names(V.Kept.book(V.Job.asked(j), x)), Sl.Defs.names(ds))),
  mo: Sp.Part.Marked(V.Job.old(j))) -> Each.Full<ds, V.Kept.book(V.Job.asked(j), x), V.Part.s(V.Job.old(j)), V.Kept.job(j, x, at, c)>:
  match j ka:
    case V.Job{+asked, _, +old, _, _, _} Kept.Is{a, ea}:
      +bk = V.Kept.book(asked, x)
      +at0 = V.At.of(ds, 0)
      +m = V.Kept.top(bk, at0, 0n)
      +n = List.length(&2, Bk.Def, bk)
      +rest = Bool.and(Nat.is_lt(0n, m), Nat.is_le(m, Nat.add(n, n)))
      %Equal.sym(Nm.Trie<U32>, at, at0, ea) : Each.Full<ds, bk, V.Part.s(old), V.Kept.ask(Bool.and(V.Part.is_empty(old), Bool.and(Nat.is_lt(0n, V.Kept.top(bk, _, 0n)), Nat.is_le(V.Kept.top(bk, _, 0n), Nat.add(n, n)))), V.Kept.top(bk, _, 0n), bk, V.Part.s(old), _, c)>
      ask_full(Bool.and(V.Part.is_empty(old), rest), old, u => K.and.l(V.Part.is_empty(old), rest, u), mo, m, bk, ds, c, a, fit, hin)

def full_is(-ds: Defs(), -rest: Defs(), -old: Nm.Trie<Bool>, -r: Bytes() & C.Core, x: Each.Full<ds, rest, old, r>) -> Each.Is<ds, rest, old, r>:
  match x:
    case Each.Full{bs, c, e, said, _, a}:
      Each.Is{bs, c, e, said, a}

# the letters of the core that stays for a job: what it said of each asked def
def kept_job(j: V.Job, +x: Sh.Shelf, +ds: Defs(), c: C.Core, +at: Nm.Trie<U32>, ka: Kept.Is<ds, c, at>, +fit: Fit(ds), +hin: Is(Th.Names.within(Sl.Defs.names(V.Kept.book(V.Job.asked(j), x)), Sl.Defs.names(ds))),
  mo: Sp.Part.Marked(V.Job.old(j))) -> Each.Is<ds, V.Kept.book(V.Job.asked(j), x), V.Part.s(V.Job.old(j)), V.Kept.job(j, x, at, c)>:
  full_is(ds, V.Kept.book(V.Job.asked(j), x), V.Part.s(V.Job.old(j)), V.Kept.job(j, x, at, c), kept_job_full(j, x, ds, c, at, ka, fit, hin, mo))

# The part that the core that stays got
# -------------------------------------

def keep_len_if(b: Bool, -d: Bk.Def, +rest: Defs(), +ks: List<&2, Bytes()>, h: Is(Nat.is_le(List.length(&2, Bk.Def, D.Defs.keep(rest, ks)), List.length(&2, Bk.Def, rest)))) ->
  Is(Nat.is_le(List.length(&2, Bk.Def, D.Defs.keep.if(b, d, D.Defs.keep(rest, ks))), 1n+List.length(&2, Bk.Def, rest))):
  match b:
    case True{}:
      h
    case False{}:
      K.le.succ(List.length(&2, Bk.Def, D.Defs.keep(rest, ks)), List.length(&2, Bk.Def, rest), h)

def keep_len(ds: Defs(), +ks: List<&2, Bytes()>) -> Is(Nat.is_le(List.length(&2, Bk.Def, D.Defs.keep(ds, ks)), List.length(&2, Bk.Def, ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      keep_len_if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, rest, ks, keep_len(rest, ks))

# each index of a part of a book that fits is one that a command can name
def fit_keep(+ds: Defs(), +ks: List<&2, Bytes()>, f: Fit(ds)) -> Fit(D.Defs.keep(ds, ks)):
  +n = List.length(&2, Bk.Def, D.Defs.keep(ds, ks))
  +l = List.length(&2, Bk.Def, ds)
  Lt.index_fits(n, Nu.fits.le(32n, n, l, keep_len(ds, ks), index_back(l, f)))

def at_has(+ds: Defs(), -k: Bytes(), -m: U32, x: At.Of<ds, k, m, 0n>) -> Is(Th.Names.has(Sl.Defs.names(ds), k)):
  match x:
    case At.Of{+n, Sp.Def.At{+d, +g, nm}, _}:
      %nm : Is(Th.Names.has(Sl.Defs.names(ds), _))
      No.has_at(ds, n, d, g)

def some_has(m: Maybe<&2, U32>, +ds: Defs(), +k: Bytes(), em: {Nm.Trie.get(U32, k, V.At.of(ds, 0)) == m : Maybe<&2, U32>}, h: Is(Maybe.is_some(&2, U32, m))) -> Is(Th.Names.has(Sl.Defs.names(ds), k)):
  match m:
    case None{}:
      K.ff(Is(Th.Names.has(Sl.Defs.names(ds), k)), h)
    case Some{+m}:
      at_has(ds, k, m, at_of(ds, 0n, k, m, em))

# each name that has an index in the core that stays is a name of its book
def held_in(ks: List<&2, Bytes()>, +ds: Defs(), +h: Is(V.Names.held(ks, V.At.of(ds, 0)))) -> Is(Th.Names.within(ks, Sl.Defs.names(ds))):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +at = V.At.of(ds, 0)
      +a = Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, at))
      K.and.i(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(rest, Sl.Defs.names(ds)), some_has(Nm.Trie.get(U32, k, at), ds, k, {==}, K.and.l(a, V.Names.held(rest, at), h)),
        held_in(rest, ds, K.and.r(a, V.Names.held(rest, at), h)))

# the asked defs of a run whose names all have an index in the core that stays, which got the part p, are defs of p
def held_book_in(+asked: List<&2, Bytes()>, +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +p: Defs(), h: Is(V.Names.held(asked, V.At.of(p, 0)))) ->
  Is(Th.Names.within(Sl.Defs.names(V.Kept.book(asked, x)), Sl.Defs.names(p))):
  %Equal.sym(Defs(), V.Kept.book(asked, x), D.Defs.keep(ds, asked), Sf.take(x, ds, sf, asked)) : Is(Th.Names.within(Sl.Defs.names(_), Sl.Defs.names(p)))
  Re.in_two(Sl.Defs.names(D.Defs.keep(ds, asked)), asked, Sl.Defs.names(p), Pt.keep_names(ds, asked), held_in(asked, p, h))
