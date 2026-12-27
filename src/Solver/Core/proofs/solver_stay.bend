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
import ../rest.bend as Y
import ./laws.bend as Lp
import ./solver_check.bend as Ck
import ./solver_whole.bend as Wh
import ./solver_shelf.bend as Sf
import ./after.bend as Af
import ./conv_open.bend as Co
import ./solver_letters.bend as Lt
import ./store_grow.bend as Gr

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

# the core that stays, or a new one for the book of the shelf, when that book is ds
def stay_or(fits: Bool, st: V.Stay, +x: Sh.Shelf, +ds: Defs(), hx: Is(fits) -> {Sh.Shelf.defs(x) == ds : Defs()}, h: Sp.Stay.Ok(st, ds)) -> Sp.Stay.Ok(V.Stay.or(fits, st, x), ds):
  match fits st:
    case True{} V.Stay.none{}:
      %Equal.sym(Defs(), Sh.Shelf.defs(x), ds, hx({==})) : Sp.Stay.Ok(V.Stay.of(_), ds)
      stay_of(ds)
    case True{} V.Stay.kept{c, at}:
      h
    case False{} _:
      Unit{}

def compiled_stay(+c: V.Compiled, +i: D.Instance, r: Sp.Represents(c, i)) -> Sp.Stay.Ok(V.Compiled.stay(c), Sp.Stay.book(i)):
  match c r:
    case V.Compiled{+j, +names, +bad, _, _, V.Tried{+world, +x, _, _, _, _, _}, _, _} Sp.Compiled.Of{ei, _, _, eg, _, _, Sp.Tried.Of{_, ex, _, _, _, _, _}, _, _}:
      %Equal.sym(D.Instance, j, i, ei) : Sp.Stay.Ok(V.Stay.or(V.Instance.fits(_, names, bad), V.Stay.none{}, x), Sp.Stay.book(i))
      stay_or(V.Instance.fits(i, names, bad), V.Stay.none{}, x, Sp.Stay.book(i),
        u => (%eg : {Sh.Shelf.defs(x) == D.Instance.fill(i, _) : Defs()}; Sf.defs(x, D.Instance.fill(i, world), ex)), Unit{})

# The index of a name
# -------------------

# each index of the book ds is one that a command can name
def Fit(ds: Defs()) -> Data:
  Is(V.Index.fits(List.length(&2, Bk.Def, ds)))

def index_back(+n: Nat, h: Is(V.Index.fits(n))) -> {Nu.fits(32n, n) == True{} : Bool}:
  %Equal.sym(Nat, n, U32.to_nat(U32.from_nat(n)), K.eq.nat(n, U32.to_nat(U32.from_nat(n)), (%Lt.add_none(U32.from_nat(n)) : {Nat.is_eq(n, U32.to_nat(_)) == True{} : Bool}; h))) : {Nu.fits(32n, _) == True{} : Bool}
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
      At.Of{1n+n, Sp.Def.At{e, get, name}, (%K.add.succ(n, j) : {m == U32.from_nat(_) : U32}; e2)}

def at_name(b: Bool, +k: Bytes(), +n: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +j: Nat, +m: U32, eb: {Sd.Name.is_eq(k, n) == b : Bool},
  h: {Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, V.At.of(rest, U32.add(U32.from_nat(j), 1)))) == Some{m} : Maybe<&2, U32>},
  go: {Nm.Trie.get(U32, k, V.At.of(rest, U32.from_nat(1n+j))) == Some{m} : Maybe<&2, U32>} -> At.Of<rest, k, m, 1n+j>) -> At.Of<Con{Bk.Def{n, T, v, o}, rest}, k, m, j>:
  match b:
    case True{}:
      +ek = Np.name.eq(k, n, eb)
      +t = V.At.of(rest, U32.add(U32.from_nat(j), 1))
      +h2 : {Nm.Trie.get(U32, n, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)) == Some{m} : Maybe<&2, U32>} = (%ek : {Nm.Trie.get(U32, _, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)) == Some{m} : Maybe<&2, U32>}; h)
      +e = Equal.trans(Maybe<&2, U32>, Some{U32.from_nat(j)}, Nm.Trie.get(U32, n, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Some{m}, Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, n, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Some{U32.from_nat(j)}, Np.get.same(U32, n, Some{U32.from_nat(j)}, t)), h2)
      At.Of{0n, Sp.Def.At{Bk.Def{n, T, v, o}, {==}, Equal.sym(Bytes(), k, n, ek)}, some_eq(U32.from_nat(j), m, e)}
    case False{}:
      +t = V.At.of(rest, U32.add(U32.from_nat(j), 1))
      +h2 = Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, k, t), Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Some{m}, Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Nm.Trie.get(U32, k, t), Np.get.other(U32, k, n, Some{U32.from_nat(j)}, t, eb)), h)
      at_next(Bk.Def{n, T, v, o}, rest, k, m, j, go((%Co.add_one(U32.from_nat(j)) : {Nm.Trie.get(U32, k, V.At.of(rest, _)) == Some{m} : Maybe<&2, U32>}; h2)))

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
  %U32.add_comm(0, U32.from_nat(n)) : {n == U32.to_nat(_) : Nat}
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
      Next.Is{L.Bytes.at(bs, 12n), c2, {==},
        letter(L.Bytes.at(bs, 12n), ds, k, m, cs, read, x, fit, Equal.cong(C.Reply, Letter(), r => L.Bytes.at(L.Reply.bytes(r), 12n), C.Core.run(a, L.Core.after(cs, C.Core.first())), C.Reply{bs, c2}, er)),
        After{List.append(&2, Bytes(), cs, [a]), Af.reads_snoc(ds, cs, m, 1, read),
          (%Equal.cong(C.Reply, C.Core, r => L.Reply.core(r), C.Core.run(a, L.Core.after(cs, C.Core.first())), C.Reply{bs, c2}, er) : Af.Is.after(_, List.append(&2, Bytes(), cs, [a]));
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

# r: what the core that stays heard for the job, h, and the core c after it, which still has the book ds
type Job.Is<-i: D.Instance, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -j: V.Job, -ds: Defs(), -r: V.Heard & C.Core> is Type:
  Job.Is{h: V.Heard, c: C.Core, e: {r == (h, c) : V.Heard & C.Core}, heard: Sp.Heard.Of<i, world, x, j, h>, a: After<ds, c>}

def heard_each(-r: Bytes() & C.Core, +i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +j: V.Job, +ds: Defs(), +ed: {D.Instance.fill(i, world) == ds : Defs()}, +hf: Sp.Fits(i), +hst: {V.Job.stays(j) == True{} : Bool},
  h: Each.Is<ds, V.Part.book(V.Job.p(j), x), V.Part.s(V.Job.old(j)), r>) -> Job.Is<i, world, x, j, ds, V.Kept.heard(V.Part.book(V.Job.p(j), x), r)>:
  match h:
    case Each.Is{+bs, c, e, said, a}:
      +part = V.Part.book(V.Job.p(j), x)
      %Equal.sym(Bytes() & C.Core, r, (bs, c), e) : Job.Is<i, world, x, j, ds, V.Kept.heard(part, _)>
      Job.Is{V.Heard.of(part, bs, 0n, Nil{}, True{}), c, {==},
        Sp.Heard.kept{bs, hf, hst, {==}, (%Equal.sym(Defs(), D.Instance.fill(i, world), ds, ed) : Sp.Said.all(_, part, V.Part.s(V.Job.old(j)), bs); said)}, a}

def heard_if(all: Bool, +asked: List<&2, Bytes()>, +p: V.Part, +old: V.Part, +step: Nat, +choices: List<&2, Sl.Choice>, +fit2: Bool, +i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ds: Defs(), c: C.Core, +at: Nm.Trie<U32>,
  +ka: Kept.Is<ds, c, at>, +ed: {D.Instance.fill(i, world) == ds : Defs()}, +hf: Sp.Fits(i), +hst: {V.Job.stays(V.Job{asked, p, old, step, choices, fit2}) == True{} : Bool}, +fit: Fit(ds),
  eall: {Y.Names.in(V.Part.ks(p), V.Part.s(old)) == all : Bool}) -> Job.Is<i, world, x, V.Job{asked, p, old, step, choices, fit2}, ds, V.Kept.heard.if(all, p, old, x, at, c)>:
  match all ka:
    case True{} Kept.Is{a, _}:
      Job.Is{V.Heard{Nil{}, True{}}, c, {==},
        Sp.Heard.fresh{(%Equal.sym(Bool, Y.Names.in(V.Part.ks(p), V.Part.s(old)), True{}, eall) : {V.Job.heard.if(_, p, old, step, x) == V.Heard{Nil{}, True{}} : V.Heard}; {==})}, a}
    case False{} Kept.Is{a, ea}:
      +part = V.Part.book(p, x)
      %Equal.sym(Nm.Trie<U32>, at, V.At.of(ds, 0), ea) : Job.Is<i, world, x, V.Job{asked, p, old, step, choices, fit2}, ds, V.Kept.heard(part, V.Kept.each(part, V.Part.s(old), _, c))>
      heard_each(V.Kept.each(part, V.Part.s(old), V.At.of(ds, 0), c), i, world, x, V.Job{asked, p, old, step, choices, fit2}, ds, ed, hf, hst, kept_each(part, ds, V.Part.s(old), c, a, fit))

# what the core that stays heard for a job: the letters are what it said of each def
def kept_job(j: V.Job, +i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ds: Defs(), c: C.Core, +at: Nm.Trie<U32>, +ka: Kept.Is<ds, c, at>, +ed: {D.Instance.fill(i, world) == ds : Defs()}, +hf: Sp.Fits(i),
  +hst: {V.Job.stays(j) == True{} : Bool}, +fit: Fit(ds)) -> Job.Is<i, world, x, j, ds, V.Kept.job(j, x, at, c)>:
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit2}:
      heard_if(Y.Names.in(V.Part.ks(p), V.Part.s(old)), asked, p, old, step, choices, fit2, i, world, x, ds, c, at, ka, ed, hf, hst, fit, {==})

# what the core that stays heard, and that it still has the book after
def Went.Ok(-i: D.Instance, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -j: V.Job, -ds: Defs(), -at: Nm.Trie<U32>, r: V.Heard & C.Core) -> Type:
  Sigma<Sp.Heard.Of<i, world, x, j, Pair.fst(V.Heard, C.Core, r)>, _ => Sp.Stay.Ok(V.Stay.kept{Pair.snd(V.Heard, C.Core, r), at}, ds)>

def job_went(-r: V.Heard & C.Core, -i: D.Instance, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -j: V.Job, -ds: Defs(), -at: Nm.Trie<U32>, ea: {at == V.At.of(ds, 0) : Nm.Trie<U32>}, h: Job.Is<i, world, x, j, ds, r>) ->
  Went.Ok(i, world, x, j, ds, at, r):
  match h:
    case Job.Is{y, c, e, heard, a}:
      %Equal.sym(V.Heard & C.Core, r, (y, c), e) : Went.Ok(i, world, x, j, ds, at, _)
      Tuple{heard, after_stay(c, at, ds, a, ea)}

def fill_given(+i: D.Instance, +t: V.Tried, ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}) -> {D.Instance.fill(i, V.Tried.world(t)) == Sp.Stay.book(i) : Defs()}:
  Equal.cong(List<&2, Bk.Term>, Defs(), w => D.Instance.fill(i, w), V.Tried.world(t), V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)), ew)

# what the core that stays heard for a job of the world that the book gives, and that it still has the book after
def kept_job_ok(+j: V.Job, +i: D.Instance, +t: V.Tried, c: C.Core, +at: Nm.Trie<U32>, hs: Sp.Stay.Ok(V.Stay.kept{c, at}, Sp.Stay.book(i)),
  ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +hf: Sp.Fits(i), +hst: {V.Job.stays(j) == True{} : Bool}) ->
  Sigma<Sp.Heard.Of<i, V.Tried.world(t), V.Tried.x(t), j, Pair.fst(V.Heard, C.Core, V.Kept.job(j, V.Tried.x(t), at, c))>, _ => Sp.Stay.Ok(V.Stay.kept{Pair.snd(V.Heard, C.Core, V.Kept.job(j, V.Tried.x(t), at, c)), at}, Sp.Stay.book(i))>:
  +ds = Sp.Stay.book(i)
  +ka = stay_kept(c, at, ds, hs)
  job_went(V.Kept.job(j, V.Tried.x(t), at, c), i, V.Tried.world(t), V.Tried.x(t), j, ds, at, Kept.Is.ea(ds, c, at, ka),
    kept_job(j, i, V.Tried.world(t), V.Tried.x(t), ds, c, at, ka, fill_given(i, t, ew), hf, hst, fits_fit(i, hf)))

# What the core that stays proves of a part
# -----------------------------------------

def Names() -> Data:
  List<&2, Bytes()>

# all letters are 1: the part is one that the solver can keep
def kept_all(+i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Instance.fill(i, world)>, +j: V.Job, +hj: Sp.Job.Ok(i, world, x, j), +bs: Bytes(), +hf: Sp.Fits(i),
  e: {V.Heard.of(V.Part.book(V.Job.p(j), x), bs, 0n, Nil{}, True{}) == V.Heard{Nil{}, True{}} : V.Heard},
  said: Sp.Said.all(D.Instance.fill(i, world), V.Part.book(V.Job.p(j), x), V.Part.s(V.Job.old(j)), bs)) -> Sp.Part.Ok(i, world, V.Job.p(j)):
  ?TODO

# the parts of the defs ks that rest on no refused def are ones that the solver can keep
def kept_fine(ks: Names(), +sure: Bool, +why: List<&2, V.Why>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +i: D.Instance, +world: List<&2, Bk.Term>, +ex: Sp.Shelf.For<x, D.Instance.fill(i, world)>, +j: V.Job,
  hp: {Th.Names.within(ks, Sp.Part.ks(V.Job.p(j))) == True{} : Bool}, +hj: Sp.Job.Ok(i, world, x, j), +bs: Bytes(), +hf: Sp.Fits(i),
  e: {V.Heard.of(V.Part.book(V.Job.p(j), x), bs, 0n, Nil{}, True{}) == V.Heard{why, sure} : V.Heard},
  said: Sp.Said.all(D.Instance.fill(i, world), V.Part.book(V.Job.p(j), x), V.Part.s(V.Job.old(j)), bs),
  h: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, world, p))) -> Sp.Every(V.Part, V.Parts.fine(ks, sure, why, x, parts), p => Sp.Part.Ok(i, world, p)):
  ?TODO

# The core that stays is there only when the instance fits
# --------------------------------------------------------

def Stay.Fits(+i: D.Instance, st: V.Stay) -> Data:
  match st:
    case V.Stay.none{}:
      Unit
    case V.Stay.kept{_, _}:
      Sp.Fits(i)

def or_fits(fits: Bool, st: V.Stay, -x: Sh.Shelf, +i: D.Instance, hf: {fits == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}) -> Stay.Fits(i, V.Stay.or(fits, st, x)):
  match fits st:
    case True{} V.Stay.none{}:
      Equal.sym(Bool, True{}, V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))), hf)
    case True{} V.Stay.kept{_, _}:
      Equal.sym(Bool, True{}, V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))), hf)
    case False{} _:
      Unit{}

# r: the core that stays or a new one, st, which has the book ds and is there only when the instance fits
type Or.Is<-i: D.Instance, -ds: Defs(), -r: V.Stay> is Type:
  Or.Is{st: V.Stay, e: {r == st : V.Stay}, hs: Sp.Stay.Ok(st, ds), sf: Stay.Fits(i, st)}

def or_is(fits: Bool, st: V.Stay, +x: Sh.Shelf, +ds: Defs(), +i: D.Instance, hx: Is(fits) -> {Sh.Shelf.defs(x) == ds : Defs()}, h: Sp.Stay.Ok(st, ds),
  +hf: {fits == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}) -> Or.Is<i, ds, V.Stay.or(fits, st, x)>:
  match fits st:
    case True{} V.Stay.none{}:
      Or.Is{V.Stay.or(True{}, V.Stay.none{}, x), {==}, stay_or(True{}, V.Stay.none{}, x, ds, hx, h), or_fits(True{}, V.Stay.none{}, x, i, hf)}
    case True{} V.Stay.kept{c, +at}:
      Or.Is{V.Stay.kept{c, at}, {==}, h, Equal.sym(Bool, True{}, V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))), hf)}
    case False{} _:
      Or.Is{V.Stay.none{}, {==}, Unit{}, Unit{}}
