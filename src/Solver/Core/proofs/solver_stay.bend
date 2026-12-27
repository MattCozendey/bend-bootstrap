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
import ./solver_named.bend as Bo
import ./solver_names.bend as Ns
import ./run_clear.bend as Rc
import ./solver_run.bend as Ru
import ./part_known.bend as Pk
import ./part_proof.bend as Pp
import ./part_piece.bend as Pi
import ./solver_part.bend as Pt
import ./solver_index.bend as Ix
import ./solver_closed.bend as Cl
import ./solver_every.bend as E
import ./edit_refs.bend as R
import ./sealed.bend as Se
import ../../../Theory/proofs/part.bend as Pa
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

# Each name once
# --------------

def none_true(h: {None{} == Some{True{}} : Maybe<&2, Bool>}) -> Empty:
  K.none.some(Bool, Empty, True{}, h)

def bool_of(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      b
    case None{}:
      False{}

def false_true(h: {Some{False{}} == Some{True{}} : Maybe<&2, Bool>}) -> Empty:
  K.ff(Empty, Equal.cong(Maybe<&2, Bool>, Bool, m => bool_of(m), Some{False{}}, Some{True{}}, h))

# no name of the book ds is there twice
def Twice(ds: Defs()) -> Type:
  @k: Bytes() -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool} -> {Nm.Trie.get(Bool, k, V.Names.of(Sl.Defs.names(ds))) == Some{True{}} : Maybe<&2, Bool>} -> Empty

def Once(+ds: Defs()) -> Data:
  Is(V.Names.are_once(Sl.Defs.names(ds), V.Names.of(Sl.Defs.names(ds))))

def once_has(b: Bool, +j: Bytes(), -rest: Names(), +t: Nm.Trie<Bool>, +k: Bytes(), -m: Maybe<&2, Bool>, eb: {Sd.Name.is_eq(j, k) == b : Bool}, em: {Nm.Trie.get(Bool, j, t) == m : Maybe<&2, Bool>},
  nm: {m == Some{True{}} : Maybe<&2, Bool>} -> Empty, hk: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool}, e: {Nm.Trie.get(Bool, k, t) == Some{True{}} : Maybe<&2, Bool>},
  go: {Th.Names.has(rest, k) == True{} : Bool} -> Empty) -> Empty:
  match b:
    case True{}:
      +ej = Np.name.eq(j, k, eb)
      nm(Equal.trans(Maybe<&2, Bool>, m, Nm.Trie.get(Bool, j, t), Some{True{}}, Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, j, t), m, em),
        (%Equal.sym(Bytes(), j, k, ej) : {Nm.Trie.get(Bool, _, t) == Some{True{}} : Maybe<&2, Bool>}; e)))
    case False{}:
      go(hk)

def once_name(m: Maybe<&2, Bool>, +j: Bytes(), +rest: Names(), +t: Nm.Trie<Bool>, +k: Bytes(), em: {Nm.Trie.get(Bool, j, t) == m : Maybe<&2, Bool>}, ho: Is(Bool.not(Maybe.is_some(&2, V.Misnamed, V.Name.twice(m, j, V.Names.twice(rest, t))))),
  hk: {Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)) == True{} : Bool}, e: {Nm.Trie.get(Bool, k, t) == Some{True{}} : Maybe<&2, Bool>},
  go: Is(V.Names.are_once(rest, t)) -> {Th.Names.has(rest, k) == True{} : Bool} -> Empty) -> Empty:
  match m:
    case Some{True{}}:
      K.ff(Empty, ho)
    case Some{False{}}:
      once_has(Sd.Name.is_eq(j, k), j, rest, t, k, Some{False{}}, {==}, em, x => false_true(x), hk, e, h => go(ho, h))
    case None{}:
      once_has(Sd.Name.is_eq(j, k), j, rest, t, k, None{}, {==}, em, x => none_true(x), hk, e, h => go(ho, h))

# a name of ks that is there once is no name with a True
def once_get(ks: Names(), +t: Nm.Trie<Bool>, +k: Bytes(), ho: Is(V.Names.are_once(ks, t)), hk: {Th.Names.has(ks, k) == True{} : Bool}, +e: {Nm.Trie.get(Bool, k, t) == Some{True{}} : Maybe<&2, Bool>}) -> Empty:
  match ks:
    case Nil{}:
      K.ff(Empty, hk)
    case Con{+j, +rest}:
      once_name(Nm.Trie.get(Bool, j, t), j, rest, t, k, {==}, ho, hk, e, h2 => hk2 => once_get(rest, t, k, h2, hk2, e))

def twice_here(+k: Bytes(), +rest: Names(), h: {Th.Names.has(rest, k) == True{} : Bool}) -> {Nm.Trie.get(Bool, k, V.Names.of(Con{k, rest})) == Some{True{}} : Maybe<&2, Bool>}:
  +s = V.Names.of(rest)
  Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, k, Some{Y.Marks.has(k, s)}, s)), Some{Y.Marks.has(k, s)}, Some{True{}}, Np.get.same(Bool, k, Some{Y.Marks.has(k, s)}, s),
    Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Y.Marks.has(k, s), True{}, Equal.trans(Bool, Y.Marks.has(k, s), Th.Names.has(rest, k), True{}, Bo.named(rest, k), h)))

def twice_if(b: Bool, +n: Bytes(), +rest: Names(), +k: Bytes(), eb: {Sd.Name.is_eq(k, n) == b : Bool}, h: {Nm.Trie.get(Bool, k, V.Names.of(rest)) == Some{True{}} : Maybe<&2, Bool>}) ->
  {Nm.Trie.get(Bool, k, V.Names.of(Con{n, rest})) == Some{True{}} : Maybe<&2, Bool>}:
  match b:
    case True{}:
      +s = V.Names.of(rest)
      +ek = Np.name.eq(k, n, eb)
      +hn : {Nm.Trie.get(Bool, n, s) == Some{True{}} : Maybe<&2, Bool>} = (%ek : {Nm.Trie.get(Bool, _, s) == Some{True{}} : Maybe<&2, Bool>}; h)
      %Equal.sym(Bytes(), k, n, ek) : {Nm.Trie.get(Bool, _, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)) == Some{True{}} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)), Some{Y.Marks.has(n, s)}, Np.get.same(Bool, n, Some{Y.Marks.has(n, s)}, s)) : {_ == Some{True{}} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, s), Some{True{}}, hn) : {Some{Maybe.is_some(&2, Bool, _)} == Some{True{}} : Maybe<&2, Bool>}
      {==}
    case False{}:
      +s = V.Names.of(rest)
      Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)), Nm.Trie.get(Bool, k, s), Some{True{}}, Np.get.other(Bool, k, n, Some{Y.Marks.has(n, s)}, s, eb), h)

def once_rest(+n: Bytes(), +rest: Names(), no: @k: Bytes() -> {Th.Names.has(Con{n, rest}, k) == True{} : Bool} -> {Nm.Trie.get(Bool, k, V.Names.of(Con{n, rest})) == Some{True{}} : Maybe<&2, Bool>} -> Empty) ->
  @k: Bytes() -> {Th.Names.has(rest, k) == True{} : Bool} -> {Nm.Trie.get(Bool, k, V.Names.of(rest)) == Some{True{}} : Maybe<&2, Bool>} -> Empty:
  +k => hk => h => no(k, Ns.or.r(Sd.Name.is_eq(n, k), Th.Names.has(rest, k), hk), twice_if(Sd.Name.is_eq(k, n), n, rest, k, {==}, h))

def has_at(r: Defs(), +b: Nat, +d: Bk.Def, g: {List.get(&2, Bk.Def, r, b) == Some{d} : Maybe<&2, Bk.Def>}) -> {Th.Names.has(Sl.Defs.names(r), L.Def.name(d)) == True{} : Bool}:
  match r b:
    case Nil{} _:
      K.none.some(Bk.Def, {Th.Names.has(Nil{}, L.Def.name(d)) == True{} : Bool}, d, g)
    case Con{+x, +rest} 0n:
      +n = L.Def.name(x)
      %Equal.sym(Bytes(), L.Def.name(d), n, Rc.name_eq(x, d, g)) : {Th.Names.has(Con{n, Sl.Defs.names(rest)}, _) == True{} : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Th.Names.has(Sl.Defs.names(rest), n)) == True{} : Bool}
      {==}
    case Con{+x, +rest} 1n+b:
      Ns.or.r(Sd.Name.is_eq(L.Def.name(x), L.Def.name(d)), Th.Names.has(Sl.Defs.names(rest), L.Def.name(d)), has_at(rest, b, d, g))

# two defs with one name are one def
def uniq(ds: Defs(), +a: Nat, +b: Nat, -k: Bytes(), ga: Sp.Def.At<ds, a, k>, gb: Sp.Def.At<ds, b, k>, no: Twice(ds)) -> {a == b : Nat}:
  match ds a b ga gb:
    case Nil{} _ _ Sp.Def.At{d, g, _} _:
      K.none.some(Bk.Def, {a == b : Nat}, d, g)
    case Con{x, r} 0n 0n _ _:
      {==}
    case Con{+x, +r} 0n 1n+b Sp.Def.At{d, g, na} Sp.Def.At{d2, g2, nb}:
      +n = L.Def.name(x)
      +hx : {L.Def.name(x) == k : Bytes()} = Equal.trans(Bytes(), L.Def.name(x), L.Def.name(d), k, Equal.sym(Bytes(), L.Def.name(d), L.Def.name(x), Rc.name_eq(x, d, g)), na)
      +hr : {Th.Names.has(Sl.Defs.names(r), n) == True{} : Bool} = (%Equal.sym(Bytes(), L.Def.name(x), k, hx) : {Th.Names.has(Sl.Defs.names(r), _) == True{} : Bool}; (%nb : {Th.Names.has(Sl.Defs.names(r), _) == True{} : Bool}; has_at(r, b, d2, g2)))
      Empty.absurd({0n == 1n+b : Nat}, no(n, (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), n)) == True{} : Bool}; {==}), twice_here(n, Sl.Defs.names(r), hr)))
    case Con{+x, +r} 1n+a 0n Sp.Def.At{d2, g2, nb} Sp.Def.At{d, g, na}:
      +n = L.Def.name(x)
      +hx : {L.Def.name(x) == k : Bytes()} = Equal.trans(Bytes(), L.Def.name(x), L.Def.name(d), k, Equal.sym(Bytes(), L.Def.name(d), L.Def.name(x), Rc.name_eq(x, d, g)), na)
      +hr : {Th.Names.has(Sl.Defs.names(r), n) == True{} : Bool} = (%Equal.sym(Bytes(), L.Def.name(x), k, hx) : {Th.Names.has(Sl.Defs.names(r), _) == True{} : Bool}; (%nb : {Th.Names.has(Sl.Defs.names(r), _) == True{} : Bool}; has_at(r, a, d2, g2)))
      Empty.absurd({1n+a == 0n : Nat}, no(n, (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Th.Names.has(Sl.Defs.names(r), n)) == True{} : Bool}; {==}), twice_here(n, Sl.Defs.names(r), hr)))
    case Con{+x, +r} 1n+a 1n+b Sp.Def.At{d, g, na} Sp.Def.At{d2, g2, nb}:
      Equal.cong(Nat, Nat, m => 1n+m, a, b, uniq(r, a, b, k, Sp.Def.At{d, g, na}, Sp.Def.At{d2, g2, nb}, once_rest(L.Def.name(x), Sl.Defs.names(r), no)))

def fits_once(i: D.Instance, hf: Sp.Fits(i)) -> Is(V.Names.are_once(Sl.Defs.names(Sl.Instance.book(i)), Sp.Names.marked(i))):
  match i:
    case D.Instance{+ds, +open}:
      +names = Sp.Names.marked(D.Instance{ds, open})
      +bad = V.Hints.bad(ds, names)
      +l = List.length(&2, Bk.Def, ds)
      K.and.l(V.Names.are_once(Sl.Defs.names(ds), names), V.Index.fits(l), K.and.r(Bool.and(V.Hints.none(bad), V.Names.none(open)), Bool.and(V.Names.are_once(Sl.Defs.names(ds), names), V.Index.fits(l)), hf))

def names_fill(ds: Defs(), +open: Names(), +world: List<&2, Bk.Term>) -> {Sl.Defs.names(D.Defs.fill(ds, open, world)) == Sl.Defs.names(ds) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Equal.cong(Names(), Names(), r => Con{k, r}, Sl.Defs.names(D.Defs.fill(rest, open, world)), Sl.Defs.names(rest), names_fill(rest, open, world))

# in an instance that fits, no name of the filled book is there twice
def fill_once(i: D.Instance, +world: List<&2, Bk.Term>, hf: Sp.Fits(i)) -> Once(D.Instance.fill(i, world)):
  match i:
    case D.Instance{+ds, +open}:
      %Equal.sym(Names(), Sl.Defs.names(D.Defs.fill(ds, open, world)), Sl.Defs.names(ds), names_fill(ds, open, world)) : Is(V.Names.are_once(_, V.Names.of(_)))
      fits_once(D.Instance{ds, open}, hf)

# What the letters say
# ---------------------

def Whys() -> Data:
  List<&2, V.Why>

def Heard.sure(h: V.Heard) -> Bool:
  match h:
    case V.Heard{_, sure}:
      sure

def Heard.why(h: V.Heard) -> Whys():
  match h:
    case V.Heard{why, _}:
      why

# each def of rest that has a letter has a 1, or is one of the refused ones. No def is without a letter
def OneOr(why: Whys(), rest: Defs(), more: Bytes()) -> Data:
  match rest more:
    case Nil{} _:
      Unit
    case Con{_, _} Nil{}:
      Sp.Never()
    case Con{d, r} Con{b, m}:
      Sp.And<{Bool.or(V.Byte.is_one(b), Ru.Whys.has(why, L.Def.name(d))) == True{} : Bool}, OneOr(why, r, m)>

def unsure(-acc: Whys(), -why: Whys(), e: {V.Heard{acc, False{}} == V.Heard{why, True{}} : V.Heard}) -> Empty:
  K.ff(Empty, Equal.cong(V.Heard, Bool, h => Heard.sure(h), V.Heard{acc, False{}}, V.Heard{why, True{}}, e))

def false_stays(rest: Defs(), more: Bytes(), +from: Nat, acc: Whys(), -why: Whys(), e: {V.Heard.of(rest, more, from, acc, False{}) == V.Heard{why, True{}} : V.Heard}) -> Empty:
  match rest more:
    case Nil{} _:
      unsure(acc, why, e)
    case Con{_, _} Nil{}:
      unsure(acc, why, e)
    case Con{+d, r} Con{+b, m}:
      false_stays(r, m, 1n+from, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b))), L.Def.name(d), from, b, acc), why, e)

def and_false(s: Bool) -> {Bool.and(s, False{}) == False{} : Bool}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def put_has(bad: Bool, +n: Bytes(), -j: Nat, -b: Word(8n), +acc: Whys(), +k: Bytes(), h: {Ru.Whys.has(acc, k) == True{} : Bool}) -> {Ru.Whys.has(V.Why.put(bad, n, j, b, acc), k) == True{} : Bool}:
  match bad:
    case True{}:
      Ns.or.r(Sd.Name.is_eq(n, k), Ru.Whys.has(acc, k), h)
    case False{}:
      h

# a def that is refused is among the refused ones at the end
def grows(rest: Defs(), more: Bytes(), +from: Nat, +acc: Whys(), s: Bool, +k: Bytes(), h: {Ru.Whys.has(acc, k) == True{} : Bool}, -why: Whys(), -sure: Bool, e: {V.Heard.of(rest, more, from, acc, s) == V.Heard{why, sure} : V.Heard}) ->
  {Ru.Whys.has(why, k) == True{} : Bool}:
  match rest more:
    case Nil{} _:
      %Equal.cong(V.Heard, Whys(), y => Heard.why(y), V.Heard{acc, s}, V.Heard{why, sure}, e) : {Ru.Whys.has(_, k) == True{} : Bool}
      h
    case Con{_, _} Nil{}:
      %Equal.cong(V.Heard, Whys(), y => Heard.why(y), V.Heard{acc, False{}}, V.Heard{why, sure}, e) : {Ru.Whys.has(_, k) == True{} : Bool}
      h
    case Con{+d, r} Con{+b, m}:
      +bad = Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b)))
      grows(r, m, 1n+from, V.Why.put(bad, L.Def.name(d), from, b, acc), Bool.and(s, V.Index.fits(from)), k, put_has(bad, L.Def.name(d), from, b, acc, k, h), why, sure, e)

def ones_step(fits: Bool, one: Bool, +d: Bk.Def, r: Defs(), +b: Word(8n), m: Bytes(), +from: Nat, +acc: Whys(), +s: Bool, -why: Whys(), eo: {V.Byte.is_one(b) == one : Bool},
  +e: {V.Heard.of(r, m, 1n+from, V.Why.put(Bool.and(fits, Bool.not(one)), L.Def.name(d), from, b, acc), Bool.and(s, fits)) == V.Heard{why, True{}} : V.Heard},
  ih: @+acc: Whys() -> @s: Bool -> {V.Heard.of(r, m, 1n+from, acc, s) == V.Heard{why, True{}} : V.Heard} -> OneOr(why, r, m)) ->
  Sp.And<{Bool.or(V.Byte.is_one(b), Ru.Whys.has(why, L.Def.name(d))) == True{} : Bool}, OneOr(why, r, m)>:
  match fits one:
    case True{} True{}:
      Sp.And{Ns.or.l(V.Byte.is_one(b), Ru.Whys.has(why, L.Def.name(d)), eo), ih(V.Why.put(Bool.and(True{}, Bool.not(True{})), L.Def.name(d), from, b, acc), Bool.and(s, True{}), e)}
    case True{} False{}:
      +n = L.Def.name(d)
      +w : Whys() = Con{V.Why{from, n, b}, acc}
      +hn : {Ru.Whys.has(w, n) == True{} : Bool} = (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, Ru.Whys.has(acc, n)) == True{} : Bool}; {==})
      Sp.And{Ns.or.r(V.Byte.is_one(b), Ru.Whys.has(why, n), grows(r, m, 1n+from, w, Bool.and(s, True{}), n, hn, why, True{}, e)), ih(w, Bool.and(s, True{}), e)}
    case False{} _:
      Empty.absurd(Sp.And<{Bool.or(V.Byte.is_one(b), Ru.Whys.has(why, L.Def.name(d))) == True{} : Bool}, OneOr(why, r, m)>,
        false_stays(r, m, 1n+from, V.Why.put(Bool.and(False{}, Bool.not(one)), L.Def.name(d), from, b, acc), why, (%and_false(s) : {V.Heard.of(r, m, 1n+from, V.Why.put(Bool.and(False{}, Bool.not(one)), L.Def.name(d), from, b, acc), _) == V.Heard{why, True{}} : V.Heard}; e)))

# a sure run: what each letter says
def ones(rest: Defs(), more: Bytes(), +from: Nat, +acc: Whys(), s: Bool, -why: Whys(), e: {V.Heard.of(rest, more, from, acc, s) == V.Heard{why, True{}} : V.Heard}) -> OneOr(why, rest, more):
  match rest more:
    case Nil{} _:
      Unit{}
    case Con{_, _} Nil{}:
      Empty.absurd(Sp.Never(), unsure(acc, why, e))
    case Con{+d, +r} Con{+b, +m}:
      ones_step(V.Index.fits(from), V.Byte.is_one(b), d, r, b, m, from, acc, s, why, {==}, e, +acc2 => s2 => e2 => ones(r, m, 1n+from, acc2, s2, why, e2))

# What the core that stays accepted
# ---------------------------------

# the core that stays said 1 of the def at the index i of the book ds, or accepted it before
type KFact<-ds: Defs(), -i: Nat> is Data:
  KFact.one{f: L.Found<ds, i>}
  KFact.old{x: Sp.Known<ds, i>}

def KFact.if(b: Bool, -ds: Defs(), -i: Nat) -> Data:
  match b:
    case True{}:
      KFact<ds, i>
    case False{}:
      Unit

def KFacts(-ds: Defs(), +cs: Names(), +i: Nat, rest: Defs()) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, more}:
      Sp.And<KFact.if(Th.Names.has(cs, k), ds, i), KFacts(ds, cs, 1n+i, more)>

def or_left(a: Bool, -b: Bool, h: {Bool.or(a, b) == True{} : Bool}, nb: {b == True{} : Bool} -> Empty) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, nb(h))

def kfact(known: Bool, +ds: Defs(), +old: Names(), +i: Nat, +k: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +b: Word(8n), ek: {Y.Marks.has(k, V.Marks.of(old)) == known : Bool}, sb: Sp.Said.if(known, ds, k, b),
  xk: Sp.Known.if(Th.Names.has(old, k), ds, i), one: {V.Byte.is_one(b) == True{} : Bool}, at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, no: Once(ds)) -> KFact<ds, i>:
  match known sb:
    case True{} _:
      KFact.old{Rc.known_true(Th.Names.has(old, k), ds, i, (%Ck.marks(old, k) : {_ == True{} : Bool}; ek), xk)}
    case False{} Sp.Said.At{+j, a2, told}:
      KFact.one{(%uniq(ds, j, i, k, a2, Sp.Def.At{Bk.Def{k, T, v, o}, at, {==}}, +n => hn => e => once_get(Sl.Defs.names(ds), V.Names.of(Sl.Defs.names(ds)), n, no, hn, e)) : L.Found<ds, _>; Ru.found_of(ds, j, b, one, told))}

def no_part(-G: Data, +cs: Names(), +ps: Names(), +k: Bytes(), +hp: {Th.Names.within(cs, ps) == True{} : Bool}, ec: {Th.Names.has(cs, k) == True{} : Bool}, ep: {Th.Names.has(ps, k) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Th.Names.has(ps, k), False{}, Equal.sym(Bool, Th.Names.has(ps, k), True{}, Pk.within_has(cs, ps, k, hp, ec)), ep))

def walk_step(bp: Bool, bc: Bool, +ds: Defs(), +ps: Names(), +cs: Names(), +old: Names(), +why: Whys(), +i: Nat, +k: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(), more: Bytes(),
  ebp: {Th.Names.has(ps, k) == bp : Bool}, +ebc: {Th.Names.has(cs, k) == bc : Bool}, +at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, +er: {Pa.drop(ds, 1n+i) == r : Defs()},
  +hp: {Th.Names.within(cs, ps) == True{} : Bool}, +m: Rc.Not(V.Whys.meet(why, V.Marks.of(cs))), +no: Once(ds),
  oo: OneOr(why, D.Defs.keep.if(bp, Bk.Def{k, T, v, o}, D.Defs.keep(r, ps)), more), sa: Sp.Said.all(ds, D.Defs.keep.if(bp, Bk.Def{k, T, v, o}, D.Defs.keep(r, ps)), V.Marks.of(old), more),
  xk: Sp.Known.if(Th.Names.has(old, k), ds, i),
  go: @m: Bytes() -> OneOr(why, D.Defs.keep(r, ps), m) -> Sp.Said.all(ds, D.Defs.keep(r, ps), V.Marks.of(old), m) -> KFacts(ds, cs, 1n+i, r)) -> Sp.And<KFact.if(bc, ds, i), KFacts(ds, cs, 1n+i, r)>:
  match bp bc more oo sa:
    case True{} True{} Con{+b, mm} Sp.And{ob, oo} Sp.And{sb, sa}:
      +hk : {Y.Marks.has(k, V.Marks.of(cs)) == True{} : Bool} = Equal.trans(Bool, Y.Marks.has(k, V.Marks.of(cs)), Th.Names.has(cs, k), True{}, Ck.marks(cs, k), ebc)
      +one = or_left(V.Byte.is_one(b), Ru.Whys.has(why, k), ob, h => Rc.not_refused(why, k, V.Marks.of(cs), hk, m, h))
      Sp.And{kfact(Y.Marks.has(k, V.Marks.of(old)), ds, old, i, k, T, v, o, b, {==}, sb, xk, one, at, no), go(mm, oo, sa)}
    case True{} False{} Con{+b, mm} Sp.And{_, oo} Sp.And{_, sa}:
      Sp.And{Unit{}, go(mm, oo, sa)}
    case True{} _ Nil{} _ _:
      K.ff(Sp.And<KFact.if(bc, ds, i), KFacts(ds, cs, 1n+i, r)>, oo)
    case False{} True{} _ _ _:
      no_part(Sp.And<KFact.if(True{}, ds, i), KFacts(ds, cs, 1n+i, r)>, cs, ps, k, hp, ebc, ebp)
    case False{} False{} more oo sa:
      Sp.And{Unit{}, go(more, oo, sa)}

# each def of the names cs, which are some of the part ps, has a fact: none of them is refused
def walk(rest: Defs(), more: Bytes(), +ds: Defs(), +ps: Names(), +cs: Names(), +old: Names(), +why: Whys(), +i: Nat, +ef: {Pa.drop(ds, i) == rest : Defs()}, +hp: {Th.Names.within(cs, ps) == True{} : Bool},
  +m: Rc.Not(V.Whys.meet(why, V.Marks.of(cs))), +no: Once(ds), oo: OneOr(why, D.Defs.keep(rest, ps), more), sa: Sp.Said.all(ds, D.Defs.keep(rest, ps), V.Marks.of(old), more), xs: Sp.KnownsIn(ds, old, i, rest)) ->
  KFacts(ds, cs, i, rest):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{xk, xs}:
      walk_step(Th.Names.has(ps, k), Th.Names.has(cs, k), ds, ps, cs, old, why, i, k, T, v, o, r, more, {==}, {==}, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, ef), Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, ef),
        hp, m, no, oo, sa, xk, m2 => oo2 => sa2 => walk(r, m2, ds, ps, cs, old, why, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, ef), hp, m, no, oo2, sa2, xs))

# They name nothing else
# ----------------------

def kfact_within(+ds: Defs(), +i: Nat, +k: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, x: KFact<ds, i>) ->
  Sp.And<R.Within(T, Sl.Defs.names(ds)), R.Within(v, Sl.Defs.names(ds))>:
  match x:
    case KFact.one{f}:
      Rc.one_within(ds, Sl.Defs.names(ds), Rc.same_names(ds), i, k, T, v, o, at, Lp.Law.Def()(ds, i, f))
    case KFact.old{x}:
      Rc.one_within(ds, Sl.Defs.names(ds), Rc.same_names(ds), i, k, T, v, o, at, Pk.known_fact(ds, i, x))

def krest_within(b: Bool, +ds: Defs(), +i: Nat, +k: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +more: Defs(), +cs: Names(), at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  f: KFact.if(b, ds, i), +h: Rc.Rests(ds, cs, D.Defs.keep.if(b, Bk.Def{k, T, v, o}, more)), go: Rc.Rests(ds, cs, more) -> {Sl.Defs.within(more, cs) == True{} : Bool}) ->
  {Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, more), cs) == True{} : Bool}:
  match b:
    case True{}:
      +ns = Sl.Defs.names(ds)
      +l = K.and.r(Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns))), h)
      +x = kfact_within(ds, i, k, T, v, o, at, f)
      Pi.three(Sl.Term.within(T, cs), Sl.Term.within(v, cs), Sl.Defs.within(more, cs),
        Sp.And{
          Rc.both_within(T, cs, ns, E.And.l(R.Within(T, ns), R.Within(v, ns), x), K.and.l(Cl.Term.closed(T, V.Marks.of(cs), V.Names.of(ns)), Bool.and(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns))), h)),
          Rc.both_within(v, cs, ns, E.And.r(R.Within(T, ns), R.Within(v, ns), x), K.and.l(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns)), l))},
        go(K.and.r(Cl.Term.closed(v, V.Marks.of(cs), V.Names.of(ns)), Cl.Defs.closed(more, V.Marks.of(cs), V.Names.of(ns)), l)))
    case False{}:
      go(h)

# the defs of cs, which each have a fact, name only defs of cs
def kclosed(+ds: Defs(), rest: Defs(), +cs: Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Defs()}, fs: KFacts(ds, cs, i, rest), h: Rc.Rests(ds, cs, D.Defs.keep(rest, cs))) ->
  {Sl.Defs.within(D.Defs.keep(rest, cs), cs) == True{} : Bool}:
  match rest fs:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{f, fr}:
      krest_within(Th.Names.has(cs, k), ds, i, k, T, v, o, D.Defs.keep(r, cs), cs, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e), f, h,
        h2 => kclosed(ds, r, cs, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), fr, h2))

# A piece
# -------

def kknown(b: Bool, +ds: Defs(), +cs: Names(), +i: Nat, +ec: {Pb.kept(ds, i, cs) == b : Bool}, +hw: {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool}, x: KFact.if(b, ds, i)) -> Sp.Known.if(b, ds, i):
  match b x:
    case False{} _:
      Unit{}
    case True{} KFact.old{x}:
      x
    case True{} KFact.one{f}:
      Sp.Known{ds, i, cs, cs, f, ec, ec, {==}, Pk.heads_refl(D.Defs.keep(ds, cs)), hw, Rc.run_seal(Se.Def.flag(ds, i), ds, i, D.Defs.keep(ds, cs), Se.Def.flag(ds, i), {==}, {==})}

def kknowns(+ds: Defs(), rest: Defs(), +cs: Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Defs()}, +hw: {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool}, fs: KFacts(ds, cs, i, rest)) -> Sp.KnownsIn(ds, cs, i, rest):
  match rest fs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{f, fr}:
      Sp.And{kknown(Th.Names.has(cs, k), ds, cs, i, Pa.kept_drop(ds, i, cs, k, T, v, o, r, e), hw, f), kknowns(ds, r, cs, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), hw, fr)}

def kpiece(+ds: Defs(), +cs: Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool}, fs: KFacts(ds, cs, 0n, ds)) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  Pk.piece(ds, cs, hw, kknowns(ds, ds, cs, 0n, Pa.drop_zero(ds), hw, fs))

def old_s(p: V.Part, m: Sp.Part.Marked(p)) -> {V.Part.s(p) == V.Marks.of(Sp.Part.ks(p)) : Nm.Trie<Bool>}:
  match p:
    case V.Part{_, _}:
      m

# what the core that stays said of the part p of a job, when the run is sure: the defs of cs, which none of the refused ones
# has, each have a fact
def kept_facts(+i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Instance.fill(i, world)>, +asked: Names(), +p: V.Part, +old: V.Part, ep: {V.Names.part(asked, x) == p : V.Part}, mo: Sp.Part.Marked(old),
  xs: Sp.KnownsIn(D.Instance.fill(i, world), Sp.Part.ks(old), 0n, D.Instance.fill(i, world)), +bs: Bytes(), +hf: Sp.Fits(i), +why: Whys(),
  e: {V.Heard.of(V.Part.book(p, x), bs, 0n, Nil{}, True{}) == V.Heard{why, True{}} : V.Heard}, said: Sp.Said.all(D.Instance.fill(i, world), V.Part.book(p, x), V.Part.s(old), bs),
  +cs: Names(), +hp: {Th.Names.within(cs, Sp.Part.ks(p)) == True{} : Bool}, +m: Rc.Not(V.Whys.meet(why, V.Marks.of(cs)))) -> KFacts(D.Instance.fill(i, world), cs, 0n, D.Instance.fill(i, world)):
  +ds = D.Instance.fill(i, world)
  +eb : {V.Part.book(p, x) == D.Defs.keep(ds, Sp.Part.ks(p)) : Defs()} = (%ep : {V.Part.book(_, x) == D.Defs.keep(ds, Sp.Part.ks(_)) : Defs()}; Pt.book_is(x, ds, ex, asked))
  +e2 : {V.Heard.of(D.Defs.keep(ds, Sp.Part.ks(p)), bs, 0n, Nil{}, True{}) == V.Heard{why, True{}} : V.Heard} = (%eb : {V.Heard.of(_, bs, 0n, Nil{}, True{}) == V.Heard{why, True{}} : V.Heard}; e)
  +s2 : Sp.Said.all(ds, D.Defs.keep(ds, Sp.Part.ks(p)), V.Marks.of(Sp.Part.ks(old)), bs) = (%old_s(old, mo) : Sp.Said.all(ds, D.Defs.keep(ds, Sp.Part.ks(p)), _, bs); (%eb : Sp.Said.all(ds, _, V.Part.s(old), bs); said))
  walk(ds, bs, ds, Sp.Part.ks(p), cs, Sp.Part.ks(old), why, 0n, Pa.drop_zero(ds), hp, m, fill_once(i, world, hf), ones(D.Defs.keep(ds, Sp.Part.ks(p)), bs, 0n, Nil{}, True{}, why, e2), s2, xs)

def job_p(+asked: Names(), +p: V.Part, +old: V.Part, +step: Nat, +choices: List<&2, Sl.Choice>, +fit: Bool, +i: D.Instance, +x: Sh.Shelf, ej: {V.Job{asked, p, old, step, choices, fit} == Sp.Job.over(asked, old, step, i, x) : V.Job}) ->
  {V.Names.part(asked, x) == p : V.Part}:
  Equal.cong(V.Job, V.Part, j => V.Job.p(j), Sp.Job.over(asked, old, step, i, x), V.Job{asked, p, old, step, choices, fit}, Equal.sym(V.Job, V.Job{asked, p, old, step, choices, fit}, Sp.Job.over(asked, old, step, i, x), ej))

# all letters are 1: the part is one that the solver can keep
def kept_all(+i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Instance.fill(i, world)>, +j: V.Job, +hj: Sp.Job.Ok(i, world, x, j), +bs: Bytes(), +hf: Sp.Fits(i),
  e: {V.Heard.of(V.Part.book(V.Job.p(j), x), bs, 0n, Nil{}, True{}) == V.Heard{Nil{}, True{}} : V.Heard},
  said: Sp.Said.all(D.Instance.fill(i, world), V.Part.book(V.Job.p(j), x), V.Part.s(V.Job.old(j)), bs)) -> Sp.Part.Ok(i, world, V.Job.p(j)):
  match j hj:
    case V.Job{+asked, +p, +old, +step, +choices, +fit} Sp.And{ej, Sp.And{Sp.And{mo, _}, Sp.And{_, xs}}}:
      +ds = D.Instance.fill(i, world)
      +ep = job_p(asked, p, old, step, choices, fit, i, x, ej)
      +ks = Sp.Part.ks(p)
      +fs = kept_facts(i, world, x, ex, asked, p, old, ep, mo, xs, bs, hf, Nil{}, e, said, ks, Pb.within_self(ks), {==})
      +hc : Rc.Rests(ds, ks, D.Defs.keep(ds, ks)) = (%ep : Rc.Rests(ds, Sp.Part.ks(_), D.Defs.keep(ds, Sp.Part.ks(_))); Pt.closed(x, ds, ex, asked))
      Sp.And{(%ep : Sp.Part.Marked(_); Pt.marked(x, ds, ex, asked)), kpiece(ds, ks, kclosed(ds, ds, ks, 0n, Pa.drop_zero(ds), fs, hc), fs)}

def parts_out_if(less: Bool, -y: V.Part, -rest: List<&2, V.Part>, -P: V.Part -> Data, a: P(y), b: Sp.Every(V.Part, rest, P)) -> Sp.Every(V.Part, V.Parts.out.if(less, y, rest), P):
  match less:
    case True{}:
      b
    case False{}:
      Sp.And{a, b}

def parts_out(ps: List<&2, V.Part>, +p: V.Part, -P: V.Part -> Data, h: Sp.Every(V.Part, ps, P)) -> Sp.Every(V.Part, V.Parts.out(ps, p), P):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{+y, rest} Sp.And{a, b}:
      parts_out_if(V.Part.is_less(y, p), y, V.Parts.out(rest, p), P, a, parts_out(rest, p, P, b))

def parts_put(b: Bool, +ps: List<&2, V.Part>, +p: V.Part, -P: V.Part -> Data, a: Is(b) -> P(p), h: Sp.Every(V.Part, ps, P)) -> Sp.Every(V.Part, V.Parts.put(b, p, ps), P):
  match b:
    case True{}:
      Sp.And{a({==}), parts_out(ps, p, P, h)}
    case False{}:
      h

# the parts of the defs ks that rest on no refused def are ones that the solver can keep
def kept_fine(ks: Names(), +sure: Bool, +why: List<&2, V.Why>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +i: D.Instance, +world: List<&2, Bk.Term>, +ex: Sp.Shelf.For<x, D.Instance.fill(i, world)>, +j: V.Job,
  hp: {Th.Names.within(ks, Sp.Part.ks(V.Job.p(j))) == True{} : Bool}, +hj: Sp.Job.Ok(i, world, x, j), +bs: Bytes(), +hf: Sp.Fits(i),
  e: {V.Heard.of(V.Part.book(V.Job.p(j), x), bs, 0n, Nil{}, True{}) == V.Heard{why, sure} : V.Heard},
  said: Sp.Said.all(D.Instance.fill(i, world), V.Part.book(V.Job.p(j), x), V.Part.s(V.Job.old(j)), bs),
  h: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, world, p))) -> Sp.Every(V.Part, V.Parts.fine(ks, sure, why, x, parts), p => Sp.Part.Ok(i, world, p)):
  match ks j hj:
    case Nil{} _ _:
      h
    case Con{+k, +rest} V.Job{+asked, +p, +old, +step, +choices, +fit} Sp.And{ej, Sp.And{Sp.And{mo, _}, Sp.And{_, xs}}}:
      +ds = D.Instance.fill(i, world)
      +cs : Names() = Con{k, rest}
      +b = V.Whys.meet(why, V.Marks.of(cs))
      +c = Y.Index.is_closed(Sh.Shelf.x(x), cs, V.Marks.of(cs))
      parts_put(Bool.and(sure, Bool.and(Bool.not(b), c)), parts, V.Part.of(cs), q => Sp.Part.Ok(i, world, q),
        +y => Sp.And{{==}, kpiece(ds, cs, Ix.is_closed(x, ds, ex, cs, K.and.r(Bool.not(b), c, K.and.r(sure, Bool.and(Bool.not(b), c), y))),
          kept_facts(i, world, x, ex, asked, p, old, job_p(asked, p, old, step, choices, fit, i, x, ej), mo, xs, bs, hf, why,
            (%K.and.l(sure, Bool.and(Bool.not(b), c), y) : {V.Heard.of(V.Part.book(p, x), bs, 0n, Nil{}, True{}) == V.Heard{why, _} : V.Heard}; e), said, cs, hp,
            Rc.not_true(b, K.and.l(Bool.not(b), c, K.and.r(sure, Bool.and(Bool.not(b), c), y)))))}, h)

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
