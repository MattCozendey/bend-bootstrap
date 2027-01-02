import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/num.bend as Nu
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../impl.bend as C
import ../laws.bend as La
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_hints.bend as H
import ./solver_letters.bend as Le
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_parts.bend as Pa
import ./solver_reach.bend as Re
import ./solver_rest.bend as R
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ./read_seek.bend as Rea
import ../../../Shared/proofs/digits.bend as Dg
import ../../../Shared/proofs/bools.bend as Bo
import ./solver_told.bend as Sol
import ./terms.bend as Te

# What a run tells of a question that rests on no hole
# ====================================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Terms() -> Data:
  List<&2, Bk.Term>

def Has(a: Names(), k: Name()) -> Data:
  K.Yes(Th.Names.has(a, k))

def Reply(+n: Sl.Sizes, +ds: Defs(), c: U32) -> List<&2, Word(8n)>:
  La.Reply.bytes(C.Core.run(La.Command.ask(0, c), La.Core.after(Sl.Commands.whole(n, ds), C.Core.first())))

# the letter of the law at j is the one that the solver reads
def letter_read(+n: Sl.Sizes, +ds: Defs(), +j: Nat, +b: Word(8n), +h: {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>}) -> {La.Bytes.at(V.Core.letters(n, ds), j) == Some{b} : Maybe<&2, Word(8n)>}:
  +t1 = V.Bytes.drop(12n, Reply(n, ds, 0))
  +c = U32.from_nat(List.length(&2, Bk.Def, ds))
  %Ck.reply_letters(n, ds) : {La.Bytes.at(_, j) == Some{b} : Maybe<&2, Word(8n)>}
  By.bool.of(U32.is_zero(c), b2 => {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, V.Count.if(b2, c))), j) == Some{b} : Maybe<&2, Word(8n)>}, +e => K.none.some(Word(8n), {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, 1)), j) == Some{b} : Maybe<&2, Word(8n)>}, b, Equal.trans(Maybe<&2, Word(8n)>, None{}, La.Bytes.at(t1, j), Some{b}, Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(t1, j), None{}, {\{Nil: h2 => {==}; \{Con: w2892 => +rest => h2 => K.ft({La.Bytes.at(Con{w2892, rest}, j) == None{} : Maybe<&2, Word(8n)>}, Equal.cong(Nat, Bool, m => By.nat(m, n2 => Bool, True{}, _ => False{}), 0n, 1n+List.length(&2, Word(8n), rest), Equal.sym(Nat, 1n+List.length(&2, Word(8n), rest), 0n, h2))); \{}}} : @bs2: List<&2, Word(8n)> -> @h2: {List.length(&2, Word(8n), bs2) == 0n : Nat} -> {La.Bytes.at(bs2, j) == None{} : Maybe<&2, Word(8n)>}}(t1, Le.ask_letters(Sl.Commands.whole(n, ds), 0))), (%Q.eq.of(c, 0, e) : {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, _)), j) == Some{b} : Maybe<&2, Word(8n)>}; (%Ck.at_drop(12n, Reply(n, ds, c), j) : {_ == Some{b} : Maybe<&2, Word(8n)>}; h)))), e => (%Ck.at_drop(12n, Reply(n, ds, c), j) : {_ == Some{b} : Maybe<&2, Word(8n)>}; h))

# With no hole, a part is the same in the book and in each world
# ---------------------------------------------------------------

# the defs of xs that are in r are not holes
def Shuts(xs: Defs(), +r: Names(), +open: Names()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Bool.and(Bool.not(Te.and.has(r, k, open)), Shuts(rest, r, open))
def fill_same(xs: Defs(), +open: Names(), +w: Terms(), +r: Names(), +h: K.Yes(Shuts(xs, r, open))) -> {Te.keep.fill2(xs, open, w, r) == D.Defs.keep(xs, r) : Defs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      -t1 = Te.keep.fill2(rest, open, w, r)
      +x = Bool.not(Te.and.has(r, k, open))
      +t2 = fill_same(rest, open, w, r, K.and.r(x, Shuts(rest, r, open), h))
      By.bool(Th.Names.has(r, k), a => @h2: K.Yes(Bool.not(Bool.and(a, Th.Names.has(open, k)))) -> {D.Defs.keep.if(a, Te.Def.body(k, T, open, w, v, o), t1) == Te.if.Def(a, k, T, v, o, rest, r) : Defs()}, h2 => (%t2 : {Con{Te.Def.body(k, T, open, w, v, o), t1} == Con{Bk.Def{k, T, v, o}, _} : Defs()}; %Equal.sym(Bk.Term, D.World.body(open, w, k, v), v, H.body_closed(open, w, k, v, K.not.t(Th.Names.has(open, k), h2))) : {Con{Bk.Def{k, T, _, o}, t1} == Con{Bk.Def{k, T, v, o}, t1} : Defs()}; {==}), h2 => t2)(K.and.l(x, Shuts(rest, r, open), h))

def apart_no(ks: Names(), +open: Names(), +k: Name(), +h: K.Yes(Sl.Names.apart(ks, open)), hk: Has(ks, k)) -> K.No(Th.Names.has(open, k)):
  match ks:
    case Nil{}:
      K.ff(K.No(Th.Names.has(open, k)), hk)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: K.Yes(Te.or.of2(b, rest, k)) -> K.No(Th.Names.has(open, k)), +e => h2 => (%Np.name.eq(j, k, e) : K.No(Th.Names.has(open, _)); K.not.t(Th.Names.has(open, j), K.and.l(Te.not.of2(open, j), Sl.Names.apart(rest, open), h))), e => h2 => apart_no(rest, open, k, K.and.r(Te.not.of2(open, j), Sl.Names.apart(rest, open), h), h2))(hk)

def shut_if(b: Bool, +k: Name(), +open: Names(), h: K.Yes(b) -> K.No(Th.Names.has(open, k))) -> K.Yes(Bool.not(Bool.and(b, Th.Names.has(open, k)))):
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(open, k), False{}, h({==})) : {Bool.not(_) == b : Bool}
      {==}
    case False{}:
      {==}

def shuts_apart(xs: Defs(), +r: Names(), +open: Names(), +h: K.Yes(Sl.Names.apart(r, open))) -> K.Yes(Shuts(xs, r, open)):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      K.and.i(Bool.not(Te.and.has(r, k, open)), Shuts(rest, r, open), shut_if(Th.Names.has(r, k), k, open, y => apart_no(r, open, k, h, y)), shuts_apart(rest, r, open, h))

# The run may take more than the question needs
# ---------------------------------------------
#
# all: names that hold the ones that the question asks for. Their part, with the names in it that no def has, is the
# list js of Law.Checks.

def Asked.names(asked: List<&2, D.Asked>) -> Names():
  match asked:
    case Nil{}:
      Nil{}
    case Con{D.Asked{D.Position{_, _}, Contract.Ignore{}}, more}:
      Asked.names(more)
    case Con{D.Asked{D.Position{k, _}, _}, more}:
      Con{k, Asked.names(more)}

def Question.names(q: D.Question) -> Names():
  match q:
    case D.Question{asked, _}:
      Asked.names(asked)

def asked_in(asked: List<&2, D.Asked>, +ks: Names(), +js: Names(), +names: Names(), +h: K.Yes(Sl.Asked.within(asked, ks)), +kn: K.Yes(Sl.Asked.Known(asked, names)), +all: Names(), +ha: O.In(Asked.names(asked), all),
  +cv: K.Yes(R.Cover(all, js, names))) -> K.Yes(Sl.Asked.within(asked, js)):
  match asked:
    case Nil{}:
      {==}
    case Con{D.Asked{D.Position{+k, D.Claim.Proven{}}, Contract.Obey{}}, +more}:
      K.and.i(Th.Names.has(js, k), Sl.Asked.within(more, js),
        R.cover_in(k, js, names, R.cover_at(all, js, names, k, cv, K.and.l(Th.Names.has(all, k), Th.Names.within(Asked.names(more), all), ha)), K.and.l(Th.Names.has(names, k), Sl.Asked.Known(more, names), kn)),
        asked_in(more, ks, js, names, K.and.r(Th.Names.has(ks, k), Sl.Asked.within(more, ks), h), K.and.r(Th.Names.has(names, k), Sl.Asked.Known(more, names), kn), all, K.and.r(Th.Names.has(all, k), Th.Names.within(Asked.names(more), all), ha), cv))
    case Con{D.Asked{D.Position{_, D.Claim.Proven{}}, Contract.Break{}}, _}:
      K.ff(K.Yes(False{}), h)
    case Con{D.Asked{D.Position{+k, D.Claim.Proven{}}, Contract.Ignore{}}, +more}:
      asked_in(more, ks, js, names, h, K.and.r(Th.Names.has(names, k), Sl.Asked.Known(more, names), kn), all, ha, cv)
    case Con{D.Asked{D.Position{+k, D.Claim.True{}}, Contract.Ignore{}}, +more}:
      asked_in(more, ks, js, names, h, K.and.r(Th.Names.has(names, k), Sl.Asked.Known(more, names), kn), all, ha, cv)
    case Con{D.Asked{D.Position{_, D.Claim.True{}}, Contract.Obey{}}, _}:
      K.ff(K.Yes(False{}), h)
    case Con{D.Asked{D.Position{_, D.Claim.True{}}, Contract.Break{}}, _}:
      K.ff(K.Yes(False{}), h)

def Asked.known(q: D.Question, +names: Names()) -> Bool:
  match q:
    case D.Question{asked, _}:
      Sl.Asked.Known(asked, names)

def question_in(q: D.Question, +ks: Names(), +js: Names(), +names: Names(), +all: Names(), h: K.Yes(Sl.Question.within(q, ks)), kn: K.Yes(Asked.known(q, names)), ha: O.In(Question.names(q), all), cv: K.Yes(R.Cover(all, js, names))) ->
  K.Yes(Sl.Question.within(q, js)):
  match q:
    case D.Question{asked, Contract.Ignore{}}:
      asked_in(asked, ks, js, names, h, kn, all, ha, cv)
    case D.Question{_, Contract.Obey{}}:
      h
    case D.Question{_, Contract.Break{}}:
      h

# each name of all that a def has is in js
def cover_asked(xs: Names(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +all: Names(), +js: Names(), +hx: O.In(xs, all), +hj: O.In(Pt.C(x, all), js)) -> K.Yes(R.Cover(xs, js, Sl.Defs.names(ds))):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(R.Cover.one(k, js, Sl.Defs.names(ds)), R.Cover(rest, js, Sl.Defs.names(ds)),
        R.cover_if(Te.has.names(ds, k), k, js, Sl.Defs.names(ds), {==}, y => O.has_in(Pt.C(x, all), js, k, hj, Pt.asked(x, ds, sf, all, k, K.and.l(Th.Names.has(all, k), Th.Names.within(rest, all), hx), y))),
        cover_asked(rest, x, ds, sf, all, js, K.and.r(Th.Names.has(all, k), Th.Names.within(rest, all), hx), hj))

# the names that no def has bring no hole in
def outer_shut(xs: Defs(), +ds: Defs(), +names: Nm.Trie<Bool>, +r: Names(), +open: Names(), h: O.Marked(xs, names), +no: K.Yes(Shuts(xs, r, open))) -> K.Yes(Shuts(xs, O.Defs.out(ds, names, r), open)):
  match xs h:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest} Sp.And{+a, b}:
      -t1 = O.Defs.out(ds, names, r)
      +x = Bool.not(Te.and.has(r, k, open))
      K.and.i(Bool.not(Bool.and(Th.Names.has(t1, k), Th.Names.has(open, k))), Shuts(rest, t1, open),
        (%Equal.sym(Bool, Th.Names.has(t1, k), Th.Names.has(r, k), O.defs_same(ds, names, r, k, a)) : K.Yes(Bool.not(Bool.and(_, Th.Names.has(open, k)))); K.and.l(x, Shuts(rest, r, open), no)),
        outer_shut(rest, ds, names, r, open, b, K.and.r(x, Shuts(rest, r, open), no)))

# js for the names all, in the world w
def Js(+i: D.Instance, +w: Terms(), x: Sh.Shelf, all: Names()) -> Names():
  H.Outer(i, w, Pt.C(x, all))

# What Law.Checks wants of js, when no def of the part is a hole
type More<-i: D.Instance, -w: Terms(), -x: Sh.Shelf, -q: D.Question, -ks: Names(), -all: Names()> is Data:
  More{
    more: K.Yes(Th.Names.within(ks, Js(i, w, x, all))),
    closed: K.Yes(Sl.Defs.within(D.Defs.keep(Sl.Instance.book(i), Js(i, w, x, all)), Js(i, w, x, all))),
    same: {H.Kept(i, w, Pt.C(x, all)) == D.Defs.keep(Sl.Instance.book(i), Js(i, w, x, all)) : Defs()}}

def rest_closed(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +all: Names()) -> K.Yes(H.Closed(D.Instance{book, open}, w, Pt.C(x, all))):
  %H.fill_names(book, open, w) : K.Yes(Cl.Defs.closed(H.Kept(D.Instance{book, open}, w, Pt.C(x, all)), V.Marks.of(Pt.C(x, all)), V.Names.of(_)))
  Pt.closed(x, D.Defs.fill(book, open, w), sf, all)

def js_same(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +all: Names(), +no: K.Yes(Shuts(book, Pt.C(x, all), open))) -> {H.Kept(D.Instance{book, open}, w, Pt.C(x, all)) == D.Defs.keep(book, Js(D.Instance{book, open}, w, x, all)) : Defs()}:
  +t1: D.Instance = D.Instance{book, open}
  +r = Pt.C(x, all)
  %fill_same(book, open, w, Js(t1, w, x, all), outer_shut(book, H.Kept(t1, w, r), H.Known(book), r, open, H.marked_all(book, H.Known(book), book, {==}, O.in_self(Sl.Defs.names(book))), no)) : {H.Kept(t1, w, r) == _ : Defs()}
  H.outer_keep(t1, w, r)

def js_within(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +all: Names(), +no: K.Yes(Shuts(book, Pt.C(x, all), open))) -> K.Yes(Sl.Defs.within(D.Defs.keep(book, Js(D.Instance{book, open}, w, x, all)), Js(D.Instance{book, open}, w, x, all))):
  %js_same(book, open, w, x, sf, all, no) : K.Yes(Sl.Defs.within(_, Js(D.Instance{book, open}, w, x, all)))
  H.outer_within(D.Instance{book, open}, w, Pt.C(x, all), rest_closed(book, open, w, x, sf, all))

def fill_closed(xs: Defs(), +open: Names(), +w: Terms(), +ks: Names(), +ap: K.Yes(Sl.Names.apart(ks, open)), +h: K.Yes(Te.within.keep(xs, ks))) -> K.Yes(R.Closed(D.Defs.fill(xs, open, w), ks, ks)):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t2 = D.World.body(open, w, k, v)
      -t1 = Te.within.keep(rest, ks)
      +A = Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(t2, ks)))
      +x = By.bool.of(Th.Names.has(ks, k), a => @+h2: K.Yes(Sl.Defs.within(Te.if.Def(a, k, T, v, o, rest, ks), ks)) -> Sp.And<K.Yes(Bool.or(Bool.not(a), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(t2, ks)))), K.Yes(t1)>, +e => +h2 => (+hd = K.and.l(Te.and.within(T, ks, v), t1, h2); Sp.And{ (%Equal.sym(Bk.Term, t2, v, H.body_closed(open, w, k, v, apart_no(ks, open, k, ap, e))) : K.Yes(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(_, ks))); hd), K.and.r(Te.and.within(T, ks, v), t1, h2)}), e => h2 => Sp.And{{==}, h2})(h)
      K.and.i(A, R.Closed(D.Defs.fill(rest, open, w), ks, ks), E.And.l(K.Yes(A), K.Yes(t1), x),
        fill_closed(rest, open, w, ks, ap, E.And.r(K.Yes(A), K.Yes(t1), x)))

def asked_names(asked: List<&2, D.Asked>, +ks: Names(), +h: K.Yes(Sl.Asked.within(asked, ks))) -> O.In(Asked.names(asked), ks):
  match asked:
    case Nil{}:
      {==}
    case Con{D.Asked{D.Position{+k, D.Claim.Proven{}}, Contract.Obey{}}, +more}:
      K.and.i(Th.Names.has(ks, k), Th.Names.within(Asked.names(more), ks), K.and.l(Th.Names.has(ks, k), Sl.Asked.within(more, ks), h), asked_names(more, ks, K.and.r(Th.Names.has(ks, k), Sl.Asked.within(more, ks), h)))
    case Con{D.Asked{D.Position{+k, D.Claim.Proven{}}, Contract.Break{}}, +more}:
      K.ff(O.In(Con{k, Asked.names(more)}, ks), h)
    case Con{D.Asked{D.Position{_, D.Claim.Proven{}}, Contract.Ignore{}}, +more}:
      asked_names(more, ks, h)
    case Con{D.Asked{D.Position{_, D.Claim.True{}}, Contract.Ignore{}}, +more}:
      asked_names(more, ks, h)
    case Con{D.Asked{D.Position{+k, D.Claim.True{}}, Contract.Obey{}}, +more}:
      K.ff(O.In(Con{k, Asked.names(more)}, ks), h)
    case Con{D.Asked{D.Position{+k, D.Claim.True{}}, Contract.Break{}}, +more}:
      K.ff(O.In(Con{k, Asked.names(more)}, ks), h)

def question_names(q: D.Question, +ks: Names(), h: K.Yes(Sl.Question.within(q, ks))) -> O.In(Question.names(q), ks):
  match q:
    case D.Question{asked, Contract.Ignore{}}:
      asked_names(asked, ks, h)
    case D.Question{asked, Contract.Obey{}}:
      K.ff(O.In(Asked.names(asked), ks), h)
    case D.Question{asked, Contract.Break{}}:
      K.ff(O.In(Asked.names(asked), ks), h)

def own_in(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +q: D.Question, +ks: Names(), +hq: K.Yes(Sl.Question.within(q, ks)), +hc: K.Yes(Te.within.keep(book, ks)), +ap: K.Yes(Sl.Names.apart(ks, open))) ->
  O.In(Pt.C(x, Question.names(q)), ks):
  +t2 = Question.names(q)
  +t1 = D.Defs.fill(book, open, w)
  Re.in_two(Pt.C(x, t2), R.Of(t1, t2), ks, Pt.less(x, t1, sf, t2), R.names_least(t1, t2, ks, question_names(q, ks, hq), fill_closed(book, open, w, ks, ap, hc)))

def shuts_less(xs: Defs(), +r: Names(), +ks: Names(), +open: Names(), +h: O.In(r, ks), +ap: K.Yes(Sl.Names.apart(ks, open))) -> K.Yes(Shuts(xs, r, open)):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      K.and.i(Bool.not(Te.and.has(r, k, open)), Shuts(rest, r, open), shut_if(Th.Names.has(r, k), k, open, y => apart_no(ks, open, k, ap, O.has_in(r, ks, k, h, y))), shuts_less(rest, r, ks, open, h, ap))

# The letters of the law and what the solver hears
# -------------------------------------------------
def When(+accepts: Bool, +n: Sl.Sizes, +ds: Defs(), +ks: Names(), +p: Nat) -> Data:
  K.Yes(Sl.Letter.when(Sl.Name.among(Sl.Name.at(ds, p), ks), Sl.Letter(n, ds, p), accepts))

def letters_at(m: Nat, +accepts: Bool, +n: Sl.Sizes, +ds: Defs(), +ks: Names(), +p: Nat, l: Sl.Letters(accepts, n, ds, ks, m), +lt: K.Yes(Nat.is_lt(p, m))) -> When(accepts, n, ds, ks, p):
  match m l:
    case 0n _:
      K.lt.zero(When(accepts, n, ds, ks, p), p, lt)
    case 1n++q Tuple{here, rest}:
      By.bool.of(Nat.is_eq(p, q), b => When(accepts, n, ds, ks, p), +e => (%Equal.sym(Nat, p, q, K.eq.nat(p, q, e)) : When(accepts, n, ds, ks, _); here), e => letters_at(q, accepts, n, ds, ks, p, rest, Rea.lt_before(p, q, lt, e)))

# The defs from the index n on
def Drop(n: Nat, ds: Defs()) -> Defs():
  match n ds:
    case 0n ds:
      ds
    case 1n+_ Nil{}:
      ds
    case 1n+p Con{_, rest}:
      Drop(p, rest)

def tail(ds: Defs()) -> Defs():
  match ds:
    case Nil{}:
      ds
    case Con{_, rest}:
      rest

def drop_tail(n: Nat, ds: Defs()) -> {Drop(1n+n, ds) == tail(Drop(n, ds)) : Defs()}:
  match n ds:
    case _ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+p Con{_, rest}:
      drop_tail(p, rest)

def drop_name(n: Nat, ds: Defs()) -> {Sl.Name.at(ds, n) == Sl.Name.at(Drop(n, ds), 0n) : Maybe<&2, Name()>}:
  match n ds:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+p Con{_, rest}:
      drop_name(p, rest)

def drop_lt(n: Nat, ds: Defs(), -d: Bk.Def, -rest: Defs(), h: {Drop(n, ds) == Con{d, rest} : Defs()}) -> K.Yes(Nat.is_lt(n, List.length(&2, Bk.Def, ds))):
  match n ds:
    case _ Nil{}:
      K.ft(K.Yes(False{}), Equal.sym(Bool, False{}, True{}, Equal.cong(Defs(), Bool, z => {\{Nil: False{}; \{Con: _ => _ => True{}; \{}}} : @ds2: Defs() -> Bool}(z), Nil{}, Con{d, rest}, h)))
    case 0n Con{_, _}:
      {==}
    case 1n+p Con{_, more}:
      drop_lt(p, more, d, rest, h)

def drop_bytes(n: Nat, bs: List<&2, Word(8n)>) -> {V.Bytes.drop(1n+n, bs) == Sd.Name.tail(V.Bytes.drop(n, bs)) : List<&2, Word(8n)>}:
  match n bs:
    case _ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+p Con{_, rest}:
      drop_bytes(p, rest)

def Quiet(ks: Names(), w: V.Why) -> Data:
  match w:
    case V.Why{_, k, _}:
      K.No(Th.Names.has(ks, k))

def quiet_name(a: Bool, one: Bool, fits: Bool, h: K.Yes.of2(a, one), bad: K.Yes(Bool.and(fits, Bool.not(one)))) -> K.No(a):
  match a one fits:
    case False{} _ _:
      {==}
    case True{} False{} _:
      K.ff({a == one : Bool}, h)
    case True{} True{} True{}:
      K.ff(K.No(a), bad)
    case True{} True{} False{}:
      K.ff({a == fits : Bool}, bad)

def quiet_go(xs: Defs(), ys: List<&2, Word(8n)>, +from: Nat, +why: List<&2, V.Why>, +clean: Bool, +n: Sl.Sizes, +ds: Defs(), +ks: Names(), +l: Sl.Letters(True{}, n, ds, ks, List.length(&2, Bk.Def, ds)),
  +ex: {Drop(from, ds) == xs : Defs()}, +ey: {V.Bytes.drop(from, V.Core.letters(n, ds)) == ys : List<&2, Word(8n)>}, +a: Sp.Every(V.Why, why, w => Quiet(ks, w))) -> Sp.Every(V.Why, Pa.Heard.why(V.Heard.of(xs, ys, from, why, clean)), w => Quiet(ks, w)):
  match xs ys:
    case Nil{} _:
      a
    case Con{_, _} Nil{}:
      a
    case Con{+d, +rest} Con{+b, +more}:
      +t4 = V.Byte.is_one(b)
      +t3 = Th.Names.has(ks, La.Def.name(d))
      +t2 = Sl.Letter(n, ds, from)
      +t1 = V.Core.letters(n, ds)
      +one = t4
      +bad = Bool.and(V.Index.fits(from), Bool.not(one))
      quiet_go(rest, more, 1n+from, V.Why.put(bad, La.Def.name(d), from, b, why), Bool.and(clean, V.Index.fits(from)), n, ds, ks, l,
        (%ex : {Drop(1n+from, ds) == tail(_) : Defs()}; drop_tail(from, ds)),
        (%ey : {V.Bytes.drop(1n+from, t1) == Sd.Name.tail(_) : List<&2, Word(8n)>}; drop_bytes(from, t1)),
        By.bool(bad, bad2 => @h2: (K.Yes(bad2) -> K.No(t3)) -> Sp.Every(V.Why, V.Why.put(bad2, La.Def.name(d), from, b, why), w2 => Quiet(ks, w2)), h2 => Sp.And{h2({==}), a}, h2 => a)(y => quiet_name(t3, one, V.Index.fits(from), By.bool(t3, in_ks => @h: K.Yes(Sl.Letter.when(in_ks, t2, True{})) -> K.Yes(Bool.or(Bool.not(in_ks), t4)), By.maybe.of(Word(8n), t2, m => @h: K.Yes(Sl.Letter.when(True{}, m, True{})) -> K.Yes(Bool.or(Bool.not(True{}), t4)), +em => h => K.ff(K.Yes(t4), h), +b2 => em => h => (%K.some.inj(Word(8n), b2, b, (%letter_read(n, ds, from, b2, em) : {_ == Some{b} : Maybe<&2, Word(8n)>}; (%K.add.zero(from) : {La.Bytes.at(t1, _) == Some{b} : Maybe<&2, Word(8n)>}; %Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(t1, Nat.add(from, 0n)), La.Bytes.at(V.Bytes.drop(from, t1), 0n), Ck.at_drop(from, t1, 0n)) : {_ == Some{b} : Maybe<&2, Word(8n)>}; %Equal.sym(List<&2, Word(8n)>, V.Bytes.drop(from, t1), ys, ey) : {La.Bytes.at(_, 0n) == Some{b} : Maybe<&2, Word(8n)>}; {==}))) : K.Yes(V.Byte.is_one(_)); (%Dg.byte(b2) : K.Yes(V.Byte.is_one(_)); %Equal.sym(U32, Sd.Byte.to_u32(b2), 49, Q.eq.of(Sd.Byte.to_u32(b2), 49, h)) : K.Yes(V.Byte.is_one(Sd.Byte.from_u32(_))); {==}))), By.maybe.of(Word(8n), t2, m => @h: K.Yes(Sl.Letter.when(False{}, m, True{})) -> K.Yes(Bool.or(Bool.not(False{}), t4)), em => h => {==}, _ => em => h => {==}))((%ex : K.Yes(Sl.Letter.when(Sl.Name.among(Sl.Name.at(_, 0n), ks), t2, True{})); %drop_name(from, ds) : K.Yes(Sl.Letter.when(Sl.Name.among(_, ks), t2, True{})); letters_at(List.length(&2, Bk.Def, ds), True{}, n, ds, ks, from, l, drop_lt(from, ds, d, rest, ex)))), y)))

# a def of ks whose letter gives up is told of; so when none is, the sizes fit the law
def Calm(ks: Names(), w: V.Why) -> Data:
  match w:
    case V.Why{_, k, b}:
      K.Yes(Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.not(Sl.Letter.gives_up(Sd.Byte.to_u32(b)))))

def get_name(ds: Defs(), j: Nat, d: Bk.Def, h: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}) -> {Sl.Name.at(ds, j) == Some{La.Def.name(d)} : Maybe<&2, Name()>}:
  match ds j:
    case Nil{} _:
      K.none.some(Bk.Def, {None{} == Some{La.Def.name(d)} : Maybe<&2, Name()>}, d, h)
    case Con{+x, _} 0n:
      Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Name()>, m => By.maybe(Bk.Def, m, m2 => Maybe<&2, Name()>, None{}, d2 => Some{La.Def.name(d2)}), Some{x}, Some{d}, h)
    case Con{_, rest} 1n+p:
      get_name(rest, p, d, h)

type There<-A: Data, -m: Maybe<&2, A>> is Data:
  There{x: A, e: {m == Some{x} : Maybe<&2, A>}}

def def_there(ds: Defs(), j: Nat, h: K.Yes(Nat.is_lt(j, List.length(&2, Bk.Def, ds)))) -> There<Bk.Def, List.get(&2, Bk.Def, ds, j)>:
  match ds j:
    case Nil{} j:
      K.lt.zero(There<Bk.Def, None{}>, j, h)
    case Con{x, _} 0n:
      There{x, {==}}
    case Con{_, rest} 1n+p:
      def_there(rest, p, h)

def byte_there(bs: List<&2, Word(8n)>, j: Nat, h: K.Yes(Nat.is_lt(j, List.length(&2, Word(8n), bs)))) -> There<Word(8n), La.Bytes.at(bs, j)>:
  match bs j:
    case Nil{} j:
      K.lt.zero(There<Word(8n), None{}>, j, h)
    case Con{x, _} 0n:
      There{x, {==}}
    case Con{_, rest} 1n+p:
      byte_there(rest, p, h)

def calm_to(m: Nat, +n: Sl.Sizes, +ds: Defs(), +ks: Names(), +le: K.Yes(Nat.is_le(m, List.length(&2, Bk.Def, ds))), +no: K.No(U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, ds)))), +hf: K.Yes(Nu.fits(32n, List.length(&2, Bk.Def, ds))),
  +el: {List.length(&2, Word(8n), V.Core.letters(n, ds)) == List.length(&2, Bk.Def, ds) : Nat}, +a: Sp.Every(V.Why, Pa.Heard.why(V.Core.heard(n, ds)), w => Calm(ks, w))) -> Sl.Letters(False{}, n, ds, ks, m):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      +t4 = V.Core.letters(n, ds)
      +lt = K.le.lt(p, List.length(&2, Bk.Def, ds), le)
      +t5 = K.lt.weak(p, List.length(&2, Bk.Def, ds), lt)
      Tuple{{\{There: +d => +ed => (+t1 = Th.Names.has(ks, La.Def.name(d)); \{There: +b => +eb => (-t3 = Bool.not(Sl.Letter.gives_up(Sd.Byte.to_u32(b))); (%Equal.sym(Maybe<&2, Name()>, Sl.Name.at(ds, p), Some{La.Def.name(d)}, get_name(ds, p, d, ed)) : K.Yes(Sl.Letter.when(Sl.Name.among(_, ks), Sl.Letter(n, ds, p), False{})); %Equal.sym(Maybe<&2, Word(8n)>, Sl.Letter(n, ds, p), Some{b}, (+c = U32.from_nat(List.length(&2, Bk.Def, ds)); -t2 = La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, c)), p); %Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(Reply(n, ds, c), Nat.add(12n, p)), t2, Ck.at_drop(12n, Reply(n, ds, c), p)) : {_ == Some{b} : Maybe<&2, Word(8n)>}; By.bool.of(U32.is_zero(c), b2 => @h2: {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, V.Count.if(b2, c))), p) == Some{b} : Maybe<&2, Word(8n)>} -> {t2 == Some{b} : Maybe<&2, Word(8n)>}, +e2 => h2 => K.no.both({t2 == Some{b} : Maybe<&2, Word(8n)>}, U32.is_zero(c), e2, no), e2 => h2 => h2)((%Equal.sym(List<&2, Word(8n)>, V.Bytes.drop(12n, Ck.Reply(n, ds)), t4, Ck.reply_letters(n, ds)) : {La.Bytes.at(_, p) == Some{b} : Maybe<&2, Word(8n)>}; eb)))) : K.Yes(Sl.Letter.when(t1, _, False{})); By.bool(t1, a2 => @h: K.Yes(Bool.or(Bool.not(a2), t3)) -> K.Yes(Sl.Letter.when(a2, Some{b}, False{})), h => h, h => {==})(By.bool.of(V.Byte.is_one(b), one => K.Yes(Bool.or(Bool.not(t1), t3)), +e => (%Equal.sym(U32, Sd.Byte.to_u32(b), 49, Q.eq.of(Sd.Byte.to_u32(b), 49, Le.is_49(b, e))) : K.Yes(Bool.or(Bool.not(t1), Bool.not(Sl.Letter.gives_up(_)))); Bo.or.r(Bool.not(t1), True{}, {==})), e => (%Equal.sym(Bool, t1, t1, {==}) : K.Yes(Bool.or(Bool.not(_), t3)); Pa.heard_at(ds, t4, p, w2 => Calm(ks, w2), 0n, Nil{}, True{}, d, b, ed, eb, e, Nu.fits.le(32n, p, List.length(&2, Bk.Def, ds), t5, hf), a)))))); \{}}); \{}} : @x2: There<Bk.Def, List.get(&2, Bk.Def, ds, p)> -> @y2: There<Word(8n), La.Bytes.at(t4, p)> -> When(False{}, n, ds, ks, p)}(def_there(ds, p, lt), byte_there(t4, p, (%Equal.sym(Nat, List.length(&2, Word(8n), t4), List.length(&2, Bk.Def, ds), el) : K.Yes(Nat.is_lt(p, _)); lt))),
        calm_to(p, n, ds, ks, t5, no, hf, el, a)}

def some_fits(+m: Nat, +hf: K.Yes(Nu.fits(32n, 1n+m)), b: Bool, +e: {U32.is_zero(U32.from_nat(1n+m)) == b : Bool}) -> K.No(b):
  match b:
    case True{}:
      Equal.cong(Nat, Bool, z => Sd.Nat.is_zero(z), 0n, 1n+m, (%U321.to.from(1n+m, hf) : {0n == _ : Nat}; (%Equal.sym(U32, U32.from_nat(1n+m), 0, Q.eq.of(U32.from_nat(1n+m), 0, e)) : {0n == U32.to_nat(_) : Nat}; {==})))
    case False{}:
      {==}

def letters_calm(+n: Sl.Sizes, ds: Defs(), +ks: Names(), +hf: K.Yes(Nu.fits(32n, List.length(&2, Bk.Def, ds))), +a: Sp.Every(V.Why, Pa.Heard.why(V.Core.heard(n, ds)), w => Calm(ks, w))) -> Sl.Letters(False{}, n, ds, ks, List.length(&2, Bk.Def, ds)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      calm_to(List.length(&2, Bk.Def, ds), n, ds, ks, K.le.refl(List.length(&2, Bk.Def, ds)), some_fits(List.length(&2, Bk.Def, rest), hf, U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, ds))), {==}), hf, (%Sol.some_if(U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, Con{d, rest}))), U32.from_nat(List.length(&2, Bk.Def, Con{d, rest})), List.length(&2, Bk.Def, rest), {==}, U321.to.from(List.length(&2, Bk.Def, Con{d, rest}), hf)) : {List.length(&2, Word(8n), V.Core.letters(n, Con{d, rest})) == _ : Nat}; Sol.letters_len(n, Con{d, rest})), a)

# so it has no hole when the one of the law has none
def own_shut(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +q: D.Question, +ks: Names(), +hq: K.Yes(Sl.Question.within(q, ks)), +hc: K.Yes(Te.within.keep(book, ks)), +ap: K.Yes(Sl.Names.apart(ks, open))) ->
  K.Yes(Shuts(book, Pt.C(x, Question.names(q)), open)):
  shuts_less(book, Pt.C(x, Question.names(q)), ks, open, own_in(book, open, w, x, sf, q, ks, hq, hc, ap), ap)
