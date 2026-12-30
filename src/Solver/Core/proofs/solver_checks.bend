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
import ./solver_told.bend as To
import ./read_letter.bend as Rl
import ../../../Shared/proofs/u32.bend as U321
import ./ctx.bend as Ctx

# What a run tells of a question that rests on no hole
# ====================================================

def Terms() -> Data:
  List<&2, Bk.Term>

def Has(a: Ctx.Names(), k: Ctx.Name()) -> Data:
  {Th.Names.has(a, k) == True{} : Bool}

# A def of the law is the one of the solver
# -----------------------------------------

def is_none(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def Reply(+n: Sl.Sizes, +ds: Ctx.Defs(), c: U32) -> List<&2, Word(8n)>:
  La.Reply.bytes(C.Core.run(La.Command.ask(0, c), La.Core.after(Sl.Commands.whole(n, ds), C.Core.first())))

def no_byte(bs: List<&2, Word(8n)>, -j: Nat, h: {List.length(&2, Word(8n), bs) == 0n : Nat}) -> {La.Bytes.at(bs, j) == None{} : Maybe<&2, Word(8n)>}:
  match bs:
    case Nil{}:
      {==}
    case Con{b, rest}:
      K.ft({La.Bytes.at(Con{b, rest}, j) == None{} : Maybe<&2, Word(8n)>}, Equal.cong(Nat, Bool, m => is_none(m), 0n, 1n+List.length(&2, Word(8n), rest), Equal.sym(Nat, 1n+List.length(&2, Word(8n), rest), 0n, h)))

def count_if(b: Bool, +n: Sl.Sizes, +ds: Ctx.Defs(), +j: Nat, +b1: Word(8n), +c: U32, +e: {U32.is_zero(c) == b : Bool}, h: {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, c)), j) == Some{b1} : Maybe<&2, Word(8n)>}) ->
  {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, V.Count.if(b, c))), j) == Some{b1} : Maybe<&2, Word(8n)>}:
  match b:
    case True{}:
      K.none.some(Word(8n), {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, 1)), j) == Some{b1} : Maybe<&2, Word(8n)>}, b1,
        Equal.trans(Maybe<&2, Word(8n)>, None{}, La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, 0)), j), Some{b1},
          Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, 0)), j), None{}, no_byte(V.Bytes.drop(12n, Reply(n, ds, 0)), j, Le.ask_letters(Sl.Commands.whole(n, ds), 0))),
          (%Q.eq.of(c, 0, e) : {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, _)), j) == Some{b1} : Maybe<&2, Word(8n)>}; h)))
    case False{}:
      h

# the letter of the law at j is the one that the solver reads
def letter_read(+n: Sl.Sizes, +ds: Ctx.Defs(), +j: Nat, +b: Word(8n), h: {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>}) -> {La.Bytes.at(V.Core.letters(n, ds), j) == Some{b} : Maybe<&2, Word(8n)>}:
  +c = U32.from_nat(List.length(&2, Bk.Def, ds))
  %Ck.reply_letters(n, ds) : {La.Bytes.at(_, j) == Some{b} : Maybe<&2, Word(8n)>}
  count_if(U32.is_zero(c), n, ds, j, b, c, {==}, (%Ck.at_drop(12n, Reply(n, ds, c), j) : {_ == Some{b} : Maybe<&2, Word(8n)>}; h))

def count_back(b: Bool, +n: Sl.Sizes, +ds: Ctx.Defs(), +j: Nat, +b1: Word(8n), +c: U32, +e: {U32.is_zero(c) == b : Bool}, +no: {U32.is_zero(c) == False{} : Bool}, h: {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, V.Count.if(b, c))), j) == Some{b1} : Maybe<&2, Word(8n)>}) ->
  {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, c)), j) == Some{b1} : Maybe<&2, Word(8n)>}:
  match b:
    case True{}:
      H.true_not({La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, c)), j) == Some{b1} : Maybe<&2, Word(8n)>}, U32.is_zero(c), e, no)
    case False{}:
      h

# and the other way, when the number of the defs is not zero as a U32
def letter_law(+n: Sl.Sizes, +ds: Ctx.Defs(), +j: Nat, +b: Word(8n), +no: {U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, ds))) == False{} : Bool}, h: {La.Bytes.at(V.Core.letters(n, ds), j) == Some{b} : Maybe<&2, Word(8n)>}) -> {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>}:
  +c = U32.from_nat(List.length(&2, Bk.Def, ds))
  %Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(Reply(n, ds, c), Nat.add(12n, j)), La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, c)), j), Ck.at_drop(12n, Reply(n, ds, c), j)) : {_ == Some{b} : Maybe<&2, Word(8n)>}
  count_back(U32.is_zero(c), n, ds, j, b, c, {==}, no,
    (%Equal.sym(List<&2, Word(8n)>, V.Bytes.drop(12n, Ck.Reply(n, ds)), V.Core.letters(n, ds), Ck.reply_letters(n, ds)) : {La.Bytes.at(_, j) == Some{b} : Maybe<&2, Word(8n)>}; h))

# With no hole, a part is the same in the book and in each world
# ---------------------------------------------------------------

# the defs of xs that are in r are not holes
def Shuts(xs: Ctx.Defs(), +r: Ctx.Names(), +open: Ctx.Names()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Bool.and(Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k))), Shuts(rest, r, open))

def shut_same(a: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Ctx.Names(), +w: Terms(), +xs: Ctx.Defs(), +ys: Ctx.Defs(), h: {Bool.not(Bool.and(a, Th.Names.has(open, k))) == True{} : Bool}, +e: {xs == ys : Ctx.Defs()}) ->
  {D.Defs.keep.if(a, Bk.Def{k, T, D.World.body(open, w, k, v), o}, xs) == D.Defs.keep.if(a, Bk.Def{k, T, v, o}, ys) : Ctx.Defs()}:
  match a:
    case True{}:
      %e : {Con{Bk.Def{k, T, D.World.body(open, w, k, v), o}, xs} == Con{Bk.Def{k, T, v, o}, _} : Ctx.Defs()}
      %Equal.sym(Bk.Term, D.World.body(open, w, k, v), v, H.body_closed(open, w, k, v, Ctx.not_true(Th.Names.has(open, k), h))) : {Con{Bk.Def{k, T, _, o}, xs} == Con{Bk.Def{k, T, v, o}, xs} : Ctx.Defs()}
      {==}
    case False{}:
      e

def fill_same(xs: Ctx.Defs(), +open: Ctx.Names(), +w: Terms(), +r: Ctx.Names(), +h: {Shuts(xs, r, open) == True{} : Bool}) -> {D.Defs.keep(D.Defs.fill(xs, open, w), r) == D.Defs.keep(xs, r) : Ctx.Defs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +x = Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k)))
      shut_same(Th.Names.has(r, k), k, T, v, o, open, w, D.Defs.keep(D.Defs.fill(rest, open, w), r), D.Defs.keep(rest, r), K.and.l(x, Shuts(rest, r, open), h), fill_same(rest, open, w, r, K.and.r(x, Shuts(rest, r, open), h)))

def apart_if(b: Bool, +j: Ctx.Name(), +k: Ctx.Name(), +rest: Ctx.Names(), +open: Ctx.Names(), +e: {Sd.Name.is_eq(j, k) == b : Bool}, no: {Th.Names.has(open, j) == False{} : Bool}, h: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool}, go: Has(rest, k) -> {Th.Names.has(open, k) == False{} : Bool}) ->
  {Th.Names.has(open, k) == False{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Th.Names.has(open, _) == False{} : Bool}
      no
    case False{}:
      go(h)

def apart_no(ks: Ctx.Names(), +open: Ctx.Names(), +k: Ctx.Name(), +h: {Sl.Names.apart(ks, open) == True{} : Bool}, hk: Has(ks, k)) -> {Th.Names.has(open, k) == False{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Th.Names.has(open, k) == False{} : Bool}, hk)
    case Con{+j, +rest}:
      apart_if(Sd.Name.is_eq(j, k), j, k, rest, open, {==}, Ctx.not_true(Th.Names.has(open, j), K.and.l(Bool.not(Th.Names.has(open, j)), Sl.Names.apart(rest, open), h)), hk,
        y => apart_no(rest, open, k, K.and.r(Bool.not(Th.Names.has(open, j)), Sl.Names.apart(rest, open), h), y))

def shut_if(b: Bool, +k: Ctx.Name(), +open: Ctx.Names(), h: {b == True{} : Bool} -> {Th.Names.has(open, k) == False{} : Bool}) -> {Bool.not(Bool.and(b, Th.Names.has(open, k))) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(open, k), False{}, h({==})) : {Bool.not(_) == True{} : Bool}
      {==}
    case False{}:
      {==}

def shuts_apart(xs: Ctx.Defs(), +r: Ctx.Names(), +open: Ctx.Names(), +h: {Sl.Names.apart(r, open) == True{} : Bool}) -> {Shuts(xs, r, open) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      K.and.i(Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k))), Shuts(rest, r, open), shut_if(Th.Names.has(r, k), k, open, y => apart_no(r, open, k, h, y)), shuts_apart(rest, r, open, h))

# The run may take more than the question needs
# ---------------------------------------------
#
# all: names that hold the ones that the question asks for. Their part, with the names in it that no def has, is the
# list js of Law.Checks.

def Asked.names(asked: List<&2, D.Asked>) -> Ctx.Names():
  match asked:
    case Nil{}:
      Nil{}
    case Con{D.Asked{D.Position{_, _}, Contract.Ignore{}}, more}:
      Asked.names(more)
    case Con{D.Asked{D.Position{k, _}, _}, more}:
      Con{k, Asked.names(more)}

def Question.names(q: D.Question) -> Ctx.Names():
  match q:
    case D.Question{asked, _}:
      Asked.names(asked)

def asked_in(asked: List<&2, D.Asked>, +ks: Ctx.Names(), +js: Ctx.Names(), +names: Ctx.Names(), +h: {Sl.Asked.within(asked, ks) == True{} : Bool}, +kn: {Sl.Asked.Known(asked, names) == True{} : Bool}, +all: Ctx.Names(), +ha: O.In(Asked.names(asked), all),
  +cv: {R.Cover(all, js, names) == True{} : Bool}) -> {Sl.Asked.within(asked, js) == True{} : Bool}:
  match asked:
    case Nil{}:
      {==}
    case Con{D.Asked{D.Position{+k, D.Claim.Proven{}}, Contract.Obey{}}, +more}:
      K.and.i(Th.Names.has(js, k), Sl.Asked.within(more, js),
        R.cover_in(k, js, names, R.cover_at(all, js, names, k, cv, K.and.l(Th.Names.has(all, k), Th.Names.within(Asked.names(more), all), ha)), K.and.l(Th.Names.has(names, k), Sl.Asked.Known(more, names), kn)),
        asked_in(more, ks, js, names, K.and.r(Th.Names.has(ks, k), Sl.Asked.within(more, ks), h), K.and.r(Th.Names.has(names, k), Sl.Asked.Known(more, names), kn), all, K.and.r(Th.Names.has(all, k), Th.Names.within(Asked.names(more), all), ha), cv))
    case Con{D.Asked{D.Position{k, D.Claim.Proven{}}, Contract.Break{}}, more}:
      K.ff({False{} == True{} : Bool}, h)
    case Con{D.Asked{D.Position{+k, D.Claim.Proven{}}, Contract.Ignore{}}, +more}:
      asked_in(more, ks, js, names, h, K.and.r(Th.Names.has(names, k), Sl.Asked.Known(more, names), kn), all, ha, cv)
    case Con{D.Asked{D.Position{+k, D.Claim.True{}}, Contract.Ignore{}}, +more}:
      asked_in(more, ks, js, names, h, K.and.r(Th.Names.has(names, k), Sl.Asked.Known(more, names), kn), all, ha, cv)
    case Con{D.Asked{D.Position{k, D.Claim.True{}}, Contract.Obey{}}, more}:
      K.ff({False{} == True{} : Bool}, h)
    case Con{D.Asked{D.Position{k, D.Claim.True{}}, Contract.Break{}}, more}:
      K.ff({False{} == True{} : Bool}, h)

def Asked.known(q: D.Question, +names: Ctx.Names()) -> Bool:
  match q:
    case D.Question{asked, _}:
      Sl.Asked.Known(asked, names)

def question_in(q: D.Question, +ks: Ctx.Names(), +js: Ctx.Names(), +names: Ctx.Names(), +all: Ctx.Names(), h: {Sl.Question.within(q, ks) == True{} : Bool}, kn: {Asked.known(q, names) == True{} : Bool}, ha: O.In(Question.names(q), all), cv: {R.Cover(all, js, names) == True{} : Bool}) ->
  {Sl.Question.within(q, js) == True{} : Bool}:
  match q:
    case D.Question{asked, Contract.Ignore{}}:
      asked_in(asked, ks, js, names, h, kn, all, ha, cv)
    case D.Question{asked, Contract.Obey{}}:
      h
    case D.Question{asked, Contract.Break{}}:
      h

# each name of all that a def has is in js
def cover_asked(xs: Ctx.Names(), +x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +all: Ctx.Names(), +js: Ctx.Names(), +hx: O.In(xs, all), +hj: O.In(Pt.C(x, all), js)) -> {R.Cover(xs, js, Sl.Defs.names(ds)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(R.Cover.one(k, js, Sl.Defs.names(ds)), R.Cover(rest, js, Sl.Defs.names(ds)),
        R.cover_if(Th.Names.has(Sl.Defs.names(ds), k), k, js, Sl.Defs.names(ds), {==}, y => O.has_in(Pt.C(x, all), js, k, hj, Pt.asked(x, ds, sf, all, k, K.and.l(Th.Names.has(all, k), Th.Names.within(rest, all), hx), y))),
        cover_asked(rest, x, ds, sf, all, js, K.and.r(Th.Names.has(all, k), Th.Names.within(rest, all), hx), hj))

# the names that no def has bring no hole in
def outer_shut(xs: Ctx.Defs(), +ds: Ctx.Defs(), +names: Nm.Trie<Bool>, +r: Ctx.Names(), +open: Ctx.Names(), h: O.Marked(xs, names), +no: {Shuts(xs, r, open) == True{} : Bool}) -> {Shuts(xs, O.Defs.out(ds, names, r), open) == True{} : Bool}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest} Sp.And{+a, b}:
      +x = Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k)))
      K.and.i(Bool.not(Bool.and(Th.Names.has(O.Defs.out(ds, names, r), k), Th.Names.has(open, k))), Shuts(rest, O.Defs.out(ds, names, r), open),
        (%Equal.sym(Bool, Th.Names.has(O.Defs.out(ds, names, r), k), Th.Names.has(r, k), O.defs_same(ds, names, r, k, a)) : {Bool.not(Bool.and(_, Th.Names.has(open, k))) == True{} : Bool}; K.and.l(x, Shuts(rest, r, open), no)),
        outer_shut(rest, ds, names, r, open, b, K.and.r(x, Shuts(rest, r, open), no)))

# js for the names all, in the world w
def Js(+i: D.Instance, +w: Terms(), x: Sh.Shelf, all: Ctx.Names()) -> Ctx.Names():
  H.Outer(i, w, Pt.C(x, all))

# What Law.Checks wants of js, when no def of the part is a hole
type More<-i: D.Instance, -w: Terms(), -x: Sh.Shelf, -q: D.Question, -ks: Ctx.Names(), -all: Ctx.Names()> is Data:
  More{
    more: {Th.Names.within(ks, Js(i, w, x, all)) == True{} : Bool},
    closed: {Sl.Defs.within(D.Defs.keep(Sl.Instance.book(i), Js(i, w, x, all)), Js(i, w, x, all)) == True{} : Bool},
    same: {H.Kept(i, w, Pt.C(x, all)) == D.Defs.keep(Sl.Instance.book(i), Js(i, w, x, all)) : Ctx.Defs()}}

def rest_closed(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +all: Ctx.Names()) -> {H.Closed(D.Instance{book, open}, w, Pt.C(x, all)) == True{} : Bool}:
  %H.fill_names(book, open, w) : {Cl.Defs.closed(H.Kept(D.Instance{book, open}, w, Pt.C(x, all)), V.Marks.of(Pt.C(x, all)), V.Names.of(_)) == True{} : Bool}
  Pt.closed(x, D.Defs.fill(book, open, w), sf, all)

def js_same(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +all: Ctx.Names(), +no: {Shuts(book, Pt.C(x, all), open) == True{} : Bool}) -> {H.Kept(D.Instance{book, open}, w, Pt.C(x, all)) == D.Defs.keep(book, Js(D.Instance{book, open}, w, x, all)) : Ctx.Defs()}:
  +r = Pt.C(x, all)
  Equal.trans(Ctx.Defs(), H.Kept(D.Instance{book, open}, w, r), H.Kept(D.Instance{book, open}, w, Js(D.Instance{book, open}, w, x, all)), D.Defs.keep(book, Js(D.Instance{book, open}, w, x, all)), H.outer_keep(D.Instance{book, open}, w, r),
    fill_same(book, open, w, Js(D.Instance{book, open}, w, x, all), outer_shut(book, H.Kept(D.Instance{book, open}, w, r), H.Known(book), r, open, H.marked_all(book, H.Known(book), book, {==}, O.in_self(Sl.Defs.names(book))), no)))

def js_within(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +all: Ctx.Names(), +no: {Shuts(book, Pt.C(x, all), open) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep(book, Js(D.Instance{book, open}, w, x, all)), Js(D.Instance{book, open}, w, x, all)) == True{} : Bool}:
  %js_same(book, open, w, x, sf, all, no) : {Sl.Defs.within(_, Js(D.Instance{book, open}, w, x, all)) == True{} : Bool}
  H.outer_within(D.Instance{book, open}, w, Pt.C(x, all), rest_closed(book, open, w, x, sf, all))

def js_cover(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +all: Ctx.Names()) -> {R.Cover(all, Js(D.Instance{book, open}, w, x, all), Sl.Defs.names(book)) == True{} : Bool}:
  %H.fill_names(book, open, w) : {R.Cover(all, Js(D.Instance{book, open}, w, x, all), _) == True{} : Bool}
  cover_asked(all, x, D.Defs.fill(book, open, w), sf, all, Js(D.Instance{book, open}, w, x, all), O.in_self(all),
    O.defs_tail(H.Kept(D.Instance{book, open}, w, Pt.C(x, all)), H.Known(book), Pt.C(x, all), Js(D.Instance{book, open}, w, x, all), O.in_self(Js(D.Instance{book, open}, w, x, all))))

# one run can serve many questions: js holds the least part ks of each question whose names it covers
def more_in(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +q: D.Question, +ks: Ctx.Names(), +all: Ctx.Names(), +kn: {Asked.known(q, Sl.Defs.names(book)) == True{} : Bool}, +hq: {Sl.Question.within(q, ks) == True{} : Bool},
  least: @js: Ctx.Names() -> Sl.Holds(D.Instance{book, open}, q, js) -> {Th.Names.within(ks, js) == True{} : Bool}, +cv: {R.Cover(Question.names(q), Js(D.Instance{book, open}, w, x, all), Sl.Defs.names(book)) == True{} : Bool}, +no: {Shuts(book, Pt.C(x, all), open) == True{} : Bool}) ->
  More<D.Instance{book, open}, w, x, q, ks, all>:
  +wi = js_within(book, open, w, x, sf, all, no)
  More{least(Js(D.Instance{book, open}, w, x, all), Tuple{question_in(q, ks, Js(D.Instance{book, open}, w, x, all), Sl.Defs.names(book), Question.names(q), hq, kn, O.in_self(Question.names(q)), cv), wi}), wi, js_same(book, open, w, x, sf, all, no)}

# The solver's part of a question is in each closed list of the law
# ------------------------------------------------------------------

def one_closed(a: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Ctx.Names(), +w: Terms(), +kept: Ctx.Defs(), +ks: Ctx.Names(), +e: {Th.Names.has(ks, k) == a : Bool}, +ap: {Sl.Names.apart(ks, open) == True{} : Bool},
  +h: {Sl.Defs.within(D.Defs.keep.if(a, Bk.Def{k, T, v, o}, kept), ks) == True{} : Bool}) ->
  Sp.And<{Bool.or(Bool.not(a), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, w, k, v), ks))) == True{} : Bool}, {Sl.Defs.within(kept, ks) == True{} : Bool}>:
  match a:
    case True{}:
      +hd = K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(kept, ks), h)
      Sp.And{
        (%Equal.sym(Bk.Term, D.World.body(open, w, k, v), v, H.body_closed(open, w, k, v, apart_no(ks, open, k, ap, e))) : {Bool.and(Sl.Term.within(T, ks), Sl.Term.within(_, ks)) == True{} : Bool}; hd),
        K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(kept, ks), h)}
    case False{}:
      Sp.And{{==}, h}

def fill_closed(xs: Ctx.Defs(), +open: Ctx.Names(), +w: Terms(), +ks: Ctx.Names(), +ap: {Sl.Names.apart(ks, open) == True{} : Bool}, +h: {Sl.Defs.within(D.Defs.keep(xs, ks), ks) == True{} : Bool}) -> {R.Closed(D.Defs.fill(xs, open, w), ks, ks) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +A = Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, w, k, v), ks)))
      +x = one_closed(Th.Names.has(ks, k), k, T, v, o, open, w, D.Defs.keep(rest, ks), ks, {==}, ap, h)
      K.and.i(A, R.Closed(D.Defs.fill(rest, open, w), ks, ks), E.And.l({A == True{} : Bool}, {Sl.Defs.within(D.Defs.keep(rest, ks), ks) == True{} : Bool}, x),
        fill_closed(rest, open, w, ks, ap, E.And.r({A == True{} : Bool}, {Sl.Defs.within(D.Defs.keep(rest, ks), ks) == True{} : Bool}, x)))

def asked_names(asked: List<&2, D.Asked>, +ks: Ctx.Names(), +h: {Sl.Asked.within(asked, ks) == True{} : Bool}) -> O.In(Asked.names(asked), ks):
  match asked:
    case Nil{}:
      {==}
    case Con{D.Asked{D.Position{+k, D.Claim.Proven{}}, Contract.Obey{}}, +more}:
      K.and.i(Th.Names.has(ks, k), Th.Names.within(Asked.names(more), ks), K.and.l(Th.Names.has(ks, k), Sl.Asked.within(more, ks), h), asked_names(more, ks, K.and.r(Th.Names.has(ks, k), Sl.Asked.within(more, ks), h)))
    case Con{D.Asked{D.Position{+k, D.Claim.Proven{}}, Contract.Break{}}, +more}:
      K.ff(O.In(Con{k, Asked.names(more)}, ks), h)
    case Con{D.Asked{D.Position{+k, D.Claim.Proven{}}, Contract.Ignore{}}, +more}:
      asked_names(more, ks, h)
    case Con{D.Asked{D.Position{+k, D.Claim.True{}}, Contract.Ignore{}}, +more}:
      asked_names(more, ks, h)
    case Con{D.Asked{D.Position{+k, D.Claim.True{}}, Contract.Obey{}}, +more}:
      K.ff(O.In(Con{k, Asked.names(more)}, ks), h)
    case Con{D.Asked{D.Position{+k, D.Claim.True{}}, Contract.Break{}}, +more}:
      K.ff(O.In(Con{k, Asked.names(more)}, ks), h)

def question_names(q: D.Question, +ks: Ctx.Names(), h: {Sl.Question.within(q, ks) == True{} : Bool}) -> O.In(Question.names(q), ks):
  match q:
    case D.Question{asked, Contract.Ignore{}}:
      asked_names(asked, ks, h)
    case D.Question{asked, Contract.Obey{}}:
      K.ff(O.In(Asked.names(asked), ks), h)
    case D.Question{asked, Contract.Break{}}:
      K.ff(O.In(Asked.names(asked), ks), h)

def own_in(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +q: D.Question, +ks: Ctx.Names(), +hq: {Sl.Question.within(q, ks) == True{} : Bool}, +hc: {Sl.Defs.within(D.Defs.keep(book, ks), ks) == True{} : Bool}, +ap: {Sl.Names.apart(ks, open) == True{} : Bool}) ->
  O.In(Pt.C(x, Question.names(q)), ks):
  Re.in_two(Pt.C(x, Question.names(q)), R.Of(D.Defs.fill(book, open, w), Question.names(q)), ks, Pt.less(x, D.Defs.fill(book, open, w), sf, Question.names(q)), R.names_least(D.Defs.fill(book, open, w), Question.names(q), ks, question_names(q, ks, hq), fill_closed(book, open, w, ks, ap, hc)))

def shuts_less(xs: Ctx.Defs(), +r: Ctx.Names(), +ks: Ctx.Names(), +open: Ctx.Names(), +h: O.In(r, ks), +ap: {Sl.Names.apart(ks, open) == True{} : Bool}) -> {Shuts(xs, r, open) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      K.and.i(Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k))), Shuts(rest, r, open), shut_if(Th.Names.has(r, k), k, open, y => apart_no(ks, open, k, ap, O.has_in(r, ks, k, h, y))), shuts_less(rest, r, ks, open, h, ap))

# so it has no hole when the one of the law has none
def own_shut(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +q: D.Question, +ks: Ctx.Names(), +hq: {Sl.Question.within(q, ks) == True{} : Bool}, +hc: {Sl.Defs.within(D.Defs.keep(book, ks), ks) == True{} : Bool}, +ap: {Sl.Names.apart(ks, open) == True{} : Bool}) ->
  {Shuts(book, Pt.C(x, Question.names(q)), open) == True{} : Bool}:
  shuts_less(book, Pt.C(x, Question.names(q)), ks, open, own_in(book, open, w, x, sf, q, ks, hq, hc, ap), ap)

# The letters of the law and what the solver hears
# -------------------------------------------------

def lt_step(p: Nat, q: Nat, h: {Nat.is_lt(p, 1n+q) == True{} : Bool}, ne: {Nat.is_eq(p, q) == False{} : Bool}) -> {Nat.is_lt(p, q) == True{} : Bool}:
  match p q:
    case 0n 0n:
      K.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, ne)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      K.lt.zero({Nat.is_lt(1n+p, 0n) == True{} : Bool}, p, h)
    case 1n+p 1n+q:
      lt_step(p, q, h, ne)

def When(+accepts: Bool, +n: Sl.Sizes, +ds: Ctx.Defs(), +ks: Ctx.Names(), +p: Nat) -> Data:
  {Sl.Letter.when(Sl.Name.among(Sl.Name.at(ds, p), ks), Sl.Letter(n, ds, p), accepts) == True{} : Bool}

def at_if(b: Bool, +accepts: Bool, +n: Sl.Sizes, +ds: Ctx.Defs(), +ks: Ctx.Names(), +p: Nat, +q: Nat, +e: {Nat.is_eq(p, q) == b : Bool}, here: When(accepts, n, ds, ks, q), go: {Nat.is_eq(p, q) == False{} : Bool} -> When(accepts, n, ds, ks, p)) -> When(accepts, n, ds, ks, p):
  match b:
    case True{}:
      %Equal.sym(Nat, p, q, K.eq.nat(p, q, e)) : When(accepts, n, ds, ks, _)
      here
    case False{}:
      go(e)

def letters_at(m: Nat, +accepts: Bool, +n: Sl.Sizes, +ds: Ctx.Defs(), +ks: Ctx.Names(), +p: Nat, l: Sl.Letters(accepts, n, ds, ks, m), +lt: {Nat.is_lt(p, m) == True{} : Bool}) -> When(accepts, n, ds, ks, p):
  match m l:
    case 0n _:
      K.lt.zero(When(accepts, n, ds, ks, p), p, lt)
    case 1n++q Tuple{here, rest}:
      at_if(Nat.is_eq(p, q), accepts, n, ds, ks, p, q, {==}, here, y => letters_at(q, accepts, n, ds, ks, p, rest, lt_step(p, q, lt, y)))

# The defs from the index n on
def Drop(n: Nat, ds: Ctx.Defs()) -> Ctx.Defs():
  match n ds:
    case 0n ds:
      ds
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{_, rest}:
      Drop(p, rest)

def tail(ds: Ctx.Defs()) -> Ctx.Defs():
  match ds:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def drop_tail(n: Nat, ds: Ctx.Defs()) -> {Drop(1n+n, ds) == tail(Drop(n, ds)) : Ctx.Defs()}:
  match n ds:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+p Con{_, rest}:
      drop_tail(p, rest)

def drop_name(n: Nat, ds: Ctx.Defs()) -> {Sl.Name.at(ds, n) == Sl.Name.at(Drop(n, ds), 0n) : Maybe<&2, Ctx.Name()>}:
  match n ds:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+p Con{_, rest}:
      drop_name(p, rest)

def has_con(ds: Ctx.Defs()) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def no_con(-A: Type, -d: Bk.Def, -rest: Ctx.Defs(), h: {Nil{} == Con{d, rest} : Ctx.Defs()}) -> A:
  K.ft(A, Equal.sym(Bool, False{}, True{}, Equal.cong(Ctx.Defs(), Bool, z => has_con(z), Nil{}, Con{d, rest}, h)))

def drop_lt(n: Nat, ds: Ctx.Defs(), -d: Bk.Def, -rest: Ctx.Defs(), h: {Drop(n, ds) == Con{d, rest} : Ctx.Defs()}) -> {Nat.is_lt(n, List.length(&2, Bk.Def, ds)) == True{} : Bool}:
  match n ds:
    case 0n Nil{}:
      no_con({False{} == True{} : Bool}, d, rest, h)
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      no_con({False{} == True{} : Bool}, d, rest, h)
    case 1n+p Con{_, more}:
      drop_lt(p, more, d, rest, h)

def name_first(ds: Ctx.Defs()) -> Maybe<&2, Ctx.Name()>:
  Sl.Name.at(ds, 0n)

def byte_tail(bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def drop_bytes(n: Nat, bs: List<&2, Word(8n)>) -> {V.Bytes.drop(1n+n, bs) == byte_tail(V.Bytes.drop(n, bs)) : List<&2, Word(8n)>}:
  match n bs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+p Con{_, rest}:
      drop_bytes(p, rest)

# a def of ks has the letter 1 when the law says so
def one_49(+b: Word(8n), h: {U32.is_eq(Sd.Byte.to_u32(b), 49) == True{} : Bool}) -> {V.Byte.is_one(b) == True{} : Bool}:
  %Rl.byte_back(b) : {V.Byte.is_one(_) == True{} : Bool}
  %Equal.sym(U32, Sd.Byte.to_u32(b), 49, Q.eq.of(Sd.Byte.to_u32(b), 49, h)) : {V.Byte.is_one(Sd.Byte.from_u32(_)) == True{} : Bool}
  {==}

def one_if(in_ks: Bool, m: Maybe<&2, Word(8n)>, +n: Sl.Sizes, +ds: Ctx.Defs(), +j: Nat, +b: Word(8n), +em: {Sl.Letter(n, ds, j) == m : Maybe<&2, Word(8n)>}, +hb: {La.Bytes.at(V.Core.letters(n, ds), j) == Some{b} : Maybe<&2, Word(8n)>},
  h: {Sl.Letter.when(in_ks, m, True{}) == True{} : Bool}) -> {Bool.or(Bool.not(in_ks), V.Byte.is_one(b)) == True{} : Bool}:
  match in_ks m:
    case False{} _:
      {==}
    case True{} None{}:
      K.ff({V.Byte.is_one(b) == True{} : Bool}, h)
    case True{} Some{+b2}:
      %K.some.inj(Word(8n), b2, b, Equal.trans(Maybe<&2, Word(8n)>, Some{b2}, La.Bytes.at(V.Core.letters(n, ds), j), Some{b}, Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(V.Core.letters(n, ds), j), Some{b2}, letter_read(n, ds, j, b2, em)), hb)) : {V.Byte.is_one(_) == True{} : Bool}
      one_49(b2, h)

def Quiet(ks: Ctx.Names(), w: V.Why) -> Data:
  match w:
    case V.Why{_, k, _}:
      {Th.Names.has(ks, k) == False{} : Bool}

def put_quiet(bad: Bool, +ks: Ctx.Names(), +k: Ctx.Name(), +j: Nat, +b: Word(8n), +why: List<&2, V.Why>, h: {bad == True{} : Bool} -> {Th.Names.has(ks, k) == False{} : Bool}, a: Sp.Every(V.Why, why, w => Quiet(ks, w))) -> Sp.Every(V.Why, V.Why.put(bad, k, j, b, why), w => Quiet(ks, w)):
  match bad:
    case True{}:
      Sp.And{h({==}), a}
    case False{}:
      a

def quiet_name(a: Bool, one: Bool, fits: Bool, h: {Bool.or(Bool.not(a), one) == True{} : Bool}, bad: {Bool.and(fits, Bool.not(one)) == True{} : Bool}) -> {a == False{} : Bool}:
  match a one fits:
    case False{} _ _:
      {==}
    case True{} False{} _:
      K.ff({True{} == False{} : Bool}, h)
    case True{} True{} True{}:
      K.ff({True{} == False{} : Bool}, bad)
    case True{} True{} False{}:
      K.ff({True{} == False{} : Bool}, bad)

def quiet_go(xs: Ctx.Defs(), ys: List<&2, Word(8n)>, +from: Nat, +why: List<&2, V.Why>, +clean: Bool, +n: Sl.Sizes, +ds: Ctx.Defs(), +ks: Ctx.Names(), +l: Sl.Letters(True{}, n, ds, ks, List.length(&2, Bk.Def, ds)),
  +ex: {Drop(from, ds) == xs : Ctx.Defs()}, +ey: {V.Bytes.drop(from, V.Core.letters(n, ds)) == ys : List<&2, Word(8n)>}, a: Sp.Every(V.Why, why, w => Quiet(ks, w))) -> Sp.Every(V.Why, Pa.Heard.why(V.Heard.of(xs, ys, from, why, clean)), w => Quiet(ks, w)):
  match xs ys:
    case Nil{} _:
      a
    case Con{_, _} Nil{}:
      a
    case Con{+d, +rest} Con{+b, +more}:
      +one = V.Byte.is_one(b)
      +bad = Bool.and(V.Index.fits(from), Bool.not(one))
      quiet_go(rest, more, 1n+from, V.Why.put(bad, La.Def.name(d), from, b, why), Bool.and(clean, V.Index.fits(from)), n, ds, ks, l,
        Equal.trans(Ctx.Defs(), Drop(1n+from, ds), tail(Drop(from, ds)), rest, drop_tail(from, ds), Equal.cong(Ctx.Defs(), Ctx.Defs(), z => tail(z), Drop(from, ds), Con{d, rest}, ex)),
        Equal.trans(List<&2, Word(8n)>, V.Bytes.drop(1n+from, V.Core.letters(n, ds)), byte_tail(V.Bytes.drop(from, V.Core.letters(n, ds))), more, drop_bytes(from, V.Core.letters(n, ds)), Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => byte_tail(z), V.Bytes.drop(from, V.Core.letters(n, ds)), Con{b, more}, ey)),
        put_quiet(bad, ks, La.Def.name(d), from, b, why,
          y => quiet_name(Th.Names.has(ks, La.Def.name(d)), one, V.Index.fits(from),
            one_if(Th.Names.has(ks, La.Def.name(d)), Sl.Letter(n, ds, from), n, ds, from, b, {==},
              (%K.add.zero(from) : {La.Bytes.at(V.Core.letters(n, ds), _) == Some{b} : Maybe<&2, Word(8n)>};
               %Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(V.Core.letters(n, ds), Nat.add(from, 0n)), La.Bytes.at(V.Bytes.drop(from, V.Core.letters(n, ds)), 0n), Ck.at_drop(from, V.Core.letters(n, ds), 0n)) : {_ == Some{b} : Maybe<&2, Word(8n)>};
               %Equal.sym(List<&2, Word(8n)>, V.Bytes.drop(from, V.Core.letters(n, ds)), Con{b, more}, ey) : {La.Bytes.at(_, 0n) == Some{b} : Maybe<&2, Word(8n)>}; {==}),
              (%Equal.trans(Maybe<&2, Ctx.Name()>, Sl.Name.at(ds, from), Sl.Name.at(Drop(from, ds), 0n), Some{La.Def.name(d)}, drop_name(from, ds), Equal.cong(Ctx.Defs(), Maybe<&2, Ctx.Name()>, z => name_first(z), Drop(from, ds), Con{d, rest}, ex)) :
                {Sl.Letter.when(Sl.Name.among(_, ks), Sl.Letter(n, ds, from), True{}) == True{} : Bool};
               letters_at(List.length(&2, Bk.Def, ds), True{}, n, ds, ks, from, l, drop_lt(from, ds, d, rest, ex)))), y), a))

# the law accepts the defs of ks in a run: then the solver hears nothing of them
def letters_quiet(+n: Sl.Sizes, +ds: Ctx.Defs(), +ks: Ctx.Names(), +l: Sl.Letters(True{}, n, ds, ks, List.length(&2, Bk.Def, ds))) -> Sp.Every(V.Why, Pa.Heard.why(V.Core.heard(n, ds)), w => Quiet(ks, w)):
  quiet_go(ds, V.Core.letters(n, ds), 0n, Nil{}, True{}, n, ds, ks, l, {==}, {==}, Unit{})

# a def of ks whose letter gives up is told of; so when none is, the sizes fit the law
def Calm(ks: Ctx.Names(), w: V.Why) -> Data:
  match w:
    case V.Why{_, k, b}:
      {Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.not(Sl.Letter.gives_up(Sd.Byte.to_u32(b)))) == True{} : Bool}

def when_if(a: Bool, +b: Word(8n), h: {Bool.or(Bool.not(a), Bool.not(Sl.Letter.gives_up(Sd.Byte.to_u32(b)))) == True{} : Bool}) -> {Sl.Letter.when(a, Some{b}, False{}) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def calm_one(one: Bool, +b: Word(8n), -a: Bool, +e: {V.Byte.is_one(b) == one : Bool}, no: {V.Byte.is_one(b) == False{} : Bool} -> {Bool.or(Bool.not(a), Bool.not(Sl.Letter.gives_up(Sd.Byte.to_u32(b)))) == True{} : Bool}, +a2: Bool, +ea: {a2 == a : Bool}) ->
  {Bool.or(Bool.not(a2), Bool.not(Sl.Letter.gives_up(Sd.Byte.to_u32(b)))) == True{} : Bool}:
  match one:
    case True{}:
      %Equal.sym(U32, Sd.Byte.to_u32(b), 49, Q.eq.of(Sd.Byte.to_u32(b), 49, Le.is_49(b, e))) : {Bool.or(Bool.not(a2), Bool.not(Sl.Letter.gives_up(_))) == True{} : Bool}
      O.or_right(Bool.not(a2), True{}, {==})
    case False{}:
      %Equal.sym(Bool, a2, a, ea) : {Bool.or(Bool.not(_), Bool.not(Sl.Letter.gives_up(Sd.Byte.to_u32(b)))) == True{} : Bool}
      no(e)

def def_name(m: Maybe<&2, Bk.Def>) -> Maybe<&2, Ctx.Name()>:
  match m:
    case Some{d}:
      Some{La.Def.name(d)}
    case None{}:
      None{}

def get_name(ds: Ctx.Defs(), j: Nat, d: Bk.Def, h: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}) -> {Sl.Name.at(ds, j) == Some{La.Def.name(d)} : Maybe<&2, Ctx.Name()>}:
  match ds j:
    case Nil{} _:
      K.none.some(Bk.Def, {None{} == Some{La.Def.name(d)} : Maybe<&2, Ctx.Name()>}, d, h)
    case Con{+x, _} 0n:
      Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Ctx.Name()>, m => def_name(m), Some{x}, Some{d}, h)
    case Con{_, rest} 1n+p:
      get_name(rest, p, d, h)

type There<-A: Data, -m: Maybe<&2, A>> is Data:
  There{x: A, e: {m == Some{x} : Maybe<&2, A>}}

def def_there(ds: Ctx.Defs(), j: Nat, h: {Nat.is_lt(j, List.length(&2, Bk.Def, ds)) == True{} : Bool}) -> There<Bk.Def, List.get(&2, Bk.Def, ds, j)>:
  match ds j:
    case Nil{} j:
      K.lt.zero(There<Bk.Def, None{}>, j, h)
    case Con{x, _} 0n:
      There{x, {==}}
    case Con{_, rest} 1n+p:
      def_there(rest, p, h)

def byte_there(bs: List<&2, Word(8n)>, j: Nat, h: {Nat.is_lt(j, List.length(&2, Word(8n), bs)) == True{} : Bool}) -> There<Word(8n), La.Bytes.at(bs, j)>:
  match bs j:
    case Nil{} j:
      K.lt.zero(There<Word(8n), None{}>, j, h)
    case Con{x, _} 0n:
      There{x, {==}}
    case Con{_, rest} 1n+p:
      byte_there(rest, p, h)

def calm_at(+n: Sl.Sizes, +ds: Ctx.Defs(), +ks: Ctx.Names(), +j: Nat, +no: {U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, ds))) == False{} : Bool}, +hf: {Nu.fits(32n, j) == True{} : Bool}, a: Sp.Every(V.Why, Pa.Heard.why(V.Core.heard(n, ds)), w => Calm(ks, w)),
  x: There<Bk.Def, List.get(&2, Bk.Def, ds, j)>, y: There<Word(8n), La.Bytes.at(V.Core.letters(n, ds), j)>) -> When(False{}, n, ds, ks, j):
  match x y:
    case There{+d, +ed} There{+b, +eb}:
      %Equal.sym(Maybe<&2, Ctx.Name()>, Sl.Name.at(ds, j), Some{La.Def.name(d)}, get_name(ds, j, d, ed)) : {Sl.Letter.when(Sl.Name.among(_, ks), Sl.Letter(n, ds, j), False{}) == True{} : Bool}
      %Equal.sym(Maybe<&2, Word(8n)>, Sl.Letter(n, ds, j), Some{b}, letter_law(n, ds, j, b, no, eb)) : {Sl.Letter.when(Th.Names.has(ks, La.Def.name(d)), _, False{}) == True{} : Bool}
      when_if(Th.Names.has(ks, La.Def.name(d)), b, calm_one(V.Byte.is_one(b), b, Th.Names.has(ks, La.Def.name(d)), {==},
        z => Pa.heard_at(ds, V.Core.letters(n, ds), j, w => Calm(ks, w), 0n, Nil{}, True{}, d, b, ed, eb, z, hf, a), Th.Names.has(ks, La.Def.name(d)), {==}))

def fits_lt(+j: Nat, +m: Nat, h: {Nat.is_lt(j, m) == True{} : Bool}, hf: {Nu.fits(32n, m) == True{} : Bool}) -> {Nu.fits(32n, j) == True{} : Bool}:
  Nu.fits.le(32n, j, m, K.lt.weak(j, m, h), hf)

def calm_to(m: Nat, +n: Sl.Sizes, +ds: Ctx.Defs(), +ks: Ctx.Names(), +le: {Nat.is_le(m, List.length(&2, Bk.Def, ds)) == True{} : Bool}, +no: {U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, ds))) == False{} : Bool}, +hf: {Nu.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool},
  +el: {List.length(&2, Word(8n), V.Core.letters(n, ds)) == List.length(&2, Bk.Def, ds) : Nat}, +a: Sp.Every(V.Why, Pa.Heard.why(V.Core.heard(n, ds)), w => Calm(ks, w))) -> Sl.Letters(False{}, n, ds, ks, m):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      +lt = K.le.lt(p, List.length(&2, Bk.Def, ds), le)
      Tuple{calm_at(n, ds, ks, p, no, fits_lt(p, List.length(&2, Bk.Def, ds), lt, hf), a, def_there(ds, p, lt), byte_there(V.Core.letters(n, ds), p, (%Equal.sym(Nat, List.length(&2, Word(8n), V.Core.letters(n, ds)), List.length(&2, Bk.Def, ds), el) : {Nat.is_lt(p, _) == True{} : Bool}; lt))),
        calm_to(p, n, ds, ks, K.lt.weak(p, List.length(&2, Bk.Def, ds), lt), no, hf, el, a)}

def some_fits(+m: Nat, +hf: {Nu.fits(32n, 1n+m) == True{} : Bool}, b: Bool, +e: {U32.is_zero(U32.from_nat(1n+m)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.cong(Nat, Bool, z => To.is_none(z), 0n, 1n+m, Equal.trans(Nat, 0n, U32.to_nat(U32.from_nat(1n+m)), 1n+m, (%Equal.sym(U32, U32.from_nat(1n+m), 0, Q.eq.of(U32.from_nat(1n+m), 0, e)) : {0n == U32.to_nat(_) : Nat}; {==}), U321.to.from(1n+m, hf)))
    case False{}:
      {==}

def letters_calm(+n: Sl.Sizes, ds: Ctx.Defs(), +ks: Ctx.Names(), +hf: {Nu.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, +a: Sp.Every(V.Why, Pa.Heard.why(V.Core.heard(n, ds)), w => Calm(ks, w))) -> Sl.Letters(False{}, n, ds, ks, List.length(&2, Bk.Def, ds)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      calm_to(List.length(&2, Bk.Def, Con{d, rest}), n, Con{d, rest}, ks, K.le.refl(List.length(&2, Bk.Def, Con{d, rest})), some_fits(List.length(&2, Bk.Def, rest), hf, U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, Con{d, rest}))), {==}), hf, Pa.letters_all(n, d, rest, hf), a)
