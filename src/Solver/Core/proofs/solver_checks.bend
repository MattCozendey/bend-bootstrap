import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../solver_contract/spec.bend as Contract
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../impl.bend as C
import ../laws.bend as La
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_hints.bend as H
import ./solver_letters.bend as Le
import ./solver_out.bend as O
import ./solver_rest.bend as R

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
  {Th.Names.has(a, k) == True{} : Bool}

# A def of the law is the one of the solver
# -----------------------------------------

def is_none(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def Reply(+n: Sl.Sizes, +ds: Defs(), c: U32) -> List<&2, Word(8n)>:
  La.Reply.bytes(C.Core.run(La.Command.ask(0, c), La.Core.after(Sl.Commands.whole(n, ds), C.Core.first())))

def no_byte(bs: List<&2, Word(8n)>, -j: Nat, h: {List.length(&2, Word(8n), bs) == 0n : Nat}) -> {La.Bytes.at(bs, j) == None{} : Maybe<&2, Word(8n)>}:
  match bs:
    case Nil{}:
      {==}
    case Con{b, rest}:
      K.ft({La.Bytes.at(Con{b, rest}, j) == None{} : Maybe<&2, Word(8n)>}, Equal.cong(Nat, Bool, m => is_none(m), 0n, 1n+List.length(&2, Word(8n), rest), Equal.sym(Nat, 1n+List.length(&2, Word(8n), rest), 0n, h)))

def count_if(b: Bool, +n: Sl.Sizes, +ds: Defs(), +j: Nat, +b1: Word(8n), +c: U32, +e: {U32.is_zero(c) == b : Bool}, h: {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, c)), j) == Some{b1} : Maybe<&2, Word(8n)>}) ->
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
def letter_read(+n: Sl.Sizes, +ds: Defs(), +j: Nat, +b: Word(8n), h: {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>}) -> {La.Bytes.at(V.Core.letters(n, ds), j) == Some{b} : Maybe<&2, Word(8n)>}:
  +c = U32.from_nat(List.length(&2, Bk.Def, ds))
  count_if(U32.is_zero(c), n, ds, j, b, c, {==}, (%Ck.at_drop(12n, Reply(n, ds, c), j) : {_ == Some{b} : Maybe<&2, Word(8n)>}; h))

def count_back(b: Bool, +n: Sl.Sizes, +ds: Defs(), +j: Nat, +b1: Word(8n), +c: U32, +e: {U32.is_zero(c) == b : Bool}, +no: {U32.is_zero(c) == False{} : Bool}, h: {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, V.Count.if(b, c))), j) == Some{b1} : Maybe<&2, Word(8n)>}) ->
  {La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, c)), j) == Some{b1} : Maybe<&2, Word(8n)>}:
  match b:
    case True{}:
      H.true_not({La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, c)), j) == Some{b1} : Maybe<&2, Word(8n)>}, U32.is_zero(c), e, no)
    case False{}:
      h

# and the other way, when the number of the defs is not zero as a U32
def letter_law(+n: Sl.Sizes, +ds: Defs(), +j: Nat, +b: Word(8n), +no: {U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, ds))) == False{} : Bool}, h: {La.Bytes.at(V.Core.letters(n, ds), j) == Some{b} : Maybe<&2, Word(8n)>}) -> {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>}:
  +c = U32.from_nat(List.length(&2, Bk.Def, ds))
  %Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(Reply(n, ds, c), Nat.add(12n, j)), La.Bytes.at(V.Bytes.drop(12n, Reply(n, ds, c)), j), Ck.at_drop(12n, Reply(n, ds, c), j)) : {_ == Some{b} : Maybe<&2, Word(8n)>}
  count_back(U32.is_zero(c), n, ds, j, b, c, {==}, no, h)

# With no hole, a part is the same in the book and in each world
# ---------------------------------------------------------------

# the defs of xs that are in r are not holes
def Shuts(xs: Defs(), +r: Names(), +open: Names()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Bool.and(Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k))), Shuts(rest, r, open))

def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def shut_same(a: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: Terms(), +xs: Defs(), +ys: Defs(), h: {Bool.not(Bool.and(a, Th.Names.has(open, k))) == True{} : Bool}, +e: {xs == ys : Defs()}) ->
  {D.Defs.keep.if(a, Bk.Def{k, T, D.World.body(open, w, k, v), o}, xs) == D.Defs.keep.if(a, Bk.Def{k, T, v, o}, ys) : Defs()}:
  match a:
    case True{}:
      %e : {Con{Bk.Def{k, T, D.World.body(open, w, k, v), o}, xs} == Con{Bk.Def{k, T, v, o}, _} : Defs()}
      %Equal.sym(Bk.Term, D.World.body(open, w, k, v), v, H.body_closed(open, w, k, v, not_true(Th.Names.has(open, k), h))) : {Con{Bk.Def{k, T, _, o}, xs} == Con{Bk.Def{k, T, v, o}, xs} : Defs()}
      {==}
    case False{}:
      e

def fill_same(xs: Defs(), +open: Names(), +w: Terms(), +r: Names(), +h: {Shuts(xs, r, open) == True{} : Bool}) -> {D.Defs.keep(D.Defs.fill(xs, open, w), r) == D.Defs.keep(xs, r) : Defs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +x = Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k)))
      shut_same(Th.Names.has(r, k), k, T, v, o, open, w, D.Defs.keep(D.Defs.fill(rest, open, w), r), D.Defs.keep(rest, r), K.and.l(x, Shuts(rest, r, open), h), fill_same(rest, open, w, r, K.and.r(x, Shuts(rest, r, open), h)))

def apart_if(b: Bool, +j: Name(), +k: Name(), +rest: Names(), +open: Names(), +e: {Sd.Name.is_eq(j, k) == b : Bool}, no: {Th.Names.has(open, j) == False{} : Bool}, h: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool}, go: Has(rest, k) -> {Th.Names.has(open, k) == False{} : Bool}) ->
  {Th.Names.has(open, k) == False{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Th.Names.has(open, _) == False{} : Bool}
      no
    case False{}:
      go(h)

def apart_no(ks: Names(), +open: Names(), +k: Name(), +h: {Sl.Names.apart(ks, open) == True{} : Bool}, hk: Has(ks, k)) -> {Th.Names.has(open, k) == False{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Th.Names.has(open, k) == False{} : Bool}, hk)
    case Con{+j, +rest}:
      apart_if(Sd.Name.is_eq(j, k), j, k, rest, open, {==}, not_true(Th.Names.has(open, j), K.and.l(Bool.not(Th.Names.has(open, j)), Sl.Names.apart(rest, open), h)), hk,
        y => apart_no(rest, open, k, K.and.r(Bool.not(Th.Names.has(open, j)), Sl.Names.apart(rest, open), h), y))

def shut_if(b: Bool, +k: Name(), +open: Names(), h: {b == True{} : Bool} -> {Th.Names.has(open, k) == False{} : Bool}) -> {Bool.not(Bool.and(b, Th.Names.has(open, k))) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(open, k), False{}, h({==})) : {Bool.not(_) == True{} : Bool}
      {==}
    case False{}:
      {==}

def shuts_apart(xs: Defs(), +r: Names(), +open: Names(), +h: {Sl.Names.apart(r, open) == True{} : Bool}) -> {Shuts(xs, r, open) == True{} : Bool}:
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

def Asked.names(asked: List<&2, S.Asked>) -> Names():
  match asked:
    case Nil{}:
      Nil{}
    case Con{S.Asked{S.Position{k, _}, _}, more}:
      Con{k, Asked.names(more)}

def Question.names(q: S.Question) -> Names():
  match q:
    case S.Question{asked, _}:
      Asked.names(asked)

def asked_in(asked: List<&2, S.Asked>, +ks: Names(), +js: Names(), +names: Names(), +h: {Sl.Asked.within(asked, ks) == True{} : Bool}, +kn: {Sl.Asked.Known(asked, names) == True{} : Bool}, +all: Names(), +ha: O.In(Asked.names(asked), all),
  +cv: {R.Cover(all, js, names) == True{} : Bool}) -> {Sl.Asked.within(asked, js) == True{} : Bool}:
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, S.Claim.Proven{}}, Contract.Obey{}}, +more}:
      K.and.i(Th.Names.has(js, k), Sl.Asked.within(more, js),
        R.cover_in(k, js, names, R.cover_at(all, js, names, k, cv, K.and.l(Th.Names.has(all, k), Th.Names.within(Asked.names(more), all), ha)), K.and.l(Th.Names.has(names, k), Sl.Asked.Known(more, names), kn)),
        asked_in(more, ks, js, names, K.and.r(Th.Names.has(ks, k), Sl.Asked.within(more, ks), h), K.and.r(Th.Names.has(names, k), Sl.Asked.Known(more, names), kn), all, K.and.r(Th.Names.has(all, k), Th.Names.within(Asked.names(more), all), ha), cv))
    case Con{S.Asked{S.Position{k, S.Claim.Proven{}}, Contract.Break{}}, more}:
      K.ff({False{} == True{} : Bool}, h)
    case Con{S.Asked{S.Position{k, S.Claim.Proven{}}, Contract.Ignore{}}, more}:
      K.ff({False{} == True{} : Bool}, h)
    case Con{S.Asked{S.Position{k, S.Claim.True{}}, t}, more}:
      K.ff({Sl.Asked.within(Con{S.Asked{S.Position{k, S.Claim.True{}}, t}, more}, js) == True{} : Bool}, h)

def Asked.known(q: S.Question, +names: Names()) -> Bool:
  match q:
    case S.Question{asked, _}:
      Sl.Asked.Known(asked, names)

def question_in(q: S.Question, +ks: Names(), +js: Names(), +names: Names(), +all: Names(), h: {Sl.Question.within(q, ks) == True{} : Bool}, kn: {Asked.known(q, names) == True{} : Bool}, ha: O.In(Question.names(q), all), cv: {R.Cover(all, js, names) == True{} : Bool}) ->
  {Sl.Question.within(q, js) == True{} : Bool}:
  match q:
    case S.Question{asked, Contract.Ignore{}}:
      asked_in(asked, ks, js, names, h, kn, all, ha, cv)
    case S.Question{asked, Contract.Obey{}}:
      h
    case S.Question{asked, Contract.Break{}}:
      h

# each name of all that a def has is in js
def cover_asked(xs: Names(), +all: Names(), +ds: Defs(), +js: Names(), +hx: O.In(xs, all), +hj: O.In(R.Of(ds, all), js)) -> {R.Cover(xs, js, Sl.Defs.names(ds)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(R.Cover.one(k, js, Sl.Defs.names(ds)), R.Cover(rest, js, Sl.Defs.names(ds)),
        R.cover_if(Th.Names.has(Sl.Defs.names(ds), k), k, js, Sl.Defs.names(ds), {==}, y => O.has_in(R.Of(ds, all), js, k, hj, R.names_asked(ds, all, k, K.and.l(Th.Names.has(all, k), Th.Names.within(rest, all), hx), y))),
        cover_asked(rest, all, ds, js, K.and.r(Th.Names.has(all, k), Th.Names.within(rest, all), hx), hj))

# the names that no def has bring no hole in
def outer_shut(xs: Defs(), +ds: Defs(), +names: Nm.Trie<Bool>, +r: Names(), +open: Names(), h: O.Marked(xs, names), +no: {Shuts(xs, r, open) == True{} : Bool}) -> {Shuts(xs, O.Defs.out(ds, names, r), open) == True{} : Bool}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest} Sp.And{+a, b}:
      +x = Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k)))
      K.and.i(Bool.not(Bool.and(Th.Names.has(O.Defs.out(ds, names, r), k), Th.Names.has(open, k))), Shuts(rest, O.Defs.out(ds, names, r), open),
        (%Equal.sym(Bool, Th.Names.has(O.Defs.out(ds, names, r), k), Th.Names.has(r, k), O.defs_same(ds, names, r, k, a)) : {Bool.not(Bool.and(_, Th.Names.has(open, k))) == True{} : Bool}; K.and.l(x, Shuts(rest, r, open), no)),
        outer_shut(rest, ds, names, r, open, b, K.and.r(x, Shuts(rest, r, open), no)))

# js for the names all, in the world w
def Js(+i: S.Instance, +w: Terms(), all: Names()) -> Names():
  H.Outer(i, w, H.Resting(i, w, all))

# What Law.Checks wants of js, when no def of the part is a hole
type More<-i: S.Instance, -w: Terms(), -q: S.Question, -ks: Names(), -all: Names()> is Data:
  More{
    more: {Th.Names.within(ks, Js(i, w, all)) == True{} : Bool},
    closed: {Sl.Defs.within(D.Defs.keep(Old.Instance.book(i), Js(i, w, all)), Js(i, w, all)) == True{} : Bool},
    same: {H.Kept(i, w, H.Resting(i, w, all)) == D.Defs.keep(Old.Instance.book(i), Js(i, w, all)) : Defs()}}

def rest_closed(+book: Defs(), +open: Names(), +w: Terms(), +all: Names()) -> {H.Closed(S.Instance{book, open}, w, H.Resting(S.Instance{book, open}, w, all)) == True{} : Bool}:
  %H.fill_names(book, open, w) : {V.Defs.closed(H.Kept(S.Instance{book, open}, w, H.Resting(S.Instance{book, open}, w, all)), V.Marks.of(H.Resting(S.Instance{book, open}, w, all)), V.Names.of(_)) == True{} : Bool}
  R.names_closed(D.Defs.fill(book, open, w), all)

def js_same(+book: Defs(), +open: Names(), +w: Terms(), +all: Names(), +no: {Shuts(book, H.Resting(S.Instance{book, open}, w, all), open) == True{} : Bool}) -> {H.Kept(S.Instance{book, open}, w, H.Resting(S.Instance{book, open}, w, all)) == D.Defs.keep(book, Js(S.Instance{book, open}, w, all)) : Defs()}:
  +r = H.Resting(S.Instance{book, open}, w, all)
  Equal.trans(Defs(), H.Kept(S.Instance{book, open}, w, r), H.Kept(S.Instance{book, open}, w, Js(S.Instance{book, open}, w, all)), D.Defs.keep(book, Js(S.Instance{book, open}, w, all)), H.outer_keep(S.Instance{book, open}, w, r),
    fill_same(book, open, w, Js(S.Instance{book, open}, w, all), outer_shut(book, H.Kept(S.Instance{book, open}, w, r), H.Known(book), r, open, H.marked_all(book, H.Known(book), book, {==}, O.in_self(Sl.Defs.names(book))), no)))

def js_within(+book: Defs(), +open: Names(), +w: Terms(), +all: Names(), +no: {Shuts(book, H.Resting(S.Instance{book, open}, w, all), open) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep(book, Js(S.Instance{book, open}, w, all)), Js(S.Instance{book, open}, w, all)) == True{} : Bool}:
  %js_same(book, open, w, all, no) : {Sl.Defs.within(_, Js(S.Instance{book, open}, w, all)) == True{} : Bool}
  H.outer_within(S.Instance{book, open}, w, H.Resting(S.Instance{book, open}, w, all), rest_closed(book, open, w, all))

def js_cover(+book: Defs(), +open: Names(), +w: Terms(), +all: Names()) -> {R.Cover(all, Js(S.Instance{book, open}, w, all), Sl.Defs.names(book)) == True{} : Bool}:
  %H.fill_names(book, open, w) : {R.Cover(all, Js(S.Instance{book, open}, w, all), _) == True{} : Bool}
  cover_asked(all, all, D.Defs.fill(book, open, w), Js(S.Instance{book, open}, w, all), O.in_self(all),
    O.defs_tail(H.Kept(S.Instance{book, open}, w, H.Resting(S.Instance{book, open}, w, all)), H.Known(book), H.Resting(S.Instance{book, open}, w, all), Js(S.Instance{book, open}, w, all), O.in_self(Js(S.Instance{book, open}, w, all))))

# one run can serve many questions: js holds the least part ks of each question whose names are in all
def more_in(+book: Defs(), +open: Names(), +w: Terms(), +q: S.Question, +ks: Names(), +all: Names(), +kn: {Asked.known(q, Sl.Defs.names(book)) == True{} : Bool}, +hq: {Sl.Question.within(q, ks) == True{} : Bool},
  least: @js: Names() -> Sl.Holds(S.Instance{book, open}, q, js) -> {Th.Names.within(ks, js) == True{} : Bool}, +ha: O.In(Question.names(q), all), +no: {Shuts(book, H.Resting(S.Instance{book, open}, w, all), open) == True{} : Bool}) ->
  More<S.Instance{book, open}, w, q, ks, all>:
  +wi = js_within(book, open, w, all, no)
  More{least(Js(S.Instance{book, open}, w, all), Tuple{question_in(q, ks, Js(S.Instance{book, open}, w, all), Sl.Defs.names(book), all, hq, kn, ha, js_cover(book, open, w, all)), wi}), wi, js_same(book, open, w, all, no)}

# The solver's part of a question is in each closed list of the law
# ------------------------------------------------------------------

def one_closed(a: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: Terms(), +kept: Defs(), +ks: Names(), +e: {Th.Names.has(ks, k) == a : Bool}, +ap: {Sl.Names.apart(ks, open) == True{} : Bool},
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

def fill_closed(xs: Defs(), +open: Names(), +w: Terms(), +ks: Names(), +ap: {Sl.Names.apart(ks, open) == True{} : Bool}, +h: {Sl.Defs.within(D.Defs.keep(xs, ks), ks) == True{} : Bool}) -> {R.Closed(D.Defs.fill(xs, open, w), ks, ks) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +A = Bool.or(Bool.not(Th.Names.has(ks, k)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(D.World.body(open, w, k, v), ks)))
      +x = one_closed(Th.Names.has(ks, k), k, T, v, o, open, w, D.Defs.keep(rest, ks), ks, {==}, ap, h)
      K.and.i(A, R.Closed(D.Defs.fill(rest, open, w), ks, ks), E.And.l({A == True{} : Bool}, {Sl.Defs.within(D.Defs.keep(rest, ks), ks) == True{} : Bool}, x),
        fill_closed(rest, open, w, ks, ap, E.And.r({A == True{} : Bool}, {Sl.Defs.within(D.Defs.keep(rest, ks), ks) == True{} : Bool}, x)))

def asked_names(asked: List<&2, S.Asked>, +ks: Names(), +h: {Sl.Asked.within(asked, ks) == True{} : Bool}) -> O.In(Asked.names(asked), ks):
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, S.Claim.Proven{}}, Contract.Obey{}}, +more}:
      K.and.i(Th.Names.has(ks, k), Th.Names.within(Asked.names(more), ks), K.and.l(Th.Names.has(ks, k), Sl.Asked.within(more, ks), h), asked_names(more, ks, K.and.r(Th.Names.has(ks, k), Sl.Asked.within(more, ks), h)))
    case Con{S.Asked{S.Position{+k, S.Claim.Proven{}}, Contract.Break{}}, +more}:
      K.ff(O.In(Con{k, Asked.names(more)}, ks), h)
    case Con{S.Asked{S.Position{+k, S.Claim.Proven{}}, Contract.Ignore{}}, +more}:
      K.ff(O.In(Con{k, Asked.names(more)}, ks), h)
    case Con{S.Asked{S.Position{+k, S.Claim.True{}}, t}, +more}:
      K.ff(O.In(Con{k, Asked.names(more)}, ks), h)

def question_names(q: S.Question, +ks: Names(), h: {Sl.Question.within(q, ks) == True{} : Bool}) -> O.In(Question.names(q), ks):
  match q:
    case S.Question{asked, Contract.Ignore{}}:
      asked_names(asked, ks, h)
    case S.Question{asked, Contract.Obey{}}:
      K.ff(O.In(Asked.names(asked), ks), h)
    case S.Question{asked, Contract.Break{}}:
      K.ff(O.In(Asked.names(asked), ks), h)

def own_in(+book: Defs(), +open: Names(), +w: Terms(), +q: S.Question, +ks: Names(), +hq: {Sl.Question.within(q, ks) == True{} : Bool}, +hc: {Sl.Defs.within(D.Defs.keep(book, ks), ks) == True{} : Bool}, +ap: {Sl.Names.apart(ks, open) == True{} : Bool}) ->
  O.In(H.Resting(S.Instance{book, open}, w, Question.names(q)), ks):
  R.names_least(D.Defs.fill(book, open, w), Question.names(q), ks, question_names(q, ks, hq), fill_closed(book, open, w, ks, ap, hc))

def shuts_less(xs: Defs(), +r: Names(), +ks: Names(), +open: Names(), +h: O.In(r, ks), +ap: {Sl.Names.apart(ks, open) == True{} : Bool}) -> {Shuts(xs, r, open) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      K.and.i(Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k))), Shuts(rest, r, open), shut_if(Th.Names.has(r, k), k, open, y => apart_no(ks, open, k, ap, O.has_in(r, ks, k, h, y))), shuts_less(rest, r, ks, open, h, ap))

# so it has no hole when the one of the law has none
def own_shut(+book: Defs(), +open: Names(), +w: Terms(), +q: S.Question, +ks: Names(), +hq: {Sl.Question.within(q, ks) == True{} : Bool}, +hc: {Sl.Defs.within(D.Defs.keep(book, ks), ks) == True{} : Bool}, +ap: {Sl.Names.apart(ks, open) == True{} : Bool}) ->
  {Shuts(book, H.Resting(S.Instance{book, open}, w, Question.names(q)), open) == True{} : Bool}:
  shuts_less(book, H.Resting(S.Instance{book, open}, w, Question.names(q)), ks, open, own_in(book, open, w, q, ks, hq, hc, ap), ap)
