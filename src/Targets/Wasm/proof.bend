# compiler: the proofs of the laws of README 2.5
# ================================================
#
# proofs/right.bend has the law for each amount of optimization, from the laws of the stages:
#   Naive (a book to K), Drive (the optimizer) and Flat (none), Select (to the low language
#   Native, with the runtime), Link and Module (to the bytes of a module).

import Base
import ../../Book/impl.bend as Bk
import ../../Incremental/Engine/impl.bend as En
import ../../Incremental/Engine/spec.bend as Is
import ../../Incremental/Engine/steps.bend as St
import ../../Incremental/Engine/proof.bend as Ip
import ../../Session/Server/spec.bend as Sv
import ../../Session/Server/contract.bend as G
import ../../Session/Server/proof.bend as SvProof
import ../../Compiler/Build/impl.bend as Bd
import ./Build/impl.bend as Bui
import ./spec.bend as S
import ./proofs/build.bend as Wb
import ./proofs/right.bend as R

def build_of_read(+o: Bd.Own, +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) ->
  {Bui.Book.build(Bui.Own.runtime(o), n, ds) == Bui.Bytes.build.of(o, Bd.Bytes.are_few(p, 0), n, Bk.Book.read(p)) : List<&2, Word(8n)>}:
  %Equal.sym(Bool, Bd.Bytes.are_few(p, 0), True{}, few) : {Bui.Book.build(Bui.Own.runtime(o), n, ds) == Bui.Bytes.build.of(o, _, n, Bk.Book.read(p)) : List<&2, Word(8n)>}
  %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, read) : {Bui.Book.build(Bui.Own.runtime(o), n, ds) == Bui.Bytes.build.of(o, True{}, n, _) : List<&2, Word(8n)>}
  {==}

def bytes_build_is(o: Bd.Own, +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) ->
  {Bui.Book.build(Bui.Own.runtime(o), n, ds) == Bui.Bytes.build(n, p) : List<&2, Word(8n)>}:
  match o:
    case Bd.Own{}:
      Equal.trans(List<&2, Word(8n)>, Bui.Book.build(Bui.Own.runtime(Bd.Own{}), n, ds), Bui.Bytes.build.of(Bd.Own{}, Bd.Bytes.are_few(p, 0), n, Bk.Book.read(p)), Bui.Bytes.build(n, p),
        build_of_read(Bd.Own{}, n, p, ds, read, few), Wb.form.build(n, p))

def module_right_of_eq(+o: Bd.Own, +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool},
  +w: List<&2, Word(8n)>,
  eq: {w == Bui.Book.build(Bui.Own.runtime(o), n, ds) : List<&2, Word(8n)>}) -> S.Right(w, p):
  %Equal.sym(List<&2, Word(8n)>, w, Bui.Bytes.build(n, p),
    Equal.trans(List<&2, Word(8n)>, w, Bui.Book.build(Bui.Own.runtime(o), n, ds), Bui.Bytes.build(n, p), eq, bytes_build_is(o, n, p, ds, read, few))) :
    S.Right(_, p)
  S.right(n, p)

def books_agree_refl(ks: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>) -> Is.Books.agree(ks, ds, ds):
  match ks:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      ({==}, books_agree_refl(rest, ds))

def books_same_refl(+b: List<&2, Bk.Def>) -> Is.Books.same(b, b):
  books_agree_refl(Is.Book.names(b, Is.Book.names(b, Nil{})), b)

def build_same_books(+o: Bd.Own, +n: Nat, +b: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, same: Is.Books.same(ds, b)) ->
  {Bui.Book.build(Bui.Own.runtime(o), n, b) == Bui.Book.build(Bui.Own.runtime(o), n, ds) : List<&2, Word(8n)>}:
  +xs : List<&2, Is.Step> = [St.Step.load{b}]
  +m = Is.Session.module(Is.Session.steps(xs, Is.Session{En.Engine.open(Bui.Own.runtime(o), n), Nil{}}))
  Equal.trans(List<&2, Word(8n)>, Bui.Book.build(Bui.Own.runtime(o), n, b), m, Bui.Book.build(Bui.Own.runtime(o), n, ds),
    Equal.sym(List<&2, Word(8n)>, m, Bui.Book.build(Bui.Own.runtime(o), n, b), Is.incremental_equals_fresh(o, n, xs, b, books_same_refl(b))),
    Is.incremental_equals_fresh(o, n, xs, ds, same))

def incremental() -> G.Incremental.right(~S.After, ~S.Right):
  +o => +n => +xs => +p => +ds => +read => +few => +same =>
  module_right_of_eq(o, n, p, ds, read, few,
    Is.Session.module(Is.Session.steps(xs, Is.Session{En.Engine.open(Bui.Own.runtime(o), n), Nil{}})),
    Is.incremental_equals_fresh(o, n, xs, ds, same))

# FACT: a module w that is that of a fresh compile of b is right for the bytes p of a book with the same defs
def right_of_fresh(+o: Bd.Own, +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +b: List<&2, Bk.Def>,
  +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +same: Is.Books.same(ds, b),
  +w: List<&2, Word(8n)>, eq: {w == Bui.Book.build(Bui.Own.runtime(o), n, b) : List<&2, Word(8n)>}) -> S.Right(w, p):
  module_right_of_eq(o, n, p, ds, read, few, w,
    Equal.trans(List<&2, Word(8n)>, w, Bui.Book.build(Bui.Own.runtime(o), n, b), Bui.Book.build(Bui.Own.runtime(o), n, ds), eq, build_same_books(o, n, b, ds, same)))

def client() -> G.Client.right(~S.Live, ~Sv.Client.module, ~S.Right):
  +o => +n => +t => +before => +after => +p => +ds => once => done => small => +read => +few => +same =>
  right_of_fresh(o, n, p, ds, Sv.Requests.book(before, Nil{}), read, few, same, Sv.Client.module(G.Client.replies(~S.Live, t, o, n, before, after)),
    SvProof.fresh()(o, n, t, before, after, once, done, small))

def S.incremental_is_right(o, n, xs, p, ds, read, few, same):
  incremental()(o, n, xs, p, ds, read, few, same)

def S.a_client_has_a_right_module(o, n, t, before, after, p, ds, once, done, small, read, few, same):
  right_of_fresh(o, n, p, ds, Sv.Requests.book(before, Nil{}), read, few, same,
    Sv.Client.module(Sv.Server.replies(t, o, n, List.append(&2, Sv.Bytes(), before, Con{Sv.Compile(), after}))),
    Sv.a_client_has_the_fresh_module(o, n, t, before, after, once, done, small))
