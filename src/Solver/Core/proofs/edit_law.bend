import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_check.bend as Ck
import ./solver_hints.bend as H
import ./solver_named.bend as Bo
import ./part_piece.bend as Pi
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ./edit_fill.bend as Fl
import ./edit_less.bend as Le
import ./edit_fails.bend as Fa
import ./edit_shelf.bend as Es
import ./edit_users.bend as Eu
import ./ones_edit.bend as Oe
import ./ones_put.bend as Op
import ./part_known.bend as Pk
import ./solver_shelf.bend as Sf
import ../../../Theory/proofs/part_book.bend as Pb
import ../shelf.bend as Sh
import ../ones.bend as O

# Law.Edit, for the edit that keeps the parts
# ===========================================

def Defs() -> Data:
  List<&2, Bk.Def>

# The parts
# ---------

def piece_closed(-ks: R.Names(), -ds: Defs(), x: Sp.Piece<ks, ds>) -> {Sl.Defs.within(ds, ks) == True{} : Bool}:
  match x:
    case Sp.Piece{closed, _}:
      closed

# what stays of a good part is one
def piece_less(+f: Defs(), +ks: R.Names(), +n: R.Name(), +x: Sp.Piece<ks, D.Defs.keep(f, ks)>) -> Sp.Piece<E.Names.out(ks, Lf.Went(D.Defs.keep(f, ks), n)), D.Defs.keep(f, E.Names.out(ks, Lf.Went(D.Defs.keep(f, ks), n)))>:
  +g = Lf.Went(D.Defs.keep(f, ks), n)
  Pk.piece_less(f, ks, E.Names.out(ks, g), Fa.out_less(ks, ks, g, Pb.within_self(ks)),
    (%Le.keep_less(f, ks, g) : {Sl.Defs.within(_, E.Names.out(ks, g)) == True{} : Bool}; Le.less_within(D.Defs.keep(f, ks), ks, g, piece_closed(ks, D.Defs.keep(f, ks), x), Lf.settled(D.Defs.keep(f, ks), n))), x)

# Which parts are good after a change: all that was one, or a good rest
def BookAt(+i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change) -> Defs():
  D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))

def Good(+i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, p: V.Part) -> Data:
  Sp.Part.Ok(Sl.Instance.change(i, c), Fl.Next(i, w, c), p)

# a part of the names ks, that are not the changed one, is good after the change when its defs were before
def good_after(+i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +ks: R.Names(), hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool}, e: Fl.Fits(Sl.Instance.open(i), w), g: Sp.Piece<ks, D.Defs.keep(D.Instance.fill(i, w), ks)>) -> Good(i, w, c, V.Part{ks, V.Marks.of(ks)}):
  Sp.And{{==},
    (%Equal.sym(Defs(), D.Defs.keep(BookAt(i, w, c), ks), D.Defs.keep(D.Instance.fill(i, w), ks), Fl.change_keep(i, w, c, ks, hn, e)) : Sp.Piece<ks, _>
      g)}

def put_good(js: R.Names(), +i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, -rest: List<&2, V.Part>, hn: {Th.Names.has(js, Sl.Change.name(c)) == False{} : Bool}, e: Fl.Fits(Sl.Instance.open(i), w), g: Sp.Piece<js, D.Defs.keep(D.Instance.fill(i, w), js)>,
  r: Sp.Every(V.Part, rest, p => Good(i, w, c, p))) -> Sp.Every(V.Part, E.Parts.put(js, rest), p => Good(i, w, c, p)):
  match js:
    case Nil{}:
      r
    case Con{+k, +more}:
      Sp.And{good_after(i, w, c, Con{k, more}, hn, e, g), r}

def not_there(b: Bool, -ks: R.Names(), -gone: Lf.Gone(), -n: R.Name(), h: Lf.In(gone, n), eb: {Th.Names.has(E.Names.out(ks, gone), n) == b : Bool}, go: {Th.Names.has(E.Names.out(ks, gone), n) == True{} : Bool} -> Le.Stays<ks, gone, n>) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%Le.stays_not(ks, gone, n, go(eb)) : {_ == True{} : Bool}; h))
    case False{}:
      {==}

def marked_if(b: Bool, -ks: R.Names(), -s: Nm.Trie<Bool>, +n: R.Name(), em: {s == V.Marks.of(ks) : Nm.Trie<Bool>}, eb: {Y.Marks.has(n, s) == b : Bool}, h: {Y.Marks.has(n, V.Marks.of(ks)) == Th.Names.has(ks, n) : Bool}) -> {Th.Names.has(ks, n) == b : Bool}:
  %h : {_ == b : Bool}
  %em : {Y.Marks.has(n, _) == b : Bool}
  eb

def part_change(b: Bool, +ks: R.Names(), +s: Nm.Trie<Bool>, +i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, -rest: List<&2, V.Part>, +e: Fl.Fits(Sl.Instance.open(i), w), eb: {Y.Marks.has(Sl.Change.name(c), s) == b : Bool}, ok: Sp.Part.Ok(i, w, V.Part{ks, s}),
  r: Sp.Every(V.Part, rest, p => Good(i, w, c, p))) -> Sp.Every(V.Part, E.Part.change(b, V.Part{ks, s}, D.Instance.fill(i, w), Sl.Change.name(c), rest), p => Good(i, w, c, p)):
  match b ok:
    case True{} Sp.And{+em, g}:
      +f = D.Instance.fill(i, w)
      +n = Sl.Change.name(c)
      +ed : {Sh.Defs.part(f, s) == D.Defs.keep(f, ks) : Defs()} = (%Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks), em) : {Sh.Defs.part(f, _) == D.Defs.keep(f, ks) : Defs()}; Ck.part_keep(f, ks))
      %Equal.sym(Defs(), Sh.Defs.part(f, s), D.Defs.keep(f, ks), ed) : Sp.Every(V.Part, E.Parts.put(E.Names.out(ks, Lf.Went(_, n)), rest), p => Good(i, w, c, p))
      +gone = Lf.Went(D.Defs.keep(f, ks), n)
      put_good(E.Names.out(ks, gone), i, w, c, rest, not_there(Th.Names.has(E.Names.out(ks, gone), n), ks, gone, n, Lf.went_n(D.Defs.keep(f, ks), n), {==}, x => Le.out_in(ks, gone, n, x)), e, piece_less(f, ks, n, g), r)
    case False{} Sp.And{+em, g}:
      +f = D.Instance.fill(i, w)
      +n = Sl.Change.name(c)
      %Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks), em) : Sp.And<Good(i, w, c, V.Part{ks, _}), Sp.Every(V.Part, rest, p => Good(i, w, c, p))>
      Sp.And{good_after(i, w, c, ks, marked_if(False{}, ks, s, n, em, eb, Ck.marks(ks, n)), e, g), r}

def parts_change(ps: List<&2, V.Part>, +i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +e: Fl.Fits(Sl.Instance.open(i), w), ok: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) ->
  Sp.Every(V.Part, E.Parts.change(ps, D.Instance.fill(i, w), Sl.Change.name(c)), p => Good(i, w, c, p)):
  match ps ok:
    case Nil{} _:
      Unit{}
    case Con{V.Part{+ks, +s}, +rest} Sp.And{a, b}:
      part_change(Y.Marks.has(Sl.Change.name(c), s), ks, s, i, w, c, E.Parts.change(rest, D.Instance.fill(i, w), Sl.Change.name(c)), e, {==}, a, parts_change(rest, i, w, c, e, b))

# the same, with the names g that go. They are n and at least all that names one of them
def piece_gone(+f: Defs(), +ks: R.Names(), +g: Lf.Gone(), +x: Sp.Piece<ks, D.Defs.keep(f, ks)>, hs: Eu.Stays(f, g)) -> Sp.Piece<E.Names.out(ks, g), D.Defs.keep(f, E.Names.out(ks, g))>:
  Pk.piece_less(f, ks, E.Names.out(ks, g), Fa.out_less(ks, ks, g, Pb.within_self(ks)),
    (%Le.keep_less(f, ks, g) : {Sl.Defs.within(_, E.Names.out(ks, g)) == True{} : Bool}; Le.less_within(D.Defs.keep(f, ks), ks, g, piece_closed(ks, D.Defs.keep(f, ks), x), Eu.stays_keep(f, ks, g, hs))), x)

def part_less(b: Bool, +ks: R.Names(), +s: Nm.Trie<Bool>, +i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Lf.Gone(), -rest: List<&2, V.Part>, +e: Fl.Fits(Sl.Instance.open(i), w), eb: {Y.Marks.has(Sl.Change.name(c), s) == b : Bool}, hn: Lf.In(g, Sl.Change.name(c)),
  hs: Eu.Stays(D.Instance.fill(i, w), g), ok: Sp.Part.Ok(i, w, V.Part{ks, s}), r: Sp.Every(V.Part, rest, p => Good(i, w, c, p))) -> Sp.Every(V.Part, E.Part.less(b, V.Part{ks, s}, g, rest), p => Good(i, w, c, p)):
  match b ok:
    case True{} Sp.And{_, x}:
      +n = Sl.Change.name(c)
      put_good(E.Names.out(ks, g), i, w, c, rest, not_there(Th.Names.has(E.Names.out(ks, g), n), ks, g, n, hn, {==}, y => Le.out_in(ks, g, n, y)), e, piece_gone(D.Instance.fill(i, w), ks, g, x, hs), r)
    case False{} Sp.And{+em, x}:
      +n = Sl.Change.name(c)
      %Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks), em) : Sp.And<Good(i, w, c, V.Part{ks, _}), Sp.Every(V.Part, rest, p => Good(i, w, c, p))>
      Sp.And{good_after(i, w, c, ks, marked_if(False{}, ks, s, n, em, eb, Ck.marks(ks, n)), e, x), r}

def parts_less(ps: List<&2, V.Part>, +i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Lf.Gone(), +e: Fl.Fits(Sl.Instance.open(i), w), +hn: Lf.In(g, Sl.Change.name(c)), +hs: Eu.Stays(D.Instance.fill(i, w), g), ok: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) ->
  Sp.Every(V.Part, E.Parts.less(ps, Sl.Change.name(c), g), p => Good(i, w, c, p)):
  match ps ok:
    case Nil{} _:
      Unit{}
    case Con{V.Part{+ks, +s}, +rest} Sp.And{a, b}:
      part_less(Y.Marks.has(Sl.Change.name(c), s), ks, s, i, w, c, g, E.Parts.less(rest, Sl.Change.name(c), g), e, {==}, hn, hs, a, parts_less(rest, i, w, c, g, e, hn, hs, b))

def parts_out(m: Maybe<&2, Lf.Gone()>, +ps: List<&2, V.Part>, +i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, em: {Sh.Shelf.gone(x, Sl.Change.name(c)) == m : Maybe<&2, Lf.Gone()>}, +e: Fl.Fits(Sl.Instance.open(i), w), ok: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) ->
  Sp.Every(V.Part, E.Parts.out(m, ps, D.Instance.fill(i, w), Sl.Change.name(c)), p => Good(i, w, c, p)):
  match m:
    case Some{+g}:
      +n = Sl.Change.name(c)
      +go = Eu.walk(x, n, g, em)
      parts_less(ps, i, w, c, g, e, Eu.gone_n(x, n, g, go, Eu.Rf(x), {==}), Eu.stays_all(x, D.Instance.fill(i, w), ex, n, g, go), ok)
    case None{}:
      parts_change(ps, i, w, c, e, ok)

# The compiled instance
# ---------------------

def tried_change(t: V.Tried, +i: S.Instance, +c: Sl.Change, +names: Nm.Trie<Bool>, +en: {names == H.Known(Old.Instance.book(i)) : Nm.Trie<Bool>}, ok: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(Sl.Instance.change(i, c), E.Tried.change(t, i, Sl.Instance.change(i, c), names, c)):
  match t ok:
    case V.Tried{+w, +x0, +parts, +ones, +fails, _, _} Sp.Tried.Of{+el, +ex0, ps, os, +fs, _, _}:
      +f = D.Instance.fill(i, w)
      +x = Sh.Shelf.users(x0)
      +ex : Sp.Shelf.For<x, f> = Sp.For.users{x0, ex0, {==}}
      +n = Sl.Change.name(c)
      Sp.Tried.Of{Fl.change_fits(i, w, c, el),
        (%Equal.sym(Defs(), Sh.Shelf.defs(x), f, Sf.defs(x, f, ex)) :
            Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Nm.Trie.get(Bool, n, names), c, _), c, Sl.Instance.open(i), _), E.Change.is_new(Nm.Trie.get(Bool, n, names), E.Change.place(c, names), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>
          %Equal.sym(Nm.Trie<Bool>, names, H.Known(Old.Instance.book(i)), en) :
            Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Nm.Trie.get(Bool, n, _), c, f), c, Sl.Instance.open(i), f), E.Change.is_new(Nm.Trie.get(Bool, n, _), E.Change.place(c, _), c), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>
          Es.shelf_ok(i, c, w, x, el, ex)),
        (%Equal.sym(Defs(), Sh.Shelf.defs(x), f, Sf.defs(x, f, ex)) : Sp.Every(V.Part, E.Parts.out(Sh.Shelf.gone(x, n), E.Fails.parts(fails, _, parts), _, n), p => Good(i, w, c, p))
          parts_out(Sh.Shelf.gone(x, n), E.Fails.parts(fails, f, parts), i, w, c, x, ex, {==}, el, Fa.fails_parts(fails, parts, i, w, x0, ex0, fs, ps))),
        (%Equal.sym(Defs(), Sh.Shelf.defs(x), f, Sf.defs(x, f, ex)) : Sp.Ones.Ok(BookAt(i, w, c), O.Ones.more(O.Ones.change(ones, n, E.Change.is_typed(Nm.Trie.get(Bool, n, names), c, _)), n, E.Change.refs(c, _)))
          %Equal.sym(Nm.Trie<Bool>, names, H.Known(Old.Instance.book(i)), en) : Sp.Ones.Ok(BookAt(i, w, c), O.Ones.more(O.Ones.change(ones, n, E.Change.is_typed(Nm.Trie.get(Bool, n, _), c, f)), n, E.Change.refs(c, f)))
          Op.more_ok(O.Ones.change(ones, n, E.Change.is_typed(Nm.Trie.get(Bool, n, H.Known(Old.Instance.book(i))), c, f)), BookAt(i, w, c), n, E.Change.refs(c, f),
            Oe.ones_after(ones, i, w, c, E.Change.is_typed(Nm.Trie.get(Bool, n, H.Known(Old.Instance.book(i))), c, f), {==}, el, os))),
        Unit{}, Unit{}, Unit{}}

def worlds_change(ts: List<&2, V.Tried>, +i: S.Instance, +c: Sl.Change, +names: Nm.Trie<Bool>, +en: {names == H.Known(Old.Instance.book(i)) : Nm.Trie<Bool>}, ok: Sp.Every(V.Tried, ts, t => Sp.Tried.Ok(i, t))) -> Sp.Every(V.Tried, E.Worlds.change(ts, i, Sl.Instance.change(i, c), names, c), t => Sp.Tried.Ok(Sl.Instance.change(i, c), t)):
  match ts ok:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Sp.And{a, b}:
      Sp.And{tried_change(t, i, c, names, en, a), worlds_change(rest, i, c, names, en, b)}

# the names that the edit gives are the ones of the new book
def names_same(m: Maybe<&2, Bool>, +ds: Defs(), +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, em: {Nm.Trie.get(Bool, n, H.Known(ds)) == m : Maybe<&2, Bool>}) ->
  {E.Names.same.if(m, H.Known(ds), u => H.Known(Old.Defs.put(ds, Bk.Def{n, T, v, o}))) == H.Known(Old.Defs.put(ds, Bk.Def{n, T, v, o})) : Nm.Trie<Bool>}:
  match m:
    case Some{False{}}:
      +em2 = em
      %Equal.sym(Bool, Nat.is_gt(Old.Defs.count(ds, n), 1n), False{}, Oe.once_of(ds, n, em2)) : {H.Known(ds) == H.Known(Old.Defs.put.at(_, ds, Bk.Def{n, T, v, o})) : Nm.Trie<Bool>}
      %Equal.sym(R.Names(), Sl.Defs.names(Old.Defs.swap(ds, Bk.Def{n, T, v, o})), Sl.Defs.names(ds),
        Oe.swap_names(ds, n, T, v, o, Oe.there_of(ds, n, em2))) : {H.Known(ds) == V.Names.of(_) : Nm.Trie<Bool>}
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

def names_change(+i: S.Instance, c: Sl.Change) -> {E.Names.change(c, H.Known(Old.Instance.book(i)), Sl.Instance.change(i, c)) == H.Known(Old.Instance.book(Sl.Instance.change(i, c))) : Nm.Trie<Bool>}:
  match i c:
    case S.Instance{+ds, open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, is_open}:
      names_same(Nm.Trie.get(Bool, n, H.Known(ds)), ds, n, T, v, o, {==})
    case S.Instance{+ds, open} Sl.Change.before{+d, at, is_open}:
      {==}
    case S.Instance{+ds, open} Sl.Change.drop{+k}:
      {==}

def given_change(t: V.Tried, +i: S.Instance, +c: Sl.Change, +names: Nm.Trie<Bool>, eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}) ->
  {V.Tried.world(E.Tried.change(t, i, Sl.Instance.change(i, c), names, c)) == V.World.given(Sl.Instance.open(Sl.Instance.change(i, c)), Old.Instance.book(Sl.Instance.change(i, c))) : List<&2, Bk.Term>}:
  match t:
    case V.Tried{+w, _, _, _, _, _, _}:
      %Equal.sym(List<&2, Bk.Term>, w, V.World.given(Sl.Instance.open(i), Old.Instance.book(i)), eg) :
        {Fl.Next(i, _, c) == V.World.given(Sl.Instance.open(Sl.Instance.change(i, c)), Old.Instance.book(Sl.Instance.change(i, c))) : List<&2, Bk.Term>}
      Fl.change_given(i, c)

# A def that the book has, and that is to go before another one
def there_put(c: Nat, +b: Bool, +ds: Defs(), +d: Bk.Def, +at: R.Name(), h: {H.Counted(c) == Some{b} : Maybe<&2, Bool>}) -> {Old.Defs.put(ds, d) == Sl.Defs.insert(c, ds, d, at) : Defs()}:
  match c:
    case 0n:
      K.ff({Old.Defs.put(ds, d) == Sl.Defs.before(ds, d, at) : Defs()}, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), None{}, Some{b}, h))
    case 1n+_:
      {==}

def seen_same(m: Maybe<&2, Bool>, i: S.Instance, c: Sl.Change, em: {Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Old.Instance.book(i))) == m : Maybe<&2, Bool>}) -> {Sl.Instance.change(i, E.Change.seen(m, c)) == Sl.Instance.change(i, c) : S.Instance}:
  match m i c:
    case Some{+b} S.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, +is_open}:
      Equal.cong(Defs(), S.Instance, x => S.Instance{x, Sl.Names.put(open, n, is_open)}, Old.Defs.put(ds, Bk.Def{n, T, v, o}), Sl.Defs.insert(Old.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at),
        there_put(Old.Defs.count(ds, n), b, ds, Bk.Def{n, T, v, o}, at, (%H.counted(ds, n) : {_ == Some{b} : Maybe<&2, Bool>}; em)))
    case Some{_} i Sl.Change.put{_, _}:
      {==}
    case Some{_} i Sl.Change.drop{_}:
      {==}
    case None{} i c:
      {==}

def seen_name(m: Maybe<&2, Bool>, c: Sl.Change) -> {Sl.Change.name(E.Change.seen(m, c)) == Sl.Change.name(c) : R.Name()}:
  match m c:
    case Some{_} Sl.Change.before{_, _, _}:
      {==}
    case Some{_} Sl.Change.put{_, _}:
      {==}
    case Some{_} Sl.Change.drop{_}:
      {==}
    case None{} c:
      {==}

# Law.Edit: what the edit gives stands for the instance after the change
def edited(c: V.Compiled, +i: S.Instance, +given: Sl.Change, r: Sp.Represents(c, i)) -> Sp.Represents(E.Edit.solver(c, given), Sl.Instance.change(i, given)):
  match c r:
    case V.Compiled{+j, +names, +bad, _, _, +t, +more, _} Sp.Compiled.Of{+ei, +en, +eb, +eg, _, _, +tt, +ts, _}:
      +change = E.Change.seen(Nm.Trie.get(Bool, Sl.Change.name(given), names), given)
      +i2 = Sl.Instance.change(i, change)
      %Equal.sym(S.Instance, j, i, ei) : Sp.Represents(E.Edit.with(_, Sl.Instance.change(_, given), names, bad, t, more, change), Sl.Instance.change(i, given))
      %seen_same(Nm.Trie.get(Bool, Sl.Change.name(given), names), i, given, (%en : {Nm.Trie.get(Bool, Sl.Change.name(given), _) == Nm.Trie.get(Bool, Sl.Change.name(given), names) : Maybe<&2, Bool>}; {==})) : Sp.Represents(E.Edit.with(i, _, names, bad, t, more, change), _)
      Sp.Compiled.Of{{==},
        (%Equal.sym(Nm.Trie<Bool>, names, H.Known(Old.Instance.book(i)), en) : {E.Names.change(change, _, i2) == H.Known(Old.Instance.book(i2)) : Nm.Trie<Bool>}; names_change(i, change)),
        Es.hints_ok(i, change, bad, names, en, eb), given_change(t, i, change, names, eg), {==}, {==}, tried_change(t, i, change, names, en, tt), worlds_change(more, i, change, names, en, ts), Unit{}}
