import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_check.bend as Ck
import ./solver_hints.bend as H
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ./edit_fill.bend as Fl
import ./edit_book.bend as Ob
import ./edit_less.bend as Le
import ./edit_fails.bend as Fa
import ./edit_kept.bend as Kp
import ./fails_known.bend as Fk
import ./edit_shelf.bend as Es
import ./edit_bad.bend as Eb
import ./edit_users.bend as Eu
import ./ones_edit.bend as Oe
import ./ones_put.bend as Op
import ./part_known.bend as Pk
import ./solver_shelf.bend as Sf
import ../../../Theory/proofs/part_book.bend as Pb
import ../shelf.bend as Sh
import ../ones.bend as O
import ./ctx.bend as Ctx

# Law.Edit, for the edit that keeps the parts
# ===========================================

# The parts
# ---------

def piece_closed(-ks: R.Names(), -ds: Ctx.Defs(), x: Sp.Piece<ks, ds>) -> {Sl.Defs.within(ds, ks) == True{} : Bool}:
  match x:
    case Sp.Piece{closed, _}:
      closed

# what stays of a good part is one
def piece_less(+f: Ctx.Defs(), +ks: R.Names(), +n: R.Name(), +x: Sp.Piece<ks, D.Defs.keep(f, ks)>) -> Sp.Piece<E.Names.out(ks, Lf.Went(D.Defs.keep(f, ks), n)), D.Defs.keep(f, E.Names.out(ks, Lf.Went(D.Defs.keep(f, ks), n)))>:
  +g = Lf.Went(D.Defs.keep(f, ks), n)
  Pk.piece_less(f, ks, E.Names.out(ks, g), Fa.out_less(ks, ks, g, Pb.within_self(ks)),
    (%Le.keep_less(f, ks, g) : {Sl.Defs.within(_, E.Names.out(ks, g)) == True{} : Bool}; Le.less_within(D.Defs.keep(f, ks), ks, g, piece_closed(ks, D.Defs.keep(f, ks), x), Lf.settled(D.Defs.keep(f, ks), n))), x)

# Which parts are good after a change: all that was one, or a good rest
def BookAt(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change) -> Ctx.Defs():
  D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))

def Good(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, p: V.Part) -> Data:
  Sp.Part.Ok(Sl.Instance.change(i, c), Fl.Next(i, w, c), p)

# a part of the names ks, that are not the changed one, is good after the change when its defs were before
def good_after(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +ks: R.Names(), hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool}, e: Fl.Fits(Sl.Instance.open(i), w), g: Sp.Piece<ks, D.Defs.keep(D.Instance.fill(i, w), ks)>) -> Good(i, w, c, V.Part{ks, V.Marks.of(ks)}):
  Sp.And{{==},
    (%Equal.sym(Ctx.Defs(), D.Defs.keep(BookAt(i, w, c), ks), D.Defs.keep(D.Instance.fill(i, w), ks), Fl.change_keep(i, w, c, ks, hn, e)) : Sp.Piece<ks, _>
      g)}

def put_good(js: R.Names(), +i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, -rest: List<&2, V.Part>, hn: {Th.Names.has(js, Sl.Change.name(c)) == False{} : Bool}, e: Fl.Fits(Sl.Instance.open(i), w), g: Sp.Piece<js, D.Defs.keep(D.Instance.fill(i, w), js)>,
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

def part_change(b: Bool, +ks: R.Names(), +s: Nm.Trie<Bool>, +i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, -rest: List<&2, V.Part>, +e: Fl.Fits(Sl.Instance.open(i), w), eb: {Y.Marks.has(Sl.Change.name(c), s) == b : Bool}, ok: Sp.Part.Ok(i, w, V.Part{ks, s}),
  r: Sp.Every(V.Part, rest, p => Good(i, w, c, p))) -> Sp.Every(V.Part, E.Part.change(b, V.Part{ks, s}, D.Instance.fill(i, w), Sl.Change.name(c), rest), p => Good(i, w, c, p)):
  match b ok:
    case True{} Sp.And{+em, g}:
      +f = D.Instance.fill(i, w)
      +n = Sl.Change.name(c)
      +ed : {Sh.Defs.part(f, s) == D.Defs.keep(f, ks) : Ctx.Defs()} = (%Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks), em) : {Sh.Defs.part(f, _) == D.Defs.keep(f, ks) : Ctx.Defs()}; Ck.part_keep(f, ks))
      %Equal.sym(Ctx.Defs(), Sh.Defs.part(f, s), D.Defs.keep(f, ks), ed) : Sp.Every(V.Part, E.Parts.put(E.Names.out(ks, Lf.Went(_, n)), rest), p => Good(i, w, c, p))
      +gone = Lf.Went(D.Defs.keep(f, ks), n)
      put_good(E.Names.out(ks, gone), i, w, c, rest, not_there(Th.Names.has(E.Names.out(ks, gone), n), ks, gone, n, Lf.went_n(D.Defs.keep(f, ks), n), {==}, x => Le.out_in(ks, gone, n, x)), e, piece_less(f, ks, n, g), r)
    case False{} Sp.And{+em, g}:
      +f = D.Instance.fill(i, w)
      +n = Sl.Change.name(c)
      %Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks), em) : Sp.And<Good(i, w, c, V.Part{ks, _}), Sp.Every(V.Part, rest, p => Good(i, w, c, p))>
      Sp.And{good_after(i, w, c, ks, marked_if(False{}, ks, s, n, em, eb, Ck.marks(ks, n)), e, g), r}

def parts_change(ps: List<&2, V.Part>, +i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +e: Fl.Fits(Sl.Instance.open(i), w), ok: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) ->
  Sp.Every(V.Part, E.Parts.change(ps, D.Instance.fill(i, w), Sl.Change.name(c)), p => Good(i, w, c, p)):
  match ps ok:
    case Nil{} _:
      Unit{}
    case Con{V.Part{+ks, +s}, +rest} Sp.And{a, b}:
      part_change(Y.Marks.has(Sl.Change.name(c), s), ks, s, i, w, c, E.Parts.change(rest, D.Instance.fill(i, w), Sl.Change.name(c)), e, {==}, a, parts_change(rest, i, w, c, e, b))

# the same, with the names g that go. They are n and at least all that names one of them
def piece_gone(+f: Ctx.Defs(), +ks: R.Names(), +g: Lf.Gone(), +x: Sp.Piece<ks, D.Defs.keep(f, ks)>, hs: Eu.Stays(f, g)) -> Sp.Piece<E.Names.out(ks, g), D.Defs.keep(f, E.Names.out(ks, g))>:
  Pk.piece_less(f, ks, E.Names.out(ks, g), Fa.out_less(ks, ks, g, Pb.within_self(ks)),
    (%Le.keep_less(f, ks, g) : {Sl.Defs.within(_, E.Names.out(ks, g)) == True{} : Bool}; Le.less_within(D.Defs.keep(f, ks), ks, g, piece_closed(ks, D.Defs.keep(f, ks), x), Eu.stays_keep(f, ks, g, hs))), x)

def part_less(b: Bool, +ks: R.Names(), +s: Nm.Trie<Bool>, +i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Lf.Gone(), -rest: List<&2, V.Part>, +e: Fl.Fits(Sl.Instance.open(i), w), eb: {Y.Marks.has(Sl.Change.name(c), s) == b : Bool}, hn: Lf.In(g, Sl.Change.name(c)),
  hs: Eu.Stays(D.Instance.fill(i, w), g), ok: Sp.Part.Ok(i, w, V.Part{ks, s}), r: Sp.Every(V.Part, rest, p => Good(i, w, c, p))) -> Sp.Every(V.Part, E.Part.less(b, V.Part{ks, s}, g, rest), p => Good(i, w, c, p)):
  match b ok:
    case True{} Sp.And{_, x}:
      +n = Sl.Change.name(c)
      put_good(E.Names.out(ks, g), i, w, c, rest, not_there(Th.Names.has(E.Names.out(ks, g), n), ks, g, n, hn, {==}, y => Le.out_in(ks, g, n, y)), e, piece_gone(D.Instance.fill(i, w), ks, g, x, hs), r)
    case False{} Sp.And{+em, x}:
      +n = Sl.Change.name(c)
      %Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks), em) : Sp.And<Good(i, w, c, V.Part{ks, _}), Sp.Every(V.Part, rest, p => Good(i, w, c, p))>
      Sp.And{good_after(i, w, c, ks, marked_if(False{}, ks, s, n, em, eb, Ck.marks(ks, n)), e, x), r}

def parts_less(ps: List<&2, V.Part>, +i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Lf.Gone(), +e: Fl.Fits(Sl.Instance.open(i), w), +hn: Lf.In(g, Sl.Change.name(c)), +hs: Eu.Stays(D.Instance.fill(i, w), g), ok: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) ->
  Sp.Every(V.Part, E.Parts.less(ps, Sl.Change.name(c), g), p => Good(i, w, c, p)):
  match ps ok:
    case Nil{} _:
      Unit{}
    case Con{V.Part{+ks, +s}, +rest} Sp.And{a, b}:
      part_less(Y.Marks.has(Sl.Change.name(c), s), ks, s, i, w, c, g, E.Parts.less(rest, Sl.Change.name(c), g), e, {==}, hn, hs, a, parts_less(rest, i, w, c, g, e, hn, hs, b))

def parts_out(m: Maybe<&2, Lf.Gone()>, +ps: List<&2, V.Part>, +i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, em: {Sh.Shelf.gone(x, Sl.Change.name(c)) == m : Maybe<&2, Lf.Gone()>}, +e: Fl.Fits(Sl.Instance.open(i), w), ok: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) ->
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

# what the change makes of what is proven in a world, by the lookup of the laws
def Changed(+i: D.Instance, +w: List<&2, Bk.Term>, +x0: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +names: Nm.Trie<Bool>, +c: Sl.Change, +kp: Bool) -> V.Tried:
  +n = Sl.Change.name(c)
  E.Tried.at(w, Sh.Shelf.users(x0), parts, ones, fails, i, Sl.Instance.change(i, c), names, c, Nm.Trie.get(Bool, n, names), E.Def.kept(Ev.Book.get(D.Instance.fill(i, w), n)), u => V.Given.body(Ev.Book.get(Sl.Instance.book(Sl.Instance.change(i, c)), n)), kp)

def changed_is(+i: D.Instance, +w: List<&2, Bk.Term>, +x0: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +names: Nm.Trie<Bool>, +c: Sl.Change, +kp: Bool, en: {names == H.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +ex: Sp.Shelf.For<Sh.Shelf.users(x0), D.Instance.fill(i, w)>) ->
  {E.Tried.at(w, Sh.Shelf.users(x0), parts, ones, fails, i, Sl.Instance.change(i, c), names, c, Nm.Trie.get(Bool, Sl.Change.name(c), names), E.Change.old(Nm.Trie.get(Bool, Sl.Change.name(c), names), Sh.Shelf.defs(Sh.Shelf.users(x0)), Sl.Change.name(c)), u => V.Given.body(E.Book.find(Sl.Instance.book(Sl.Instance.change(i, c)), Sl.Change.name(c))), kp) ==
    Changed(i, w, x0, parts, ones, fails, names, c, kp) : V.Tried}:
  +n = Sl.Change.name(c)
  +x = Sh.Shelf.users(x0)
  +f = D.Instance.fill(i, w)
  +j = Sl.Instance.change(i, c)
  +m = Nm.Trie.get(Bool, n, names)
  %Equal.sym(Maybe<Bk.Def>, E.Book.find(Sl.Instance.book(j), n), Ev.Book.get(Sl.Instance.book(j), n), Ob.find_is(Sl.Instance.book(j), n)) :
    {E.Tried.at(w, x, parts, ones, fails, i, j, names, c, m, E.Change.old(m, Sh.Shelf.defs(x), n), u => V.Given.body(_), kp) == Changed(i, w, x0, parts, ones, fails, names, c, kp) : V.Tried}
  %Equal.sym(Ctx.Defs(), Sh.Shelf.defs(x), f, Sf.defs(x, f, ex)) :
    {E.Tried.at(w, x, parts, ones, fails, i, j, names, c, m, E.Change.old(m, _, n), u => V.Given.body(Ev.Book.get(Sl.Instance.book(j), n)), kp) == Changed(i, w, x0, parts, ones, fails, names, c, kp) : V.Tried}
  %Equal.sym(Maybe<&2, Bk.Def>, E.Change.old(m, f, n), E.Def.kept(Ev.Book.get(f, n)),
    (%Equal.sym(Nm.Trie<Bool>, names, H.Known(Sl.Instance.book(i)), en) : {E.Change.old(Nm.Trie.get(Bool, n, _), f, n) == E.Def.kept(Ev.Book.get(f, n)) : Maybe<&2, Bk.Def>}; Ob.old_is(Sl.Instance.book(i), f, n, Fk.names_filled(i, w)))) :
    {E.Tried.at(w, x, parts, ones, fails, i, j, names, c, m, _, u => V.Given.body(Ev.Book.get(Sl.Instance.book(j), n)), kp) == Changed(i, w, x0, parts, ones, fails, names, c, kp) : V.Tried}
  {==}

# the shelf after the change
def Shelf2(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +x0: Sh.Shelf, +names: Nm.Trie<Bool>) -> Sh.Shelf:
  +x = Sh.Shelf.users(x0)
  +n = Sl.Change.name(c)
  +g = E.Def.kept(Ev.Book.get(D.Instance.fill(i, w), n))
  E.Shelf.change(E.Change.is_body(E.Change.is_typed(Nm.Trie.get(Bool, n, names), c, g), c, Sl.Instance.open(i), g), E.Change.is_new(Nm.Trie.get(Bool, n, names), E.Change.place(c, names), c), u => E.Change.spot(E.Mark.is_twice(Nm.Trie.get(Bool, n, names)), n, names, Sh.Shelf.defs(x)), c, x, u => Sh.Shelf.of(BookAt(i, w, c)))

def shelf2_ok(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +names: Nm.Trie<Bool>, +en: {names == H.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>},
  +el: Fl.Fits(Sl.Instance.open(i), w)) -> Sp.Shelf.For<Shelf2(i, w, c, x0, names), BookAt(i, w, c)>:
  +f = D.Instance.fill(i, w)
  +x = Sh.Shelf.users(x0)
  +ex : Sp.Shelf.For<x, f> = Sp.For.users{x0, ex0, {==}}
  +n = Sl.Change.name(c)
  +g = E.Def.kept(Ev.Book.get(f, n))
  (%Equal.sym(Ctx.Defs(), Sh.Shelf.defs(x), f, Sf.defs(x, f, ex)) :
            Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Nm.Trie.get(Bool, n, names), c, g), c, Sl.Instance.open(i), g), E.Change.is_new(Nm.Trie.get(Bool, n, names), E.Change.place(c, names), c), u => E.Change.spot(E.Mark.is_twice(Nm.Trie.get(Bool, n, names)), n, names, _), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>
          %Equal.sym(Nm.Trie<Bool>, names, H.Known(Sl.Instance.book(i)), en) :
            Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Nm.Trie.get(Bool, n, _), c, g), c, Sl.Instance.open(i), g), E.Change.is_new(Nm.Trie.get(Bool, n, _), E.Change.place(c, _), c), u => E.Change.spot(E.Mark.is_twice(Nm.Trie.get(Bool, n, _)), n, _, f), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>
          Es.shelf_ok(i, c, w, x, el, ex))

def tried_change(t: V.Tried, +i: D.Instance, +c: Sl.Change, +names: Nm.Trie<Bool>, +en: {names == H.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +kp: Bool, +hf: {kp == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}, ok: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(Sl.Instance.change(i, c), E.Tried.change(t, i, Sl.Instance.change(i, c), names, c, kp)):
  match t ok:
    case V.Tried{+w, +x0, +parts, +ones, +fails, _, _} Sp.Tried.Of{+el, +ex0, ps, os, +fs, _, _}:
      +f = D.Instance.fill(i, w)
      +x = Sh.Shelf.users(x0)
      +ex : Sp.Shelf.For<x, f> = Sp.For.users{x0, ex0, {==}}
      +n = Sl.Change.name(c)
      +g = E.Def.kept(Ev.Book.get(f, n))
      %Equal.sym(V.Tried, E.Tried.change(V.Tried{w, x0, parts, ones, fails, Nil{}, Nm.Trie.empty{}}, i, Sl.Instance.change(i, c), names, c, kp), Changed(i, w, x0, parts, ones, fails, names, c, kp), changed_is(i, w, x0, parts, ones, fails, names, c, kp, en, ex)) : Sp.Tried.Ok(Sl.Instance.change(i, c), _)
      +sp = shelf2_ok(i, w, c, x0, ex0, names, en, el)
      Sp.Tried.Of{Fl.change_fits(i, w, c, el), sp,
        (%Equal.sym(Ctx.Defs(), Sh.Shelf.defs(x), f, Sf.defs(x, f, ex)) : Sp.Every(V.Part, E.Parts.out(Sh.Shelf.gone(x, n), E.Fails.parts(E.Fails.gone(fails, Sh.Shelf.gone(x, n), kp), _, parts), _, n), p => Good(i, w, c, p))
          parts_out(Sh.Shelf.gone(x, n), E.Fails.parts(E.Fails.gone(fails, Sh.Shelf.gone(x, n), kp), f, parts), i, w, c, x, ex, {==}, el,
            Fa.fails_parts(E.Fails.gone(fails, Sh.Shelf.gone(x, n), kp), parts, i, w, x0, ex0, Kp.gone_ok(Sh.Shelf.gone(x, n), fails, kp, q => Sp.Failed.Ok(i, w, x0, q), fs), ps))),
        (%Equal.sym(Nm.Trie<Bool>, names, H.Known(Sl.Instance.book(i)), en) : Sp.Ones.Ok(BookAt(i, w, c), O.Ones.more(O.Ones.change(ones, n, E.Change.is_typed(Nm.Trie.get(Bool, n, _), c, g), Sh.Shelf.gone(x, n)), n, E.Change.refs(c, g)))
          Op.more_ok(O.Ones.change(ones, n, E.Change.is_typed(Nm.Trie.get(Bool, n, H.Known(Sl.Instance.book(i))), c, g), Sh.Shelf.gone(x, n)), BookAt(i, w, c), n, E.Change.refs(c, g),
            Oe.ones_after(ones, i, w, c, E.Change.is_typed(Nm.Trie.get(Bool, n, H.Known(Sl.Instance.book(i))), c, g), {==}, el, x0, ex0, os))),
        Kp.kept_ok(Sh.Shelf.gone(x, n), i, w, c, x0, ex0, Shelf2(i, w, c, x0, names), sp, el, {==}, kp, hf, fails, fs), Unit{}, Unit{}}

def worlds_change(ts: List<&2, V.Tried>, +i: D.Instance, +c: Sl.Change, +names: Nm.Trie<Bool>, +en: {names == H.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +kp: Bool, +hf: {kp == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}, ok: Sp.Every(V.Tried, ts, t => Sp.Tried.Ok(i, t))) -> Sp.Every(V.Tried, E.Worlds.change(ts, i, Sl.Instance.change(i, c), names, c, kp), t => Sp.Tried.Ok(Sl.Instance.change(i, c), t)):
  match ts ok:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Sp.And{a, b}:
      Sp.And{tried_change(t, i, c, names, en, kp, hf, a), worlds_change(rest, i, c, names, en, kp, hf, b)}

def names_change(+i: D.Instance, c: Sl.Change) -> {E.Names.change(c, H.Known(Sl.Instance.book(i)), Sl.Instance.change(i, c)) == H.Known(Sl.Instance.book(Sl.Instance.change(i, c))) : Nm.Trie<Bool>}:
  match i c:
    case D.Instance{+ds, open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, is_open}:
      Eb.names_same(Nm.Trie.get(Bool, n, H.Known(ds)), ds, n, T, v, o, {==})
    case D.Instance{+ds, open} Sl.Change.before{+d, at, is_open}:
      {==}
    case D.Instance{+ds, open} Sl.Change.drop{+k}:
      {==}

def given_change(t: V.Tried, +i: D.Instance, +c: Sl.Change, +names: Nm.Trie<Bool>, +en: {names == H.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +kp: Bool, ok: Sp.Tried.Ok(i, t), eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}) ->
  {V.Tried.world(E.Tried.change(t, i, Sl.Instance.change(i, c), names, c, kp)) == V.World.given(Sl.Instance.open(Sl.Instance.change(i, c)), Sl.Instance.book(Sl.Instance.change(i, c))) : List<&2, Bk.Term>}:
  match t ok:
    case V.Tried{+w, +x0, +parts, +ones, +fails, _, _} Sp.Tried.Of{_, +ex0, _, _, _, _, _}:
      %Equal.sym(V.Tried, E.Tried.change(V.Tried{w, x0, parts, ones, fails, Nil{}, Nm.Trie.empty{}}, i, Sl.Instance.change(i, c), names, c, kp), Changed(i, w, x0, parts, ones, fails, names, c, kp), changed_is(i, w, x0, parts, ones, fails, names, c, kp, en, Sp.For.users{x0, ex0, {==}})) :
        {V.Tried.world(_) == V.World.given(Sl.Instance.open(Sl.Instance.change(i, c)), Sl.Instance.book(Sl.Instance.change(i, c))) : List<&2, Bk.Term>}
      %Equal.sym(List<&2, Bk.Term>, w, V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)), eg) :
        {Fl.Next(i, _, c) == V.World.given(Sl.Instance.open(Sl.Instance.change(i, c)), Sl.Instance.book(Sl.Instance.change(i, c))) : List<&2, Bk.Term>}
      Fl.change_given(i, c)

def seen_same(m: Maybe<&2, Bool>, i: D.Instance, c: Sl.Change, em: {Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Sl.Instance.book(i))) == m : Maybe<&2, Bool>}) -> {Sl.Instance.change(i, E.Change.seen(m, c)) == Sl.Instance.change(i, c) : D.Instance}:
  match m i c:
    case Some{+b} D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, +is_open}:
      Equal.cong(Ctx.Defs(), D.Instance, x => D.Instance{x, Sl.Names.put(open, n, is_open)}, Sl.Defs.put(ds, Bk.Def{n, T, v, o}), Sl.Defs.insert(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at),
        Eb.there_put(Sl.Defs.count(ds, n), b, ds, Bk.Def{n, T, v, o}, at, (%H.counted(ds, n) : {_ == Some{b} : Maybe<&2, Bool>}; em)))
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

# the edit makes the instance after the change
def seen_is(+i: D.Instance, +c: Sl.Change, +names: Nm.Trie<Bool>, en: {names == H.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}) ->
  {E.Instance.change(Nm.Trie.get(Bool, Sl.Change.name(c), names), i, E.Change.seen(Nm.Trie.get(Bool, Sl.Change.name(c), names), c)) == Sl.Instance.change(i, E.Change.seen(Nm.Trie.get(Bool, Sl.Change.name(c), names), c)) : D.Instance}:
  Ob.change_is(Nm.Trie.get(Bool, Sl.Change.name(c), names), i, c, (%en : {Nm.Trie.get(Bool, Sl.Change.name(c), _) == Nm.Trie.get(Bool, Sl.Change.name(c), names) : Maybe<&2, Bool>}; {==}))

# the hints for the misnamed that the edit gives are the ones of the new book
def hints_change(t: V.Tried, +i: D.Instance, +c: Sl.Change, +bad: List<&2, Sl.Hint>, +names: Nm.Trie<Bool>, +en: {names == H.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, eb: {bad == V.Hints.bad(Sl.Instance.book(i), names) : List<&2, Sl.Hint>}, tt: Sp.Tried.Ok(i, t)) ->
  {E.Hints.change(Nm.Trie.get(Bool, Sl.Change.name(c), names), c, bad, u => Sh.Shelf.gone(Sh.Shelf.users(V.Tried.x(t)), Sl.Change.name(c)), E.Names.change(c, names, Sl.Instance.change(i, c)), Sl.Instance.change(i, c)) ==
    V.Hints.bad(Sl.Instance.book(Sl.Instance.change(i, c)), E.Names.change(c, names, Sl.Instance.change(i, c))) : List<&2, Sl.Hint>}:
  match t tt:
    case V.Tried{+w, +x0, _, _, _, _, _} Sp.Tried.Of{_, +ex0, _, _, _, _, _}:
      Eb.hints_ok(i, c, bad, names, E.Names.change(c, names, Sl.Instance.change(i, c)), w, Sh.Shelf.users(x0), Sp.For.users{x0, ex0, {==}}, en, eb,
        (%Equal.sym(Nm.Trie<Bool>, names, H.Known(Sl.Instance.book(i)), en) : {E.Names.change(c, _, Sl.Instance.change(i, c)) == H.Known(Sl.Instance.book(Sl.Instance.change(i, c))) : Nm.Trie<Bool>}; names_change(i, c)))

# Law.Edit: what the edit gives stands for the instance after the change
def edited(c: V.Compiled, +i: D.Instance, +given: Sl.Change, r: Sp.Represents(c, i)) -> Sp.Represents(E.Edit.solver(c, given), Sl.Instance.change(i, given)):
  match c r:
    case V.Compiled{+j, +names, +bad, _, _, +t, +more, _} Sp.Compiled.Of{+ei, +en, +eb, +eg, _, _, +tt, +ts, _}:
      +m = Nm.Trie.get(Bool, Sl.Change.name(given), names)
      +change = E.Change.seen(m, given)
      +i2 = Sl.Instance.change(i, change)
      +kp = V.Instance.fits(i, names, bad)
      +hf : {kp == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool} =
        (%en : {kp == V.Instance.fits(i, _, V.Hints.bad(Sl.Instance.book(i), _)) : Bool};
          (%eb : {kp == V.Instance.fits(i, names, _) : Bool}; {==}))
      %Equal.sym(D.Instance, j, i, ei) : Sp.Represents(E.Edit.with(_, E.Instance.change(m, _, change), names, bad, t, more, change), Sl.Instance.change(i, given))
      %Equal.sym(D.Instance, E.Instance.change(m, i, change), i2, seen_is(i, given, names, en)) : Sp.Represents(E.Edit.with(i, _, names, bad, t, more, change), Sl.Instance.change(i, given))
      %seen_same(Nm.Trie.get(Bool, Sl.Change.name(given), names), i, given, (%en : {Nm.Trie.get(Bool, Sl.Change.name(given), _) == Nm.Trie.get(Bool, Sl.Change.name(given), names) : Maybe<&2, Bool>}; {==})) : Sp.Represents(E.Edit.with(i, i2, names, bad, t, more, change), _)
      Sp.Compiled.Of{{==},
        (%Equal.sym(Nm.Trie<Bool>, names, H.Known(Sl.Instance.book(i)), en) : {E.Names.change(change, _, i2) == H.Known(Sl.Instance.book(i2)) : Nm.Trie<Bool>}; names_change(i, change)),
        hints_change(t, i, change, bad, names, en, eb, tt), given_change(t, i, change, names, en, kp, tt, eg), {==}, {==}, tried_change(t, i, change, names, en, kp, hf, tt), worlds_change(more, i, change, names, en, kp, hf, ts), Unit{}}
