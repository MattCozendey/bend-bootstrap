import Base
import ./ones_known.bend as Ok
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_named.bend as Bo
import ./edit_refs.bend as R
import ./edit_fill.bend as Fl
import ./edit_stay.bend as St
import ./edit_fails.bend as Fa
import ./fails_known.bend as Fk
import ./edit_law.bend as El
import ./keep_parts.bend as Kp
import ./edit_kept.bend as Ek
import ./edit_users.bend as Eu
import ./look_near.bend as Ln
import ./keep_ask.bend as Ka
import ./solver_found.bend as F
import ./solver_shelf.bend as Sf
import ./solver_hints.bend as Hi
import ./solver_every.bend as Se
import ../shelf.bend as Sh
import ../ones.bend as O

# An answer that is known stays known over an edit
# ================================================
#
# js: the names that a question asks for. ks: names that name only names of ks, and js are some of them. A world in
# which js are proven is one of the worlds of the compiled instance, and an edit that changes no def of ks keeps it.

def Defs() -> Data:
  List<&2, Bk.Def>

def World() -> Data:
  List<&2, Bk.Term>

# One world, after it
# -------------------

def marks_of(ps: List<&2, V.Part>, +i: D.Instance, +w: World(), ok: Sp.Every(V.Part, ps, p => Sp.Part.In(D.Instance.fill(i, w), p))) -> Sp.Every(V.Part, ps, Sp.Part.Marked):
  match ps ok:
    case Nil{} _:
      Unit{}
    case Con{+p, +rest} Sp.And{Sp.And{m, _}, b}:
      Sp.And{m, marks_of(rest, i, w, b)}

# js are proven in the world of t, and ks is closed there
def Holds.at(t: V.Tried, +i: D.Instance, +js: R.Names(), +ks: R.Names()) -> Bool:
  match t:
    case V.Tried{+w, x, +ps, _, fs, _, _}:
      Bool.and(Bool.or(V.Parts.all(js, ps), V.Fails.clear(fs, js, V.Names.part(js, x))), Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, w), ks), ks))

def after(a: Bool, +j: D.Instance, +w: World(), +ks: R.Names(), +b: Bool, ha: {a == True{} : Bool}, hc: {Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks) == True{} : Bool}) ->
  {Bool.and(Bool.or(a, b), Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks)) == True{} : Bool}:
  match a:
    case True{}:
      hc
    case False{}:
      K.ff({Bool.and(b, Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks)) == True{} : Bool}, ha)

def after2(b: Bool, a: Bool, +j: D.Instance, +w: World(), +ks: R.Names(), hb: {b == True{} : Bool}, hc: {Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks) == True{} : Bool}) ->
  {Bool.and(Bool.or(a, b), Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Bool.or(a, True{}), True{}, K.or.t(a)) : {Bool.and(_, Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks)) == True{} : Bool}
      hc
    case False{}:
      K.ff({Bool.and(Bool.or(a, False{}), Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks)) == True{} : Bool}, hb)

# the names js, in the closed names ks that do not meet what goes, do not meet it
def meet_apart(js: R.Names(), +ks: R.Names(), +g: Nm.Trie<Bool>, +a: R.Apart(ks, g), +h: {Th.Names.within(js, ks) == True{} : Bool}) -> {Y.Names.meet(js, g) == False{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Y.Marks.has(j, g), False{}, R.every_has(ks, j, k => {Y.Marks.has(k, g) == False{} : Bool}, a, K.and.l(Th.Names.has(ks, j), Th.Names.within(rest, ks), h))) :
        {Bool.or(_, Y.Names.meet(rest, g)) == False{} : Bool}
      meet_apart(rest, ks, g, a, K.and.r(Th.Names.has(ks, j), Th.Names.within(rest, ks), h))

# what the runs that go leave as parts holds the names after the change
def by_parts(+i: D.Instance, +w: World(), +c: Sl.Change, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +parts: List<&2, V.Part>, +ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p)),
  +went: List<&2, V.Failed>, +okw: Sp.Every(V.Failed, went, f => Sp.Failed.Ok(i, w, x0, f)), +js: R.Names(), +hb2: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool},
  hw: {Bool.or(V.Parts.all(js, parts), V.Fails.clear(went, js, V.Names.part(js, x0))) == True{} : Bool}, +m: Maybe<&2, Nm.Trie<Bool>>, +em: {Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)) == m : Maybe<&2, Nm.Trie<Bool>>},
  +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks), +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool}, +hj: {Th.Names.within(js, ks) == True{} : Bool}, +el: Fl.Fits(Sl.Instance.open(i), w), +b: Bool) ->
  {Bool.and(Bool.or(V.Parts.all(js, E.Parts.out(m, E.Fails.parts(went, D.Instance.fill(i, w), parts), D.Instance.fill(i, w), Sl.Change.name(c))), b), Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks)) == True{} : Bool}:
  +f = D.Instance.fill(i, w)
  +x = Sh.Shelf.users(x0)
  +ex : Sp.Shelf.For<x, f> = Sp.For.users{x0, ex0, {==}}
  +n = Sl.Change.name(c)
  +hp = Fk.in_parts(i, w, x0, ex0, parts, went, js, hb2, okw, hw)
  +ps2 = E.Fails.parts(went, f, parts)
  +hs = Kp.all_out(m, js, ps2, f, n, x, ex, em, ks, hc, hn, hj, marks_of(ps2, i, w, Fa.fails_parts(went, parts, i, w, x0, ex0, okw, ps)), hp)
  after(V.Parts.all(js, E.Parts.out(m, ps2, f, n)), Sl.Instance.change(i, c), Fl.Next(i, w, c), ks, b, hs,
    (%Equal.sym(Defs(), D.Defs.keep(El.BookAt(i, w, c), ks), D.Defs.keep(f, ks), Fl.change_keep(i, w, c, ks, hn, el)) : {Sl.Defs.within(_, ks) == True{} : Bool}; hc))


def Gone(+x0: Sh.Shelf, +c: Sl.Change) -> Maybe<&2, Nm.Trie<Bool>>:
  Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c))

# a run that stays tells of js after the change what it told before
def kept_clear(cw: Bool, +i: D.Instance, +w: World(), +c: Sl.Change, +kp: Bool, +names: Nm.Trie<Bool>, +en: {names == Hi.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>,
  +el: Fl.Fits(Sl.Instance.open(i), w), +parts: List<&2, V.Part>, +ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p)), +fs: List<&2, V.Failed>, +ok2: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x0, f)),
  +js: R.Names(), +hb2: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool}, +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks), +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool},
  +hj: {Th.Names.within(js, ks) == True{} : Bool}, +g: Nm.Trie<Bool>, +em: {Gone(x0, c) == Some{g} : Maybe<&2, Nm.Trie<Bool>>},
  ecw: {V.Fails.clear(E.Fails.went(fs, g, kp), js, V.Names.part(js, x0)) == cw : Bool},
  hs: {Bool.or(cw, V.Fails.clear(E.Fails.less(fs, g, kp), js, V.Names.part(js, x0))) == True{} : Bool}) -> {Bool.and(Bool.or(V.Parts.all(js, E.Parts.out(Some{g}, E.Fails.parts(E.Fails.gone(fs, Some{g}, kp), D.Instance.fill(i, w), parts), D.Instance.fill(i, w), Sl.Change.name(c))), V.Fails.clear(E.Fails.kept(fs, Some{g}, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))), Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks)) == True{} : Bool}:
  match cw:
    case True{}:
      by_parts(i, w, c, x0, ex0, parts, ps, E.Fails.went(fs, g, kp), Ek.went_ok(fs, g, kp, q => Sp.Failed.Ok(i, w, x0, q), ok2), js, hb2,
        (%Equal.sym(Bool, V.Fails.clear(E.Fails.went(fs, g, kp), js, V.Names.part(js, x0)), True{}, ecw) : {Bool.or(V.Parts.all(js, parts), _) == True{} : Bool}; K.or.t(V.Parts.all(js, parts))),
        Some{g}, em, ks, hc, hn, hj, el, V.Fails.clear(E.Fails.less(fs, g, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names))))
    case False{}:
      +f = D.Instance.fill(i, w)
      +x = Sh.Shelf.users(x0)
      +ex : Sp.Shelf.For<x, f> = Sp.For.users{x0, ex0, {==}}
      +n = Sl.Change.name(c)
      +hc2 : {Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks) == True{} : Bool} = (%Equal.sym(Defs(), D.Defs.keep(El.BookAt(i, w, c), ks), D.Defs.keep(f, ks), Fl.change_keep(i, w, c, ks, hn, el)) : {Sl.Defs.within(_, ks) == True{} : Bool}; hc)
      +x2 = El.Shelf2(i, w, c, x0, names)
      +wk = Eu.walk(x, n, g, em)
      +meet = meet_apart(js, ks, g, Eu.apart(x, f, ex, ks, hc, n, hn, g, wk), hj)
      +ep = Equal.trans(V.Part, V.Names.part(js, x0), V.Names.part(js, x), V.Names.part(js, x2), Equal.sym(V.Part, V.Names.part(js, x), V.Names.part(js, x0), Ln.part_users(js, x0)),
        Ek.part_same(i, w, c, g, x, ex, x2, El.shelf2_ok(i, w, c, x0, ex0, names, en, el), el, Eu.gone_n(x, n, g, wk, Eu.Rf(x), {==}), wk, js, meet))
      +hk : {V.Fails.clear(E.Fails.less(fs, g, kp), js, V.Names.part(js, x2)) == True{} : Bool} = (%ep : {V.Fails.clear(E.Fails.less(fs, g, kp), js, _) == True{} : Bool}; hs)
      after2(V.Fails.clear(E.Fails.less(fs, g, kp), js, V.Names.part(js, x2)), V.Parts.all(js, E.Parts.out(Some{g}, E.Fails.parts(E.Fails.went(fs, g, kp), f, parts), f, n)), Sl.Instance.change(i, c), Fl.Next(i, w, c), ks, hk, hc2)

def some_case(a0: Bool, +i: D.Instance, +w: World(), +c: Sl.Change, +kp: Bool, +names: Nm.Trie<Bool>, +en: {names == Hi.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>,
  +el: Fl.Fits(Sl.Instance.open(i), w), +parts: List<&2, V.Part>, +ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p)), +fs: List<&2, V.Failed>, +ok2: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x0, f)),
  +js: R.Names(), +hb2: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool}, +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks), +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool},
  +hj: {Th.Names.within(js, ks) == True{} : Bool}, +g: Nm.Trie<Bool>, +em: {Gone(x0, c) == Some{g} : Maybe<&2, Nm.Trie<Bool>>},
  ea0: {V.Parts.all(js, parts) == a0 : Bool}, h0: {Bool.or(a0, V.Fails.clear(fs, js, V.Names.part(js, x0))) == True{} : Bool}) -> {Bool.and(Bool.or(V.Parts.all(js, E.Parts.out(Some{g}, E.Fails.parts(E.Fails.gone(fs, Some{g}, kp), D.Instance.fill(i, w), parts), D.Instance.fill(i, w), Sl.Change.name(c))), V.Fails.clear(E.Fails.kept(fs, Some{g}, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))), Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks)) == True{} : Bool}:
  match a0:
    case True{}:
      by_parts(i, w, c, x0, ex0, parts, ps, E.Fails.went(fs, g, kp), Ek.went_ok(fs, g, kp, q => Sp.Failed.Ok(i, w, x0, q), ok2), js, hb2,
        (%Equal.sym(Bool, V.Parts.all(js, parts), True{}, ea0) : {Bool.or(_, V.Fails.clear(E.Fails.went(fs, g, kp), js, V.Names.part(js, x0))) == True{} : Bool}; {==}),
        Some{g}, em, ks, hc, hn, hj, el, V.Fails.clear(E.Fails.less(fs, g, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names))))
    case False{}:
      +sp = Ek.clear_split(fs, g, kp, js, V.Names.part(js, x0), h0)
      kept_clear(V.Fails.clear(E.Fails.went(fs, g, kp), js, V.Names.part(js, x0)), i, w, c, kp, names, en, x0, ex0, el, parts, ps, fs, ok2, js, hb2, ks, hc, hn, hj, g, em, {==}, sp)

def holds_after(m: Maybe<&2, Nm.Trie<Bool>>, +i: D.Instance, +w: World(), +c: Sl.Change, +kp: Bool, +names: Nm.Trie<Bool>, +en: {names == Hi.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>,
  +el: Fl.Fits(Sl.Instance.open(i), w), +parts: List<&2, V.Part>, +ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p)), +fs: List<&2, V.Failed>, +ok2: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x0, f)),
  +js: R.Names(), +hb2: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool}, +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks), +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool},
  +hj: {Th.Names.within(js, ks) == True{} : Bool}, em: {Gone(x0, c) == m : Maybe<&2, Nm.Trie<Bool>>},
  h0: {Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x0))) == True{} : Bool}) -> {Bool.and(Bool.or(V.Parts.all(js, E.Parts.out(m, E.Fails.parts(E.Fails.gone(fs, m, kp), D.Instance.fill(i, w), parts), D.Instance.fill(i, w), Sl.Change.name(c))), V.Fails.clear(E.Fails.kept(fs, m, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))), Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks)) == True{} : Bool}:
  match m:
    case Some{+g}:
      some_case(V.Parts.all(js, parts), i, w, c, kp, names, en, x0, ex0, el, parts, ps, fs, ok2, js, hb2, ks, hc, hn, hj, g, em, {==}, h0)
    case None{}:
      by_parts(i, w, c, x0, ex0, parts, ps, fs, ok2, js, hb2, h0, None{}, em, ks, hc, hn, hj, el, V.Fails.clear(Nil{}, js, V.Names.part(js, El.Shelf2(i, w, c, x0, names))))

def world_step(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +en: {names == Hi.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +c: Sl.Change, +kp: Bool, +js: R.Names(), +ks: R.Names(), +hj: {Th.Names.within(js, ks) == True{} : Bool}, hb: {Th.Names.within(js, Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool}, +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool}, ok: Sp.Tried.Ok(i, t), +h: {Holds.at(t, i, js, ks) == True{} : Bool}) ->
  {Holds.at(E.Tried.change(t, i, Sl.Instance.change(i, c), names, c, kp), Sl.Instance.change(i, c), js, ks) == True{} : Bool}:
  match t ok:
    case V.Tried{+w, +x0, +parts, +ones, +fs, _, _} Sp.Tried.Of{+el, +ex0, +ps, _, +ok2, _, _}:
      +f = D.Instance.fill(i, w)
      +x = Sh.Shelf.users(x0)
      +ex : Sp.Shelf.For<x, f> = Sp.For.users{x0, ex0, {==}}
      +n = Sl.Change.name(c)
      +hc = K.and.r(Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x0))), Sl.Defs.within(D.Defs.keep(f, ks), ks), h)
      +hb2 : {Th.Names.within(js, Sl.Defs.names(f)) == True{} : Bool} = (%Equal.sym(R.Names(), Sl.Defs.names(f), Sl.Defs.names(Sl.Instance.book(i)), Fk.names_filled(i, w)) : {Th.Names.within(js, _) == True{} : Bool}; hb)
      +h0 = K.and.l(Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x0))), Sl.Defs.within(D.Defs.keep(f, ks), ks), h)
      %Equal.sym(V.Tried, E.Tried.change(V.Tried{w, x0, parts, ones, fs, Nil{}, Nm.Trie.empty{}}, i, Sl.Instance.change(i, c), names, c, kp), El.Changed(i, w, x0, parts, ones, fs, names, c, kp), El.changed_is(i, w, x0, parts, ones, fs, names, c, kp, en, ex)) :
        {Holds.at(_, Sl.Instance.change(i, c), js, ks) == True{} : Bool}
      %Equal.sym(Defs(), Sh.Shelf.defs(x), f, Sf.defs(x, f, ex)) :
        {Holds.at(E.Tried.with(Fl.Next(i, w, c), El.Shelf2(i, w, c, x0, names), E.Parts.out(Sh.Shelf.gone(x, n), E.Fails.parts(E.Fails.gone(fs, Sh.Shelf.gone(x, n), kp), _, parts), _, n), ones, E.Fails.kept(fs, Sh.Shelf.gone(x, n), kp)), Sl.Instance.change(i, c), js, ks) == True{} : Bool}
      holds_after(Gone(x0, c), i, w, c, kp, names, en, x0, ex0, el, parts, ps, fs, ok2, js, hb2, ks, hc, hn, hj, {==}, h0)

# All worlds
# ----------

def Holds(ts: List<&2, V.Tried>, +i: D.Instance, +js: R.Names(), +ks: R.Names()) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, rest}:
      Bool.or(Holds.at(t, i, js, ks), Holds(rest, i, js, ks))

def or_step(a: Bool, -b: Bool, +c: Bool, +d: Bool, ea: {a == a : Bool}, h: {Bool.or(a, b) == True{} : Bool}, one: {a == True{} : Bool} -> {c == True{} : Bool}, two: {b == True{} : Bool} -> {d == True{} : Bool}) -> {Bool.or(c, d) == True{} : Bool}:
  match a:
    case True{}:
      %Equal.sym(Bool, c, True{}, one(h)) : {Bool.or(_, d) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, d, True{}, two(h)) : {Bool.or(c, _) == True{} : Bool}
      K.or.t(c)

def worlds_step(ts: List<&2, V.Tried>, +i: D.Instance, +names: Nm.Trie<Bool>, +en: {names == Hi.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +c: Sl.Change, +kp: Bool, +js: R.Names(), +ks: R.Names(), +hj: {Th.Names.within(js, ks) == True{} : Bool}, +hb: {Th.Names.within(js, Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool}, +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool},
  ok: Sp.Every(V.Tried, ts, t => Sp.Tried.Ok(i, t)), h: {Holds(ts, i, js, ks) == True{} : Bool}) -> {Holds(E.Worlds.change(ts, i, Sl.Instance.change(i, c), names, c, kp), Sl.Instance.change(i, c), js, ks) == True{} : Bool}:
  match ts ok:
    case Nil{} _:
      K.ff({False{} == True{} : Bool}, h)
    case Con{+t, +rest} Sp.And{a, b}:
      or_step(Holds.at(t, i, js, ks), Holds(rest, i, js, ks), Holds.at(E.Tried.change(t, i, Sl.Instance.change(i, c), names, c, kp), Sl.Instance.change(i, c), js, ks), Holds(E.Worlds.change(rest, i, Sl.Instance.change(i, c), names, c, kp), Sl.Instance.change(i, c), js, ks), {==}, h,
        x => world_step(t, i, names, en, c, kp, js, ks, hj, hb, hn, a, x), y => worlds_step(rest, i, names, en, c, kp, js, ks, hj, hb, hn, b, y))

# The compiled instance
# ---------------------

def Compiled.tried(c: V.Compiled) -> List<&2, V.Tried>:
  match c:
    case V.Compiled{_, _, _, _, _, t, more, _}:
      Con{t, more}

type Known<-c: V.Compiled, -i: D.Instance, -js: R.Names(), -ks: R.Names()> is Data:
  Known{r: Sp.Represents(c, i), hb: {Th.Names.within(js, Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool}, h: {Holds(Compiled.tried(c), i, js, ks) == True{} : Bool}}

def changed(i: D.Instance, c: Sl.Change) -> Fl.Changed<Sl.Instance.book(i), Sl.Change.name(c), Sl.Instance.book(Sl.Instance.change(i, c))>:
  match i c:
    case D.Instance{+ds, open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, is_open}:
      Fl.Changed.put{T, v, o, {==}}
    case D.Instance{+ds, open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, is_open}:
      Fl.Changed.before{T, v, o, at, {==}}
    case D.Instance{+ds, open} Sl.Change.drop{+k}:
      Fl.Changed.drop{{==}}

def holds_step(c: V.Compiled, +i: D.Instance, +x: Sl.Change, +js: R.Names(), +ks: R.Names(), +hj: {Th.Names.within(js, ks) == True{} : Bool}, +hb: {Th.Names.within(js, Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool}, +hn: {Th.Names.has(ks, Sl.Change.name(x)) == False{} : Bool}, r: Sp.Represents(c, i),
  h: {Holds(Compiled.tried(c), i, js, ks) == True{} : Bool}) -> {Holds(Compiled.tried(E.Edit.solver(c, x)), Sl.Instance.change(i, x), js, ks) == True{} : Bool}:
  match c r:
    case V.Compiled{+j, +names, +bad, _, _, +t, +more, _} Sp.Compiled.Of{+ei, +en, _, _, _, _, +tt, +ts, _}:
      +m = Nm.Trie.get(Bool, Sl.Change.name(x), names)
      +x2 = E.Change.seen(m, x)
      %Equal.sym(D.Instance, j, i, ei) : {Holds(Compiled.tried(E.Edit.with(_, E.Instance.change(m, _, x2), names, bad, t, more, x2)), Sl.Instance.change(i, x), js, ks) == True{} : Bool}
      %Equal.sym(D.Instance, E.Instance.change(m, i, x2), Sl.Instance.change(i, x2), El.seen_is(i, x, names, en)) : {Holds(Compiled.tried(E.Edit.with(i, _, names, bad, t, more, x2)), Sl.Instance.change(i, x), js, ks) == True{} : Bool}
      %El.seen_same(m, i, x, (%en : {Nm.Trie.get(Bool, Sl.Change.name(x), _) == m : Maybe<&2, Bool>}; {==})) : {Holds(Compiled.tried(E.Edit.with(i, Sl.Instance.change(i, x2), names, bad, t, more, x2)), _, js, ks) == True{} : Bool}
      worlds_step(Con{t, more}, i, names, en, x2, V.Instance.fits(i, names, bad), js, ks, hj, hb, (%Equal.sym(R.Name(), Sl.Change.name(x2), Sl.Change.name(x), El.seen_name(m, x)) : {Th.Names.has(ks, _) == False{} : Bool}; hn), Sp.And{tt, ts}, h)

# one edit that is apart from ks
def known_step(+c: V.Compiled, +i: D.Instance, +x: Sl.Change, +js: R.Names(), +ks: R.Names(), +hj: {Th.Names.within(js, ks) == True{} : Bool}, +hn: {Th.Names.has(ks, Sl.Change.name(x)) == False{} : Bool}, k: Known<c, i, js, ks>) -> Known<E.Edit.solver(c, x), Sl.Instance.change(i, x), js, ks>:
  match k:
    case Known{+r, +hb, h}:
      Known{El.edited(c, i, x, r), Kp.all_named(js, Sl.Instance.book(i), Sl.Change.name(x), Sl.Instance.book(Sl.Instance.change(i, x)), changed(i, x), ks, hn, hj, hb), holds_step(c, i, x, js, ks, hj, hb, hn, r, h)}

# What is known is found
# ----------------------

def Found(y: V.Say) -> Data:
  {Sp.Say.verdict(y) == Contract.Verdict.Found{} : Contract.Verdict}

def say_if(b: Bool, +room: Bool, +w: World(), -rest: Unit -> V.Say, -G: Bool, h: {Bool.or(b, G) == True{} : Bool}, go: {G == True{} : Bool} -> Found(rest(Unit{}))) -> Found(V.Say.if(b, room, w, rest)):
  match b:
    case True{}:
      {==}
    case False{}:
      go(h)

# a question with its names in parts is known
def known_has(b: Bool, js: R.Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, -c: Bool, eb: {V.Parts.all(js, ps) == b : Bool}, h: {Bool.or(b, c) == True{} : Bool}) -> {Bool.or(V.Known.all(js, ps, os), c) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, V.Known.all(js, ps, os), True{}, Ok.parts_known(js, ps, os, eb)) : {Bool.or(_, c) == True{} : Bool}
      {==}
    case False{}:
      Ok.or_right(V.Known.all(js, ps, os), c, h)

def tried_has(t: V.Tried, +i: D.Instance, +js: R.Names(), +ks: R.Names(), h: {Holds.at(t, i, js, ks) == True{} : Bool}) -> {V.Tried.has(t, js) == True{} : Bool}:
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, _, _}:
      known_has(V.Parts.all(js, ps), js, ps, os, V.Fails.clear(fs, js, V.Names.part(js, x)), {==}, K.and.l(Bool.or(V.Parts.all(js, ps), V.Fails.clear(fs, js, V.Names.part(js, x))), Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, w), ks), ks), h))

def more_found(ts: List<&2, V.Tried>, +i: D.Instance, +js: R.Names(), +ks: R.Names(), +room: Bool, -rest: Unit -> V.Say, h: {Holds(ts, i, js, ks) == True{} : Bool}) -> Found(V.Tried.say(ts, js, room, rest)):
  match ts:
    case Nil{}:
      K.ff(Found(rest(Unit{})), h)
    case Con{+t, +more}:
      say_if(V.Tried.has(t, js), room, V.Tried.world(t), u => V.Tried.say(more, js, room, rest), Holds(more, i, js, ks),
        or_step(Holds.at(t, i, js, ks), Holds(more, i, js, ks), V.Tried.has(t, js), Holds(more, i, js, ks), {==}, h, x => tried_has(t, i, js, ks, x), y => y), z => more_found(more, i, js, ks, room, rest, z))

def look_is(t: V.Tried, +i: D.Instance, +open: R.Names(), +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +js: R.Names(), ok: Sp.Tried.Ok(i, t)) -> {F.Glance.clear(V.Glance.get(t, open, names, bad, js)) == V.Fails.clear(V.Tried.fails(t), js, V.Names.part(js, V.Tried.x(t))) : Bool}:
  match t ok:
    case V.Tried{+w, +x, +ps, +os, +fs, +runs, +gs} Sp.Tried.Of{_, _, _, _, _, _, og}:
      +t : V.Tried = V.Tried{w, x, ps, os, fs, runs, gs}
      F.look_or(Nm.Trie.get(V.Glance, V.Names.key(js), gs), i, js, x, fs, u => V.Glance.of(t, open, names, bad, js), Se.get(V.Glance, V.Names.key(js), gs, g => Sp.Glance.Ok(i, x, fs, g), og),
        F.new_clear(V.Fails.clear(fs, js, V.Names.part(js, x)), js, u => V.Tried.hints(t, open, names, bad, js, V.Names.part(js, x))))

def has_or(t: V.Tried, +js: R.Names(), h: {V.Tried.has(t, js) == True{} : Bool}, e: {V.Known.all(js, V.Tried.parts(t), V.Tried.ones(t)) == False{} : Bool}) -> {V.Fails.clear(V.Tried.fails(t), js, V.Names.part(js, V.Tried.x(t))) == True{} : Bool}:
  match t:
    case V.Tried{w, +x, +ps, +os, +fs, _, _}:
      %e : {Bool.or(_, V.Fails.clear(fs, js, V.Names.part(js, x))) == True{} : Bool}
      h

def goals_found(k: V.Glance, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +js: R.Names(), +ks: R.Names(), h: {Bool.or(Holds.at(t, i, js, ks), Holds(more, i, js, ks)) == True{} : Bool},
  +hn: {V.Known.all(js, V.Tried.parts(t), V.Tried.ones(t)) == False{} : Bool}, +ek: {F.Glance.clear(k) == V.Fails.clear(V.Tried.fails(t), js, V.Names.part(js, V.Tried.x(t))) : Bool}) -> Found(V.Goals.say(k, i, names, whole, V.Tried.world(t), more, turns, room, js)):
  match k:
    case V.Glance{_, +clear, +hints}:
      +hs = V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(js, names), V.Names.within(js, Sl.Instance.open(i)))), i, V.Turns.hints(turns, js, hints))
      say_if(clear, room, V.Tried.world(t), u => V.Tried.say(more, js, room, v => V.Say.unknown{hs}), Holds(more, i, js, ks),
        or_step(Holds.at(t, i, js, ks), Holds(more, i, js, ks), clear, Holds(more, i, js, ks), {==}, h,
          z => Equal.trans(Bool, clear, V.Fails.clear(V.Tried.fails(t), js, V.Names.part(js, V.Tried.x(t))), True{}, ek, has_or(t, js, tried_has(t, i, js, ks, z), hn)), y => y),
        z => more_found(more, i, js, ks, room, v => V.Say.unknown{hs}, z))

def ask_if(b: Bool, +i: D.Instance, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +js: R.Names(), +ks: R.Names(), h: {Bool.or(Holds.at(t, i, js, ks), Holds(more, i, js, ks)) == True{} : Bool},
  eb: {V.Known.all(js, V.Tried.parts(t), V.Tried.ones(t)) == b : Bool}, ok: Sp.Tried.Ok(i, t)) -> Found(V.Say.if(b, room, V.Tried.world(t), u => V.Goals.say(V.Glance.get(t, Sl.Instance.open(i), names, bad, js), i, names, whole, V.Tried.world(t), more, turns, room, js))):
  match b:
    case True{}:
      {==}
    case False{}:
      goals_found(V.Glance.get(t, Sl.Instance.open(i), names, bad, js), t, i, names, whole, more, turns, room, js, ks, h, eb, look_is(t, i, Sl.Instance.open(i), names, bad, js, ok))

# what is known is found, at each limit
def known_found(c: V.Compiled, +i: D.Instance, +q: D.Question, +ks: R.Names(), +room: Bool, hq: {Sl.Question.within(q, ks) == True{} : Bool}, hl: {Th.Names.within(Sl.Question.names(q), Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool}, k: Known<c, i, Ka.Question.names(q), ks>) -> Found(V.Say.of(c, q, room)):
  match c k:
    case V.Compiled{+j, +names, +bad, +whole, _, +t, +more, +turns} Known{Sp.Compiled.Of{ei, en, _, _, _, _, tt, _, _}, _, h}:
      +ns = Sl.Defs.names(Sl.Instance.book(i))
      %Equal.sym(D.Instance, j, i, ei) : Found(V.Ask.say(V.Question.ask(q, names), _, names, bad, whole, t, more, turns, room))
      %Equal.sym(Nm.Trie<Bool>, names, V.Names.of(ns), en) : Found(V.Ask.say(V.Question.ask(q, _), i, _, bad, whole, t, more, turns, room))
      %Equal.sym(V.Ask, V.Question.ask(q, V.Names.of(ns)), V.Ask.goals{Ka.Question.names(q)}, Ka.question_asks(q, ks, ns, hq, hl)) : Found(V.Ask.say(_, i, V.Names.of(ns), bad, whole, t, more, turns, room))
      ask_if(V.Known.all(Ka.Question.names(q), V.Tried.parts(t), V.Tried.ones(t)), i, V.Names.of(ns), bad, whole, t, more, turns, room, Ka.Question.names(q), ks, h, {==}, tt)
