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
import ./ones_kept.bend as Oq
import ./users_some.bend as Us
import ../../../Eval/impl.bend as Ev
import ./part_known.bend as Pk
import ./solver_names.bend as Ns
import ../../../Compiler/Names/proof.bend as Np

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
    case V.Tried{+w, x, +ps, os, fs, _, _}:
      Bool.and(Bool.or(V.Known.all(js, ps, os), V.Fails.clear(fs, js, V.Names.part(js, x))), Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, w), ks), ks))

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

# a question with its names in parts is known
def known_has(b: Bool, js: R.Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, -c: Bool, eb: {V.Parts.all(js, ps) == b : Bool}, h: {Bool.or(b, c) == True{} : Bool}) -> {Bool.or(V.Known.all(js, ps, os), c) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, V.Known.all(js, ps, os), True{}, Ok.parts_known(js, ps, os, eb)) : {Bool.or(_, c) == True{} : Bool}
      {==}
    case False{}:
      Ok.or_right(V.Known.all(js, ps, os), c, h)

# The 1s of the core that stay
# ----------------------------

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# the walk of the users from the changed def ends
type GoneSome<-x0: Sh.Shelf, -n: R.Name()> is Data:
  GoneSome{g: Nm.Trie<Bool>, e: {Sh.Shelf.gone(Sh.Shelf.users(x0), n) == Some{g} : Maybe<&2, Nm.Trie<Bool>>}}

def gone_of(-x0: Sh.Shelf, -n: R.Name(), h: Us.Is.Some<Sh.Shelf.gone(Sh.Shelf.users(x0), n)>) -> GoneSome<x0, n>:
  match h:
    case Us.Is.Some{g, e}:
      GoneSome{g, e}

# the walk of the users ends (users_some.bend)
def gone_some(+i: D.Instance, +w: World(), +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +n: R.Name()) -> GoneSome<x0, n>:
  gone_of(x0, n, Us.gone_some(x0, n))

def small_stands(same: Bool, -s: Nm.Trie<Bool>, -shown: R.Names(), -gone: Maybe<&2, Nm.Trie<Bool>>) -> Is(O.One.stands(O.One.small(same, True{}, s, shown, True{}, gone))):
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

def change_has(v: Maybe<&2, O.One>, +n: R.Name(), +typed: Bool, -gone: Maybe<&2, Nm.Trie<Bool>>, h: Is(O.One.stands(v))) -> Is(O.One.stands(O.One.change(v, n, typed, True{}, gone))):
  match v:
    case Some{O.One.kept{}}:
      {==}
    case Some{O.One{+s, shown, True{}}}:
      small_stands(O.Small.stays(Nm.Trie.get(Bool, n, s), typed), s, shown, gone)
    case Some{O.One{+s, +shown, False{}}}:
      K.ff(Is(O.One.stands(O.One.change(Some{O.One{s, shown, False{}}}, n, typed, True{}, gone))), h)
    case None{}:
      K.ff(Is(False{}), h)

def node_same(b: Bool, -j: R.Name(), -k: R.Name(), h: {Nm.Same.if(b, j, k) == True{} : Bool}) -> {Nm.Name.same(j, k) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.ff({Nm.Name.same(j, k) == True{} : Bool}, h)

def change_step(has: Bool, zero: Bool, +i: U32, +j: R.Name(), +v: Maybe<&2, O.One>, -lo: Unit -> Maybe<&2, O.One>, -hi: Unit -> Maybe<&2, O.One>, -lo2: Unit -> Maybe<&2, O.One>, -hi2: Unit -> Maybe<&2, O.One>,
  +n: R.Name(), +typed: Bool, +gone: Maybe<&2, Nm.Trie<Bool>>, +h: U32, +k: R.Name(), eh: {Nm.Node.has(i, j, h, k) == has : Bool}, hf: Is(O.Kept.far(gone, k)),
  l: Is(O.One.stands(lo(Unit{}))) -> Is(O.One.stands(lo2(Unit{}))), r: Is(O.One.stands(hi(Unit{}))) -> Is(O.One.stands(hi2(Unit{}))), x: Is(O.One.stands(Nm.Find.if(O.One, has, zero, v, lo, hi)))) ->
  Is(O.One.stands(Nm.Find.if(O.One, has, zero, O.One.change(v, n, typed, O.Kept.far(gone, j), gone), lo2, hi2))):
  match has zero:
    case True{} _:
      +ej = Np.same.eq(j, k, node_same(U32.is_eq(i, h), j, k, eh))
      %Equal.sym(R.Name(), j, k, ej) : Is(O.One.stands(O.One.change(v, n, typed, O.Kept.far(gone, _), gone)))
      %Equal.sym(Bool, O.Kept.far(gone, k), True{}, hf) : Is(O.One.stands(O.One.change(v, n, typed, _, gone)))
      change_has(v, n, typed, gone, x)
    case False{} True{}:
      l(x)
    case False{} False{}:
      r(x)

def change_find(ones: Nm.Trie<O.One>, +n: R.Name(), +typed: Bool, +gone: Maybe<&2, Nm.Trie<Bool>>, +b: U32, +h: U32, +k: R.Name(), +hf: Is(O.Kept.far(gone, k)), x: Is(O.One.stands(Nm.Trie.find(O.One, ones, b, h, k)))) ->
  Is(O.One.stands(Nm.Trie.find(O.One, O.Ones.change(ones, n, typed, gone), b, h, k))):
  match ones:
    case Nm.Trie.empty{}:
      x
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      change_step(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, v, u => Nm.Trie.find(O.One, lo, U32.shr(b), h, k), u => Nm.Trie.find(O.One, hi, U32.shr(b), h, k),
        u => Nm.Trie.find(O.One, O.Ones.change(lo, n, typed, gone), U32.shr(b), h, k), u => Nm.Trie.find(O.One, O.Ones.change(hi, n, typed, gone), U32.shr(b), h, k), n, typed, gone, h, k, {==}, hf,
        y => change_find(lo, n, typed, gone, U32.shr(b), h, k, hf, y), y => change_find(hi, n, typed, gone, U32.shr(b), h, k, hf, y), x)

# a 1 of the core that stays of a def far from the change stays
def has_change(+ones: Nm.Trie<O.One>, +n: R.Name(), +typed: Bool, +gone: Maybe<&2, Nm.Trie<Bool>>, +k: R.Name(), +hf: Is(O.Kept.far(gone, k)), h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(O.Ones.change(ones, n, typed, gone), k)):
  Np.to.get(O.One, m => Is(O.One.stands(m)), k, O.Ones.change(ones, n, typed, gone),
    change_find(ones, n, typed, gone, Nm.Name.hash(k), Nm.Name.hash(k), k, hf, Np.to.find(O.One, m => Is(O.One.stands(m)), k, ones, h)))

def has_set_if(b: Bool, +ones: Nm.Trie<O.One>, +j: R.Name(), +k: R.Name(), +v: Maybe<&2, O.One>, +eb: {Sd.Name.is_eq(k, j) == b : Bool}, hv: Is(O.Ones.has(ones, j)) -> Is(O.One.stands(v)), h: Is(O.Ones.has(ones, k))) ->
  Is(O.Ones.has(Nm.Trie.set(O.One, j, v, ones), k)):
  match b:
    case True{}:
      +e : {k == j : R.Name()} = Np.name.eq(k, j, eb)
      %Equal.sym(R.Name(), k, j, e) : Is(O.One.stands(Nm.Trie.get(O.One, _, Nm.Trie.set(O.One, j, v, ones))))
      %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, j, Nm.Trie.set(O.One, j, v, ones)), v, Np.get.same(O.One, j, v, ones)) : Is(O.One.stands(_))
      hv((%e : Is(O.Ones.has(ones, _)); h))
    case False{}:
      %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, k, Nm.Trie.set(O.One, j, v, ones)), Nm.Trie.get(O.One, k, ones), Np.get.other(O.One, k, j, v, ones, eb)) : Is(O.One.stands(_))
      h

# a 1 that stands stays when the trie gets a new value at j that stands whenever the old one did
def has_set(+ones: Nm.Trie<O.One>, +j: R.Name(), +k: R.Name(), +v: Maybe<&2, O.One>, hv: Is(O.Ones.has(ones, j)) -> Is(O.One.stands(v)), h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(Nm.Trie.set(O.One, j, v, ones), k)):
  has_set_if(Sd.Name.is_eq(k, j), ones, j, k, v, {==}, hv, h)

def more_if(m: Maybe<&2, O.One>, +ones: Nm.Trie<O.One>, +j: R.Name(), +ks: R.Names(), +k: R.Name(), em: {Nm.Trie.get(O.One, j, ones) == m : Maybe<&2, O.One>}, h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(O.Ones.more.if(m, j, ks, ones), k)):
  match m:
    case Some{O.One{+s, +shown, +stands}}:
      has_set(ones, j, k, Some{O.One{s, List.append(&2, R.Name(), ks, shown), stands}}, y => (%em : Is(O.One.stands(_)); y), h)
    case Some{O.One.kept{}}:
      h
    case None{}:
      h

def has_more(+ones: Nm.Trie<O.One>, +j: R.Name(), +ks: R.Names(), +k: R.Name(), h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(O.Ones.more(ones, j, ks), k)):
  more_if(Nm.Trie.get(O.One, j, ones), ones, j, ks, k, {==}, h)

def Old(+i: D.Instance, +w: World(), +c: Sl.Change) -> Maybe<&2, Bk.Def>:
  E.Def.kept(Ev.Book.get(D.Instance.fill(i, w), Sl.Change.name(c)))

# the ones after the change
def Ones2(+i: D.Instance, +w: World(), +c: Sl.Change, +names: Nm.Trie<Bool>, +ones: Nm.Trie<O.One>, +gone: Maybe<&2, Nm.Trie<Bool>>) -> Nm.Trie<O.One>:
  +n = Sl.Change.name(c)
  O.Ones.more(O.Ones.change(ones, n, E.Change.is_typed(Nm.Trie.get(Bool, n, names), c, Old(i, w, c)), gone), n, E.Change.refs(c, Old(i, w, c)))

def Parts2(+i: D.Instance, +w: World(), +c: Sl.Change, +kp: Bool, +parts: List<&2, V.Part>, +fs: List<&2, V.Failed>, +gone: Maybe<&2, Nm.Trie<Bool>>) -> List<&2, V.Part>:
  +f = D.Instance.fill(i, w)
  E.Parts.out(gone, E.Fails.parts(E.Fails.gone(fs, gone, kp), f, parts), f, Sl.Change.name(c))

def After.at(+i: D.Instance, +w: World(), +c: Sl.Change, +kp: Bool, +names: Nm.Trie<Bool>, +x0: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fs: List<&2, V.Failed>, +gone: Maybe<&2, Nm.Trie<Bool>>, +js: R.Names(), +ks: R.Names()) -> Bool:
  Holds.at(E.Tried.with(Fl.Next(i, w, c), El.Shelf2(i, w, c, x0, names), Parts2(i, w, c, kp, parts, fs, gone), Ones2(i, w, c, names, ones, gone), E.Fails.kept(fs, gone, kp)), Sl.Instance.change(i, c), js, ks)

# a name of js that was in a part is in one after the change
def part_one(+i: D.Instance, +w: World(), +c: Sl.Change, +kp: Bool, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +el: Fl.Fits(Sl.Instance.open(i), w), +parts: List<&2, V.Part>, +ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p)),
  +fs: List<&2, V.Failed>, +ok2: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x0, f)), +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks),
  +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool}, +g: Nm.Trie<Bool>, +eg: {Gone(x0, c) == Some{g} : Maybe<&2, Nm.Trie<Bool>>}, +k: R.Name(), +hk: Is(Th.Names.has(ks, k)), +hkf: Is(Th.Names.has(Sl.Defs.names(D.Instance.fill(i, w)), k)),
  p: Is(V.Parts.has(parts, k))) -> Is(V.Parts.has(Parts2(i, w, c, kp, parts, fs, Some{g}), k)):
  +f = D.Instance.fill(i, w)
  +P2 = Parts2(i, w, c, kp, parts, fs, Some{g})
  +W2 = Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks)
  +went = E.Fails.went(fs, g, kp)
  K.and.l(V.Parts.has(P2, k), True{}, Ok.or_case(V.Parts.all([k], P2), False{}, Is(V.Parts.all([k], P2)), K.and.l(Bool.or(V.Parts.all([k], P2), False{}), W2,
    by_parts(i, w, c, x0, ex0, parts, ps, went, Ek.went_ok(fs, g, kp, q => Sp.Failed.Ok(i, w, x0, q), ok2), [k], K.and.i(Th.Names.has(Sl.Defs.names(f), k), True{}, hkf, {==}),
      Ns.or.l(V.Parts.all([k], parts), V.Fails.clear(went, [k], V.Names.part([k], x0)), K.and.i(V.Parts.has(parts, k), True{}, p, {==})), Some{g}, eg, ks, hc, hn, K.and.i(Th.Names.has(ks, k), True{}, hk, {==}), el, False{})),
    y => y, y => K.ff(Is(V.Parts.all([k], P2)), y)))

# a name of the closed ks, apart from what goes, that had a 1 of the core that stays has it after the change
def one_one(+i: D.Instance, +w: World(), +c: Sl.Change, +names: Nm.Trie<Bool>, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +ones: Nm.Trie<O.One>, +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks),
  +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool}, +g: Nm.Trie<Bool>, +eg: {Gone(x0, c) == Some{g} : Maybe<&2, Nm.Trie<Bool>>}, +k: R.Name(), +hk: Is(Th.Names.has(ks, k)), o: Is(O.Ones.has(ones, k))) ->
  Is(O.Ones.has(Ones2(i, w, c, names, ones, Some{g}), k)):
  +f = D.Instance.fill(i, w)
  +n = Sl.Change.name(c)
  +x = Sh.Shelf.users(x0)
  +ex : Sp.Shelf.For<x, f> = Sp.For.users{x0, ex0, {==}}
  +ap = Eu.apart(x, f, ex, ks, hc, n, hn, g, Eu.walk(x, n, g, eg))
  +far : Is(O.Kept.far(Some{g}, k)) = (%Equal.sym(Bool, Y.Marks.has(k, g), False{}, R.every_has(ks, k, z => {Y.Marks.has(z, g) == False{} : Bool}, ap, hk)) : Is(Bool.not(_)); {==})
  +typed = E.Change.is_typed(Nm.Trie.get(Bool, n, names), c, Old(i, w, c))
  has_more(O.Ones.change(ones, n, typed, Some{g}), n, E.Change.refs(c, Old(i, w, c)), k, has_change(ones, n, typed, Some{g}, k, far, o))

# each name of js that is in a part or has a 1 of the core that stays, is so after the change
def known_map(js: R.Names(), +i: D.Instance, +w: World(), +c: Sl.Change, +kp: Bool, +names: Nm.Trie<Bool>, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +el: Fl.Fits(Sl.Instance.open(i), w),
  +parts: List<&2, V.Part>, +ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p)), +ones: Nm.Trie<O.One>, +fs: List<&2, V.Failed>, +ok2: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x0, f)),
  +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks), +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool}, +g: Nm.Trie<Bool>, +eg: {Gone(x0, c) == Some{g} : Maybe<&2, Nm.Trie<Bool>>},
  +hj: Is(Th.Names.within(js, ks)), +hb: Is(Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w)))), +h: Is(V.Known.all(js, parts, ones))) ->
  Is(V.Known.all(js, Parts2(i, w, c, kp, parts, fs, Some{g}), Ones2(i, w, c, names, ones, Some{g}))):
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +P2 = Parts2(i, w, c, kp, parts, fs, Some{g})
      +O2 = Ones2(i, w, c, names, ones, Some{g})
      +nf = Sl.Defs.names(D.Instance.fill(i, w))
      +hk = K.and.l(Th.Names.has(ks, k), Th.Names.within(rest, ks), hj)
      +hkf = K.and.l(Th.Names.has(nf, k), Th.Names.within(rest, nf), hb)
      +a = K.and.l(Bool.or(V.Parts.has(parts, k), O.Ones.has(ones, k)), V.Known.all(rest, parts, ones), h)
      K.and.i(Bool.or(V.Parts.has(P2, k), O.Ones.has(O2, k)), V.Known.all(rest, P2, O2),
        Ok.or_case(V.Parts.has(parts, k), O.Ones.has(ones, k), Is(Bool.or(V.Parts.has(P2, k), O.Ones.has(O2, k))), a,
          p => Ns.or.l(V.Parts.has(P2, k), O.Ones.has(O2, k), part_one(i, w, c, kp, x0, ex0, el, parts, ps, fs, ok2, ks, hc, hn, g, eg, k, hk, hkf, p)),
          o => Ns.or.r(V.Parts.has(P2, k), O.Ones.has(O2, k), one_one(i, w, c, names, x0, ex0, ones, ks, hc, hn, g, eg, k, hk, o))),
        known_map(rest, i, w, c, kp, names, x0, ex0, el, parts, ps, ones, fs, ok2, ks, hc, hn, g, eg, K.and.r(Th.Names.has(ks, k), Th.Names.within(rest, ks), hj),
          K.and.r(Th.Names.has(nf, k), Th.Names.within(rest, nf), hb), K.and.r(Bool.or(V.Parts.has(parts, k), O.Ones.has(ones, k)), V.Known.all(rest, parts, ones), h)))

def known_case(v: Bool, +i: D.Instance, +w: World(), +c: Sl.Change, +kp: Bool, +names: Nm.Trie<Bool>, +en: {names == Hi.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>,
  +el: Fl.Fits(Sl.Instance.open(i), w), +parts: List<&2, V.Part>, +ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p)), +ones: Nm.Trie<O.One>, +fs: List<&2, V.Failed>, +ok2: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x0, f)),
  +js: R.Names(), +hb2: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool}, +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks), +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool},
  +hj: {Th.Names.within(js, ks) == True{} : Bool}, +g: Nm.Trie<Bool>, +eg: {Gone(x0, c) == Some{g} : Maybe<&2, Nm.Trie<Bool>>},
  ev: {Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x0))) == v : Bool}, ah: Is(Bool.or(V.Known.all(js, parts, ones), V.Fails.clear(fs, js, V.Names.part(js, x0))))) ->
  Is(After.at(i, w, c, kp, names, x0, parts, ones, fs, Some{g}, js, ks)):
  match v:
    case True{}:
      +P2 = Parts2(i, w, c, kp, parts, fs, Some{g})
      +O2 = Ones2(i, w, c, names, ones, Some{g})
      +C2 = V.Fails.clear(E.Fails.kept(fs, Some{g}, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))
      +W2 = Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks)
      +r = holds_after(Some{g}, i, w, c, kp, names, en, x0, ex0, el, parts, ps, fs, ok2, js, hb2, ks, hc, hn, hj, eg, ev)
      K.and.i(Bool.or(V.Known.all(js, P2, O2), C2), W2, known_has(V.Parts.all(js, P2), js, P2, O2, C2, {==}, K.and.l(Bool.or(V.Parts.all(js, P2), C2), W2, r)), K.and.r(Bool.or(V.Parts.all(js, P2), C2), W2, r))
    case False{}:
      +f = D.Instance.fill(i, w)
      +P2 = Parts2(i, w, c, kp, parts, fs, Some{g})
      +O2 = Ones2(i, w, c, names, ones, Some{g})
      +C2 = V.Fails.clear(E.Fails.kept(fs, Some{g}, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))
      +W2 = Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks)
      +c0 = Hi.or_no_r(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x0)), ev)
      +known = Ok.or_case(V.Known.all(js, parts, ones), V.Fails.clear(fs, js, V.Names.part(js, x0)), Is(V.Known.all(js, parts, ones)), ah, y => y,
        y => K.ft(Is(V.Known.all(js, parts, ones)), Equal.trans(Bool, True{}, V.Fails.clear(fs, js, V.Names.part(js, x0)), False{}, Equal.sym(Bool, V.Fails.clear(fs, js, V.Names.part(js, x0)), True{}, y), c0)))
      +hc2 : Is(W2) = (%Equal.sym(Defs(), D.Defs.keep(El.BookAt(i, w, c), ks), D.Defs.keep(f, ks), Fl.change_keep(i, w, c, ks, hn, el)) : {Sl.Defs.within(_, ks) == True{} : Bool}; hc)
      K.and.i(Bool.or(V.Known.all(js, P2, O2), C2), W2, Ns.or.l(V.Known.all(js, P2, O2), C2, known_map(js, i, w, c, kp, names, x0, ex0, el, parts, ps, ones, fs, ok2, ks, hc, hn, g, eg, hj, hb2, known)), hc2)

def gone_case(+i: D.Instance, +w: World(), +c: Sl.Change, +kp: Bool, +names: Nm.Trie<Bool>, +en: {names == Hi.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>,
  +el: Fl.Fits(Sl.Instance.open(i), w), +parts: List<&2, V.Part>, +ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p)), +ones: Nm.Trie<O.One>, +fs: List<&2, V.Failed>, +ok2: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x0, f)),
  +js: R.Names(), +hb2: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool}, +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks), +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool},
  +hj: {Th.Names.within(js, ks) == True{} : Bool}, gs: GoneSome<x0, Sl.Change.name(c)>, ah: Is(Bool.or(V.Known.all(js, parts, ones), V.Fails.clear(fs, js, V.Names.part(js, x0))))) ->
  Is(After.at(i, w, c, kp, names, x0, parts, ones, fs, Gone(x0, c), js, ks)):
  match gs:
    case GoneSome{+g, +eg}:
      %Equal.sym(Maybe<&2, Nm.Trie<Bool>>, Gone(x0, c), Some{g}, eg) : Is(After.at(i, w, c, kp, names, x0, parts, ones, fs, _, js, ks))
      known_case(Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x0))), i, w, c, kp, names, en, x0, ex0, el, parts, ps, ones, fs, ok2, js, hb2, ks, hc, hn, hj, g, eg, {==}, ah)

def world_step(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +en: {names == Hi.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}, +c: Sl.Change, +kp: Bool, +js: R.Names(), +ks: R.Names(), +hj: {Th.Names.within(js, ks) == True{} : Bool}, hb: {Th.Names.within(js, Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool}, +hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool}, ok: Sp.Tried.Ok(i, t), +h: {Holds.at(t, i, js, ks) == True{} : Bool}) ->
  {Holds.at(E.Tried.change(t, i, Sl.Instance.change(i, c), names, c, kp), Sl.Instance.change(i, c), js, ks) == True{} : Bool}:
  match t ok:
    case V.Tried{+w, +x0, +parts, +ones, +fs, _, _} Sp.Tried.Of{+el, +ex0, +ps, _, +ok2, _, _}:
      +f = D.Instance.fill(i, w)
      +x = Sh.Shelf.users(x0)
      +ex : Sp.Shelf.For<x, f> = Sp.For.users{x0, ex0, {==}}
      +n = Sl.Change.name(c)
      +hc = K.and.r(Bool.or(V.Known.all(js, parts, ones), V.Fails.clear(fs, js, V.Names.part(js, x0))), Sl.Defs.within(D.Defs.keep(f, ks), ks), h)
      +hb2 : {Th.Names.within(js, Sl.Defs.names(f)) == True{} : Bool} = (%Equal.sym(R.Names(), Sl.Defs.names(f), Sl.Defs.names(Sl.Instance.book(i)), Fk.names_filled(i, w)) : {Th.Names.within(js, _) == True{} : Bool}; hb)
      +ah = K.and.l(Bool.or(V.Known.all(js, parts, ones), V.Fails.clear(fs, js, V.Names.part(js, x0))), Sl.Defs.within(D.Defs.keep(f, ks), ks), h)
      %Equal.sym(V.Tried, E.Tried.change(V.Tried{w, x0, parts, ones, fs, Nil{}, Nm.Trie.empty{}}, i, Sl.Instance.change(i, c), names, c, kp), El.Changed(i, w, x0, parts, ones, fs, names, c, kp), El.changed_is(i, w, x0, parts, ones, fs, names, c, kp, en, ex)) :
        {Holds.at(_, Sl.Instance.change(i, c), js, ks) == True{} : Bool}
      %Equal.sym(Defs(), Sh.Shelf.defs(x), f, Sf.defs(x, f, ex)) :
        {Holds.at(E.Tried.with(Fl.Next(i, w, c), El.Shelf2(i, w, c, x0, names), E.Parts.out(Sh.Shelf.gone(x, n), E.Fails.parts(E.Fails.gone(fs, Sh.Shelf.gone(x, n), kp), _, parts), _, n), Ones2(i, w, c, names, ones, Sh.Shelf.gone(x, n)), E.Fails.kept(fs, Sh.Shelf.gone(x, n), kp)), Sl.Instance.change(i, c), js, ks) == True{} : Bool}
      gone_case(i, w, c, kp, names, en, x0, ex0, el, parts, ps, ones, fs, ok2, js, hb2, ks, hc, hn, hj, gone_some(i, w, x0, ex0, n), ah)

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

def tried_has(t: V.Tried, +i: D.Instance, +js: R.Names(), +ks: R.Names(), h: {Holds.at(t, i, js, ks) == True{} : Bool}) -> {V.Tried.has(t, js) == True{} : Bool}:
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, _, _}:
      K.and.l(Bool.or(V.Known.all(js, ps, os), V.Fails.clear(fs, js, V.Names.part(js, x))), Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, w), ks), ks), h)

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
