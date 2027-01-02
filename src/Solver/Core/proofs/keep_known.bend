import Base
import ./ones_known.bend as Ok
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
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
import ./users_some.bend as Us
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/split.bend as By
import ./eval_u32.bend as Eva
import ../../../Shared/proofs/bools.bend as Bo
import ./solver_part.bend as Sol
import ../../../Theory/proofs/part_book.bend as Par
import ./terms.bend as Te
import ./solver_names.bend as Ns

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
    case Con{_, +rest} Sp.And{Sp.And{m, _}, b}:
      Sp.And{m, marks_of(rest, i, w, b)}

# js are proven in the world of t, and ks is closed there
def Holds.at(t: V.Tried, +i: D.Instance, +js: R.Names(), +ks: R.Names()) -> Bool:
  match t:
    case V.Tried{+w, x, +ps, os, fs, _, _}:
      Bool.and(Bool.or(V.Known.all(js, ps, os), V.Fails.clear(fs, js, V.Names.part(js, x))), Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, w), ks), ks))

def after2(b: Bool, a: Bool, +j: D.Instance, +w: World(), +ks: R.Names(), hb: K.Yes(b), hc: K.Yes(Sl.Defs.within(Te.keep.fill(j, w, ks), ks))) ->
  K.Yes(Bool.and(Bool.or(a, b), Sl.Defs.within(Te.keep.fill(j, w, ks), ks))):
  match b:
    case True{}:
      %Equal.sym(Bool, Bool.or(a, b), b, K.or.t(a)) : {Bool.and(_, Sl.Defs.within(Te.keep.fill(j, w, ks), ks)) == b : Bool}
      hc
    case False{}:
      K.ff(K.Yes(Bool.and(Bool.or(a, b), Sl.Defs.within(Te.keep.fill(j, w, ks), ks))), hb)

# the names js, in the closed names ks that do not meet what goes, do not meet it
def meet_apart(js: R.Names(), +ks: R.Names(), +g: Nm.Trie<Bool>, +a: R.Apart(ks, g), +h: K.Yes(Th.Names.within(js, ks))) -> K.No(Y.Names.meet(js, g)):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Y.Marks.has(j, g), False{}, R.every_has(ks, j, k => K.No(Y.Marks.has(k, g)), a, K.and.l(Th.Names.has(ks, j), Th.Names.within(rest, ks), h))) :
        K.No(Bool.or(_, Y.Names.meet(rest, g)))
      meet_apart(rest, ks, g, a, K.and.r(Th.Names.has(ks, j), Th.Names.within(rest, ks), h))

# what the runs that go leave as parts holds the names after the change
def by_parts(+i: D.Instance, +w: World(), +c: Sl.Change, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +parts: List<&2, V.Part>, +ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p)),
  +went: List<&2, V.Failed>, +okw: Sp.Every(V.Failed, went, f => Sp.Failed.Ok(i, w, x0, f)), +js: R.Names(), +hb2: K.Yes(Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w)))),
  hw: K.Yes(Bool.or(V.Parts.all(js, parts), Te.clear.part(went, js, x0))), +m: Maybe<&2, Nm.Trie<Bool>>, +em: {Te.gone.users(x0, c) == m : Maybe<&2, Nm.Trie<Bool>>},
  +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks), +hn: K.No(Th.Names.has(ks, Sl.Change.name(c))), +hj: K.Yes(Th.Names.within(js, ks)), +el: Fl.Fits.open(i, w), +b: Bool) ->
  K.Yes(Bool.and(Bool.or(V.Parts.all(js, E.Parts.out(m, E.Fails.parts(went, D.Instance.fill(i, w), parts), D.Instance.fill(i, w), Sl.Change.name(c))), b), Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks))):
  +t2 = D.Instance.fill(i, w)
  -t1 = Sl.Defs.within(D.Defs.keep(D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c)), ks), ks)
  +f = t2
  +x = Sh.Shelf.users(x0)
  +ex : Sp.Shelf.For<x, f> = Sp.For.users{x0, ex0, {==}}
  +n = Sl.Change.name(c)
  +hp = By.bool.of(V.Parts.all(js, parts), b => @h2: K.Yes(Bool.or(b, V.Fails.clear(went, js, V.Part.of(Sol.C(x0, js))))) -> K.Yes(V.Parts.all(js, E.Fails.parts(went, t2, parts))), eb => h2 => Fk.all_old(js, went, t2, parts, eb), eb => h2 => Fk.all_new(js, i, w, x0, ex0, went, parts, js, Par.within_self(js), hb2, okw, h2))((%Sol.part_is(x0, t2, ex0, js) : K.Yes(Bool.or(V.Parts.all(js, parts), V.Fails.clear(went, js, _))); hw))
  +ps2 = E.Fails.parts(went, f, parts)
  +hs = Kp.all_out(m, js, ps2, f, n, x, ex, em, ks, hc, hn, hj, marks_of(ps2, i, w, Fa.fails_parts(went, parts, i, w, x0, ex0, okw, ps)), hp)
  By.bool(V.Parts.all(js, E.Parts.out(m, ps2, f, n)), a => @ha: K.Yes(a) -> K.Yes(Bool.and(Bool.or(a, b), t1)), ha => (%Equal.sym(Defs(), D.Defs.keep(El.BookAt(i, w, c), ks), D.Defs.keep(f, ks), Fl.change_keep(i, w, c, ks, hn, el)) : K.Yes(Sl.Defs.within(_, ks)); hc), ha => K.ff(K.Yes(Bool.and(b, t1)), ha))(hs)

def Gone(+x0: Sh.Shelf, +c: Sl.Change) -> Maybe<&2, Nm.Trie<Bool>>:
  Te.gone.users(x0, c)

# The 1s of the core that stay
# ----------------------------

# the walk of the users from the changed def ends
type GoneSome<-x0: Sh.Shelf, -n: R.Name()> is Data:
  GoneSome{g: Nm.Trie<Bool>, e: {Sh.Shelf.gone(Sh.Shelf.users(x0), n) == Some{g} : Maybe<&2, Nm.Trie<Bool>>}}

def change_has(v: Maybe<&2, O.One>, +n: R.Name(), +typed: Bool, -gone: Maybe<&2, Nm.Trie<Bool>>, h: K.Yes(O.One.stands(v))) -> K.Yes(O.One.stands(O.One.change(v, n, typed, True{}, gone))):
  match v:
    case Some{O.One.kept{}}:
      {==}
    case Some{O.One{+s, shown, True{}}}:
      By.bool(O.Small.stays(Nm.Trie.get(Bool, n, s), typed), same => K.Yes(O.One.stands(O.One.small(same, True{}, s, shown, True{}, gone))), {==}, {==})
    case Some{O.One{_, _, False{}}}:
      K.ff(K.Yes(O.One.stands(O.One.change(v, n, typed, True{}, gone))), h)
    case None{}:
      K.ff(K.Yes(False{}), h)

def change_find(ones: Nm.Trie<O.One>, +n: R.Name(), +typed: Bool, +gone: Maybe<&2, Nm.Trie<Bool>>, +b: U32, +h: U32, +k: R.Name(), +hf: K.Yes(O.Kept.far(gone, k)), x: K.Yes(O.One.stands(Nm.Trie.find(O.One, ones, b, h, k)))) ->
  K.Yes(O.One.stands(Nm.Trie.find(O.One, O.Ones.change(ones, n, typed, gone), b, h, k))):
  match ones:
    case Nm.Trie.empty{}:
      x
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      {\{True: _ => eh2 => x2 => (+ej = Np.same.eq(j, k, By.bool(U32.is_eq(i, h), b2 => @h2: K.Yes(Nm.Same.if(b2, j, k)) -> K.Yes(Nm.Name.same(j, k)), h2 => h2, h2 => K.ff(K.Yes(Nm.Name.same(j, k)), h2))(eh2)); %Equal.sym(R.Name(), j, k, ej) : K.Yes(O.One.stands(O.One.change(v, n, typed, O.Kept.far(gone, _), gone))); %Equal.sym(Bool, O.Kept.far(gone, k), True{}, hf) : K.Yes(O.One.stands(O.One.change(v, n, typed, _, gone))); change_has(v, n, typed, gone, x2)); \{False: \{True: eh2 => x2 => change_find(lo, n, typed, gone, U32.shr(b), h, k, hf, x2); \{False: eh2 => x2 => change_find(hi, n, typed, gone, U32.shr(b), h, k, hf, x2); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @eh2: {Nm.Node.has(i, j, h, k) == has2 : Bool} -> @x2: K.Yes(O.One.stands(Nm.Find.if(O.One, has2, zero2, v, u => Nm.Trie.find(O.One, lo, U32.shr(b), h, k), u => Nm.Trie.find(O.One, hi, U32.shr(b), h, k)))) -> K.Yes(O.One.stands(Nm.Find.if(O.One, has2, zero2, O.One.change(v, n, typed, O.Kept.far(gone, j), gone), u => Nm.Trie.find(O.One, O.Ones.change(lo, n, typed, gone), U32.shr(b), h, k), u => Nm.Trie.find(O.One, O.Ones.change(hi, n, typed, gone), U32.shr(b), h, k))))}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), {==}, x)

def has_more(+ones: Nm.Trie<O.One>, +j: R.Name(), +ks: R.Names(), +k: R.Name(), +h: K.Yes(O.Ones.has(ones, k))) -> K.Yes(O.Ones.has(O.Ones.more(ones, j, ks), k)):
  {\{Some: \{O.One: +s => +shown => +stands => em2 => (+t1: O.One = O.One{s, List.append(&2, R.Name(), ks, shown), stands}; -t2 = Nm.Trie.set(O.One, j, Some{t1}, ones); By.bool.of(Sd.Name.is_eq(k, j), b => K.Yes(O.Ones.has(t2, k)), +eb => (+e : {k == j : R.Name()} = Np.name.eq(k, j, eb); %Equal.sym(R.Name(), k, j, e) : K.Yes(O.One.stands(Nm.Trie.get(O.One, _, t2))); %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, j, t2), Some{t1}, Np.get.same(O.One, j, Some{t1}, ones)) : K.Yes(O.One.stands(_)); (%em2 : K.Yes(O.One.stands(_)); (%e : K.Yes(O.Ones.has(ones, _)); h))), eb => (%Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, k, t2), Nm.Trie.get(O.One, k, ones), Np.get.other(O.One, k, j, Some{t1}, ones, eb)) : K.Yes(O.One.stands(_)); h))); \{O.One.kept: em2 => h; \{}}}; \{None: em2 => h; \{}}} : @m2: Maybe<&2, O.One> -> @em2: {Nm.Trie.get(O.One, j, ones) == m2 : Maybe<&2, O.One>} -> K.Yes(O.Ones.has(O.Ones.more.if(m2, j, ks, ones), k))}(Nm.Trie.get(O.One, j, ones), {==})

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

# each name of js that is in a part or has a 1 of the core that stays, is so after the change
def known_map(js: R.Names(), +i: D.Instance, +w: World(), +c: Sl.Change, +kp: Bool, +names: Nm.Trie<Bool>, +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +el: Fl.Fits.open(i, w),
  +parts: List<&2, V.Part>, +ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p)), +ones: Nm.Trie<O.One>, +fs: List<&2, V.Failed>, +ok2: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x0, f)),
  +ks: R.Names(), +hc: St.Closed(D.Instance.fill(i, w), ks), +hn: K.No(Th.Names.has(ks, Sl.Change.name(c))), +g: Nm.Trie<Bool>, +eg: {Gone(x0, c) == Some{g} : Maybe<&2, Nm.Trie<Bool>>},
  +hj: K.Yes(Th.Names.within(js, ks)), +hb: K.Yes(Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w)))), +h: K.Yes(V.Known.all(js, parts, ones))) ->
  K.Yes(V.Known.all(js, Parts2(i, w, c, kp, parts, fs, Some{g}), Ones2(i, w, c, names, ones, Some{g}))):
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +P2 = Parts2(i, w, c, kp, parts, fs, Some{g})
      +t2 = V.Parts.has(P2, k)
      +O2 = Ones2(i, w, c, names, ones, Some{g})
      -t3 = O.Ones.has(O2, k)
      +nf = Sl.Defs.names(D.Instance.fill(i, w))
      +hk = K.and.l(Th.Names.has(ks, k), Th.Names.within(rest, ks), hj)
      +hkf = K.and.l(Th.Names.has(nf, k), Th.Names.within(rest, nf), hb)
      +a = K.and.l(Te.or.has(parts, k, ones), V.Known.all(rest, parts, ones), h)
      K.and.i(Bool.or(t2, t3), V.Known.all(rest, P2, O2),
        Eva.or_of(V.Parts.has(parts, k), O.Ones.has(ones, k), K.Yes(Bool.or(t2, t3)), a,
          p => Bo.or.l(t2, t3, (+f2 = D.Instance.fill(i, w); +P2 = Parts2(i, w, c, kp, parts, fs, Some{g}); +t1 = V.Parts.all([k], P2); +W2 = Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks); +went = E.Fails.went(fs, g, kp); K.and.l(V.Parts.has(P2, k), True{}, Eva.or_of(t1, False{}, K.Yes(t1), K.and.l(Bool.or(t1, False{}), W2, by_parts(i, w, c, x0, ex0, parts, ps, went, Ek.went_ok(fs, g, kp, q => Sp.Failed.Ok(i, w, x0, q), ok2), [k], K.and.i(Te.has.names(f2, k), True{}, hkf, {==}), Bo.or.l(V.Parts.all([k], parts), V.Fails.clear(went, [k], V.Names.part([k], x0)), K.and.i(V.Parts.has(parts, k), True{}, p, {==})), Some{g}, eg, ks, hc, hn, K.and.i(Th.Names.has(ks, k), True{}, hk, {==}), el, False{})), y => y, y => K.ff(K.Yes(t1), y))))),
          o => Bo.or.r(t2, t3, (+f = D.Instance.fill(i, w); +n = Sl.Change.name(c); +x = Sh.Shelf.users(x0); +ex : Sp.Shelf.For<x, f> = Sp.For.users{x0, ex0, {==}}; +ap = Eu.apart(x, f, ex, ks, hc, n, hn, g, Eu.walk(x, n, g, eg)); +far : K.Yes(O.Kept.far(Some{g}, k)) = (%Equal.sym(Bool, Y.Marks.has(k, g), False{}, R.every_has(ks, k, z => K.No(Y.Marks.has(z, g)), ap, hk)) : K.Yes(Bool.not(_)); {==}); +typed = E.Change.is_typed(Nm.Trie.get(Bool, n, names), c, Old(i, w, c)); has_more(O.Ones.change(ones, n, typed, Some{g}), n, E.Change.refs(c, Old(i, w, c)), k, Np.to.get(O.One, m => K.Yes(O.One.stands(m)), k, O.Ones.change(ones, n, typed, Some{g}), change_find(ones, n, typed, Some{g}, Nm.Name.hash(k), Nm.Name.hash(k), k, far, Np.to.find(O.One, m => K.Yes(O.One.stands(m)), k, ones, o))))))),
        known_map(rest, i, w, c, kp, names, x0, ex0, el, parts, ps, ones, fs, ok2, ks, hc, hn, g, eg, K.and.r(Th.Names.has(ks, k), Th.Names.within(rest, ks), hj),
          K.and.r(Th.Names.has(nf, k), Th.Names.within(rest, nf), hb), K.and.r(Te.or.has(parts, k, ones), V.Known.all(rest, parts, ones), h)))

# All worlds
# ----------

def Holds(ts: List<&2, V.Tried>, +i: D.Instance, +js: R.Names(), +ks: R.Names()) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, rest}:
      Bool.or(Holds.at(t, i, js, ks), Holds(rest, i, js, ks))

def or_step(a: Bool, -b: Bool, +c: Bool, +d: Bool, ea: {a == a : Bool}, h: K.Yes(Bool.or(a, b)), one: K.Yes(a) -> K.Yes(c), two: K.Yes(b) -> K.Yes(d)) -> K.Yes(Bool.or(c, d)):
  match a:
    case True{}:
      %Equal.sym(Bool, c, a, one(h)) : {Bool.or(_, d) == a : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, d, True{}, two(h)) : K.Yes(Bool.or(c, _))
      K.or.t(c)

def gone_of(-x0: Sh.Shelf, -n: R.Name(), h: Us.Is.Some<Sh.Shelf.gone(Sh.Shelf.users(x0), n)>) -> GoneSome<x0, n>:
  match h:
    case Us.Is.Some{g, e}:
      GoneSome{g, e}

# the walk of the users ends (users_some.bend)
def gone_some(+i: D.Instance, +w: World(), +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +n: R.Name()) -> GoneSome<x0, n>:
  gone_of(x0, n, Us.gone_some(x0, n))

# The 1s of the core that stay
# ----------------------------

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# a question with its names in parts is known
def known_has(b: Bool, js: R.Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, -c: Bool, eb: {V.Parts.all(js, ps) == b : Bool}, h: {Bool.or(b, c) == True{} : Bool}) -> {Bool.or(V.Known.all(js, ps, os), c) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, V.Known.all(js, ps, os), b, Ok.parts_known(js, ps, os, eb)) : {Bool.or(_, c) == b : Bool}
      {==}
    case False{}:
      Ok.or_right(V.Known.all(js, ps, os), c, h)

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
        (%Equal.sym(Bool, V.Fails.clear(E.Fails.went(fs, g, kp), js, V.Names.part(js, x0)), cw, ecw) : {Bool.or(V.Parts.all(js, parts), _) == cw : Bool}; K.or.t(V.Parts.all(js, parts))),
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
        (%Equal.sym(Bool, V.Parts.all(js, parts), a0, ea0) : {Bool.or(_, V.Fails.clear(E.Fails.went(fs, g, kp), js, V.Names.part(js, x0))) == a0 : Bool}; {==}),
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
      by_parts(i, w, c, x0, ex0, parts, ps, fs, ok2, js, hb2, h0, m, em, ks, hc, hn, hj, el, V.Fails.clear(Nil{}, js, V.Names.part(js, El.Shelf2(i, w, c, x0, names))))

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
        y => K.ft(Is(V.Known.all(js, parts, ones)), Equal.trans(Bool, True{}, V.Fails.clear(fs, js, V.Names.part(js, x0)), v, Equal.sym(Bool, V.Fails.clear(fs, js, V.Names.part(js, x0)), True{}, y), c0)))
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
  Known{r: Sp.Represents(c, i), hb: K.Yes(Th.Names.within(js, Sl.Defs.names(Sl.Instance.book(i)))), h: K.Yes(Holds(Compiled.tried(c), i, js, ks))}

def changed(i: D.Instance, c: Sl.Change) -> Fl.Changed<Sl.Instance.book(i), Sl.Change.name(c), Te.book.change(i, c)>:
  match i c:
    case D.Instance{_, _} Sl.Change.put{Bk.Def{_, +T, +v, +o}, _}:
      Fl.Changed.put{T, v, o, {==}}
    case D.Instance{_, _} Sl.Change.before{Bk.Def{_, +T, +v, +o}, +at, _}:
      Fl.Changed.before{T, v, o, at, {==}}
    case D.Instance{_, _} Sl.Change.drop{_}:
      Fl.Changed.drop{{==}}

# one edit that is apart from ks
def known_step(+c: V.Compiled, +i: D.Instance, +x: Sl.Change, +js: R.Names(), +ks: R.Names(), +hj: K.Yes(Th.Names.within(js, ks)), +hn: K.No(Th.Names.has(ks, Sl.Change.name(x))), k: Known<c, i, js, ks>) -> Known<E.Edit.solver(c, x), Sl.Instance.change(i, x), js, ks>:
  match k:
    case Known{+r, +hb, h}:
      -t1 = Sl.Instance.change(i, x)
      Known{El.edited(c, i, x, r), Kp.all_named(js, Sl.Instance.book(i), Sl.Change.name(x), Te.book.change(i, x), changed(i, x), ks, hn, hj, hb), {\{V.Compiled: j => +names => +bad => _ => _ => +t => +more => _ => \{Sp.Compiled.Of: ei => +en => _ => _ => _ => _ => tt => ts => _ => h2 => (+m = Te.get.name(x, names); +x2 = E.Change.seen(m, x); %Equal.sym(D.Instance, j, i, ei) : K.Yes(Holds(Compiled.tried(E.Edit.with(_, E.Instance.change(m, _, x2), names, bad, t, more, x2)), t1, js, ks)); %Equal.sym(D.Instance, E.Instance.change(m, i, x2), Sl.Instance.change(i, x2), El.seen_is(i, x, names, en)) : K.Yes(Holds(Compiled.tried(E.Edit.with(i, _, names, bad, t, more, x2)), t1, js, ks)); %El.seen_same(m, i, x, (%en : {Nm.Trie.get(Bool, Sl.Change.name(x), _) == m : Maybe<&2, Bool>}; {==})) : K.Yes(Holds(Compiled.tried(E.Edit.with(i, Sl.Instance.change(i, x2), names, bad, t, more, x2)), _, js, ks)); worlds_step(Con{t, more}, i, names, en, x2, V.Instance.fits(i, names, bad), js, ks, hj, hb, (%Equal.sym(R.Name(), Sl.Change.name(x2), Sl.Change.name(x), El.seen_name(m, x)) : K.No(Th.Names.has(ks, _)); hn), Sp.And{tt, ts}, h2)); \{}}; \{}} : @c2: V.Compiled -> @r2: Sp.Represents(c2, i) -> @h2: K.Yes(Holds(Compiled.tried(c2), i, js, ks)) -> K.Yes(Holds(Compiled.tried(E.Edit.solver(c2, x)), t1, js, ks))}(c, r, h)}

# What is known is found
# ----------------------

def Found(y: V.Say) -> Data:
  {Sp.Say.verdict(y) == Contract.Verdict.Found{} : Contract.Verdict}

def say_if(b: Bool, +room: Bool, +w: World(), -rest: Unit -> V.Say, -G: Bool, h: K.Yes(Bool.or(b, G)), go: K.Yes(G) -> Found(rest(Unit{}))) -> Found(V.Say.if(b, room, w, rest)):
  match b:
    case True{}:
      {==}
    case False{}:
      go(h)

def tried_has(t: V.Tried, +i: D.Instance, +js: R.Names(), +ks: R.Names(), h: K.Yes(Holds.at(t, i, js, ks))) -> K.Yes(V.Tried.has(t, js)):
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, _, _}:
      K.and.l(Bool.or(V.Known.all(js, ps, os), Te.clear.part(fs, js, x)), Sl.Defs.within(Te.keep.fill(i, w, ks), ks), h)

def more_found(ts: List<&2, V.Tried>, +i: D.Instance, +js: R.Names(), +ks: R.Names(), +room: Bool, -rest: Unit -> V.Say, h: K.Yes(Holds(ts, i, js, ks))) -> Found(V.Tried.say(ts, js, room, rest)):
  match ts:
    case Nil{}:
      K.ff(Found(rest(Unit{})), h)
    case Con{+t, +more}:
      say_if(V.Tried.has(t, js), room, V.Tried.world(t), u => V.Tried.say(more, js, room, rest), Holds(more, i, js, ks),
        or_step(Holds.at(t, i, js, ks), Holds(more, i, js, ks), V.Tried.has(t, js), Holds(more, i, js, ks), {==}, h, x => tried_has(t, i, js, ks, x), y => y), z => more_found(more, i, js, ks, room, rest, z))

def look_is(t: V.Tried, +i: D.Instance, +open: R.Names(), +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +js: R.Names(), ok: Sp.Tried.Ok(i, t)) -> {F.Glance.clear(V.Glance.get(t, open, names, bad, js)) == Te.clear.fails(t, js) : Bool}:
  match t ok:
    case V.Tried{+w, +x, +ps, +os, +fs, +runs, +gs} Sp.Tried.Of{_, _, _, _, _, _, og}:
      +t : V.Tried = t
      F.look_or(Nm.Trie.get(V.Glance, V.Names.key(js), gs), i, js, x, fs, u => V.Glance.of(t, open, names, bad, js), Se.get(V.Glance, V.Names.key(js), gs, g => Sp.Glance.Ok(i, x, fs, g), og),
        F.new_clear(Te.clear.part(fs, js, x), js, u => V.Tried.hints(t, open, names, bad, js, V.Names.part(js, x))))

# what is known is found, at each limit
def known_found(c: V.Compiled, +i: D.Instance, +q: D.Question, +ks: R.Names(), +room: Bool, hq: K.Yes(Sl.Question.within(q, ks)), hl: K.Yes(Th.Names.within(Sl.Question.names(q), Te.names.book(i))), k: Known<c, i, Ka.Question.names(q), ks>) -> Found(V.Say.of(c, q, room)):
  match c k:
    case V.Compiled{+j, +names, +bad, +whole, _, +t, +more, +turns} Known{Sp.Compiled.Of{ei, en, _, _, _, _, tt, _, _}, _, h}:
      +t7 = V.Tried.world(t)
      +t1 = Ka.Question.names(q)
      +t6 = Holds(more, i, t1, ks)
      -t4 = V.Fails.clear(V.Tried.fails(t), t1, V.Names.part(t1, V.Tried.x(t)))
      +ns = Te.names.book(i)
      +t3 = V.Names.of(ns)
      +t5 = V.Glance.get(t, Sl.Instance.open(i), t3, bad, t1)
      %Equal.sym(D.Instance, j, i, ei) : Found(V.Ask.say(V.Question.ask(q, names), _, names, bad, whole, t, more, turns, room))
      %Equal.sym(Nm.Trie<Bool>, names, t3, en) : Found(V.Ask.say(V.Question.ask(q, _), i, _, bad, whole, t, more, turns, room))
      %Equal.sym(V.Ask, V.Question.ask(q, t3), V.Ask.goals{t1}, Ka.question_asks(q, ks, ns, hq, hl)) : Found(V.Ask.say(_, i, t3, bad, whole, t, more, turns, room))
      By.bool.of(V.Known.all(t1, V.Tried.parts(t), V.Tried.ones(t)), b => Found(V.Say.if(b, room, t7, u => V.Goals.say(t5, i, t3, whole, t7, more, turns, room, t1))), eb => {==}, eb => {\{V.Glance: _ => +clear => hints => ek2 => (+hs = V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(t1, t3), V.Names.within(t1, Sl.Instance.open(i)))), i, V.Turns.hints(turns, t1, hints)); say_if(clear, room, t7, u2 => V.Tried.say(more, t1, room, v => V.Say.unknown{hs}), t6, or_step(Holds.at(t, i, t1, ks), t6, clear, t6, {==}, h, z => Equal.trans(Bool, clear, t4, True{}, ek2, {\{V.Tried: _ => x => _ => _ => fs => _ => _ => h2 => e2 => (%e2 : K.Yes(Bool.or(_, V.Fails.clear(fs, t1, V.Names.part(t1, x)))); h2); \{}} : @t2: V.Tried -> @h2: K.Yes(V.Tried.has(t2, t1)) -> @e2: K.No(V.Known.all(t1, V.Tried.parts(t2), V.Tried.ones(t2))) -> K.Yes(V.Fails.clear(V.Tried.fails(t2), t1, V.Names.part(t1, V.Tried.x(t2))))}(t, tried_has(t, i, t1, ks, z), eb)), y => y), z => more_found(more, i, t1, ks, room, v => V.Say.unknown{hs}, z))); \{}} : @k2: V.Glance -> @+ek2: {F.Glance.clear(k2) == t4 : Bool} -> Found(V.Goals.say(k2, i, t3, whole, t7, more, turns, room, t1))}(t5, look_is(t, i, Sl.Instance.open(i), t3, bad, t1, tt)))
