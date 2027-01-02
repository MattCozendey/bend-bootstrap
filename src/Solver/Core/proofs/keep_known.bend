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
import ../../../Shared/proofs/split.bend as By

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

def after2(b: Bool, a: Bool, +j: D.Instance, +w: World(), +ks: R.Names(), hb: {b == True{} : Bool}, hc: {Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks) == True{} : Bool}) ->
  {Bool.and(Bool.or(a, b), Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Bool.or(a, b), b, K.or.t(a)) : {Bool.and(_, Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks)) == b : Bool}
      hc
    case False{}:
      K.ff({Bool.and(Bool.or(a, b), Sl.Defs.within(D.Defs.keep(D.Instance.fill(j, w), ks), ks)) == True{} : Bool}, hb)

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
  By.bool(V.Parts.all(js, E.Parts.out(m, ps2, f, n)), a => @ha: {a == True{} : Bool} -> {Bool.and(Bool.or(a, b), Sl.Defs.within(D.Defs.keep(D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c)), ks), ks)) == True{} : Bool}, ha => (%Equal.sym(Defs(), D.Defs.keep(El.BookAt(i, w, c), ks), D.Defs.keep(f, ks), Fl.change_keep(i, w, c, ks, hn, el)) : {Sl.Defs.within(_, ks) == True{} : Bool}; hc), ha => K.ff({Bool.and(b, Sl.Defs.within(D.Defs.keep(D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c)), ks), ks)) == True{} : Bool}, ha))(hs)

def Gone(+x0: Sh.Shelf, +c: Sl.Change) -> Maybe<&2, Nm.Trie<Bool>>:
  Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c))

# The 1s of the core that stay
# ----------------------------

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# the walk of the users from the changed def ends
type GoneSome<-x0: Sh.Shelf, -n: R.Name()> is Data:
  GoneSome{g: Nm.Trie<Bool>, e: {Sh.Shelf.gone(Sh.Shelf.users(x0), n) == Some{g} : Maybe<&2, Nm.Trie<Bool>>}}

def change_has(v: Maybe<&2, O.One>, +n: R.Name(), +typed: Bool, -gone: Maybe<&2, Nm.Trie<Bool>>, h: Is(O.One.stands(v))) -> Is(O.One.stands(O.One.change(v, n, typed, True{}, gone))):
  match v:
    case Some{O.One.kept{}}:
      {==}
    case Some{O.One{+s, shown, True{}}}:
      By.bool(O.Small.stays(Nm.Trie.get(Bool, n, s), typed), same => Is(O.One.stands(O.One.small(same, True{}, s, shown, True{}, gone))), {==}, {==})
    case Some{O.One{_, _, False{}}}:
      K.ff(Is(O.One.stands(O.One.change(v, n, typed, True{}, gone))), h)
    case None{}:
      K.ff(Is(False{}), h)

def change_find(ones: Nm.Trie<O.One>, +n: R.Name(), +typed: Bool, +gone: Maybe<&2, Nm.Trie<Bool>>, +b: U32, +h: U32, +k: R.Name(), +hf: Is(O.Kept.far(gone, k)), x: Is(O.One.stands(Nm.Trie.find(O.One, ones, b, h, k)))) ->
  Is(O.One.stands(Nm.Trie.find(O.One, O.Ones.change(ones, n, typed, gone), b, h, k))):
  match ones:
    case Nm.Trie.empty{}:
      x
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      {\{True: _ => eh2 => x2 => (+ej = Np.same.eq(j, k, By.bool(U32.is_eq(i, h), b2 => @h2: {Nm.Same.if(b2, j, k) == True{} : Bool} -> {Nm.Name.same(j, k) == True{} : Bool}, h2 => h2, h2 => K.ff({Nm.Name.same(j, k) == True{} : Bool}, h2))(eh2)); %Equal.sym(R.Name(), j, k, ej) : Is(O.One.stands(O.One.change(v, n, typed, O.Kept.far(gone, _), gone))); %Equal.sym(Bool, O.Kept.far(gone, k), True{}, hf) : Is(O.One.stands(O.One.change(v, n, typed, _, gone))); change_has(v, n, typed, gone, x2)); \{False: \{True: eh2 => x2 => change_find(lo, n, typed, gone, U32.shr(b), h, k, hf, x2); \{False: eh2 => x2 => change_find(hi, n, typed, gone, U32.shr(b), h, k, hf, x2); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @eh2: {Nm.Node.has(i, j, h, k) == has2 : Bool} -> @x2: Is(O.One.stands(Nm.Find.if(O.One, has2, zero2, v, u => Nm.Trie.find(O.One, lo, U32.shr(b), h, k), u => Nm.Trie.find(O.One, hi, U32.shr(b), h, k)))) -> Is(O.One.stands(Nm.Find.if(O.One, has2, zero2, O.One.change(v, n, typed, O.Kept.far(gone, j), gone), u => Nm.Trie.find(O.One, O.Ones.change(lo, n, typed, gone), U32.shr(b), h, k), u => Nm.Trie.find(O.One, O.Ones.change(hi, n, typed, gone), U32.shr(b), h, k))))}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), {==}, x)

def has_more(+ones: Nm.Trie<O.One>, +j: R.Name(), +ks: R.Names(), +k: R.Name(), +h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(O.Ones.more(ones, j, ks), k)):
  {\{Some: \{O.One: +s => +shown => +stands => em2 => By.bool.of(Sd.Name.is_eq(k, j), b => Is(O.Ones.has(Nm.Trie.set(O.One, j, Some{O.One{s, List.append(&2, R.Name(), ks, shown), stands}}, ones), k)), +eb => (+e : {k == j : R.Name()} = Np.name.eq(k, j, eb); %Equal.sym(R.Name(), k, j, e) : Is(O.One.stands(Nm.Trie.get(O.One, _, Nm.Trie.set(O.One, j, Some{O.One{s, List.append(&2, R.Name(), ks, shown), stands}}, ones)))); %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, j, Nm.Trie.set(O.One, j, Some{O.One{s, List.append(&2, R.Name(), ks, shown), stands}}, ones)), Some{O.One{s, List.append(&2, R.Name(), ks, shown), stands}}, Np.get.same(O.One, j, Some{O.One{s, List.append(&2, R.Name(), ks, shown), stands}}, ones)) : Is(O.One.stands(_)); (%em2 : Is(O.One.stands(_)); (%e : Is(O.Ones.has(ones, _)); h))), +eb => (%Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, k, Nm.Trie.set(O.One, j, Some{O.One{s, List.append(&2, R.Name(), ks, shown), stands}}, ones)), Nm.Trie.get(O.One, k, ones), Np.get.other(O.One, k, j, Some{O.One{s, List.append(&2, R.Name(), ks, shown), stands}}, ones, eb)) : Is(O.One.stands(_)); h)); \{O.One.kept: em2 => h; \{}}}; \{None: em2 => h; \{}}} : @m2: Maybe<&2, O.One> -> @em2: {Nm.Trie.get(O.One, j, ones) == m2 : Maybe<&2, O.One>} -> Is(O.Ones.has(O.Ones.more.if(m2, j, ks, ones), k))}(Nm.Trie.get(O.One, j, ones), {==})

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
  has_more(O.Ones.change(ones, n, typed, Some{g}), n, E.Change.refs(c, Old(i, w, c)), k, Np.to.get(O.One, m => Is(O.One.stands(m)), k, O.Ones.change(ones, n, typed, Some{g}), change_find(ones, n, typed, Some{g}, Nm.Name.hash(k), Nm.Name.hash(k), k, far, Np.to.find(O.One, m => Is(O.One.stands(m)), k, ones, o))))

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
          p => Ns.or.l(V.Parts.has(P2, k), O.Ones.has(O2, k), (+f2 = D.Instance.fill(i, w); +P2 = Parts2(i, w, c, kp, parts, fs, Some{g}); +W2 = Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks); +went = E.Fails.went(fs, g, kp); K.and.l(V.Parts.has(P2, k), True{}, Ok.or_case(V.Parts.all([k], P2), False{}, Is(V.Parts.all([k], P2)), K.and.l(Bool.or(V.Parts.all([k], P2), False{}), W2, by_parts(i, w, c, x0, ex0, parts, ps, went, Ek.went_ok(fs, g, kp, q => Sp.Failed.Ok(i, w, x0, q), ok2), [k], K.and.i(Th.Names.has(Sl.Defs.names(f2), k), True{}, hkf, {==}), Ns.or.l(V.Parts.all([k], parts), V.Fails.clear(went, [k], V.Names.part([k], x0)), K.and.i(V.Parts.has(parts, k), True{}, p, {==})), Some{g}, eg, ks, hc, hn, K.and.i(Th.Names.has(ks, k), True{}, hk, {==}), el, False{})), y => y, y => K.ff(Is(V.Parts.all([k], P2)), y))))),
          o => Ns.or.r(V.Parts.has(P2, k), O.Ones.has(O2, k), one_one(i, w, c, names, x0, ex0, ones, ks, hc, hn, g, eg, k, hk, o))),
        known_map(rest, i, w, c, kp, names, x0, ex0, el, parts, ps, ones, fs, ok2, ks, hc, hn, g, eg, K.and.r(Th.Names.has(ks, k), Th.Names.within(rest, ks), hj),
          K.and.r(Th.Names.has(nf, k), Th.Names.within(rest, nf), hb), K.and.r(Bool.or(V.Parts.has(parts, k), O.Ones.has(ones, k)), V.Known.all(rest, parts, ones), h)))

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
      %Equal.sym(Bool, c, a, one(h)) : {Bool.or(_, d) == a : Bool}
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
        +x => {\{V.Tried: +w => +x0 => +parts => +ones => +fs => _ => _ => \{Sp.Tried.Of: +el => +ex0 => +ps => _ => +ok2 => _ => _ => +h4 => (+f = D.Instance.fill(i, w); +x4 = Sh.Shelf.users(x0); +ex : Sp.Shelf.For<x4, f> = Sp.For.users{x0, ex0, {==}}; +n = Sl.Change.name(c); +hc = K.and.r(Bool.or(V.Known.all(js, parts, ones), V.Fails.clear(fs, js, V.Names.part(js, x0))), Sl.Defs.within(D.Defs.keep(f, ks), ks), h4); +hb2 : {Th.Names.within(js, Sl.Defs.names(f)) == True{} : Bool} = (%Equal.sym(R.Names(), Sl.Defs.names(f), Sl.Defs.names(Sl.Instance.book(i)), Fk.names_filled(i, w)) : {Th.Names.within(js, _) == True{} : Bool}; hb); +ah = K.and.l(Bool.or(V.Known.all(js, parts, ones), V.Fails.clear(fs, js, V.Names.part(js, x0))), Sl.Defs.within(D.Defs.keep(f, ks), ks), h4); %Equal.sym(V.Tried, E.Tried.change(V.Tried{w, x0, parts, ones, fs, Nil{}, Nm.Trie.empty{}}, i, Sl.Instance.change(i, c), names, c, kp), El.Changed(i, w, x0, parts, ones, fs, names, c, kp), El.changed_is(i, w, x0, parts, ones, fs, names, c, kp, en, ex)) : {Holds.at(_, Sl.Instance.change(i, c), js, ks) == True{} : Bool}; %Equal.sym(Defs(), Sh.Shelf.defs(x4), f, Sf.defs(x4, f, ex)) : {Holds.at(E.Tried.with(Fl.Next(i, w, c), El.Shelf2(i, w, c, x0, names), E.Parts.out(Sh.Shelf.gone(x4, n), E.Fails.parts(E.Fails.gone(fs, Sh.Shelf.gone(x4, n), kp), _, parts), _, n), Ones2(i, w, c, names, ones, Sh.Shelf.gone(x4, n)), E.Fails.kept(fs, Sh.Shelf.gone(x4, n), kp)), Sl.Instance.change(i, c), js, ks) == True{} : Bool}; {\{GoneSome: +g3 => +eg => (%Equal.sym(Maybe<&2, Nm.Trie<Bool>>, Gone(x0, c), Some{g3}, eg) : Is(After.at(i, w, c, kp, names, x0, parts, ones, fs, _, js, ks)); By.bool.of(Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x0))), v => Is(After.at(i, w, c, kp, names, x0, parts, ones, fs, Some{g3}, js, ks)), +ev => (+P2 = Parts2(i, w, c, kp, parts, fs, Some{g3}); +O2 = Ones2(i, w, c, names, ones, Some{g3}); +C2 = V.Fails.clear(E.Fails.kept(fs, Some{g3}, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names))); +W2 = Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks); +r = By.maybe(Nm.Trie<Bool>, Some{g3}, m => @+em: {Gone(x0, c) == m : Maybe<&2, Nm.Trie<Bool>>} -> {Bool.and(Bool.or(V.Parts.all(js, E.Parts.out(m, E.Fails.parts(E.Fails.gone(fs, m, kp), D.Instance.fill(i, w), parts), D.Instance.fill(i, w), Sl.Change.name(c))), V.Fails.clear(E.Fails.kept(fs, m, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))), Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks)) == True{} : Bool}, +em => by_parts(i, w, c, x0, ex0, parts, ps, fs, ok2, js, hb2, ev, None{}, em, ks, hc, hn, hj, el, V.Fails.clear(Nil{}, js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))), +g2 => +em => By.bool.of(V.Parts.all(js, parts), a0 => @h02: {Bool.or(a0, V.Fails.clear(fs, js, V.Names.part(js, x0))) == True{} : Bool} -> {Bool.and(Bool.or(V.Parts.all(js, E.Parts.out(Some{g2}, E.Fails.parts(E.Fails.gone(fs, Some{g2}, kp), D.Instance.fill(i, w), parts), D.Instance.fill(i, w), Sl.Change.name(c))), V.Fails.clear(E.Fails.kept(fs, Some{g2}, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))), Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks)) == True{} : Bool}, ea0 => h02 => by_parts(i, w, c, x0, ex0, parts, ps, E.Fails.went(fs, g2, kp), Ek.went_ok(fs, g2, kp, q => Sp.Failed.Ok(i, w, x0, q), ok2), js, hb2, (%Equal.sym(Bool, V.Parts.all(js, parts), True{}, ea0) : {Bool.or(_, V.Fails.clear(E.Fails.went(fs, g2, kp), js, V.Names.part(js, x0))) == True{} : Bool}; {==}), Some{g2}, em, ks, hc, hn, hj, el, V.Fails.clear(E.Fails.less(fs, g2, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))), ea0 => h02 => (+sp = Ek.clear_split(fs, g2, kp, js, V.Names.part(js, x0), h02); By.bool.of(V.Fails.clear(E.Fails.went(fs, g2, kp), js, V.Names.part(js, x0)), cw => @hs: {Bool.or(cw, V.Fails.clear(E.Fails.less(fs, g2, kp), js, V.Names.part(js, x0))) == True{} : Bool} -> {Bool.and(Bool.or(V.Parts.all(js, E.Parts.out(Some{g2}, E.Fails.parts(E.Fails.gone(fs, Some{g2}, kp), D.Instance.fill(i, w), parts), D.Instance.fill(i, w), Sl.Change.name(c))), V.Fails.clear(E.Fails.kept(fs, Some{g2}, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))), Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks)) == True{} : Bool}, ecw => hs => by_parts(i, w, c, x0, ex0, parts, ps, E.Fails.went(fs, g2, kp), Ek.went_ok(fs, g2, kp, q2 => Sp.Failed.Ok(i, w, x0, q2), ok2), js, hb2, (%Equal.sym(Bool, V.Fails.clear(E.Fails.went(fs, g2, kp), js, V.Names.part(js, x0)), True{}, ecw) : {Bool.or(V.Parts.all(js, parts), _) == True{} : Bool}; K.or.t(V.Parts.all(js, parts))), Some{g2}, em, ks, hc, hn, hj, el, V.Fails.clear(E.Fails.less(fs, g2, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names)))), ecw => hs => (+f2 = D.Instance.fill(i, w); +x3 = Sh.Shelf.users(x0); +ex2 : Sp.Shelf.For<x3, f2> = Sp.For.users{x0, ex0, {==}}; +n2 = Sl.Change.name(c); +hc22 : {Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks) == True{} : Bool} = (%Equal.sym(Defs(), D.Defs.keep(El.BookAt(i, w, c), ks), D.Defs.keep(f2, ks), Fl.change_keep(i, w, c, ks, hn, el)) : {Sl.Defs.within(_, ks) == True{} : Bool}; hc); +x2 = El.Shelf2(i, w, c, x0, names); +wk = Eu.walk(x3, n2, g2, em); +meet = meet_apart(js, ks, g2, Eu.apart(x3, f2, ex2, ks, hc, n2, hn, g2, wk), hj); +ep = Equal.trans(V.Part, V.Names.part(js, x0), V.Names.part(js, x3), V.Names.part(js, x2), Equal.sym(V.Part, V.Names.part(js, x3), V.Names.part(js, x0), Ln.part_users(js, x0)), Ek.part_same(i, w, c, g2, x3, ex2, x2, El.shelf2_ok(i, w, c, x0, ex0, names, en, el), el, Eu.gone_n(x3, n2, g2, wk, Eu.Rf(x3), {==}), wk, js, meet)); +hk : {V.Fails.clear(E.Fails.less(fs, g2, kp), js, V.Names.part(js, x2)) == True{} : Bool} = (%ep : {V.Fails.clear(E.Fails.less(fs, g2, kp), js, _) == True{} : Bool}; hs); after2(V.Fails.clear(E.Fails.less(fs, g2, kp), js, V.Names.part(js, x2)), V.Parts.all(js, E.Parts.out(Some{g2}, E.Fails.parts(E.Fails.went(fs, g2, kp), f2, parts), f2, n2)), Sl.Instance.change(i, c), Fl.Next(i, w, c), ks, hk, hc22)))(sp)))(ev))(eg); K.and.i(Bool.or(V.Known.all(js, P2, O2), C2), W2, By.bool.of(V.Parts.all(js, P2), b2 => @h3: {Bool.or(b2, C2) == True{} : Bool} -> {Bool.or(V.Known.all(js, P2, O2), C2) == True{} : Bool}, eb => h3 => (%Equal.sym(Bool, V.Known.all(js, P2, O2), True{}, Ok.parts_known(js, P2, O2, eb)) : {Bool.or(_, C2) == True{} : Bool}; {==}), eb => h3 => Ok.or_right(V.Known.all(js, P2, O2), C2, h3))(K.and.l(Bool.or(V.Parts.all(js, P2), C2), W2, r)), K.and.r(Bool.or(V.Parts.all(js, P2), C2), W2, r))), +ev => (+f3 = D.Instance.fill(i, w); +P2 = Parts2(i, w, c, kp, parts, fs, Some{g3}); +O2 = Ones2(i, w, c, names, ones, Some{g3}); +C2 = V.Fails.clear(E.Fails.kept(fs, Some{g3}, kp), js, V.Names.part(js, El.Shelf2(i, w, c, x0, names))); +W2 = Sl.Defs.within(D.Defs.keep(El.BookAt(i, w, c), ks), ks); +c0 = Hi.or_no_r(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x0)), ev); +known = Ok.or_case(V.Known.all(js, parts, ones), V.Fails.clear(fs, js, V.Names.part(js, x0)), Is(V.Known.all(js, parts, ones)), ah, y2 => y2, y2 => K.ft(Is(V.Known.all(js, parts, ones)), Equal.trans(Bool, True{}, V.Fails.clear(fs, js, V.Names.part(js, x0)), False{}, Equal.sym(Bool, V.Fails.clear(fs, js, V.Names.part(js, x0)), True{}, y2), c0))); +hc2 : Is(W2) = (%Equal.sym(Defs(), D.Defs.keep(El.BookAt(i, w, c), ks), D.Defs.keep(f3, ks), Fl.change_keep(i, w, c, ks, hn, el)) : {Sl.Defs.within(_, ks) == True{} : Bool}; hc); K.and.i(Bool.or(V.Known.all(js, P2, O2), C2), W2, Ns.or.l(V.Known.all(js, P2, O2), C2, known_map(js, i, w, c, kp, names, x0, ex0, el, parts, ps, ones, fs, ok2, ks, hc, hn, g3, eg, hj, hb2, known)), hc2)))); \{}} : @gs2: GoneSome<x0, Sl.Change.name(c)> -> Is(After.at(i, w, c, kp, names, x0, parts, ones, fs, Gone(x0, c), js, ks))}({\{Us.Is.Some: g => e => GoneSome{g, e}; \{}} : @h2: Us.Is.Some<Sh.Shelf.gone(Sh.Shelf.users(x0), n)> -> GoneSome<x0, n>}(Us.gone_some(x0, n)))); \{}}; \{}} : @t2: V.Tried -> @ok3: Sp.Tried.Ok(i, t2) -> @+h4: {Holds.at(t2, i, js, ks) == True{} : Bool} -> {Holds.at(E.Tried.change(t2, i, Sl.Instance.change(i, c), names, c, kp), Sl.Instance.change(i, c), js, ks) == True{} : Bool}}(t, a, x), y => worlds_step(rest, i, names, en, c, kp, js, ks, hj, hb, hn, b, y))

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
    case D.Instance{_, _} Sl.Change.put{Bk.Def{_, +T, +v, +o}, _}:
      Fl.Changed.put{T, v, o, {==}}
    case D.Instance{_, _} Sl.Change.before{Bk.Def{_, +T, +v, +o}, +at, _}:
      Fl.Changed.before{T, v, o, at, {==}}
    case D.Instance{_, _} Sl.Change.drop{_}:
      Fl.Changed.drop{{==}}

# one edit that is apart from ks
def known_step(+c: V.Compiled, +i: D.Instance, +x: Sl.Change, +js: R.Names(), +ks: R.Names(), +hj: {Th.Names.within(js, ks) == True{} : Bool}, +hn: {Th.Names.has(ks, Sl.Change.name(x)) == False{} : Bool}, k: Known<c, i, js, ks>) -> Known<E.Edit.solver(c, x), Sl.Instance.change(i, x), js, ks>:
  match k:
    case Known{+r, +hb, h}:
      Known{El.edited(c, i, x, r), Kp.all_named(js, Sl.Instance.book(i), Sl.Change.name(x), Sl.Instance.book(Sl.Instance.change(i, x)), changed(i, x), ks, hn, hj, hb), {\{V.Compiled: +j => +names => +bad => _ => _ => +t => +more => _ => \{Sp.Compiled.Of: +ei => +en => _ => _ => _ => _ => +tt => +ts => _ => h2 => (+m = Nm.Trie.get(Bool, Sl.Change.name(x), names); +x2 = E.Change.seen(m, x); %Equal.sym(D.Instance, j, i, ei) : {Holds(Compiled.tried(E.Edit.with(_, E.Instance.change(m, _, x2), names, bad, t, more, x2)), Sl.Instance.change(i, x), js, ks) == True{} : Bool}; %Equal.sym(D.Instance, E.Instance.change(m, i, x2), Sl.Instance.change(i, x2), El.seen_is(i, x, names, en)) : {Holds(Compiled.tried(E.Edit.with(i, _, names, bad, t, more, x2)), Sl.Instance.change(i, x), js, ks) == True{} : Bool}; %El.seen_same(m, i, x, (%en : {Nm.Trie.get(Bool, Sl.Change.name(x), _) == m : Maybe<&2, Bool>}; {==})) : {Holds(Compiled.tried(E.Edit.with(i, Sl.Instance.change(i, x2), names, bad, t, more, x2)), _, js, ks) == True{} : Bool}; worlds_step(Con{t, more}, i, names, en, x2, V.Instance.fits(i, names, bad), js, ks, hj, hb, (%Equal.sym(R.Name(), Sl.Change.name(x2), Sl.Change.name(x), El.seen_name(m, x)) : {Th.Names.has(ks, _) == False{} : Bool}; hn), Sp.And{tt, ts}, h2)); \{}}; \{}} : @c2: V.Compiled -> @r2: Sp.Represents(c2, i) -> @h2: {Holds(Compiled.tried(c2), i, js, ks) == True{} : Bool} -> {Holds(Compiled.tried(E.Edit.solver(c2, x)), Sl.Instance.change(i, x), js, ks) == True{} : Bool}}(c, r, h)}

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
      +t : V.Tried = t
      F.look_or(Nm.Trie.get(V.Glance, V.Names.key(js), gs), i, js, x, fs, u => V.Glance.of(t, open, names, bad, js), Se.get(V.Glance, V.Names.key(js), gs, g => Sp.Glance.Ok(i, x, fs, g), og),
        F.new_clear(V.Fails.clear(fs, js, V.Names.part(js, x)), js, u => V.Tried.hints(t, open, names, bad, js, V.Names.part(js, x))))

# what is known is found, at each limit
def known_found(c: V.Compiled, +i: D.Instance, +q: D.Question, +ks: R.Names(), +room: Bool, hq: {Sl.Question.within(q, ks) == True{} : Bool}, hl: {Th.Names.within(Sl.Question.names(q), Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool}, k: Known<c, i, Ka.Question.names(q), ks>) -> Found(V.Say.of(c, q, room)):
  match c k:
    case V.Compiled{+j, +names, +bad, +whole, _, +t, +more, +turns} Known{Sp.Compiled.Of{ei, en, _, _, _, _, tt, _, _}, _, h}:
      +ns = Sl.Defs.names(Sl.Instance.book(i))
      %Equal.sym(D.Instance, j, i, ei) : Found(V.Ask.say(V.Question.ask(q, names), _, names, bad, whole, t, more, turns, room))
      %Equal.sym(Nm.Trie<Bool>, names, V.Names.of(ns), en) : Found(V.Ask.say(V.Question.ask(q, _), i, _, bad, whole, t, more, turns, room))
      %Equal.sym(V.Ask, V.Question.ask(q, V.Names.of(ns)), V.Ask.goals{Ka.Question.names(q)}, Ka.question_asks(q, ks, ns, hq, hl)) : Found(V.Ask.say(_, i, V.Names.of(ns), bad, whole, t, more, turns, room))
      By.bool.of(V.Known.all(Ka.Question.names(q), V.Tried.parts(t), V.Tried.ones(t)), b => Found(V.Say.if(b, room, V.Tried.world(t), u => V.Goals.say(V.Glance.get(t, Sl.Instance.open(i), V.Names.of(ns), bad, Ka.Question.names(q)), i, V.Names.of(ns), whole, V.Tried.world(t), more, turns, room, Ka.Question.names(q)))), eb => {==}, eb => {\{V.Glance: _ => +clear => +hints => +ek2 => (+hs = V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(Ka.Question.names(q), V.Names.of(ns)), V.Names.within(Ka.Question.names(q), Sl.Instance.open(i)))), i, V.Turns.hints(turns, Ka.Question.names(q), hints)); say_if(clear, room, V.Tried.world(t), u2 => V.Tried.say(more, Ka.Question.names(q), room, v => V.Say.unknown{hs}), Holds(more, i, Ka.Question.names(q), ks), or_step(Holds.at(t, i, Ka.Question.names(q), ks), Holds(more, i, Ka.Question.names(q), ks), clear, Holds(more, i, Ka.Question.names(q), ks), {==}, h, z => Equal.trans(Bool, clear, V.Fails.clear(V.Tried.fails(t), Ka.Question.names(q), V.Names.part(Ka.Question.names(q), V.Tried.x(t))), True{}, ek2, {\{V.Tried: _ => +x => _ => _ => +fs => _ => _ => h2 => e2 => (%e2 : {Bool.or(_, V.Fails.clear(fs, Ka.Question.names(q), V.Names.part(Ka.Question.names(q), x))) == True{} : Bool}; h2); \{}} : @t2: V.Tried -> @h2: {V.Tried.has(t2, Ka.Question.names(q)) == True{} : Bool} -> @e2: {V.Known.all(Ka.Question.names(q), V.Tried.parts(t2), V.Tried.ones(t2)) == False{} : Bool} -> {V.Fails.clear(V.Tried.fails(t2), Ka.Question.names(q), V.Names.part(Ka.Question.names(q), V.Tried.x(t2))) == True{} : Bool}}(t, tried_has(t, i, Ka.Question.names(q), ks, z), eb)), y => y), z => more_found(more, i, Ka.Question.names(q), ks, room, v => V.Say.unknown{hs}, z))); \{}} : @k2: V.Glance -> @+ek2: {F.Glance.clear(k2) == V.Fails.clear(V.Tried.fails(t), Ka.Question.names(q), V.Names.part(Ka.Question.names(q), V.Tried.x(t))) : Bool} -> Found(V.Goals.say(k2, i, V.Names.of(ns), whole, V.Tried.world(t), more, turns, room, Ka.Question.names(q)))}(V.Glance.get(t, Sl.Instance.open(i), V.Names.of(ns), bad, Ka.Question.names(q)), look_is(t, i, Sl.Instance.open(i), V.Names.of(ns), bad, Ka.Question.names(q), tt)))
