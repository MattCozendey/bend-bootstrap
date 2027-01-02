import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../ones.bend as On
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../turns.bend as T
import ./costs_say.bend as Cy
import ./hint_ask.bend as Ak
import ./keep_parts.bend as Kp
import ./hint_goals.bend as Gs
import ./hint_looks.bend as Lk
import ./hint_partial.bend as Hp
import ./hint_shape.bend as Sa
import ./checks_go.bend as Go
import ./solver_hints.bend as H
import ./solver_limit.bend as Li
import ./solver_look.bend as Lo
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_told.bend as To
import ./solver_bodies.bend as Bo
import ./solver_turn.bend as Tt
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo1
import ./solver_grow.bend as Ssolver
import ./solver_failed.bend as Sol
import ./solver_rest.bend as Sol2
import ./solver_plain.bend as Sol3
import ./terms.bend as Te

# There is a hint, and each one is known
# ======================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def kept_some(ds: Defs(), +r: Names(), +k: Name(), +hr: Lk.Has(r, k), h: Lk.Has(Sl.Defs.names(ds), k)) -> K.Yes(Li.Some_(Bk.Def, D.Defs.keep(ds, r))):
  match ds:
    case Nil{}:
      K.ff(K.Yes(False{}), h)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool(Th.Names.has(r, n), b => @h2: (K.No(b) -> K.Yes(Li.Some_(Bk.Def, D.Defs.keep(rest, r)))) -> K.Yes(Li.Some_(Bk.Def, Te.if.Def(b, n, T, v, o, rest, r))), h2 => {==}, h2 => h2({==}))(e => kept_some(rest, r, k, hr, By.bool.of(Sd.Name.is_eq(n, k), a => @h3: K.Yes(Bool.or(a, Te.has.names(rest, k))) -> K.Yes(Te.has.names(rest, k)), ea => h3 => K.no.both(K.Yes(Te.has.names(rest, k)), Th.Names.has(r, k), hr, (%Np.name.eq(n, k, ea) : K.No(Th.Names.has(r, _)); e)), ea => h3 => h3)(h)))

# A look
# ------

def Shows(-i: D.Instance, -ks: Names(), -left: U32, g: V.Glance) -> Data:
  match g:
    case V.Glance{_, clear, hs}:
      Sp.And<Lk.All(i, ks, left, hs), K.Yes(Bool.or(clear, Li.Some_(Sl.Hint, hs)))>

def look_shows(+book: Defs(), +open: Names(), +world: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, To.Filled(book, open)>, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +ks: Names(), -left: U32,
  hf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(D.Instance{book, open}, V.World.given(open, book), x, f)), +hn: K.Yes(Li.Some_(Name(), ks)), +hk: O.In(ks, Sl.Defs.names(book)), hz: K.No(V.Fails.clear(fs, ks, Pt.P(x, ks))) -> K.No(V.Fails.told(fs, ks, Pt.P(x, ks), open)) -> K.Yes(U32.is_zero(left))) ->
  Shows(D.Instance{book, open}, ks, left, Lo.Look(D.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, g}, ks)):
  +t10 = V.Fails.hints(fs, ks, Pt.P(x, ks), open)
  -t8 = V.Part.book(Pt.P(x, ks), x)
  +t7 = Sl.Defs.names(book)
  +t6 = To.Filled(book, open)
  +t4 = V.World.given(open, book)
  +t3 = V.Names.twice(ks, H.Known(book))
  +t2: D.Instance = D.Instance{book, open}
  +t1 = V.Hints.bad(book, H.Known(book))
  +t = {V.Tried{world, x, ps, ones, fs, rs, g} : V.Tried}
  +bad = t1
  -t5 = V.Tried.hints(t, open, H.Known(book), bad, ks, Pt.P(x, ks))
  By.bool(V.Fails.clear(fs, ks, Pt.P(x, ks)), clear => @h: (K.No(clear) -> Lk.All(t2, ks, left, t5)) -> Shows(t2, ks, left, V.Glance.if(clear, ks, u => t5)), h => Sp.And{Unit{}, {==}}, h => Sp.And{h({==}), Li.hints_some(t, open, H.Known(book), bad, ks, Pt.P(x, ks), (+ds = t6; +k = V.Name.first(ks); +hd = {(%Equal.sym(Names(), Sl.Defs.names(ds), t7, H.fill_names(book, open, t4)) : Lk.Has(_, k); Lk.first_in(ks, t7, hn, hk)) : Lk.Has(Sl.Defs.names(ds), k)}; %Equal.sym(Defs(), t8, D.Defs.keep(ds, Pt.C(x, ks)), Pt.book_is(x, ds, sf, ks)) : K.Yes(Li.Some_(Bk.Def, _)); kept_some(ds, Pt.C(x, ks), k, Pt.asked(x, ds, sf, ks, k, {\{Nil: hn2 => K.ff(Lk.Has(Nil{}, V.Name.first(Nil{})), hn2); \{Con: +k2 => rest => hn2 => Bo1.or.l(Sd.Name.is_eq(k2, k2), Th.Names.has(rest, k2), Np.name.refl(k2)); \{}}} : @ks2: Names() -> @hn2: K.Yes(Li.Some_(Name(), ks2)) -> Lk.Has(ks2, V.Name.first(ks2))}(ks, hn), hd), hd)))})(c => (+i = {t2 : D.Instance}; +c2 = Pt.P(x, ks); +bad = t1; +rest = List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, c2, open), V.Hints.within(bad, V.Part.s(c2))); Lk.fuel_if(V.Fails.told(fs, ks, c2, open), V.Names.hints(ks, H.Known(book), bad, fs, c2, open), i, ks, left, u => V.Limit.hints(V.Part.book(c2, x), open), V.Name.first(ks), V.Left.units(V.Runs.least(rs, 0n, ks, c2, open, U32.to_nat(V.Part.units(c2, V.Part.known(0n, ps, ones, c2))))), {\{None: em3 => Lk.of_ok(rest, i, ks, left, Sol.after_true(i, t4, x, sf, fs, ks, c2, open, hf)); \{Some: +m2 => em3 => Sp.And{{\{Lk.Twin: k => em2 => hk2 => hc => (%em2 : Lk.Tells<t2, ks, left, V.Misnamed.hint(_, None{})>; Lk.Tells.twice{k, {==}, hk2, hc}); \{}} : @x2: Lk.Twin<ks, book, m2> -> Lk.Tells<t2, ks, left, V.Misnamed.hint(m2, None{})>}(Lk.twin(ks, book, m2, em3)), Lk.of_ok(rest, i, ks, left, Sol.after_true(i, t4, x, sf, fs, ks, c2, open, hf))}; \{}}} : @m3: To.Bad() -> @em3: {t3 == m3 : To.Bad()} -> Lk.All(t2, ks, left, V.Twice.put(m3, rest))}(t3, {==}), _ => e => {\{Sp.And: ht => ha => (+i2 = {t2 : D.Instance}; +w = t4; +t9 = H.Kept(i2, w, Pt.C(x, ks)); +bad2 = t1; +hb = Lk.none_r(t10, V.Hints.within(bad2, V.Part.s(Pt.P(x, ks))), ha); %Equal.sym(Lk.Defs(), t8, t9, Pt.book_is(x, t6, sf, ks)) : Lk.All(i2, ks, left, V.Limit.hints(_, open)); Lk.of_ok(V.Limit.hints(t9, open), i2, ks, left, Li.limit_of(t9, i2, w, Pt.C(x, ks), {==}, Sol.closed_at(i2, w, x, sf, ks), (+ds = t6; +r = Sol2.Of(ds, ks); +g2 = Lk.less(t1, r, Pt.C(x, ks), Pt.more(x, ds, sf, ks), Equal.cong(Lk.Hints(), Bool, y => To.Hinted(y), V.Hints.within(t1, V.Marks.of(Pt.C(x, ks))), Nil{}, (%Pt.part_is(x, t6, sf, ks) : {V.Hints.within(bad2, V.Part.s(_)) == Nil{} : Lk.Hints()}; hb))); %Equal.sym(Lk.Defs(), D.Defs.keep(ds, Pt.C(x, ks)), D.Defs.keep(ds, r), Pt.keep_is(x, ds, sf, ks)) : K.Yes(Sl.Choices.fit(H.Of(_, open), open, t7)); To.fit_if(To.Single(book, r), book, open, ks, {==}, g2, ht))))); \{}} : @h3: Sp.And<To.None_(t3), {List.append(&2, Sl.Hint, t10, V.Hints.within(t1, V.Part.s(Pt.P(x, ks)))) == Nil{} : Lk.Hints()}> -> Lk.All(t2, ks, left, V.Limit.hints(t8, open))}({\{None: h2 => Sp.And{{==}, h2}; \{Some: +m4 => h2 => K.ft(Sp.And<To.None_(Some{m4}), {rest == Nil{} : Lk.Hints()}>, (%h2 : {To.Hinted(Con{V.Misnamed.hint(m4, None{}), rest}) == To.Hinted(_) : Bool}; {==})); \{}}} : @m5: To.Bad() -> @h2: {V.Twice.put(m5, rest) == Nil{} : Lk.Hints()} -> Sp.And<To.None_(m5), {rest == Nil{} : Lk.Hints()}>}(t3, e)), Lk.first_in(ks, t7, hn, hk), hz(c))))

# a new look or a kept one
def saw_shows(-g: V.Glance, +book: Defs(), +open: Names(), +world: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, To.Filled(book, open)>, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +gs: Nm.Trie<V.Glance>, +ks: Names(), -left: U32,
  hf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(D.Instance{book, open}, V.World.given(open, book), x, f)), +hn: K.Yes(Li.Some_(Name(), ks)), +hk: O.In(ks, Sl.Defs.names(book)), hz: K.No(V.Fails.clear(fs, ks, Pt.P(x, ks))) -> K.No(V.Fails.told(fs, ks, Pt.P(x, ks), open)) -> K.Yes(U32.is_zero(left)),
  s: Cy.Saw<g, V.Tried{world, x, ps, ones, fs, rs, gs}, D.Instance{book, open}, ks>) -> Shows(D.Instance{book, open}, ks, left, g):
  match s:
    case Cy.Saw.new{e}:
      %Equal.sym(V.Glance, g, Lo.Look(D.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, gs}, ks), e) : Shows(D.Instance{book, open}, ks, left, _)
      look_shows(book, open, world, x, sf, ps, ones, fs, rs, gs, ks, left, hf, hn, hk, hz)
    case Cy.Saw.told{+h, e}:
      %Equal.sym(V.Glance, g, Lo.Look(D.Instance{book, open}, Lo.Bare(x, fs), ks), e) : Shows(D.Instance{book, open}, ks, left, _)
      look_shows(book, open, Nil{}, x, sf, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}, ks, left, hf, hn, hk, _ => n => K.no.both(K.Yes(U32.is_zero(left)), V.Fails.told(fs, ks, Pt.P(x, ks), open), h, n))

def self_are(goals: Names(), +ds: Defs(), +h: O.In(goals, Sl.Defs.names(ds))) -> Sl.Goals.Are(Sl.Defs.names(ds), ds, goals):
  match goals:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      -t1 = Sl.Goals.Are(Sl.Defs.names(ds), ds, Con{k, rest})
      +hk = K.and.l(Te.has.names(ds, k), Te.within.names3(rest, ds), h)
      {\{Some: d => e2 => hm2 => Tuple{d, Tuple{e2, Tuple{Inl{hk}, self_are(rest, ds, K.and.r(Te.has.names(ds, k), Te.within.names3(rest, ds), h))}}}; \{None: e2 => hm2 => K.ff(t1, hm2); \{}}} : @m2: Maybe<Bk.Def> -> @e2: {Ev.Book.get(ds, k) == m2 : Maybe<Bk.Def>} -> @hm2: K.Yes(Maybe.is_some(&1, Bk.Def, m2)) -> t1}(Ev.Book.get(ds, k), {==}, (%hk : {Te.is_some.of2(ds, k) == _ : Bool}; Kp.get_named(ds, k)))

def self_free(ks: Names(), +names: Names(), +open: Names(), +h: O.In(ks, open)) -> K.Yes(Sl.Names.free(ks, names, open)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +t1 = Th.Names.has(open, k)
      K.and.i(Bool.or(t1, Te.not.of2(names, k)), Sl.Names.free(rest, names, open),
        Bo1.or.l(t1, Te.not.of2(names, k), K.and.l(t1, Th.Names.within(rest, open), h)),
        self_free(rest, names, open, K.and.r(t1, Th.Names.within(rest, open), h)))

def best_at(+i: D.Instance, -q: D.Question, -left: U32, +h: Sl.Hint, -ks: Names(), x: Sp.Partial.Of<i, ks, h>, m: Hp.Means(i, q, h)) -> Sl.Hint.True(i, left, h, q):
  match i x:
    case D.Instance{+ds, +open} Sp.Partial.Of{_, _, +all, +new, _, _, _, _, _, +eh, _, _}:
      %Equal.sym(Sl.Hint, h, Sl.Hint.partial{Sh.Choices.names(all), Hp.Next(ds, open, all, new)}, (%Hp.hint_of(all, new, ds, open) : {h == _ : Sl.Hint}; eh)) : Sl.Hint.True(i, left, _, q)
      (%Hp.hint_of(all, new, ds, open) : Hp.Means(i, q, _); %eh : Hp.Means(i, q, _); m)

# What is said of a question
# --------------------------

def Trues(i: D.Instance, q: D.Question, left: U32, hs: Lk.Hints()) -> Type:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      Sigma<Sl.Hint.True(i, left, h, q), _ => Trues(i, q, left, rest)>

def trues(hs: Lk.Hints(), +i: D.Instance, +q: D.Question, +ks: Names(), +left: U32, +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, x: Lk.All(i, ks, left, hs)) -> Trues(i, q, left, hs):
  match hs x:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Sp.And{a, b}:
      Tuple{{\{Lk.Tells.ok: x2 => H.hint_true(i, h, left, q, x2); \{Lk.Tells.twice: +k => eh => hk => hc => (%Equal.sym(Sl.Hint, h, Sl.Hint.twice{None{}, k}, eh) : Sl.Hint.True(i, left, _, q); Tuple{O.has_in(ks, Sl.Question.names(q), k, Ak.names_in(q, Sp.Names.marked(i), ks, ea), hk), hc}); \{Lk.Tells.fuel: k => n => eh => hk => z => (%Equal.sym(Sl.Hint, h, Sl.Hint.fuel{k, n}, eh) : Sl.Hint.True(i, left, _, q); Tuple{hk, z}); \{Lk.Tells.best: +x2 => best_at(i, q, left, h, ks, x2, Hp.best(i, q, ks, h, ea, x2)); \{Lk.Tells.self: eh => hw => hk => (%Equal.sym(Sl.Hint, h, Sl.Hint.partial{Nil{}, i}, eh) : Sl.Hint.True(i, left, _, q); {\{D.Instance: +ds => +open => +ea2 => hw2 => hk2 => (+i2 = {D.Instance{ds, open} : D.Instance}; +e = Equal.sym(Names(), List.append(&2, Name(), open, Nil{}), open, Go.app_nil(open)); Tuple{Bo.question_known(q, i2, Sp.Names.marked(i2), ks, {==}, ea2), Tuple{{==}, Tuple{(%e : K.Yes(Sl.Names.free(_, Sl.Defs.names(ds), open)); self_free(open, Sl.Defs.names(ds), open, Pb.within_self(open))), Tuple{(%e : K.Yes(Th.Names.within(open, _)); Pb.within_self(open)), Tuple{(%Hp.with_nil(ds) : {Sl.Defs.heads(D.Defs.keep(_, Sl.Defs.names(ds))) == Sl.Defs.heads(ds) : Defs()}; Sa.heads(ds, Nil{}, Nil{}, {==})), Tuple{self_are(open, ds, hw2), w => g => Gs.holds(i2, q, w, Sp.Names.marked(i2), ks, ea2, +js => hj => g(js, Sol3.in_two(js, ks, open, hj, hk2)))}}}}}}); \{}} : @i3: D.Instance -> @+ea2: {V.Question.ask(q, Sp.Names.marked(i3)) == V.Ask.goals{ks} : V.Ask} -> @+hw2: O.In(Sl.Instance.open(i3), Te.names.book(i3)) -> @+hk2: O.In(ks, Sl.Instance.open(i3)) -> Sl.Partial.True(i3, q, Nil{}, i3)}(i, ea, hw, hk)); \{}}}}}} : @x3: Lk.Tells<i, ks, left, h> -> Sl.Hint.True(i, left, h, q)}(a), trues(rest, i, q, ks, left, ea, b)}

def Fine(i: D.Instance, q: D.Question, left: U32, y: V.Say) -> Type:
  match y:
    case V.Say.found{_}:
      Unit
    case V.Say.unknown{hs}:
      Sigma<Trues(i, q, left, hs), _ => K.Yes(Li.Some_(Sl.Hint, hs))>

def fine_if(b: Bool, -i: D.Instance, -q: D.Question, -left: U32, -room: Bool, -world: List<&2, Bk.Term>, -rest: Unit -> V.Say, h: K.No(b) -> Fine(i, q, left, rest(Unit{}))) -> Fine(i, q, left, V.Say.if(b, room, world, rest)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h({==})

def fine_tried(ts: List<&2, V.Tried>, -i: D.Instance, -q: D.Question, -left: U32, +ks: Names(), +room: Bool, -rest: Unit -> V.Say, h: Fine(i, q, left, rest(Unit{}))) -> Fine(i, q, left, V.Tried.say(ts, ks, room, rest)):
  match ts:
    case Nil{}:
      h
    case Con{+t, +more}:
      fine_if(V.Tried.has(t, ks), i, q, left, room, V.Tried.world(t), u => V.Tried.say(more, ks, room, rest), _ => fine_tried(more, i, q, left, ks, room, rest, h))

# more hints
# ----------

def Known(i: D.Instance, ks: Names(), left: U32, hs: Lk.Hints()) -> Data:
  Sp.And<Lk.All(i, ks, left, hs), K.Yes(Li.Some_(Sl.Hint, hs))>

def best_more(b: V.Best, -i: D.Instance, -ks: Names(), -left: U32, -hs: Lk.Hints(), o: Sp.Best.Ok(i, ks, b), h: Known(i, ks, left, hs)) -> Known(i, ks, left, V.Best.put(b, hs)):
  match b o h:
    case V.Best{_, None{}} _ h:
      h
    case V.Best{_, Some{_}} o Sp.And{a, _}:
      Sp.And{Sp.And{Lk.Tells.best{o}, a}, {==}}

def turns_more(ts: List<&2, V.Turn>, +ks: Names(), +rest: Lk.Hints(), +i: D.Instance, -left: U32, o: Sp.Every(V.Turn, ts, u => Sp.Turn.Ok(i, u)), +h: Known(i, ks, left, rest)) -> Known(i, ks, left, V.Turns.hints(ts, ks, rest)):
  match ts o:
    case Nil{} _:
      h
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more} Sp.And{Sp.And{_, Sp.And{oa, Sp.And{ob, oh}}}, +os}:
      -t1 = Te.append.of2(hints, rest)
      By.bool.of(V.Names.same(js, ks), b => Known(i, ks, left, V.Turn.hints.if(b, u2 => V.Best.put(stay, V.Best.put(split, t1)), v => V.Turns.hints(more, ks, rest))), eb => (+e = Ssolver.same_eq(js, ks, eb); best_more(stay, i, ks, left, V.Best.put(split, t1), (%e : Sp.Best.Ok(i, _, stay); oa), best_more(split, i, ks, left, t1, (%e : Sp.Best.Ok(i, _, split); ob), {\{Sp.And: x => s => (+a3 = hints; Sp.And{Lk.join(a3, i, ks, left, rest, Lk.of_ok(a3, i, ks, left, oh), x), {\{Nil: s; \{Con: _ => _ => {==}; \{}}} : @a2: Lk.Hints() -> K.Yes(Li.Some_(Sl.Hint, Te.append.of2(a2, rest)))}(a3)}); \{}} : @h2: Known(i, ks, left, rest) -> Known(i, ks, left, t1)}(h)))), eb => turns_more(more, ks, rest, i, left, os, h))

def within_is(ks: Names(), +open: Names(), +h: K.Yes(V.Names.within(ks, open))) -> O.In(ks, open):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(open, k), Th.Names.within(rest, open), K.and.l(Th.Names.has(open, k), V.Names.within(rest, open), h), within_is(rest, open, K.and.r(Th.Names.has(open, k), V.Names.within(rest, open), h)))

def goals_fine(g: V.Glance, +i: D.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +q: D.Question, +ks: Names(), +left: U32, +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask},
  +ew: {whole == V.Names.marked(Sl.Instance.open(i), Sp.Names.marked(i)) : Bool}, +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), h: Shows(i, ks, left, g)) -> Fine(i, q, left, V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, turns, room, ks)):
  match g h:
    case V.Glance{_, +clear, +hs} Sp.And{+a, +s}:
      +t2 = V.Turns.hints(turns, ks, hs)
      +t1 = Sl.Instance.open(i)
      +once = V.Names.are_once(ks, Sp.Names.marked(i))
      +inside = V.Names.within(ks, t1)
      +all = V.Goals.put(Bool.and(whole, Bool.and(once, inside)), i, t2)
      fine_if(clear, i, q, left, room, world, u => V.Tried.say(more, ks, room, v => V.Say.unknown{all}), c => fine_tried(more, i, q, left, ks, room, v => V.Say.unknown{all},
        {\{Sp.And: a3 => s2 => Tuple{trues(all, i, q, ks, left, ea, a3), s2}; \{}} : @h4: Known(i, ks, left, all) -> Fine(i, q, left, V.Say.unknown{all})}({\{True: \{True: \{True: hw2 => hk2 => \{Sp.And: a2 => _ => Sp.And{Sp.And{Lk.Tells.self{{==}, hw2({==}), hk2({==})}, a2}, {==}}; \{}}; \{False: hw2 => hk2 => h2 => h2; \{}}}; \{False: _ => hw2 => hk2 => h2 => h2; \{}}}; \{False: _ => _ => hw2 => hk2 => h2 => h2; \{}}} : @whole2: Bool -> @once2: Bool -> @inside2: Bool -> @hw2: (K.Yes(whole2) -> O.In(t1, Te.names.book(i))) -> @hk2: (K.Yes(inside2) -> O.In(ks, t1)) -> @h3: Known(i, ks, left, t2) -> Known(i, ks, left, V.Goals.put(Bool.and(whole2, Bool.and(once2, inside2)), i, t2))}(whole, once, inside, w => Tt.marked_in(t1, Te.names.book(i), (%ew : K.Yes(_); w)), y => within_is(ks, t1, y), turns_more(turns, ks, hs, i, left, us, Sp.And{a, (%c : K.Yes(Bool.or(_, Li.Some_(Sl.Hint, hs))); s)})))))
