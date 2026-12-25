import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../ones.bend as On
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../turns.bend as T
import ./costs_say.bend as Cy
import ./costs_want.bend as Wa
import ./hint_ask.bend as Ak
import ./keep_parts.bend as Kp
import ./hint_goals.bend as Gs
import ./hint_looks.bend as Lk
import ./hint_partial.bend as Hp
import ./hint_same.bend as Sm
import ./hint_shape.bend as Sa
import ./checks_bare.bend as Ba
import ./checks_go.bend as Go
import ./solver_core.bend as Co
import ./solver_hints.bend as H
import ./solver_limit.bend as Li
import ./solver_look.bend as Lo
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_say.bend as Y
import ./solver_told.bend as To
import ./solver_bodies.bend as Bo
import ./solver_turn.bend as Tt

# There is a hint, and each one is known
# ======================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# A part of names of the book has a def
# -------------------------------------

def some_if(b: Bool, -d: Bk.Def, -kept: Defs(), h: {b == False{} : Bool} -> Is(Li.Some_(Bk.Def, kept))) -> Is(Li.Some_(Bk.Def, D.Defs.keep.if(b, d, kept))):
  match b:
    case True{}:
      {==}
    case False{}:
      h({==})

def not_here(a: Bool, -r: Names(), +n: Name(), +k: Name(), ea: {Sd.Name.is_eq(n, k) == a : Bool}, +hr: Lk.Has(r, k), hn: {Th.Names.has(r, n) == False{} : Bool}, -more: Bool, h: Is(Bool.or(a, more))) -> Is(more):
  match a:
    case True{}:
      H.true_not(Is(more), Th.Names.has(r, k), hr, (%Np.name.eq(n, k, ea) : {Th.Names.has(r, _) == False{} : Bool}; hn))
    case False{}:
      h

def kept_some(ds: Defs(), +r: Names(), +k: Name(), +hr: Lk.Has(r, k), h: Lk.Has(Sl.Defs.names(ds), k)) -> Is(Li.Some_(Bk.Def, D.Defs.keep(ds, r))):
  match ds:
    case Nil{}:
      K.ff(Is(False{}), h)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      some_if(Th.Names.has(r, n), Bk.Def{n, T, v, o}, D.Defs.keep(rest, r), e => kept_some(rest, r, k, hr, not_here(Sd.Name.is_eq(n, k), r, n, k, {==}, hr, e, Th.Names.has(Sl.Defs.names(rest), k), h)))

def first_has(ks: Names(), hn: Is(Li.Some_(Name(), ks))) -> Lk.Has(ks, V.Name.first(ks)):
  match ks:
    case Nil{}:
      K.ff(Lk.Has(Nil{}, V.Name.first(Nil{})), hn)
    case Con{+k, +rest}:
      Lk.or_left(Sd.Name.is_eq(k, k), Th.Names.has(rest, k), Np.name.refl(k))

def part_some(+book: Defs(), +open: Names(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, To.Filled(book, open)>, +ks: Names(), +hn: Is(Li.Some_(Name(), ks)), +hk: O.In(ks, Sl.Defs.names(book))) -> Is(Li.Some_(Bk.Def, V.Part.book(Pt.P(x, ks), x))):
  +ds = To.Filled(book, open)
  +k = V.Name.first(ks)
  +hd = {(%Equal.sym(Names(), Sl.Defs.names(ds), Sl.Defs.names(book), H.fill_names(book, open, V.World.given(open, book))) : Lk.Has(_, k); Lk.first_in(ks, Sl.Defs.names(book), hn, hk)) : Lk.Has(Sl.Defs.names(ds), k)}
  %Equal.sym(Defs(), V.Part.book(Pt.P(x, ks), x), D.Defs.keep(ds, Pt.C(x, ks)), Pt.book_is(x, ds, sf, ks)) : Is(Li.Some_(Bk.Def, _))
  kept_some(ds, Pt.C(x, ks), k, Pt.asked(x, ds, sf, ks, k, first_has(ks, hn), hd), hd)

# A look
# ------

def Shows(-i: S.Instance, -ks: Names(), -left: U32, g: V.Glance) -> Data:
  match g:
    case V.Glance{_, clear, hs}:
      Sp.And<Lk.All(i, ks, left, hs), Is(Bool.or(clear, Li.Some_(Sl.Hint, hs)))>

def shows_if(clear: Bool, -i: S.Instance, +ks: Names(), -left: U32, -hs: Unit -> Lk.Hints(), h: {clear == False{} : Bool} -> Lk.All(i, ks, left, hs(Unit{})), s: Is(Li.Some_(Sl.Hint, hs(Unit{})))) -> Shows(i, ks, left, V.Glance.if(clear, ks, hs)):
  match clear:
    case True{}:
      Sp.And{Unit{}, {==}}
    case False{}:
      Sp.And{h({==}), s}

def look_shows(+book: Defs(), +open: Names(), +world: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, To.Filled(book, open)>, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +ks: Names(), -left: U32,
  hf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(S.Instance{book, open}, V.World.given(open, book), x, f)), +hn: Is(Li.Some_(Name(), ks)), +hk: O.In(ks, Sl.Defs.names(book)), hz: {V.Fails.clear(fs, ks, Pt.P(x, ks)) == False{} : Bool} -> {V.Fails.told(fs, ks, Pt.P(x, ks), open) == False{} : Bool} -> Is(U32.is_zero(left))) ->
  Shows(S.Instance{book, open}, ks, left, Lo.Look(S.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, g}, ks)):
  +t = {V.Tried{world, x, ps, ones, fs, rs, g} : V.Tried}
  +bad = V.Hints.bad(book, H.Known(book))
  shows_if(V.Fails.clear(fs, ks, Pt.P(x, ks)), S.Instance{book, open}, ks, left, u => V.Tried.hints(t, open, H.Known(book), bad, ks, Pt.P(x, ks)),
    c => Lk.looks(book, open, world, x, sf, ps, ones, fs, rs, g, ks, left, hf, hn, hk, hz(c)), Li.hints_some(t, open, H.Known(book), bad, ks, Pt.P(x, ks), part_some(book, open, x, sf, ks, hn, hk)))

def told_not(-G: Data, -b: Bool, h: Is(b), e: {b == False{} : Bool}) -> G:
  H.true_not(G, b, h, e)

# a new look or a kept one
def saw_shows(-g: V.Glance, +book: Defs(), +open: Names(), +world: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, To.Filled(book, open)>, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +gs: Nm.Trie<V.Glance>, +ks: Names(), -left: U32,
  hf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(S.Instance{book, open}, V.World.given(open, book), x, f)), +hn: Is(Li.Some_(Name(), ks)), +hk: O.In(ks, Sl.Defs.names(book)), hz: {V.Fails.clear(fs, ks, Pt.P(x, ks)) == False{} : Bool} -> {V.Fails.told(fs, ks, Pt.P(x, ks), open) == False{} : Bool} -> Is(U32.is_zero(left)),
  s: Cy.Saw<g, V.Tried{world, x, ps, ones, fs, rs, gs}, S.Instance{book, open}, ks>) -> Shows(S.Instance{book, open}, ks, left, g):
  match s:
    case Cy.Saw.new{e}:
      %Equal.sym(V.Glance, g, Lo.Look(S.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, gs}, ks), e) : Shows(S.Instance{book, open}, ks, left, _)
      look_shows(book, open, world, x, sf, ps, ones, fs, rs, gs, ks, left, hf, hn, hk, hz)
    case Cy.Saw.told{+h, e}:
      %Equal.sym(V.Glance, g, Lo.Look(S.Instance{book, open}, Lo.Bare(x, fs), ks), e) : Shows(S.Instance{book, open}, ks, left, _)
      look_shows(book, open, Nil{}, x, sf, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}, ks, left, hf, hn, hk, _ => n => told_not(Is(U32.is_zero(left)), V.Fails.told(fs, ks, Pt.P(x, ks), open), h, n))

# The instance as its own partial result
# --------------------------------------

def self_are_at(+ds: Defs(), +k: Name(), -rest: Names(), m: Maybe<Bk.Def>, e: {Ev.Book.get(ds, k) == m : Maybe<Bk.Def>}, hm: {Maybe.is_some(&1, Bk.Def, m) == True{} : Bool}, hk: Lk.Has(Sl.Defs.names(ds), k), go: Sl.Goals.Are(Sl.Defs.names(ds), ds, rest)) -> Sl.Goals.Are(Sl.Defs.names(ds), ds, Con{k, rest}):
  match m:
    case Some{d}:
      Tuple{d, Tuple{e, Tuple{Inl{hk}, go}}}
    case None{}:
      K.ff(Sl.Goals.Are(Sl.Defs.names(ds), ds, Con{k, rest}), hm)

def self_are(goals: Names(), +ds: Defs(), +h: O.In(goals, Sl.Defs.names(ds))) -> Sl.Goals.Are(Sl.Defs.names(ds), ds, goals):
  match goals:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      +hk = K.and.l(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(rest, Sl.Defs.names(ds)), h)
      self_are_at(ds, k, rest, Ev.Book.get(ds, k), {==}, Equal.trans(Bool, Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)), Th.Names.has(Sl.Defs.names(ds), k), True{}, Kp.get_named(ds, k), hk), hk,
        self_are(rest, ds, K.and.r(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(rest, Sl.Defs.names(ds)), h)))

def self_free(ks: Names(), +names: Names(), +open: Names(), +h: O.In(ks, open)) -> Is(Sl.Names.free(ks, names, open)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Bool.or(Th.Names.has(open, k), Bool.not(Th.Names.has(names, k))), Sl.Names.free(rest, names, open),
        Lk.or_left(Th.Names.has(open, k), Bool.not(Th.Names.has(names, k)), K.and.l(Th.Names.has(open, k), Th.Names.within(rest, open), h)),
        self_free(rest, names, open, K.and.r(Th.Names.has(open, k), Th.Names.within(rest, open), h)))

def self_true(+ds: Defs(), +open: Names(), +q: S.Question, +ks: Names(), +ea: {V.Question.ask(q, Sp.Names.marked(S.Instance{ds, open})) == V.Ask.goals{ks} : V.Ask}, +hw: O.In(open, Sl.Defs.names(ds)), +hk: O.In(ks, open)) -> Sl.Partial.True(S.Instance{ds, open}, q, Nil{}, S.Instance{ds, open}):
  +i = {S.Instance{ds, open} : S.Instance}
  +e = Equal.sym(Names(), List.append(&2, Name(), open, Nil{}), open, Go.app_nil(open))
  Tuple{Bo.question_known(q, i, Sp.Names.marked(i), ks, {==}, ea),
    Tuple{{==},
      Tuple{(%e : Is(Sl.Names.free(_, Sl.Defs.names(ds), open)); self_free(open, Sl.Defs.names(ds), open, Pb.within_self(open))),
        Tuple{(%e : Is(Th.Names.within(open, _)); Pb.within_self(open)),
          Tuple{(%Hp.with_nil(ds) : {Sl.Defs.heads(D.Defs.keep(_, Sl.Defs.names(ds))) == Sl.Defs.heads(ds) : Defs()}; Sa.heads(ds, Nil{}, Nil{}, {==})),
            Tuple{self_are(open, ds, hw),
              +w => g => Gs.holds(i, q, w, Sp.Names.marked(i), ks, ea, Gs.given_in(D.Instance.fill(i, w), ks, open, hk, g))}}}}}}

# What is known of a hint makes it true
# -------------------------------------

def partial_is(-i: S.Instance, -q: S.Question, -left: U32, -h: Sl.Hint, -all: List<&2, Sl.Choice>, -new: List<&2, Sh.New>, -ds: Defs(), -open: Names(), +e: {h == Sl.Hint.partial{Sh.Choices.names(all), Hp.Next(ds, open, all, new)} : Sl.Hint}, m: Hp.Means(i, q, h)) -> Sl.Hint.True(i, left, h, q):
  %Equal.sym(Sl.Hint, h, Sl.Hint.partial{Sh.Choices.names(all), Hp.Next(ds, open, all, new)}, e) : Sl.Hint.True(i, left, _, q)
  (%e : Hp.Means(i, q, _); m)

def best_at(i: S.Instance, -q: S.Question, -left: U32, +h: Sl.Hint, -ks: Names(), x: Sp.Partial.Of<i, ks, h>, m: Hp.Means(i, q, h)) -> Sl.Hint.True(i, left, h, q):
  match i x:
    case S.Instance{+ds, +open} Sp.Partial.Of{_, _, +all, +new, _, _, _, _, _, +eh, _, _}:
      partial_is(S.Instance{ds, open}, q, left, h, all, new, ds, open, Equal.trans(Sl.Hint, h, T.Partial.of(S.Instance{ds, open}, all, new), Sl.Hint.partial{Sh.Choices.names(all), Hp.Next(ds, open, all, new)}, eh, Hp.hint_of(all, new, ds, open)), m)

def best_true(+i: S.Instance, +q: S.Question, +ks: Names(), -left: U32, +h: Sl.Hint, +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, +x: Sp.Partial.Of<i, ks, h>) -> Sl.Hint.True(i, left, h, q):
  best_at(i, q, left, h, ks, x, Hp.best(i, q, ks, h, ea, x))

def self_of(i: S.Instance, +q: S.Question, +ks: Names(), +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, +hw: O.In(Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))), +hk: O.In(ks, Sl.Instance.open(i))) -> Sl.Partial.True(i, q, Nil{}, i):
  match i:
    case S.Instance{+ds, +open}:
      self_true(ds, open, q, ks, ea, hw, hk)

def means(+i: S.Instance, +q: S.Question, +ks: Names(), +left: U32, +h: Sl.Hint, +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, x: Lk.Tells<i, ks, left, h>) -> Sl.Hint.True(i, left, h, q):
  match x:
    case Lk.Tells.ok{x}:
      H.hint_true(i, h, left, q, x)
    case Lk.Tells.twice{+k, eh, +hk, +hc}:
      %Equal.sym(Sl.Hint, h, Sl.Hint.twice{None{}, k}, eh) : Sl.Hint.True(i, left, _, q)
      Tuple{O.has_in(ks, Sl.Question.names(q), k, Ak.names_in(q, Sp.Names.marked(i), ks, ea), hk), hc}
    case Lk.Tells.fuel{+k, +n, eh, +hk, +z}:
      %Equal.sym(Sl.Hint, h, Sl.Hint.fuel{k, n}, eh) : Sl.Hint.True(i, left, _, q)
      Tuple{hk, z}
    case Lk.Tells.best{x}:
      best_true(i, q, ks, left, h, ea, x)
    case Lk.Tells.self{eh, hw, hk}:
      %Equal.sym(Sl.Hint, h, Sl.Hint.partial{Nil{}, i}, eh) : Sl.Hint.True(i, left, _, q)
      self_of(i, q, ks, ea, hw, hk)

# What is said of a question
# --------------------------

def Trues(i: S.Instance, q: S.Question, left: U32, hs: Lk.Hints()) -> Type:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      Sigma<Sl.Hint.True(i, left, h, q), _ => Trues(i, q, left, rest)>

def trues(hs: Lk.Hints(), +i: S.Instance, +q: S.Question, +ks: Names(), +left: U32, +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, x: Lk.All(i, ks, left, hs)) -> Trues(i, q, left, hs):
  match hs x:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Sp.And{a, b}:
      Tuple{means(i, q, ks, left, h, ea, a), trues(rest, i, q, ks, left, ea, b)}

def Fine(i: S.Instance, q: S.Question, left: U32, y: V.Say) -> Type:
  match y:
    case V.Say.found{_}:
      Unit
    case V.Say.unknown{hs}:
      Sigma<Trues(i, q, left, hs), _ => Is(Li.Some_(Sl.Hint, hs))>

def fine_if(b: Bool, -i: S.Instance, -q: S.Question, -left: U32, -room: Bool, -world: List<&2, Bk.Term>, -rest: Unit -> V.Say, h: {b == False{} : Bool} -> Fine(i, q, left, rest(Unit{}))) -> Fine(i, q, left, V.Say.if(b, room, world, rest)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h({==})

def fine_tried(ts: List<&2, V.Tried>, -i: S.Instance, -q: S.Question, -left: U32, +ks: Names(), +room: Bool, -rest: Unit -> V.Say, h: Fine(i, q, left, rest(Unit{}))) -> Fine(i, q, left, V.Tried.say(ts, ks, room, rest)):
  match ts:
    case Nil{}:
      h
    case Con{+t, +more}:
      fine_if(V.Tried.has(t, ks), i, q, left, room, V.Tried.world(t), u => V.Tried.say(more, ks, room, rest), _ => fine_tried(more, i, q, left, ks, room, rest, h))

# more hints
# ----------

def Known(i: S.Instance, ks: Names(), left: U32, hs: Lk.Hints()) -> Data:
  Sp.And<Lk.All(i, ks, left, hs), Is(Li.Some_(Sl.Hint, hs))>

def best_more(b: V.Best, -i: S.Instance, -ks: Names(), -left: U32, -hs: Lk.Hints(), o: Sp.Best.Ok(i, ks, b), h: Known(i, ks, left, hs)) -> Known(i, ks, left, V.Best.put(b, hs)):
  match b o h:
    case V.Best{_, None{}} _ h:
      h
    case V.Best{_, Some{h0}} o Sp.And{a, _}:
      Sp.And{Sp.And{Lk.Tells.best{o}, a}, {==}}

def more_some(a: Lk.Hints(), -b: Lk.Hints(), h: Is(Li.Some_(Sl.Hint, b))) -> Is(Li.Some_(Sl.Hint, List.append(&2, Sl.Hint, a, b))):
  match a:
    case Nil{}:
      h
    case Con{_, _}:
      {==}

def ok_more(a: Lk.Hints(), +i: S.Instance, -ks: Names(), -left: U32, -hs: Lk.Hints(), o: H.Listed(i, a), h: Known(i, ks, left, hs)) -> Known(i, ks, left, List.append(&2, Sl.Hint, a, hs)):
  match h:
    case Sp.And{x, s}:
      +a = a
      Sp.And{Lk.join(a, i, ks, left, hs, Lk.of_ok(a, i, ks, left, o), x), more_some(a, hs, s)}

def turn_if(b: Bool, +js: Names(), +ks: Names(), +stay: V.Best, +split: V.Best, +hints: Lk.Hints(), +more: List<&2, V.Turn>, +rest: Lk.Hints(), +i: S.Instance, -left: U32, eb: {V.Names.same(js, ks) == b : Bool}, oa: Sp.Best.Ok(i, js, stay), ob: Sp.Best.Ok(i, js, split), oh: H.Listed(i, hints), h: Known(i, ks, left, rest),
  go: Known(i, ks, left, rest) -> Known(i, ks, left, V.Turns.hints(more, ks, rest))) -> Known(i, ks, left, V.Turn.hints.if(b, u => V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest))), v => V.Turns.hints(more, ks, rest))):
  match b:
    case True{}:
      +e = Go.names_eq(js, ks, eb)
      best_more(stay, i, ks, left, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest)), (%e : Sp.Best.Ok(i, _, stay); oa),
        best_more(split, i, ks, left, List.append(&2, Sl.Hint, hints, rest), (%e : Sp.Best.Ok(i, _, split); ob), ok_more(hints, i, ks, left, rest, oh, h)))
    case False{}:
      go(h)

def turns_more(ts: List<&2, V.Turn>, +ks: Names(), +rest: Lk.Hints(), +i: S.Instance, -left: U32, o: Sp.Every(V.Turn, ts, u => Sp.Turn.Ok(i, u)), h: Known(i, ks, left, rest)) -> Known(i, ks, left, V.Turns.hints(ts, ks, rest)):
  match ts o:
    case Nil{} _:
      h
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more} Sp.And{Sp.And{_, Sp.And{oa, Sp.And{ob, oh}}}, +os}:
      turn_if(V.Names.same(js, ks), js, ks, stay, split, hints, more, rest, i, left, {==}, oa, ob, oh, h, y => turns_more(more, ks, rest, i, left, os, y))

def within_is(ks: Names(), +open: Names(), +h: Is(V.Names.within(ks, open))) -> O.In(ks, open):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(open, k), Th.Names.within(rest, open), K.and.l(Th.Names.has(open, k), V.Names.within(rest, open), h), within_is(rest, open, K.and.r(Th.Names.has(open, k), V.Names.within(rest, open), h)))

def put_more(whole: Bool, once: Bool, inside: Bool, +i: S.Instance, +ks: Names(), -left: U32, -hs: Lk.Hints(), hw: {whole == True{} : Bool} -> O.In(Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))), hk: {inside == True{} : Bool} -> O.In(ks, Sl.Instance.open(i)), h: Known(i, ks, left, hs)) ->
  Known(i, ks, left, V.Goals.put(Bool.and(whole, Bool.and(once, inside)), i, hs)):
  match whole once inside h:
    case True{} True{} True{} Sp.And{a, _}:
      Sp.And{Sp.And{Lk.Tells.self{{==}, hw({==}), hk({==})}, a}, {==}}
    case True{} True{} False{} h:
      h
    case True{} False{} _ h:
      h
    case False{} _ _ h:
      h

def fine_known(+hs: Lk.Hints(), +i: S.Instance, +q: S.Question, +ks: Names(), +left: U32, +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, h: Known(i, ks, left, hs)) -> Fine(i, q, left, V.Say.unknown{hs}):
  match h:
    case Sp.And{a, s}:
      Tuple{trues(hs, i, q, ks, left, ea, a), s}

def goals_fine(g: V.Glance, +i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +q: S.Question, +ks: Names(), +left: U32, +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask},
  +ew: {whole == V.Names.marked(Sl.Instance.open(i), Sp.Names.marked(i)) : Bool}, +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), h: Shows(i, ks, left, g)) -> Fine(i, q, left, V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, turns, room, ks)):
  match g h:
    case V.Glance{_, +clear, +hs} Sp.And{+a, +s}:
      +once = V.Names.are_once(ks, Sp.Names.marked(i))
      +inside = V.Names.within(ks, Sl.Instance.open(i))
      +all = V.Goals.put(Bool.and(whole, Bool.and(once, inside)), i, V.Turns.hints(turns, ks, hs))
      fine_if(clear, i, q, left, room, world, u => V.Tried.say(more, ks, room, v => V.Say.unknown{all}), c => fine_tried(more, i, q, left, ks, room, v => V.Say.unknown{all},
        fine_known(all, i, q, ks, left, ea, put_more(whole, once, inside, i, ks, left, V.Turns.hints(turns, ks, hs),
          w => Tt.marked_in(Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i)), (%ew : Is(_); w)), y => within_is(ks, Sl.Instance.open(i), y),
          turns_more(turns, ks, hs, i, left, us, Sp.And{a, (%c : Is(Bool.or(_, Li.Some_(Sl.Hint, hs))); s)})))))
