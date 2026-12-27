import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../ones.bend as On
import ../proposal.bend as Pr
import ../search.bend as F
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_bare.bend as Ba
import ./costs_say.bend as Cy
import ./costs_want.bend as Wa
import ./hint_ask.bend as Ak
import ./hint_idle.bend as Id
import ./hint_looks.bend as Lk
import ./hint_same.bend as Sm
import ./hint_says.bend as Sy
import ./solver_core.bend as Co
import ./solver_hints.bend as H
import ./solver_limit.bend as Li
import ./solver_page.bend as P
import ./solver_part.bend as Pt
import ./solver_rows.bend as Rw
import ./solver_say.bend as Y
import ./solver_told.bend as To
import ./ones_known.bend as Ok

# Law.Hints
# =========

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Qs() -> Data:
  List<&2, D.Question>

# What is known of one question of the batch
# ------------------------------------------

def or_q(m: Maybe<&1, D.Question>, x: D.Question) -> D.Question:
  match m:
    case Some{q}:
      q
    case None{}:
      x

type One<-a: V.Ask, -open: Names(), -t: V.Tried, -left: U32> is Data:
  One.paid{z: {U32.is_zero(left) == True{} : Bool}}
  One.quiet{h: Sm.Settled(a, open, t)}

def some_q(-x: D.Question, -q: D.Question, e: {Some{x} == Some{q} : Maybe<&1, D.Question>}) -> {x == q : D.Question}:
  Equal.cong(Maybe<&1, D.Question>, D.Question, m => or_q(m, x), Some{x}, Some{q}, e)

def quiet_at(qs: Qs(), at: Nat, +i: D.Instance, +t: V.Tried, -q: D.Question, e: P.At(qs, at, q), h: Sm.Quiet(qs, i, t)) -> Sm.Settled(V.Question.ask(q, Sp.Names.marked(i)), Sl.Instance.open(i), t):
  match qs at h:
    case Nil{} _ _:
      P.no_question(Sm.Settled(V.Question.ask(q, Sp.Names.marked(i)), Sl.Instance.open(i), t), q, e)
    case Con{+x, _} 0n Sp.And{a, _}:
      %some_q(x, q, e) : Sm.Settled(V.Question.ask(_, Sp.Names.marked(i)), Sl.Instance.open(i), t)
      a
    case Con{_, rest} 1n+n Sp.And{_, b}:
      quiet_at(rest, n, i, t, q, e, b)

def one_of(+qs: Qs(), +at: Nat, +i: D.Instance, +t: V.Tried, -q: D.Question, -left: U32, e: P.At(qs, at, q), h: Sm.Ended<i, qs, t, left>) -> One<V.Question.ask(q, Sp.Names.marked(i)), Sl.Instance.open(i), t, left>:
  match h:
    case Sm.Ended.paid{z}:
      One.paid{z}
    case Sm.Ended.quiet{h}:
      One.quiet{quiet_at(qs, at, i, t, q, e, h)}

# a run is told, or no fuel is left
def no_fuel(-x: Sh.Shelf, -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, -fs: List<&2, V.Failed>, -ks: Names(), -open: Names(), -left: U32, k: Wa.Known<x, ps, os, fs, ks, open>, ea: {V.Known.all(ks, ps, os) == False{} : Bool}, ec: {V.Fails.clear(fs, ks, V.Names.part(ks, x)) == False{} : Bool}, et: {V.Fails.told(fs, ks, V.Names.part(ks, x), open) == False{} : Bool}) ->
  {U32.is_zero(left) == True{} : Bool}:
  match k:
    case Wa.Known.all{e}:
      H.true_not({U32.is_zero(left) == True{} : Bool}, V.Known.all(ks, ps, os), e, ea)
    case Wa.Known.clear{e}:
      H.true_not({U32.is_zero(left) == True{} : Bool}, V.Fails.clear(fs, ks, V.Names.part(ks, x)), e, ec)
    case Wa.Known.told{e}:
      H.true_not({U32.is_zero(left) == True{} : Bool}, V.Fails.told(fs, ks, V.Names.part(ks, x), open), e, et)

def zero(-world: List<&2, Bk.Term>, -x: Sh.Shelf, -ps: List<&2, V.Part>, -ones: Nm.Trie<On.One>, -fs: List<&2, V.Failed>, -rs: List<&2, V.Run>, -g: Nm.Trie<V.Glance>, -ks: Names(), -open: Names(), -left: U32, o: One<V.Ask.goals{ks}, open, V.Tried{world, x, ps, ones, fs, rs, g}, left>,
  ea: {V.Known.all(ks, ps, ones) == False{} : Bool}, ec: {V.Fails.clear(fs, ks, V.Names.part(ks, x)) == False{} : Bool}, et: {V.Fails.told(fs, ks, V.Names.part(ks, x), open) == False{} : Bool}) -> {U32.is_zero(left) == True{} : Bool}:
  match o:
    case One.paid{z}:
      z
    case One.quiet{h}:
      no_fuel(x, ps, ones, fs, ks, open, left, h, ea, ec, et)

# What is said of it
# ------------------

def some_names(ks: Names(), -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, h: {V.Known.all(ks, ps, os) == False{} : Bool}) -> {Li.Some_(List<&2, Word(8n)>, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ft({False{} == True{} : Bool}, h)
    case Con{_, _}:
      {==}

def goals_fine(+book: List<&2, Bk.Def>, +open: Names(), +whole: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +q: D.Question, +ks: Names(), +left: U32,
  +ea: {V.Question.ask(q, Sp.Names.marked(D.Instance{book, open})) == V.Ask.goals{ks} : V.Ask}, +eg: {world == V.World.given(open, book) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(D.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, g}),
  +ew: {whole == V.Names.marked(open, Sp.Names.marked(D.Instance{book, open})) : Bool}, +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(D.Instance{book, open}, u)), +o: One<V.Ask.goals{ks}, open, V.Tried{world, x, ps, ones, fs, rs, Nm.Trie.empty{}}, left>) ->
  Sy.Fine(D.Instance{book, open}, q, left, V.Ask.say(V.Ask.goals{ks}, D.Instance{book, open}, Sp.Names.marked(D.Instance{book, open}), Co.Bad(D.Instance{book, open}), whole, V.Tried{world, x, ps, ones, fs, rs, g}, more, turns, room)):
  match tt:
    case Sp.Tried.Of{_, +sf, _, _, +hf, _, _}:
      +i = {D.Instance{book, open} : D.Instance}
      +t = {V.Tried{world, x, ps, ones, fs, rs, g} : V.Tried}
      Sy.fine_if(V.Known.all(ks, ps, ones), i, q, left, room, world, u => V.Goals.say(Cy.Seen(i, t, ks), i, Sp.Names.marked(i), whole, world, more, turns, room, ks),
        +e => Sy.goals_fine(Cy.Seen(i, t, ks), i, whole, world, more, turns, room, q, ks, left, ea, ew, us,
          Sy.saw_shows(Cy.Seen(i, t, ks), book, open, world, x, (%eg : Sp.Shelf.For<x, D.Instance.fill(i, _)>; sf), ps, ones, fs, rs, g, ks, left, (%eg : Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, _, x, f)); hf), some_names(ks, ps, ones, e), Ak.book_in(q, i, ks, ea),
            c => n => zero(world, x, ps, ones, fs, rs, Nm.Trie.empty{}, ks, open, left, o, e, c, n), Cy.saw(t, i, ks, tt))))

def ask_fine(a: V.Ask, +book: List<&2, Bk.Def>, +open: Names(), +whole: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +q: D.Question, +left: U32,
  +ea: {V.Question.ask(q, Sp.Names.marked(D.Instance{book, open})) == a : V.Ask}, +eg: {world == V.World.given(open, book) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(D.Instance{book, open}, V.Tried{world, x, ps, ones, fs, rs, g}),
  +ew: {whole == V.Names.marked(open, Sp.Names.marked(D.Instance{book, open})) : Bool}, +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(D.Instance{book, open}, u)), +o: One<a, open, V.Tried{world, x, ps, ones, fs, rs, Nm.Trie.empty{}}, left>, hb: Ak.Bad.True(D.Instance{book, open}, q, a), hh: Ak.Hard(q, a)) ->
  Sy.Fine(D.Instance{book, open}, q, left, V.Ask.say(a, D.Instance{book, open}, Sp.Names.marked(D.Instance{book, open}), Co.Bad(D.Instance{book, open}), whole, V.Tried{world, x, ps, ones, fs, rs, g}, more, turns, room)):
  match a hb hh:
    case V.Ask.bad{m} hb _:
      Tuple{Tuple{hb(left), Unit{}}, {==}}
    case V.Ask.open{at, tag} _ hh:
      Tuple{Tuple{hh, Unit{}}, {==}}
    case V.Ask.goals{+ks} _ _:
      goals_fine(book, open, whole, world, x, ps, ones, fs, rs, g, more, turns, room, q, ks, left, ea, eg, tt, ew, us, o)

def tried_fine(+i: D.Instance, t: V.Tried, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +q: D.Question, +left: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ew: {whole == V.Names.marked(Sl.Instance.open(i), Sp.Names.marked(i)) : Bool}, +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), +o: One<V.Question.ask(q, Sp.Names.marked(i)), Sl.Instance.open(i), Ba.bare(t), left>) ->
  Sy.Fine(i, q, left, V.Ask.say(V.Question.ask(q, Sp.Names.marked(i)), i, Sp.Names.marked(i), Co.Bad(i), whole, t, more, turns, room)):
  match i t:
    case D.Instance{+book, +open} V.Tried{+world, +x, +ps, +ones, +fs, +rs, +g}:
      ask_fine(V.Question.ask(q, H.Known(book)), book, open, whole, world, x, ps, ones, fs, rs, g, more, turns, room, q, left, {==}, eg, tt, ew, us, o, Ak.bad(q, book, open), Ak.hard(q, H.Known(book)))

def say_fine(c: V.Compiled, +i: D.Instance, +q: D.Question, +room: Bool, +left: U32, rep: Sp.Represents(c, i), +o: One<V.Question.ask(q, Sp.Names.marked(i)), Sl.Instance.open(i), Sm.Core(c), left>) -> Sy.Fine(i, q, left, V.Say.of(c, q, room)):
  match c rep:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, eg, +ew, _, tt, _, us}:
      %Equal.sym(D.Instance, j, i, ei) : Sy.Fine(i, q, left, V.Say.of(V.Compiled{_, names, bad, whole, over, t, more, turns}, q, room))
      %Equal.sym(List<&2, Sl.Hint>, bad, V.Hints.bad(Sl.Instance.book(i), names), eb) : Sy.Fine(i, q, left, V.Say.of(V.Compiled{i, names, _, whole, over, t, more, turns}, q, room))
      %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : Sy.Fine(i, q, left, V.Say.of(V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), whole, over, t, more, turns}, q, room))
      tried_fine(i, t, whole, more, turns, room, q, left, eg, tt, (%en : {whole == V.Names.marked(Sl.Instance.open(i), _) : Bool}; ew), us, o)

# The hints of a page
# -------------------

def listed(hs: List<&2, Sl.Hint>, -i: D.Instance, -q: D.Question, -left: U32, -h: Sl.Hint, x: Sy.Trues(i, q, left, hs), l: Sl.Lists(Sl.Hint, hs, h)) -> Sl.Hint.True(i, left, h, q):
  match hs x l:
    case Nil{} _ l:
      Empty.absurd(Sl.Hint.True(i, left, h, q), l)
    case Con{_, _} Tuple{a, _} Inl{e}:
      %e : Sl.Hint.True(i, left, _, q)
      a
    case Con{_, rest} Tuple{_, b} Inr{l}:
      listed(rest, i, q, left, h, b, l)

def said(y: V.Say, -i: D.Instance, -q: D.Question, -left: U32, -h: Sl.Hint, x: Sy.Fine(i, q, left, y), l: Sl.Lists(Sl.Hint, Y.Say.hints(y), h)) -> Sl.Hint.True(i, left, h, q):
  match y x l:
    case V.Say.found{_} _ l:
      Empty.absurd(Sl.Hint.True(i, left, h, q), l)
    case V.Say.unknown{hs} Tuple{x, _} l:
      listed(hs, i, q, left, h, x, l)

def Found(v: Contract.Verdict) -> Bool:
  match v:
    case Contract.Verdict.Found{}:
      True{}
    case _:
      False{}

def FirstOf(hs: List<&2, Sl.Hint>) -> Type:
  Sigma<Sl.Hint, h => Sl.Lists(Sl.Hint, hs, h)>

def first_of(hs: List<&2, Sl.Hint>, h: {Li.Some_(Sl.Hint, hs) == True{} : Bool}) -> FirstOf(hs):
  match hs:
    case Nil{}:
      K.ff(FirstOf(Nil{}), h)
    case Con{+h, _}:
      Tuple{h, Inl{{==}}}

def has_hint(y: V.Say, -i: D.Instance, -q: D.Question, -left: U32, ev: {Sp.Say.verdict(y) == Contract.Verdict.Unknown{} : Contract.Verdict}, x: Sy.Fine(i, q, left, y)) -> FirstOf(Y.Say.hints(y)):
  match y ev x:
    case V.Say.found{t} ev _:
      K.ft(FirstOf(Y.Say.hints(V.Say.found{t})), Equal.cong(Contract.Verdict, Bool, v => Found(v), Contract.Verdict.Found{}, Contract.Verdict.Unknown{}, ev))
    case V.Say.unknown{hs} _ Tuple{_, s}:
      first_of(hs, s)

# a row of the page: its question, and what is said of it
type Row<-batch: Qs(), -i: D.Instance, -left: U32, -at: Nat, -y: V.Say> is Type:
  Row{q: D.Question, eq: P.At(batch, at, q), x: Sy.Fine(i, q, left, y)}

def row_say(-batch: Qs(), +c: V.Compiled, +i: D.Instance, +room: Bool, +left: U32, -at: Nat, +y: V.Say, rep: Sp.Represents(c, i), o: @q: D.Question -> P.At(batch, at, q) -> One<V.Question.ask(q, Sp.Names.marked(i)), Sl.Instance.open(i), Sm.Core(c), left>, x: Rw.Of<batch, c, room, at, y>) -> Row<batch, i, left, at, y>:
  match x:
    case Rw.Of{+q, +eq, ey}:
      Row{q, eq, (%ey : Sy.Fine(i, q, left, _); say_fine(c, i, q, room, left, rep, o(q, eq)))}

def row(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: D.Instance, +room: Bool, +left: U32, +at: Nat, +y: V.Say, +rep: Sp.Represents(c, i), +en: Sm.Ended<i, batch, Sm.Core(c), left>,
  e: {V.Page.at(V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at) == Some{y} : Maybe<&2, V.Say>}) -> Row<batch, i, left, at, y>:
  row_say(batch, c, i, room, left, at, y, rep, q => eq => one_of(batch, at, i, Sm.Core(c), q, left, eq, en), Rw.of_page(m, batch, next, at, c, room, y, e))

def one_first(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +p: V.Page, +at: Nat, +y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, f: FirstOf(Y.Say.hints(y))) ->
  Sigma<Sl.Hint, h => Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, p, at, h)>:
  match f:
    case Tuple{+h, l}:
      Tuple{h, Y.hint_row(~X, ~make, ~edit, ~propose, ~steps, p, at, h, y, e, l)}

def row_first(+y: V.Say, -batch: Qs(), -i: D.Instance, -left: U32, -at: Nat, ev: {Sp.Say.verdict(y) == Contract.Verdict.Unknown{} : Contract.Verdict}, r: Row<batch, i, left, at, y>) -> FirstOf(Y.Say.hints(y)):
  match r:
    case Row{+q, _, x}:
      has_hint(y, i, q, left, ev, x)

def row_true(+y: V.Say, -batch: Qs(), -i: D.Instance, -left: U32, -at: Nat, -h: Sl.Hint, l: Sl.Lists(Sl.Hint, Y.Say.hints(y), h), r: Row<batch, i, left, at, y>) -> Contract.Asked(D.domain(), batch, at, q => Sl.Hint.True(i, left, h, q)):
  match r:
    case Row{+q, eq, x}:
      Tuple{q, Tuple{eq, said(y, i, q, left, h, x, l)}}

def gives_hint(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: D.Instance, +room: Bool, +left: U32, +rep: Sp.Represents(c, i), +en: Sm.Ended<i, batch, Sm.Core(c), left>, +at: Nat,
  g: Sp.Gives<V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at, Contract.Verdict.Unknown{}>) -> Sigma<Sl.Hint, h => Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at, h)>:
  match g:
    case Sp.Gives{+y, +e, ev}:
      one_first(~X, ~make, ~edit, ~propose, ~steps, V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at, y, e, row_first(y, batch, i, left, at, ev, row(m, batch, next, c, i, room, left, at, y, rep, en, e)))

def hint_holds(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: D.Instance, +room: Bool, +left: U32, +rep: Sp.Represents(c, i), +en: Sm.Ended<i, batch, Sm.Core(c), left>, +at: Nat, +h: Sl.Hint, x: Y.Hinting<V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at, h>) ->
  Contract.Asked(D.domain(), batch, at, q => Sl.Hint.True(i, left, h, q)):
  match x:
    case Y.Hinting{+y, +e, l}:
      row_true(y, batch, i, left, at, h, l, row(m, batch, next, c, i, room, left, at, y, rep, en, e))

# The law
# -------

def solved(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, +next: Nat, +i: D.Instance, +batch: Qs(), +limits: Contract.Limits, +left: U32, -s: F.Session<X>, -done: Bool, +rep: Sp.Represents(c, i), +en: Sm.Ended<i, batch, Sm.Core(c), left>) ->
  Sl.Hints.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, i, batch, Contract.Solved{P.The(c, D.Questions.drop(next, batch), next, limits), s, left, done}):
  Tuple{+at => g => gives_hint(~X, ~make, ~edit, ~propose, ~steps, P.Limits.m(limits), batch, next, c, i, P.Limits.room(limits), left, rep, en, at, g),
    +at => +h => x => hint_holds(P.Limits.m(limits), batch, next, c, i, P.Limits.room(limits), left, rep, en, at, h, Y.row_hint(~X, ~make, ~edit, ~propose, ~steps, P.The(c, D.Questions.drop(next, batch), next, limits), at, h, x))}

def of_page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, i: D.Instance, +batch: Qs(), +limits: Contract.Limits, -page: V.Page, -s: F.Session<X>, +left: U32, -done: Bool, h: Sm.Page<i, batch, limits, page, left>) -> Sl.Hints.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, i, batch, Contract.Solved{page, s, left, done}):
  match h:
    case Sm.Page{+c, +next, +r, +en, ep}:
      +i = i
      %Equal.sym(V.Page, page, P.The(c, D.Questions.drop(next, batch), next, limits), ep) : Sl.Hints.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, i, batch, Contract.Solved{_, s, left, done})
      solved(~X, ~make, ~edit, ~propose, ~steps, c, next, i, batch, limits, left, s, done, r, en)

# Law.Hints, whole
def law_hints(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Hints(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  +i => +batch => implied => s => h => +fuel => +limits => Sm.page_ends(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, h, fuel, limits, +c => +again => st => r => hs => G => k => Id.work_ends(c, i, fuel, batch, again, st, r, hs, G, k),
    x => Sl.Hints.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, i, batch, x), page => s2 => +left => done => h2 => of_page(~X, ~make, ~edit, ~propose, ~steps, i, batch, limits, page, s2, left, done, h2))
