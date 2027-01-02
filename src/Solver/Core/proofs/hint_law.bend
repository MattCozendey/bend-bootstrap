import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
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

# Law.Hints
# =========

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Qs() -> Data:
  List<&2, D.Question>

type One<-a: V.Ask, -open: Names(), -t: V.Tried, -left: U32> is Data:
  One.paid{z: {U32.is_zero(left) == True{} : Bool}}
  One.quiet{h: Sm.Settled(a, open, t)}

def quiet_at(qs: Qs(), at: Nat, +i: D.Instance, +t: V.Tried, -q: D.Question, e: P.At(qs, at, q), h: Sm.Quiet(qs, i, t)) -> Sm.Settled(V.Question.ask(q, Sp.Names.marked(i)), Sl.Instance.open(i), t):
  match qs at h:
    case Nil{} _ _:
      P.no_question(Sm.Settled(V.Question.ask(q, Sp.Names.marked(i)), Sl.Instance.open(i), t), q, e)
    case Con{+x, _} 0n Sp.And{a, _}:
      %Equal.cong(Maybe<&1, D.Question>, D.Question, m => {\{Some: q2 => q2; \{None: x; \{}}} : @m2: Maybe<&1, D.Question> -> D.Question}(m), Some{x}, Some{q}, e) : Sm.Settled(V.Question.ask(_, Sp.Names.marked(i)), Sl.Instance.open(i), t)
      a
    case Con{_, rest} 1n+n Sp.And{_, b}:
      quiet_at(rest, n, i, t, q, e, b)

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

def Found(v: Contract.Verdict) -> Bool:
  match v:
    case Contract.Verdict.Found{}:
      True{}
    case _:
      False{}

def FirstOf(hs: List<&2, Sl.Hint>) -> Type:
  Sigma<Sl.Hint, h => Sl.Lists(Sl.Hint, hs, h)>

# a row of the page: its question, and what is said of it
type Row<-batch: Qs(), -i: D.Instance, -left: U32, -at: Nat, -y: V.Say> is Type:
  Row{q: D.Question, eq: P.At(batch, at, q), x: Sy.Fine(i, q, left, y)}

def row(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: D.Instance, +room: Bool, +left: U32, +at: Nat, +y: V.Say, +rep: Sp.Represents(c, i), +en: Sm.Ended<i, batch, Sm.Core(c), left>,
  e: {V.Page.at(V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at) == Some{y} : Maybe<&2, V.Say>}) -> Row<batch, i, left, at, y>:
  {\{Rw.Of: +q2 => +eq2 => ey => Row{q2, eq2, (%ey : Sy.Fine(i, q2, left, _); {\{V.Compiled: +j => +names => +bad => +whole => +over => +t => +more => +turns => \{Sp.Compiled.Of: ei => +en2 => eb => +eg => +ew => _ => tt => _ => us => +o5 => (%Equal.sym(D.Instance, j, i, ei) : Sy.Fine(i, q2, left, V.Say.of(V.Compiled{_, names, bad, whole, over, t, more, turns}, q2, room)); %Equal.sym(List<&2, Sl.Hint>, bad, V.Hints.bad(Sl.Instance.book(i), names), eb) : Sy.Fine(i, q2, left, V.Say.of(V.Compiled{i, names, _, whole, over, t, more, turns}, q2, room)); %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en2) : Sy.Fine(i, q2, left, V.Say.of(V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), whole, over, t, more, turns}, q2, room)); {\{D.Instance: +book => +open => \{V.Tried: +world => +x2 => +ps => +ones => +fs => +rs => +g => +eg2 => +tt3 => +ew2 => +us2 => +o4 => {\{V.Ask.bad: _ => +ea2 => +o3 => hb2 => _ => Tuple{Tuple{hb2(left), Unit{}}, {==}}; \{V.Ask.open: _ => _ => +ea2 => +o3 => _ => hh2 => Tuple{Tuple{hh2, Unit{}}, {==}}; \{V.Ask.goals: +ks => +ea2 => +o3 => _ => _ => {\{Sp.Tried.Of: +w3278 => +sf => +w3279 => +w3280 => +hf => +w3281 => +w3282 => (+i2 = {D.Instance{book, open} : D.Instance}; +t2 = {V.Tried{world, x2, ps, ones, fs, rs, g} : V.Tried}; Sy.fine_if(V.Known.all(ks, ps, ones), i2, q2, left, room, world, u2 => V.Goals.say(Cy.Seen(i2, t2, ks), i2, Sp.Names.marked(i2), whole, world, more, turns, room, ks), +e3 => Sy.goals_fine(Cy.Seen(i2, t2, ks), i2, whole, world, more, turns, room, q2, ks, left, ea2, ew2, us2, Sy.saw_shows(Cy.Seen(i2, t2, ks), book, open, world, x2, (%eg2 : Sp.Shelf.For<x2, D.Instance.fill(i2, _)>; sf), ps, ones, fs, rs, g, ks, left, (%eg2 : Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i2, _, x2, f)); hf), {\{Nil: h22 => K.ft({False{} == True{} : Bool}, h22); \{Con: _ => _ => h22 => {==}; \{}}} : @ks2: Names() -> @h22: {V.Known.all(ks2, ps, ones) == False{} : Bool} -> {Li.Some_(List<&2, Word(8n)>, ks2) == True{} : Bool}}(ks, e3), Ak.book_in(q2, i2, ks, ea2), c2 => n => {\{One.paid: z2 => z2; \{One.quiet: \{Wa.Known.all: e2 => H.true_not({U32.is_zero(left) == True{} : Bool}, V.Known.all(ks, ps, ones), e2, e3); \{Wa.Known.clear: e2 => H.true_not({U32.is_zero(left) == True{} : Bool}, V.Fails.clear(fs, ks, V.Names.part(ks, x2)), e2, c2); \{Wa.Known.told: e2 => H.true_not({U32.is_zero(left) == True{} : Bool}, V.Fails.told(fs, ks, V.Names.part(ks, x2), open), e2, n); \{}}}}; \{}}} : @o2: One<V.Ask.goals{ks}, open, V.Tried{world, x2, ps, ones, fs, rs, Nm.Trie.empty{}}, left> -> {U32.is_zero(left) == True{} : Bool}}(o3), Cy.saw(t2, i2, ks, Sp.Tried.Of{w3278, sf, w3279, w3280, hf, w3281, w3282}))))); \{}} : @+tt2: Sp.Tried.Ok(D.Instance{book, open}, V.Tried{world, x2, ps, ones, fs, rs, g}) -> Sy.Fine(D.Instance{book, open}, q2, left, V.Ask.say(V.Ask.goals{ks}, D.Instance{book, open}, Sp.Names.marked(D.Instance{book, open}), Co.Bad(D.Instance{book, open}), whole, V.Tried{world, x2, ps, ones, fs, rs, g}, more, turns, room))}(tt3); \{}}}} : @a2: V.Ask -> @+ea2: {V.Question.ask(q2, Sp.Names.marked(D.Instance{book, open})) == a2 : V.Ask} -> @+o3: One<a2, open, V.Tried{world, x2, ps, ones, fs, rs, Nm.Trie.empty{}}, left> -> @hb3: Ak.Bad.True(D.Instance{book, open}, q2, a2) -> @hh3: Ak.Hard(q2, a2) -> Sy.Fine(D.Instance{book, open}, q2, left, V.Ask.say(a2, D.Instance{book, open}, Sp.Names.marked(D.Instance{book, open}), Co.Bad(D.Instance{book, open}), whole, V.Tried{world, x2, ps, ones, fs, rs, g}, more, turns, room))}(V.Question.ask(q2, H.Known(book)), {==}, o4, Ak.bad(q2, book, open), Ak.hard(q2, H.Known(book))); \{}}; \{}} : @+i3: D.Instance -> @t3: V.Tried -> @+eg2: {V.Tried.world(t3) == V.World.given(Sl.Instance.open(i3), Sl.Instance.book(i3)) : List<&2, Bk.Term>} -> @+tt3: Sp.Tried.Ok(i3, t3) -> @+ew2: {whole == V.Names.marked(Sl.Instance.open(i3), Sp.Names.marked(i3)) : Bool} -> @+us2: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i3, u)) -> @+o4: One<V.Question.ask(q2, Sp.Names.marked(i3)), Sl.Instance.open(i3), Ba.bare(t3), left> -> Sy.Fine(i3, q2, left, V.Ask.say(V.Question.ask(q2, Sp.Names.marked(i3)), i3, Sp.Names.marked(i3), Co.Bad(i3), whole, t3, more, turns, room))}(i, t, eg, tt, (%en2 : {whole == V.Names.marked(Sl.Instance.open(i), _) : Bool}; ew), us, o5)); \{}}; \{}} : @c3: V.Compiled -> @rep2: Sp.Represents(c3, i) -> @+o5: One<V.Question.ask(q2, Sp.Names.marked(i)), Sl.Instance.open(i), Sm.Core(c3), left> -> Sy.Fine(i, q2, left, V.Say.of(c3, q2, room))}(c, rep, {\{Sm.Ended.paid: z => One.paid{z}; \{Sm.Ended.quiet: h2 => One.quiet{quiet_at(batch, at, i, Sm.Core(c), q2, eq2, h2)}; \{}}} : @h3: Sm.Ended<i, batch, Sm.Core(c), left> -> One<V.Question.ask(q2, Sp.Names.marked(i)), Sl.Instance.open(i), Sm.Core(c), left>}(en)))}; \{}} : @x3: Rw.Of<batch, c, room, at, y> -> Row<batch, i, left, at, y>}(Rw.of_page(m, batch, next, at, c, room, y, e))

def one_first(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +p: V.Page, +at: Nat, +y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, f: FirstOf(Y.Say.hints(y))) ->
  Sigma<Sl.Hint, h => Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, p, at, h)>:
  match f:
    case Tuple{+h, l}:
      Tuple{h, Y.hint_row(~X, ~make, ~edit, ~propose, ~steps, p, at, h, y, e, l)}

def gives_hint(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: D.Instance, +room: Bool, +left: U32, +rep: Sp.Represents(c, i), +en: Sm.Ended<i, batch, Sm.Core(c), left>, +at: Nat,
  g: Sp.Gives<V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at, Contract.Verdict.Unknown{}>) -> Sigma<Sl.Hint, h => Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at, h)>:
  match g:
    case Sp.Gives{+y, +e, ev}:
      one_first(~X, ~make, ~edit, ~propose, ~steps, V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at, y, e, {\{Row: +q => _ => x => {\{V.Say.found: +w3283 => ev2 => _ => K.ft(FirstOf(Y.Say.hints(V.Say.found{w3283})), Equal.cong(Contract.Verdict, Bool, v => Found(v), Contract.Verdict.Found{}, Contract.Verdict.Unknown{}, ev2)); \{V.Say.unknown: hs => _ => \{Tuple: _ => s => {\{Nil: h3 => K.ff(FirstOf(Nil{}), h3); \{Con: +h2 => _ => h3 => Tuple{h2, Inl{{==}}}; \{}}} : @hs2: List<&2, Sl.Hint> -> @h3: {Li.Some_(Sl.Hint, hs2) == True{} : Bool} -> FirstOf(hs2)}(hs, s); \{}}; \{}}} : @y2: V.Say -> @ev3: {Sp.Say.verdict(y2) == Contract.Verdict.Unknown{} : Contract.Verdict} -> @x2: Sy.Fine(i, q, left, y2) -> FirstOf(Y.Say.hints(y2))}(y, ev, x); \{}} : @r2: Row<batch, i, left, at, y> -> FirstOf(Y.Say.hints(y))}(row(m, batch, next, c, i, room, left, at, y, rep, en, e)))

# The law
# -------

def solved(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, +next: Nat, +i: D.Instance, +batch: Qs(), +limits: Contract.Limits, +left: U32, -s: F.Session<X>, -done: Bool, +rep: Sp.Represents(c, i), +en: Sm.Ended<i, batch, Sm.Core(c), left>) ->
  Sl.Hints.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, i, batch, Contract.Solved{P.The(c, D.Questions.drop(next, batch), next, limits), s, left, done}):
  Tuple{+at => g => gives_hint(~X, ~make, ~edit, ~propose, ~steps, P.Limits.m(limits), batch, next, c, i, P.Limits.room(limits), left, rep, en, at, g),
    +at => +h => x => {\{Y.Hinting: +y => +e => l => {\{Row: +q2 => eq => x4 => Tuple{q2, Tuple{eq, {\{V.Say.found: _ => _ => l2 => Empty.absurd(Sl.Hint.True(i, left, h, q2), l2); \{V.Say.unknown: hs => \{Tuple: x2 => _ => l2 => listed(hs, i, q2, left, h, x2, l2); \{}}; \{}}} : @y2: V.Say -> @x3: Sy.Fine(i, q2, left, y2) -> @l3: Sl.Lists(Sl.Hint, Y.Say.hints(y2), h) -> Sl.Hint.True(i, left, h, q2)}(y, x4, l)}}; \{}} : @r2: Row<batch, i, left, at, y> -> Contract.Asked(D.domain(), batch, at, q3 => Sl.Hint.True(i, left, h, q3))}(row(P.Limits.m(limits), batch, next, c, i, P.Limits.room(limits), left, at, y, rep, en, e)); \{}} : @x5: Y.Hinting<V.Page{next, V.Says.of(P.Limits.m(limits), D.Questions.drop(next, batch), c, P.Limits.room(limits))}, at, h> -> Contract.Asked(D.domain(), batch, at, q => Sl.Hint.True(i, left, h, q))}(Y.row_hint(~X, ~make, ~edit, ~propose, ~steps, P.The(c, D.Questions.drop(next, batch), next, limits), at, h, x))}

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
