import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_last.bend as Ls
import ./checks_run.bend as Ru
import ./checks_say.bend as Sa
import ./solver_checks.bend as Cs
import ./solver_over.bend as Ov
import ./keep_ask.bend as Ka
import ./solver_hints.bend as H
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ../../../Shared/proofs/bools.bend as Bo
import ./solver_rest.bend as Sol
import ./terms.bend as Te

# From the last state of a question to the law
# ============================================

def Names() -> Data:
  List<&2, (List<&2, Word(8n)>)>

def Defs() -> Data:
  List<&2, Bk.Def>

def Terms() -> Data:
  List<&2, Bk.Term>

def Qs(q: D.Question) -> Names():
  Cs.Question.names(q)

def same_asked(asked: List<&2, D.Asked>) -> {Ka.Names(asked) == Cs.Asked.names(asked) : Names()}:
  match asked:
    case Nil{}:
      {==}
    case Con{D.Asked{D.Position{_, _}, Contract.Ignore{}}, more}:
      same_asked(more)
    case Con{D.Asked{D.Position{+k, _}, Contract.Obey{}}, more}:
      %same_asked(more) : {Con{k, Ka.Names(more)} == Con{k, _} : Names()}
      {==}
    case Con{D.Asked{D.Position{+k, _}, Contract.Break{}}, more}:
      %same_asked(more) : {Con{k, Ka.Names(more)} == Con{k, _} : Names()}
      {==}

def same_names(q: D.Question) -> {Ka.Question.names(q) == Qs(q) : Names()}:
  match q:
    case D.Question{asked, _}:
      same_asked(asked)

# all names of the question
def listed_names(asked: List<&2, D.Asked>, +ns: Names(), h: K.Yes(Sl.Asked.Known(asked, ns))) -> O.In(Sl.Asked.names(asked), ns):
  match asked:
    case Nil{}:
      {==}
    case Con{D.Asked{D.Position{+k, _}, _}, +more}:
      +h = h
      K.and.i(Th.Names.has(ns, k), Te.within.names4(more, ns), K.and.l(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h), listed_names(more, ns, K.and.r(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h)))

def listed_all(q: D.Question, +ns: Names(), h: K.Yes(Cs.Asked.known(q, ns))) -> O.In(Sl.Question.names(q), ns):
  match q:
    case D.Question{+asked, _}:
      listed_names(asked, ns, h)

# those that it asks for
def known_names(asked: List<&2, D.Asked>, +ns: Names(), h: K.Yes(Sl.Asked.Known(asked, ns))) -> O.In(Cs.Asked.names(asked), ns):
  match asked:
    case Nil{}:
      {==}
    case Con{D.Asked{D.Position{+k, _}, Contract.Ignore{}}, +more}:
      known_names(more, ns, K.and.r(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h))
    case Con{D.Asked{D.Position{+k, _}, Contract.Obey{}}, +more}:
      +h = h
      K.and.i(Th.Names.has(ns, k), Th.Names.within(Cs.Asked.names(more), ns), K.and.l(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h), known_names(more, ns, K.and.r(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h)))
    case Con{D.Asked{D.Position{+k, _}, Contract.Break{}}, +more}:
      +h = h
      K.and.i(Th.Names.has(ns, k), Th.Names.within(Cs.Asked.names(more), ns), K.and.l(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h), known_names(more, ns, K.and.r(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h)))

def known_all(q: D.Question, +ns: Names(), h: K.Yes(Cs.Asked.known(q, ns))) -> O.In(Qs(q), ns):
  match q:
    case D.Question{+asked, _}:
      known_names(asked, ns, h)

# the question asks the core for its names
def asks(+q: D.Question, +r: Names(), +ns: Names(), +h: K.Yes(Sl.Question.within(q, r)), +kn: K.Yes(Cs.Asked.known(q, ns))) -> Go.Asks(q, V.Names.of(ns), Qs(q)):
  %same_names(q) : {V.Question.ask(q, V.Names.of(ns)) == V.Ask.goals{_} : V.Ask}
  Ka.question_asks(q, r, ns, h, listed_all(q, ns, kn))

def held_go(xs: Names(), +ds: Defs(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, ds>, +ks: Names(), +h: O.In(xs, ks), +hd: O.In(xs, Sl.Defs.names(ds))) -> O.In(xs, Pt.C(x, ks)):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +n = Sl.Defs.names(ds)
      K.and.i(Th.Names.has(Pt.C(x, ks), k), Th.Names.within(rest, Pt.C(x, ks)), Pt.asked(x, ds, sf, ks, k, K.and.l(Th.Names.has(ks, k), Th.Names.within(rest, ks), h), K.and.l(Th.Names.has(n, k), Th.Names.within(rest, n), hd)),
        held_go(rest, ds, x, sf, ks, K.and.r(Th.Names.has(ks, k), Th.Names.within(rest, ks), h), K.and.r(Th.Names.has(n, k), Th.Names.within(rest, n), hd)))

# the part of the question has all names that it asks for
def held(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +h: O.In(ks, Sl.Defs.names(book))) -> Go.Part.held(ks, x):
  +ds = D.Defs.fill(book, open, w)
  %Equal.sym(V.Part, V.Names.part(ks, x), V.Part.of(Pt.C(x, ks)), Pt.part_is(x, ds, sf, ks)) : K.Yes(Y.Names.in(ks, V.Part.s(_)))
  Ru.marks_in(ks, Pt.C(x, ks), held_go(ks, ds, x, sf, ks, O.in_self(ks), (%Equal.sym(Names(), Sl.Defs.names(ds), Sl.Defs.names(book), H.fill_names(book, open, w)) : O.In(ks, _); h)))

# after three units of work the state tells all that the law asks for
def stage_tells(+book: Defs(), +open: Names(), +w: Terms(), +t: V.Tried, +sf: Sp.Shelf.For<V.Tried.x(t), D.Defs.fill(book, open, w)>, +q: D.Question, +r: Names(), +kn: K.Yes(Cs.Asked.known(q, Sl.Defs.names(book))), +hq: K.Yes(Sl.Question.within(q, r)),
  +hc: K.Yes(Te.within.keep(book, r)), least: Sa.Least(book, open, q, r), +ap: K.Yes(Sl.Names.apart(r, open)), +ok: Sp.Every(V.Failed, V.Tried.fails(t), f => Sp.Failed.Ok(D.Instance{book, open}, w, V.Tried.x(t), f)),
  s: Go.Stage<Qs(q), open, V.Open.over(open, V.Tried.x(t)), 3n, t>) -> Sa.Tells(book, open, t, Qs(q), r):
  +t3: D.Instance = D.Instance{book, open}
  +x = V.Tried.x(t)
  +t2 = Cs.own_shut(book, open, w, x, sf, q, r, hq, hc, ap)
  +ks = Qs(q)
  +t1 = Cs.Js(t3, w, x, ks)
  +hr = Cs.own_in(book, open, w, x, sf, q, r, hq, hc, ap)
  +hk = held(book, open, w, x, sf, ks, known_all(q, Sl.Defs.names(book), kn))
  {\{Ls.End.all: h => Sa.clear_tells(book, open, t, ks, r, hc, Bo.or.l(Te.all.parts(ks, t), Te.clear.fails(t, ks), h)); \{Ls.End.clear: h => Sa.clear_tells(book, open, t, ks, r, hc, Bo.or.r(Te.all.parts(ks, t), Te.clear.fails(t, ks), h)); \{Ls.End.last: \{Ls.Last: +f2 => +m => +sv => kind => (+x2 = V.Tried.x(t); Sa.last_tells(book, open, w, t, sf, ks, r, hr, ap, hk, {\{Cs.More: more => _ => _ => more; \{}} : @m2: Cs.More<t3, w, x, q, r, ks> -> O.In(r, t1)}((+wi = Cs.js_within(book, open, w, x, sf, ks, t2); Cs.More{least(t1, Tuple{Cs.question_in(q, r, t1, Sl.Defs.names(book), Cs.Question.names(q), hq, kn, O.in_self(Cs.Question.names(q)), (%H.fill_names(book, open, w) : K.Yes(Sol.Cover(ks, t1, _)); Cs.cover_asked(ks, x, D.Defs.fill(book, open, w), sf, ks, t1, O.in_self(ks), O.defs_tail(H.Kept(t3, w, Pt.C(x, ks)), H.Known(book), Pt.C(x, ks), t1, O.in_self(t1))))), wi}), wi, Cs.js_same(book, open, w, x, sf, ks, t2)})), ok, f2, m, sv, Ru.last_facts(book, open, w, x2, sf, ks, r, hr, ap, hk, f2, sv, kind, Sa.pick(V.Tried.fails(t), f2, t3, w, x2, ok, m)), q)); \{}}; \{}}}} : @e2: Ls.End<t, ks, open> -> Sa.Tells(book, open, t, ks, r)}(Ls.end_of(t, ks, open, V.Open.over(open, x), Ru.no_meet(book, open, w, x, sf, ks, r, hr, ap), Ov.not_holed(ks, open, x, D.Defs.fill(book, open, w), sf, r, Cs.question_names(q, r, hq), ap, (%Equal.sym(Defs(), Te.keep.fill2(book, open, w, r), D.Defs.keep(book, r), Cs.fill_same(book, open, w, r, Cs.shuts_apart(book, r, open, ap))) : K.Yes(Sl.Defs.within(_, r)); hc)), s))
