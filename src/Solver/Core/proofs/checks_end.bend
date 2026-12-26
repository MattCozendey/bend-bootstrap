import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as La
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_last.bend as Ls
import ./checks_run.bend as Ru
import ./checks_say.bend as Sa
import ./checks_tell.bend as Tl
import ./solver_check.bend as Ck
import ./solver_checks.bend as Cs
import ./solver_every.bend as E
import ./solver_over.bend as Ov
import ./keep_ask.bend as Ka
import ./solver_failed.bend as Fd
import ./solver_hints.bend as H
import ./solver_letters.bend as Le
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_parts.bend as Pa
import ./solver_rest.bend as R
import ./solver_told.bend as To

# From the last state of a question to the law
# ============================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Terms() -> Data:
  List<&2, Bk.Term>

def Qs(q: S.Question) -> Names():
  Cs.Question.names(q)

def same_asked(asked: List<&2, S.Asked>) -> {Ka.Names(asked) == Cs.Asked.names(asked) : Names()}:
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, _}, Contract.Ignore{}}, more}:
      same_asked(more)
    case Con{S.Asked{S.Position{+k, _}, Contract.Obey{}}, more}:
      Equal.cong(Names(), Names(), z => Con{k, z}, Ka.Names(more), Cs.Asked.names(more), same_asked(more))
    case Con{S.Asked{S.Position{+k, _}, Contract.Break{}}, more}:
      Equal.cong(Names(), Names(), z => Con{k, z}, Ka.Names(more), Cs.Asked.names(more), same_asked(more))

def same_names(q: S.Question) -> {Ka.Question.names(q) == Qs(q) : Names()}:
  match q:
    case S.Question{asked, _}:
      same_asked(asked)

# all names of the question
def listed_names(asked: List<&2, S.Asked>, +ns: Names(), h: {Sl.Asked.Known(asked, ns) == True{} : Bool}) -> O.In(Sl.Asked.names(asked), ns):
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, _}, _}, +more}:
      +h = h
      K.and.i(Th.Names.has(ns, k), Th.Names.within(Sl.Asked.names(more), ns), K.and.l(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h), listed_names(more, ns, K.and.r(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h)))

def listed_all(q: S.Question, +ns: Names(), h: {Cs.Asked.known(q, ns) == True{} : Bool}) -> O.In(Sl.Question.names(q), ns):
  match q:
    case S.Question{+asked, _}:
      listed_names(asked, ns, h)

# those that it asks for
def known_names(asked: List<&2, S.Asked>, +ns: Names(), h: {Sl.Asked.Known(asked, ns) == True{} : Bool}) -> O.In(Cs.Asked.names(asked), ns):
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, _}, Contract.Ignore{}}, +more}:
      known_names(more, ns, K.and.r(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h))
    case Con{S.Asked{S.Position{+k, _}, Contract.Obey{}}, +more}:
      +h = h
      K.and.i(Th.Names.has(ns, k), Th.Names.within(Cs.Asked.names(more), ns), K.and.l(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h), known_names(more, ns, K.and.r(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h)))
    case Con{S.Asked{S.Position{+k, _}, Contract.Break{}}, +more}:
      +h = h
      K.and.i(Th.Names.has(ns, k), Th.Names.within(Cs.Asked.names(more), ns), K.and.l(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h), known_names(more, ns, K.and.r(Th.Names.has(ns, k), Sl.Asked.Known(more, ns), h)))

def known_all(q: S.Question, +ns: Names(), h: {Cs.Asked.known(q, ns) == True{} : Bool}) -> O.In(Qs(q), ns):
  match q:
    case S.Question{+asked, _}:
      known_names(asked, ns, h)

# the question asks the core for its names
def asks(+q: S.Question, +r: Names(), +ns: Names(), +h: {Sl.Question.within(q, r) == True{} : Bool}, +kn: {Cs.Asked.known(q, ns) == True{} : Bool}) -> Go.Asks(q, V.Names.of(ns), Qs(q)):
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
  %Equal.sym(V.Part, V.Names.part(ks, x), V.Part.of(Pt.C(x, ks)), Pt.part_is(x, ds, sf, ks)) : {Y.Names.in(ks, V.Part.s(_)) == True{} : Bool}
  Ru.marks_in(ks, Pt.C(x, ks), held_go(ks, ds, x, sf, ks, O.in_self(ks), (%Equal.sym(Names(), Sl.Defs.names(ds), Sl.Defs.names(book), H.fill_names(book, open, w)) : O.In(ks, _); h)))

def more_of(-book: Defs(), -open: Names(), -w: Terms(), -x: Sh.Shelf, -q: S.Question, -r: Names(), -ks: Names(), m: Cs.More<S.Instance{book, open}, w, x, q, r, ks>) -> O.In(r, Cs.Js(S.Instance{book, open}, w, x, ks)):
  match m:
    case Cs.More{more, _, _}:
      more

def end_tells(+book: Defs(), +open: Names(), +w: Terms(), +t: V.Tried, +sf: Sp.Shelf.For<V.Tried.x(t), D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(V.Tried.x(t), ks), r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +hk: Go.Part.held(ks, V.Tried.x(t)),
  +hs: O.In(r, Cs.Js(S.Instance{book, open}, w, V.Tried.x(t), ks)), +ok: Sp.Every(V.Failed, V.Tried.fails(t), f => Sp.Failed.Ok(S.Instance{book, open}, w, V.Tried.x(t), f)), +hc: {Sl.Defs.within(D.Defs.keep(book, r), r) == True{} : Bool}, +q: S.Question, e: Ls.End<t, ks, open>) -> Sa.Tells(book, open, t, ks, r):
  match e:
    case Ls.End.all{h}:
      Sa.clear_tells(book, open, t, ks, r, hc, Ls.or_left(V.Parts.all(ks, V.Tried.parts(t)), V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), h))
    case Ls.End.clear{h}:
      Sa.clear_tells(book, open, t, ks, r, hc, Ls.or_right(V.Parts.all(ks, V.Tried.parts(t)), V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), h))
    case Ls.End.last{Ls.Last{+f, +m, +sv, +kind}}:
      +x = V.Tried.x(t)
      Sa.last_tells(book, open, w, t, sf, ks, r, hr, ap, hk, hs, ok, f, m, sv, Ru.last_facts(book, open, w, x, sf, ks, r, hr, ap, hk, f, sv, kind, Sa.pick(V.Tried.fails(t), f, S.Instance{book, open}, w, x, ok, m)), q)

# after three units of work the state tells all that the law asks for
def stage_tells(+book: Defs(), +open: Names(), +w: Terms(), +t: V.Tried, +sf: Sp.Shelf.For<V.Tried.x(t), D.Defs.fill(book, open, w)>, +q: S.Question, +r: Names(), +kn: {Cs.Asked.known(q, Sl.Defs.names(book)) == True{} : Bool}, +hq: {Sl.Question.within(q, r) == True{} : Bool},
  +hc: {Sl.Defs.within(D.Defs.keep(book, r), r) == True{} : Bool}, least: Sa.Least(book, open, q, r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +ok: Sp.Every(V.Failed, V.Tried.fails(t), f => Sp.Failed.Ok(S.Instance{book, open}, w, V.Tried.x(t), f)),
  s: Go.Stage<Qs(q), open, V.Open.over(open, V.Tried.x(t)), 3n, t>) -> Sa.Tells(book, open, t, Qs(q), r):
  +x = V.Tried.x(t)
  +ks = Qs(q)
  +hr = Cs.own_in(book, open, w, x, sf, q, r, hq, hc, ap)
  +hk = held(book, open, w, x, sf, ks, known_all(q, Sl.Defs.names(book), kn))
  end_tells(book, open, w, t, sf, ks, r, hr, ap, hk, more_of(book, open, w, x, q, r, ks, Cs.more_in(book, open, w, x, sf, q, r, ks, kn, hq, least, Cs.js_cover(book, open, w, x, sf, ks), Cs.own_shut(book, open, w, x, sf, q, r, hq, hc, ap))), ok, hc, q,
    Ls.end_of(t, ks, open, V.Open.over(open, x), Ru.no_meet(book, open, w, x, sf, ks, r, hr, ap), Ov.not_holed(ks, open, x, D.Defs.fill(book, open, w), sf, r, Cs.question_names(q, r, hq), ap,
      (%Equal.sym(Defs(), D.Defs.keep(D.Defs.fill(book, open, w), r), D.Defs.keep(book, r), Cs.fill_same(book, open, w, r, Cs.shuts_apart(book, r, open, ap))) : {Sl.Defs.within(_, r) == True{} : Bool}; hc)), s))
