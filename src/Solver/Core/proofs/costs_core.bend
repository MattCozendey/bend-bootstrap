import Base
import ./ones_known.bend as Ok
import ../ones.bend as On
import ../../../Shared/shared.bend as Sd
import ../../../solver_contract/spec.bend as Contract
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/access.bend as Ac
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/valid.bend as Va
import ../../../Compiler/Link/proofs/num_nat.bend as Nt
import ../../spec.bend as D
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./check_cx.bend as Cx
import ./checks_end.bend as En
import ./checks_go.bend as Go
import ./checks_price.bend as Pc
import ./checks_state.bend as St
import ./checks_run.bend as Ru
import ./costs_fair.bend as Fa
import ./costs_marks.bend as Ma
import ./costs_say.bend as Cy
import ./costs_want.bend as Wa
import ./costs_work.bend as Wo
import ./keep_ask.bend as Ka
import ./solver_bodies.bend as Bo
import ./solver_checks.bend as Cs
import ./solver_core.bend as Co
import ./solver_found.bend as Fo
import ./solver_grow.bend as G
import ./solver_out.bend as O
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Sa
import ./solver_inv.bend as Inv
import ./checks_kept.bend as Kk
import ../../../Theory/proofs/run_type_fits.bend as Rf
import ./ones_edit.bend as Oe
import ./solver_every.bend as E
import ../rest.bend as Y
import ./solver_work.bend as W

# The price of a question, and what the core says after its work
# ==============================================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# The names that a question asks for
# ----------------------------------

def put_in(b: Bool, -p: D.Position, +more: Names(), +ns: Names(), +k: Name(), hk: Is(Th.Names.has(ns, k)), h: O.In(more, ns)) -> O.In(Fo.Names.put(b, k, more), ns):
  match b:
    case True{}:
      K.and.i(Th.Names.has(ns, k), Th.Names.within(more, ns), hk, h)
    case False{}:
      h

def goal_in(+k: Name(), +c: D.Claim, +t: Contract.Tag, -rest: V.Ask, -ks: Names(), +ns: Names(), g: Fo.Goal<D.Position{k, c}, t, rest, ks>, hk: Is(Th.Names.has(ns, k)), go: @more: Names() -> {rest == V.Ask.goals{more} : V.Ask} -> O.In(more, ns)) -> O.In(ks, ns):
  match g:
    case Fo.Goal{+more, er, es}:
      %Equal.sym(Names(), ks, Fo.Names.put(Fo.Tag.is_goal(D.Position{k, c}, t), k, more), es) : O.In(_, ns)
      put_in(Fo.Tag.is_goal(D.Position{k, c}, t), D.Position{k, c}, more, ns, k, hk, go(more, er))

def strip_e(-looks: Bool, -p: D.Position, -q: D.Question, -rest: V.Ask, -ks: Names(), s: Fo.Strip<looks, p, q, rest, ks>) -> {rest == V.Ask.goals{ks} : V.Ask}:
  match s:
    case Fo.Strip{e, _}:
      e

def asked_in(asked: List<&2, D.Asked>, +q: D.Question, +ks: Names(), +ns: Names(), e: {V.Asked.ask(asked, q) == V.Ask.goals{ks} : V.Ask}, +h: Is(Sl.Asked.Known(asked, ns))) -> O.In(ks, ns):
  match asked:
    case Nil{}:
      %Equal.cong(V.Ask, Names(), x => Fo.Ask.ks(x), V.Ask.goals{Nil{}}, V.Ask.goals{ks}, e) : O.In(_, ns)
      {==}
    case Con{D.Asked{D.Position{+k, +c}, +t}, +rest}:
      goal_in(k, c, t, V.Asked.ask(rest, q), ks, ns,
        Fo.goal(D.Position{k, c}, t, V.Asked.ask(rest, q), ks, strip_e(V.Tag.is_hard(D.Position{k, c}, t), D.Position{k, c}, q, V.Ask.goal(D.Position{k, c}, t, V.Asked.ask(rest, q)), ks, Fo.strip(V.Tag.is_hard(D.Position{k, c}, t), D.Position{k, c}, q, V.Ask.goal(D.Position{k, c}, t, V.Asked.ask(rest, q)), ks, e))),
        K.and.l(Th.Names.has(ns, k), Sl.Asked.Known(rest, ns), h), more => er => asked_in(rest, q, more, ns, er, K.and.r(Th.Names.has(ns, k), Sl.Asked.Known(rest, ns), h)))

def rest_in(m: Maybe<&2, V.Misnamed>, +asked: List<&2, D.Asked>, r: Contract.Tag, +ks: Names(), +ns: Names(), e: {V.Ask.rest(m, asked, r) == V.Ask.goals{ks} : V.Ask}, h: Is(Sl.Asked.Known(asked, ns))) -> O.In(ks, ns):
  match m r:
    case Some{+m} +r:
      Fo.not_goals(O.In(ks, ns), V.Ask.bad{m}, ks, e, {==})
    case None{} Contract.Ignore{}:
      asked_in(asked, D.Question{asked, Contract.Ignore{}}, ks, ns, e, h)
    case None{} Contract.Obey{}:
      Fo.not_goals(O.In(ks, ns), V.Ask.open{V.Asked.other(asked), Contract.Obey{}}, ks, e, {==})
    case None{} Contract.Break{}:
      Fo.not_goals(O.In(ks, ns), V.Ask.open{V.Asked.other(asked), Contract.Break{}}, ks, e, {==})

def names_in(q: D.Question, +i: D.Instance, +ks: Names(), +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, kn: Sl.Question.Known(i, q)) -> O.In(ks, Sl.Defs.names(Sl.Instance.book(i))):
  match q:
    case D.Question{+asked, +r}:
      rest_in(V.Asked.bad(asked, Sp.Names.marked(i)), asked, r, ks, Sl.Defs.names(Sl.Instance.book(i)), ea, kn)

def known_in(q: D.Question, -i: D.Instance, kn: Sl.Question.Known(i, q)) -> Is(Cs.Asked.known(q, Sl.Defs.names(Sl.Instance.book(i)))):
  match q:
    case D.Question{asked, r}:
      kn

# a list that holds the question has its names
def held_in(+q: D.Question, +i: D.Instance, +ks: Names(), +js: Names(), +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, +h: Is(Sl.Question.within(q, js))) -> O.In(ks, js):
  +ns = Sl.Defs.names(Sl.Instance.book(i))
  +kn = known_in(q, i, Bo.question_known(q, i, Sp.Names.marked(i), ks, {==}, ea))
  +e = Ka.question_asks(q, js, ns, h, En.listed_all(q, ns, kn))
  %Equal.cong(V.Ask, Names(), x => Fo.Ask.ks(x), V.Ask.goals{Ka.Question.names(q)}, V.Ask.goals{ks}, Equal.trans(V.Ask, V.Ask.goals{Ka.Question.names(q)}, V.Question.ask(q, Sp.Names.marked(i)), V.Ask.goals{ks}, Equal.sym(V.Ask, V.Question.ask(q, Sp.Names.marked(i)), V.Ask.goals{Ka.Question.names(q)}, e), ea)) : O.In(_, js)
  %Equal.sym(Names(), Ka.Question.names(q), Cs.Question.names(q), En.same_names(q)) : O.In(_, js)
  Cs.question_names(q, js, h)

# The price in the hint
# ---------------------

def len_one(ds: List<&2, Bk.Def>, +k: Name(), h: Is(Th.Names.has(Sl.Defs.names(ds), k))) -> Go.Le(1n, List.length(&2, Bk.Def, ds)):
  match ds:
    case Nil{}:
      K.ff(Go.Le(1n, 0n), h)
    case Con{_, rest}:
      K.le.of_zero(List.length(&2, Bk.Def, rest))

# a closed part with the names has a def
def some_def(ks: Names(), +book: List<&2, Bk.Def>, +js: Names(), -ps: List<&2, V.Part>, ea: {V.Parts.all(ks, ps) == False{} : Bool}, +hk: O.In(ks, js), +hb: O.In(ks, Sl.Defs.names(book))) -> Go.Le(1n, List.length(&2, Bk.Def, D.Defs.keep(book, js))):
  match ks:
    case Nil{}:
      K.ft(Go.Le(1n, List.length(&2, Bk.Def, D.Defs.keep(book, js))), ea)
    case Con{+k, +more}:
      len_one(D.Defs.keep(book, js), k, Pc.keep_has(book, js, k, K.and.l(Th.Names.has(js, k), Th.Names.within(more, js), hk), K.and.l(Th.Names.has(Sl.Defs.names(book), k), Th.Names.within(more, Sl.Defs.names(book)), hb)))

def units_few(p: Nat, +n: Nat, h: Go.Le(p, n), h1: Go.Le(1n, n)) -> Go.Le(U32.to_nat(V.Left.units(p)), n):
  match p:
    case 0n:
      h1
    case 1n++p:
      K.le.trans(U32.to_nat(U32.from_nat(1n+p)), 1n+p, n, Nt.bits.le(1n+p), h)

def Hint.units(h: Sl.Hint) -> U32:
  match h:
    case Sl.Hint.fuel{_, u}:
      u
    case _:
      0

def Hint.k(h: Sl.Hint) -> Name():
  match h:
    case Sl.Hint.fuel{k, _}:
      k
    case _:
      Nil{}

def units_is(-j: Name(), -u: U32, -k: Name(), -n: U32, e: {Sl.Hint.fuel{j, u} == Sl.Hint.fuel{k, n} : Sl.Hint}) -> {u == n : U32}:
  Equal.cong(Sl.Hint, U32, h => Hint.units(h), Sl.Hint.fuel{j, u}, Sl.Hint.fuel{k, n}, e)

def k_is(-j: Name(), -u: U32, -k: Name(), -n: U32, e: {Sl.Hint.fuel{j, u} == Sl.Hint.fuel{k, n} : Sl.Hint}) -> {j == k : Name()}:
  Equal.cong(Sl.Hint, Name(), h => Hint.k(h), Sl.Hint.fuel{j, u}, Sl.Hint.fuel{k, n}, e)

def world_ok(+i: D.Instance, -t: V.Tried, sf: Sp.Shelf.For<V.Tried.x(t), D.Instance.fill(i, V.Tried.world(t))>) -> Sp.Shelf.For<V.Tried.x(t), D.Defs.fill(Sl.Instance.book(i), Sl.Instance.open(i), V.Tried.world(t))>:
  match i:
    case D.Instance{_, _}:
      sf

def Fair(+i: D.Instance, +q: D.Question, +units: U32) -> Type:
  Sl.Fair(i, q, units)

def fair_of(+i: D.Instance, +q: D.Question, +t: V.Tried, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t), +ks: Names(), +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, -units: U32, eu: {V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t)) == units : U32}, b: Cy.Known3<t, ks, Sl.Instance.open(i)>, +js: Names(), h: Sl.Holds(i, q, js)) ->
  {Nat.is_le(U32.to_nat(units), List.length(&2, Bk.Def, D.Defs.keep(Sl.Instance.book(i), js))) == True{} : Bool}:
  match b h:
    case Cy.Known3{+ep, _, _} Tuple{+hq, +hc}:
      +book = Sl.Instance.book(i)
      +open = Sl.Instance.open(i)
      +n = List.length(&2, Bk.Def, D.Defs.keep(book, js))
      +hk = held_in(q, i, ks, js, ea, hq)
      %eu : Go.Le(U32.to_nat(_), n)
      units_few(Wo.Price(ks, open, t), n, Fa.fair(book, open, t, eg, world_ok(i, t, St.tried_of(i, t, tt)), ks, js, hk, hc),
        some_def(ks, book, js, V.Tried.parts(t), Ok.known_parts(ks, V.Tried.parts(t), V.Tried.ones(t), ep), hk, names_in(q, i, ks, ea, Bo.question_known(q, i, Sp.Names.marked(i), ks, {==}, ea))))

def fair(+i: D.Instance, +q: D.Question, +t: V.Tried, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t), -more: List<&2, V.Tried>, -k: Name(), +units: U32, p: Cy.Priced<V.Question.ask(q, Sp.Names.marked(i)), t, i, more, k, units>) -> Fair(i, q, units):
  match p:
    case Cy.Priced{+ks, +ea, Cy.Cost{b, +e, _}}:
      +js => h => fair_of(i, q, t, eg, tt, ks, ea, units, units_is(V.Name.first(ks), V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t)), k, units, e), Cy.blank_is(t, ks, Sl.Instance.open(i), b), js, h)

# The work
# --------

def Asked(+i: D.Instance, q: D.Question) -> V.Ask:
  V.Question.ask(q, Sp.Names.marked(i))

# st: the core that stays
def Work(+n: Nat, +t: V.Tried, +i: D.Instance, +q: D.Question, st: V.Stay) -> V.Tried:
  Go.All(n, t, i, Sp.Names.marked(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), q, False{}, Co.Fits(i), st)

def marked_at(+i: D.Instance, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +ks: Names(), +hb: O.In(ks, Sl.Defs.names(Sl.Instance.book(i)))) -> Sp.And<Go.Part.held(ks, V.Tried.x(t)), Wo.Marked(ks, Sl.Instance.open(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t)>:
  +book = Sl.Instance.book(i)
  +open = Sl.Instance.open(i)
  +w = V.Tried.world(t)
  +x = V.Tried.x(t)
  +sf = world_ok(i, t, St.tried_of(i, t, tt))
  +ds = D.Defs.fill(book, open, w)
  Sp.And{En.held(book, open, w, x, sf, ks, hb), Ma.marked(book, open, w, x, sf, ks, Ru.held_in(ds, x, sf, ks, ks, En.held(book, open, w, x, sf, ks, hb)))}

def price_pays(+i: D.Instance, +q: D.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), b: Wo.Blank(ks, Sl.Instance.open(i), t), hm: Wo.Marked(ks, Sl.Instance.open(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t)) ->
  Wo.Pays<Go.Wo(t, i, Sp.Names.marked(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), q, False{}), t, i, ks>:
  Wo.pays(t, i, Sp.Names.marked(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), q, ks, ea, b, hm, St.rests_of(i, t, tt))

# the units are the price, as a number
def units_nat(p: Nat, +u: U32, +hp: Go.Le(p, U32.to_nat(u)), +units: U32, e: {V.Left.units(p) == units : U32}) -> Sp.And<Go.Le(1n, U32.to_nat(units)), Go.Le(p, U32.to_nat(units))>:
  match p:
    case 0n:
      %e : Sp.And<Go.Le(1n, U32.to_nat(_)), Go.Le(0n, U32.to_nat(_))>
      Sp.And{{==}, {==}}
    case 1n++p:
      %e : Sp.And<Go.Le(1n, U32.to_nat(_)), Go.Le(1n+p, U32.to_nat(_))>
      %Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+p)), 1n+p, Ix.to.from(1n+p, N.fits.le(32n, 1n+p, U32.to_nat(u), hp, Ac.fits.u32(u)))) : Sp.And<Go.Le(1n, _), Go.Le(1n+p, _)>
      Sp.And{K.le.of_zero(p), K.le.refl(p)}

def Own.u(+ks: Names(), t: V.Tried) -> U32:
  match t:
    case V.Tried{_, +x, +ps, +os, _, _, _}:
      +c = V.Names.part(ks, x)
      V.Part.units(c, V.Part.known(0n, ps, os, c))

def own_low(t: V.Tried, +ks: Names(), +open: Names()) -> Go.Le(Wo.Price(ks, open, t), U32.to_nat(Own.u(ks, t))):
  match t:
    case V.Tried{_, +x, +ps, +os, _, +rs, _}:
      Fa.least_low(rs, 0n, ks, V.Names.part(ks, x), open, Wo.Own(x, ps, os, ks))

def blank_none(-A: Type, -x: Sh.Shelf, -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, -fs: List<&2, V.Failed>, -ks: Names(), -open: Names(), b: Wa.Blank<x, ps, os, fs, ks, open>, h: Wa.Known<x, ps, os, fs, ks, open>) -> A:
  match b h:
    case Wa.Blank{e, _, _} Wa.Known.all{h}:
      K.ft(A, Equal.trans(Bool, True{}, V.Known.all(ks, ps, os), False{}, Equal.sym(Bool, V.Known.all(ks, ps, os), True{}, h), e))
    case Wa.Blank{_, e, _} Wa.Known.clear{h}:
      K.ft(A, Equal.trans(Bool, True{}, V.Fails.clear(fs, ks, V.Names.part(ks, x)), False{}, Equal.sym(Bool, V.Fails.clear(fs, ks, V.Names.part(ks, x)), True{}, h), e))
    case Wa.Blank{_, _, e} Wa.Known.told{h}:
      K.ft(A, Equal.trans(Bool, True{}, V.Fails.told(fs, ks, V.Names.part(ks, x), open), False{}, Equal.sym(Bool, V.Fails.told(fs, ks, V.Names.part(ks, x), open), True{}, h), e))

def of_none(-A: Type, t: V.Tried, -ks: Names(), -open: Names(), b: Wo.Blank(ks, open, t), h: Wa.Of(ks, open, t)) -> A:
  match t:
    case V.Tried{_, x, ps, os, fs, _, _}:
      blank_none(A, x, ps, os, fs, ks, open, b, h)

# after the price is paid no price is said
def priced_none(-A: Type, -a: V.Ask, +t: V.Tried, -i: D.Instance, -more: List<&2, V.Tried>, -j: Name(), -m: U32, +ks: Names(), +ea: {a == V.Ask.goals{ks} : V.Ask}, h: Wa.Of(ks, Sl.Instance.open(i), t), p: Cy.Priced<a, t, i, more, j, m>) -> A:
  match p:
    case Cy.Priced{+ls, +el, Cy.Cost{b, _, _}}:
      +e = Equal.cong(V.Ask, Names(), x => Fo.Ask.ks(x), V.Ask.goals{ks}, V.Ask.goals{ls}, Equal.trans(V.Ask, V.Ask.goals{ks}, a, V.Ask.goals{ls}, Equal.sym(V.Ask, a, V.Ask.goals{ks}, ea), el))
      of_none(A, t, ls, Sl.Instance.open(i), b, (%e : Wa.Of(_, Sl.Instance.open(i), t); h))

def book_has(+i: D.Instance, +q: D.Question, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks)) -> O.In(ks, Sl.Defs.names(Sl.Instance.book(i))):
  names_in(q, i, ks, ea, Bo.question_known(q, i, Sp.Names.marked(i), ks, {==}, ea))

# Less is paid
# ------------

def blank_runs(t: V.Tried, -ks: Names(), -open: Names(), -rest: List<&2, V.Run>, b: Wo.Blank(ks, open, t)) -> Wo.Blank(ks, open, Go.Runs(t, rest)):
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      b

# the price l is said
def cost_less(-u: V.Tried, +t: V.Tried, -i: D.Instance, -ks: Names(), -more: List<&2, V.Tried>, -k: Name(), +left: U32, +l: Nat, +el: {U32.to_nat(left) == 1n+l : Nat}, ek: {V.Name.first(ks) == k : Name()}, b: Wo.Blank(ks, Sl.Instance.open(i), t), m: {Cy.Has(more, ks) == False{} : Bool},
  x: Wo.Less<u, t, ks, Sl.Instance.open(i), 1n+l>) -> Cy.Cost<u, i, ks, more, k, left>:
  match x:
    case Wo.Less{+rest, eu, ep}:
      %Equal.sym(V.Tried, u, Go.Runs(t, rest), eu) : Cy.Cost<_, i, ks, more, k, left>
      Cy.Cost{blank_runs(t, ks, Sl.Instance.open(i), rest, b),
        (%Equal.sym(Nat, Wo.Price(ks, Sl.Instance.open(i), Go.Runs(t, rest)), 1n+l, ep) : {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(_)} == Sl.Hint.fuel{k, left} : Sl.Hint};
         %ek : {Sl.Hint.fuel{V.Name.first(ks), U32.from_nat(1n+l)} == Sl.Hint.fuel{_, left} : Sl.Hint};
         %el : {Sl.Hint.fuel{V.Name.first(ks), U32.from_nat(_)} == Sl.Hint.fuel{V.Name.first(ks), left} : Sl.Hint};
         Equal.cong(U32, Sl.Hint, z => Sl.Hint.fuel{V.Name.first(ks), z}, U32.from_nat(U32.to_nat(left)), left, Va.back(left))), m}

def no_add(a: Nat, -l: Nat, h: {1n == 1n+Nat.add(a, 1n+l) : Nat}) -> Empty:
  match a:
    case 0n:
      K.ff(Empty, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n), 1n+(1n+l), 1n, Equal.sym(Nat, 1n, 1n+(1n+l), h)))
    case 1n+a:
      K.ff(Empty, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n), 1n+(1n+Nat.add(a, 1n+l)), 1n, Equal.sym(Nat, 1n, 1n+(1n+Nat.add(a, 1n+l)), h)))

def one_not(+a: Nat, +l: Nat, h: {1n == 1n+Nat.add(a, 1n+l) : Nat}) -> {0n == 1n+Nat.add(a, 1n+l) : Nat}:
  Empty.absurd({0n == 1n+Nat.add(a, 1n+l) : Nat}, no_add(a, l, h))

# when something is paid, the price was more than one
def price_is(p: Nat, +u: U32, +hp: Go.Le(p, U32.to_nat(u)), +units: U32, e: {V.Left.units(p) == units : U32}, +a: Nat, +l: Nat, h: {U32.to_nat(units) == 1n+Nat.add(a, 1n+l) : Nat}) -> {p == 1n+Nat.add(a, 1n+l) : Nat}:
  match p:
    case 0n:
      one_not(a, l, Equal.trans(Nat, 1n, U32.to_nat(units), 1n+Nat.add(a, 1n+l), Equal.cong(U32, Nat, z => U32.to_nat(z), 1, units, e), h))
    case 1n++p:
      Equal.trans(Nat, 1n+p, U32.to_nat(units), 1n+Nat.add(a, 1n+l), Equal.trans(Nat, 1n+p, U32.to_nat(U32.from_nat(1n+p)), U32.to_nat(units),
        Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+p)), 1n+p, Ix.to.from(1n+p, N.fits.le(32n, 1n+p, U32.to_nat(u), hp, Ac.fits.u32(u)))), Equal.cong(U32, Nat, z => U32.to_nat(z), U32.from_nat(1n+p), units, e)), h)

def work_none(t: V.Tried, -i: D.Instance, -q: D.Question, -st: V.Stay) -> {Work(0n, t, i, q, st) == t : V.Tried}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def same_units(+a: U32, +b: U32, e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b, Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Va.back(a)), Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b, Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), U32.to_nat(b), e), Va.back(b)))

def part_at(n: Nat, +i: D.Instance, +q: D.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +more: List<&2, V.Tried>, +k: Name(), +units: U32, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), +b: Wo.Blank(ks, Sl.Instance.open(i), t),
  +e: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t))} == Sl.Hint.fuel{k, units} : Sl.Hint}, m: {Cy.Has(more, ks) == False{} : Bool}, +left: U32, +l: Nat, +el: {U32.to_nat(left) == 1n+l : Nat}, +h: {U32.to_nat(units) == Nat.add(n, U32.to_nat(left)) : Nat},
  hm: Sp.And<Go.Part.held(ks, V.Tried.x(t)), Wo.Marked(ks, Sl.Instance.open(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t)>, -st: V.Stay) -> Cy.Cost<Work(n, t, i, q, st), i, ks, more, k, left>:
  match n hm:
    case 0n _:
      %Equal.sym(V.Tried, Work(0n, t, i, q, st), t, work_none(t, i, q, st)) : Cy.Cost<_, i, ks, more, k, left>
      %same_units(units, left, h) : Cy.Cost<t, i, ks, more, k, _>
      Cy.Cost{b, e, m}
    case 1n++a Sp.And{_, hm}:
      +open = Sl.Instance.open(i)
      +names = Sp.Names.marked(i)
      +over = V.Open.over(open, V.Tried.x(t))
      +h2 = {(%el : {U32.to_nat(units) == 1n+Nat.add(a, _) : Nat}; h) : {U32.to_nat(units) == 1n+Nat.add(a, 1n+l) : Nat}}
      cost_less(Work(1n+a, t, i, q, st), t, i, ks, more, k, left, l, el, k_is(V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t)), k, units, e), b, m,
        Wo.part(1n+a, l, t, i, names, over, q, ks, price_is(Wo.Price(ks, open, t), Own.u(ks, t), own_low(t, ks, open), units, units_is(V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t)), k, units, e), a, l, h2), price_pays(i, q, t, tt, ks, ea, b, hm), Co.Fits(i), st))

# with less fuel, the price is less by what was paid
def part(+i: D.Instance, +q: D.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +more: List<&2, V.Tried>, +k: Name(), +units: U32, p: Cy.Priced<Asked(i, q), t, i, more, k, units>, +n: Nat, +left: U32, nz: {U32.is_zero(left) == False{} : Bool}, +h: {U32.to_nat(units) == Nat.add(n, U32.to_nat(left)) : Nat}, -st: V.Stay) ->
  Cy.Priced<Asked(i, q), Work(n, t, i, q, st), i, more, k, left>:
  match p:
    case Cy.Priced{+ks, +ea, Cy.Cost{b, +e, m}}:
      Cy.Priced{ks, ea, part_at(n, i, q, t, tt, more, k, units, ks, ea, b, e, m, left, U32.to_nat(U32.sub(left, 1)), Cx.pred(left, nz), h, marked_at(i, t, tt, ks, book_has(i, q, ks, ea)), st)}

# Whoever pays the price hears no price
# -------------------------------------
#
# Before the run that pays the price, it is the next one to be paid, with fuel for it (A); after it, what it told stays
# (B). The core that stays is linear, so this rides the facts of the work (Inv.all_on)

type Ctx is Data:
  Ctx{ks: Names(), q: D.Question}

def Phase.A(+ks: Names(), +open: Names(), n: Nat, w: V.Work) -> Data:
  match w:
    case V.Work.run{t, V.Run{j, l}}:
      Sp.And<Sp.And<Go.Le(1n, n), Go.Le(l, n)>, Go.Starts<j, t, 0n, ks, open>>
    case V.Work.idle{_}:
      Empty

def Phase.B(+ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, w: V.Work) -> Data:
  match w:
    case V.Work.idle{t}:
      Go.After<ks, open, over, 0n, t>
    case V.Work.run{t, _}:
      Go.Kept(1n, ks, open, t)

def Pay.U(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, n: Nat, w: V.Work) -> Data:
  match c:
    case Ctx{+ks, +q}:
      Sp.And<Sp.And<Sp.And<{qs == [q] : List<&2, D.Question>}, Go.Asks(q, names, ks)>, Kk.Is(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i))))>, Either<&2, &2, Phase.A(ks, Sl.Instance.open(i), n, w), Phase.B(ks, Sl.Instance.open(i), over, w)>>

def Pay.F(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, y: V.Worked) -> Data:
  match c:
    case Ctx{+ks, _}:
      Go.After<ks, Sl.Instance.open(i), over, 0n, Go.Worked.t(y)>

def works_b(w: V.Work, -ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, h: Go.Works(1n, ks, open, w)) -> Phase.B(ks, open, over, w):
  match w:
    case V.Work.idle{_}:
      Go.After.more{h}
    case V.Work.run{_, _}:
      h

def Both(+ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, m: Nat, w: V.Work) -> Data:
  Either<&2, &2, Phase.A(ks, open, m, w), Phase.B(ks, open, over, w)>

# the work after a run that told a
def after_u(+u: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +again: Bool, +ks: Names(), +ea: Go.Asks(q, names, ks), -m: Nat, a: Go.After<ks, Sl.Instance.open(i), over, 0n, u>) ->
  Both(ks, Sl.Instance.open(i), over, m, Go.Wo(u, i, names, over, q, again)):
  match a:
    case Go.After.done{+h}:
      %Equal.sym(V.Work, Go.Wo(u, i, names, over, q, again), V.Work.idle{u}, Go.settled_idle(u, i, names, over, q, again, ks, ea, h)) : Both(ks, Sl.Instance.open(i), over, m, _)
      Inr{Go.After.done{h}}
    case Go.After.more{h}:
      Inr{works_b(Go.Wo(u, i, names, over, q, again), ks, Sl.Instance.open(i), over, Go.of_keep(u, i, names, over, q, again, 1n, ks, Sl.Instance.open(i), h))}

def or_not(a: Bool, b: Bool, ha: Kk.Is(a), h: Kk.Is(Bool.or(Bool.not(a), b))) -> Kk.Is(b):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff(Kk.Is(False{}), h)
    case False{} _:
      K.ff(Kk.Is(b), ha)

# the job that the core that stays runs again asked for the names of the question, so they are covered
def kept_a(+ds: List<&2, Bk.Def>, j: V.Job, t: V.Tried, +u: V.Tried, +over: Nm.Trie<Bool>, +ks: Names(), +open: Names(), hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(ds))), hy: {V.Job.stays(j) == True{} : Bool},
  f: Inv.Kept.Facts<ds, V.Job.again(j, t), t, u>, h: Go.Starts<j, t, 0n, ks, open>) -> Go.After<ks, open, over, 0n, u>:
  match j t f h:
    case V.Job{+asked, +p, +old, +step, +ch, +fit} V.Tried{+w, +x, +ps, +os, +fs, +rs, +g} Inv.Kept.Facts{+bs, _, el, hf, +ek, e} Go.Starts{+hs, +le, +ep, +hk, +hst}:
      +j2 = {V.Job{asked, p, V.Part.known(step, ps, os, p), step, ch, fit} : V.Job}
      +t2 = {V.Tried{w, x, ps, os, fs, rs, g} : V.Tried}
      +ea = Go.names_eq(asked, ks, or_not(V.Job.stays(V.Job{asked, p, old, step, ch, fit}), V.Names.same(asked, ks), hy, hst))
      +hc = {(%Equal.sym(List<&2, Bk.Def>, V.Kept.book(asked, x), D.Defs.keep(ds, asked), ek) : Kk.Cover(ks, _, V.Part.s(V.Part.known(step, ps, os, p)), ps, os);
        Kk.cover_of(ks, ds, asked, step, ps, os, p, hb, (%Equal.sym(Names(), asked, ks, ea) : Kk.Is(Th.Names.within(ks, _)); Rf.within_refl(ks)))) : Kk.Cover(ks, V.Kept.book(asked, x), V.Part.s(V.Part.known(step, ps, os, p)), ps, os)}
      %Equal.sym(V.Tried, u, V.Tried.kept.of(V.Kept.book(asked, x), bs, j2, t2), e) : Go.After<ks, open, over, 0n, _>
      Go.kept_ends(bs, j2, t2, 0n, ks, open, over, Go.Starts{hs, le, ep, hk, hst}, el, hf, hc)

def ran_a(+ds: List<&2, Bk.Def>, +j: V.Job, +t: V.Tried, +u: V.Tried, +over: Nm.Trie<Bool>, +ks: Names(), +open: Names(), hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(ds))), ri: Inv.Ran.Is<ds, j, t, u>, h: Go.Starts<j, t, 0n, ks, open>) -> Go.After<ks, open, over, 0n, u>:
  match ri h:
    case Inv.Ran.fresh{e} h:
      %Equal.sym(V.Tried, u, V.Tried.run(j, t), e) : Go.After<ks, open, over, 0n, _>
      Go.job_ends(j, t, 0n, ks, open, over, h)
    case Inv.Ran.kept{hy, f} h:
      kept_a(ds, j, t, u, over, ks, open, hb, hy, f, h)

def ran_b(-ds: List<&2, Bk.Def>, +j: V.Job, +t: V.Tried, +u: V.Tried, +ks: Names(), +open: Names(), h: Go.Kept(1n, ks, open, t), ri: Inv.Ran.Is<ds, j, t, u>) -> Go.Kept(1n, ks, open, u):
  match ri:
    case Inv.Ran.fresh{e}:
      %Equal.sym(V.Tried, u, V.Tried.run(j, t), e) : Go.Kept(1n, ks, open, _)
      Go.run_keep(j, t, 1n, ks, open, h)
    case Inv.Ran.kept{_, Inv.Kept.Facts{+bs, _, _, _, _, e}}:
      +j2 = V.Job.again(j, t)
      +ds2 = V.Kept.book(V.Job.asked(j2), V.Tried.x(t))
      %Equal.sym(V.Tried, u, V.Tried.kept.of(ds2, bs, j2, t), e) : Go.Kept(1n, ks, open, _)
      Go.kept_of_keep(ds2, bs, j2, t, 1n, ks, open, h)

def pay_ran(+u: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +again: Bool, +ks: Names(), +ea: Go.Asks(q, names, ks), +hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i)))), +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat,
  x: Both(ks, Sl.Instance.open(i), over, 1n+m, V.Work.run{t, V.Run{j, l}}), ri: Inv.Ran.Is<Sp.Stay.book(i), j, t, u>) -> Both(ks, Sl.Instance.open(i), over, m, Go.Wo(u, i, names, over, q, again)):
  match x:
    case Inl{Sp.And{_, h}}:
      after_u(u, i, names, over, q, again, ks, ea, m, ran_a(Sp.Stay.book(i), j, t, u, over, ks, Sl.Instance.open(i), hb, ri, h))
    case Inr{h}:
      Inr{works_b(Go.Wo(u, i, names, over, q, again), ks, Sl.Instance.open(i), over, Go.of_keep(u, i, names, over, q, again, 1n, ks, Sl.Instance.open(i), ran_b(Sp.Stay.book(i), j, t, u, ks, Sl.Instance.open(i), h, ri)))}

def pay_step(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat, +u: V.Tried,
  hu: Pay.U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}), ri: Inv.Ran.Is<Sp.Stay.book(i), j, t, u>) -> Pay.U(c, i, names, over, qs, m, V.Work.of(u, i, names, over, qs, again)):
  match c hu:
    case Ctx{+ks, +q} Sp.And{Sp.And{Sp.And{+eq, +ea}, +hb}, x}:
      Sp.And{Sp.And{Sp.And{eq, ea}, hb}, (%Equal.sym(List<&2, D.Question>, qs, [q], eq) : Both(ks, Sl.Instance.open(i), over, m, V.Work.of(u, i, names, over, _, again)); pay_ran(u, i, names, over, q, again, ks, ea, hb, m, t, j, l, x, ri))}

def pay_wait(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat,
  hu: Pay.U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, 1n+(1n+l)}})) -> Pay.U(c, i, names, over, qs, m, V.Work.run{t, V.Run{j, 1n+l}}):
  match c hu:
    case Ctx{+ks, +q} Sp.And{e, Inl{Sp.And{Sp.And{_, +hl}, h}}}:
      Sp.And{e, Inl{Sp.And{Sp.And{K.le.trans(1n, 1n+l, m, K.le.of_zero(l), hl), hl}, h}}}
    case Ctx{+ks, +q} Sp.And{e, Inr{h}}:
      Sp.And{e, Inr{h}}

def pay_idle(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, -n: Nat, -t: V.Tried, hu: Pay.U(c, i, names, over, qs, n, V.Work.idle{t})) -> Pay.F(c, i, names, over, qs, V.Worked{n, t}):
  match c hu:
    case Ctx{+ks, _} Sp.And{_, Inl{no}}:
      Empty.absurd(Go.After<ks, Sl.Instance.open(i), over, 0n, t>, no)
    case Ctx{+ks, _} Sp.And{_, Inr{a}}:
      a

def pay_out(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, +t: V.Tried, r: V.Run, hu: Pay.U(c, i, names, over, qs, 0n, V.Work.run{t, r})) -> Pay.F(c, i, names, over, qs, V.Worked{0n, V.Tried.wait(t, r)}):
  match c r hu:
    case Ctx{+ks, _} V.Run{j, l} Sp.And{_, Inl{Sp.And{Sp.And{h1, _}, _}}}:
      K.ff(Go.After<ks, Sl.Instance.open(i), over, 0n, V.Tried.wait(t, V.Run{j, l})>, h1)
    case Ctx{+ks, _} V.Run{+j, +l} Sp.And{_, Inr{h}}:
      Go.After.more{Go.wait_keep(t, V.Run{j, l}, 1n, ks, Sl.Instance.open(i), h)}

def Names.of(+i: D.Instance) -> Nm.Trie<Bool>:
  Sp.Names.marked(i)

def Over(+i: D.Instance, +t: V.Tried) -> Nm.Trie<Bool>:
  V.Open.over(Sl.Instance.open(i), V.Tried.x(t))

def Pay.Start(+ks: Names(), +i: D.Instance, +q: D.Question, n: Nat, +t: V.Tried) -> Data:
  Inv.Start(~Ctx, ~c => j => names => over => qs => n => w => Pay.U(c, j, names, over, qs, n, w), ~c => j => names => over => qs => y => Pay.F(c, j, names, over, qs, y), Ctx{ks, q}, i, Names.of(i), Over(i, t), [q], False{}, n, t)

# the book of the core that stays has the names of the book
def stay_names(i: D.Instance) -> {Sl.Defs.names(Sp.Stay.book(i)) == Sl.Defs.names(Sl.Instance.book(i)) : Names()}:
  match i:
    case D.Instance{+ds, +open}:
      Oe.fill_names(ds, open, V.World.given(open, ds))

# the first run is the one that pays the price, and there is fuel for it
def pay_start(n: Nat, +i: D.Instance, +q: D.Question, +t: V.Tried, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), hn: Go.Le(1n, n), hp: Go.Le(Wo.Price(ks, Sl.Instance.open(i), t), n), +hk: Go.Part.held(ks, V.Tried.x(t)),
  w: Wo.Pays<Go.Wo(t, i, Sp.Names.marked(i), Over(i, t), q, False{}), t, i, ks>) -> Pay.Start(ks, i, q, n, t):
  match n hn w:
    case 0n hn _:
      K.ff(Pay.Start(ks, i, q, 0n, t), hn)
    case 1n+m hn Wo.Pays{+j, +left, +rest, +e, +el, _, _, Sp.And{Sp.And{Sp.And{+ep, _}, _}, +sv}}:
      +x = V.Tried.x(t)
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, x)
      +hs = E.And.r(Go.Le(0n, Go.Job.step(j)), {V.Job.serves(j, ks, c, open) == True{} : Bool}, Go.serves_job(j, left, 0n, ks, c, open, sv))
      +ex = Equal.sym(Sh.Shelf, V.Tried.x(Go.Runs(t, rest)), x, Go.runs_x(t, rest))
      Sp.And{Sp.And{Sp.And{{==}, ea}, (%Equal.sym(Names(), Sl.Defs.names(Sp.Stay.book(i)), Sl.Defs.names(Sl.Instance.book(i)), stay_names(i)) : Kk.Is(Th.Names.within(ks, _)); book_has(i, q, ks, ea))},
        (%Equal.sym(V.Work, Go.Wo(t, i, Sp.Names.marked(i), Over(i, t), q, False{}), V.Work.run{Go.Runs(t, rest), V.Run{j, left}}, e) : Both(ks, open, Over(i, t), 1n+m, _);
         Inl{Sp.And{Sp.And{hn, (%Equal.sym(Nat, left, Wo.Price(ks, open, t), el) : Go.Le(_, 1n+m); hp)},
           Go.Starts{
             (%ex : {V.Job.serves(j, ks, V.Names.part(ks, _), open) == True{} : Bool}; hs),
             K.le.of_zero(Go.Job.step(j)),
             (%ex : {Go.Job.part(j) == V.Names.part(Go.Job.asked(j), _) : V.Part}; ep),
             (%ex : {Y.Names.in(ks, V.Part.s(V.Names.part(ks, _))) == True{} : Bool}; hk),
             Go.serves_stays(j, left, 0n, ks, c, open, sv)}}})}

# no price is said of u
def Unpriced(+i: D.Instance, +q: D.Question, u: V.Tried) -> Type:
  @-A: Type -> @-more: List<&2, V.Tried> -> @-j: Name() -> @-m: U32 -> Cy.Priced<Asked(i, q), u, i, more, j, m> -> A

def Whole.K(+i: D.Instance, +q: D.Question, -G: V.Worked & V.Stay -> Type) -> Type:
  @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> Unpriced(i, q, Go.Worked.t(Pair.fst(V.Worked, V.Stay, y))) -> G(y)

def none_by(y: V.Worked & V.Stay, +i: D.Instance, +q: D.Question, +t: V.Tried, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), +hm: Wo.Marked(ks, Sl.Instance.open(i), Over(i, t), t),
  +ok: W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)), g: G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))>, f: Go.After<ks, Sl.Instance.open(i), Over(i, t), 0n, Go.Worked.t(Pair.fst(V.Worked, V.Stay, y))>, -G: V.Worked & V.Stay -> Type, k: Whole.K(i, q, G)) -> G(y):
  match y g f:
    case (V.Worked{+n, +u}, st) G.Grows{_, +ex, _, _, _, _} f:
      +open = Sl.Instance.open(i)
      +over = Over(i, t)
      k((V.Worked{n, u}, st), ok, A => more => j => m => p2 =>
        priced_none(A, Asked(i, q), u, i, more, j, m, ks, ea, Wa.after(u, ks, open, over, (%Equal.sym(Sh.Shelf, V.Tried.x(u), V.Tried.x(t), ex) : Wa.Marked(ks, _, open, over); hm), f), p2))

def whole_go(+i: D.Instance, +q: D.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), +b: Wo.Blank(ks, Sl.Instance.open(i), t),
  +n: Nat, hn: Sp.And<Go.Le(1n, n), Go.Le(Wo.Price(ks, Sl.Instance.open(i), t), n)>, hm2: Sp.And<Go.Part.held(ks, V.Tried.x(t)), Wo.Marked(ks, Sl.Instance.open(i), Over(i, t), t)>, st: V.Stay, hs: Sp.Stay.Ok(st, Sp.Stay.book(i)), -G: V.Worked & V.Stay -> Type, kk: Whole.K(i, q, G)) ->
  G(V.Work.all(n, t, i, Sp.Names.marked(i), Over(i, t), [q], False{}, Co.Fits(i), st)):
  match hn hm2:
    case Sp.And{h1, hp} Sp.And{+hk, +hm}:
      Inv.all_on(~Ctx, ~c => j => names => over => qs => n => w => Pay.U(c, j, names, over, qs, n, w), ~c => j => names => over => qs => y => Pay.F(c, j, names, over, qs, y),
        ~c => j => names => over => qs => again => m => t => r => l => u => hu => ri => pay_step(c, j, names, over, qs, again, m, t, r, l, u, hu, ri),
        ~c => j => names => over => qs => m => t => r => l => hu => pay_wait(c, j, names, over, qs, m, t, r, l, hu),
        ~c => j => names => over => qs => n => t => hu => pay_idle(c, j, names, over, qs, n, t, hu),
        ~c => j => names => over => qs => t => r => hu => pay_out(c, j, names, over, qs, t, r, hu),
        Ctx{ks, q}, n, t, i, Sp.Names.marked(i), Over(i, t), [q], False{}, Co.Fits(i), st, tt, hs, {==}, eg,
        pay_start(n, i, q, t, ks, ea, h1, hp, hk, price_pays(i, q, t, tt, ks, ea, b, hm)), G,
        y => ok => g => hs2 => f => none_by(y, i, q, t, ks, ea, hm, ok, g, f, G, kk))

# whoever pays the price hears no price: k gets the work with that, and that what it ends in is of the instance
def whole_by(+i: D.Instance, +q: D.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, -more: List<&2, V.Tried>, -k: Name(), +units: U32,
  p: Cy.Priced<Asked(i, q), t, i, more, k, units>, st: V.Stay, hs: Sp.Stay.Ok(st, Sp.Stay.book(i)), -G: V.Worked & V.Stay -> Type, kk: Whole.K(i, q, G)) ->
  G(V.Work.all(U32.to_nat(units), t, i, Sp.Names.marked(i), Over(i, t), [q], False{}, Co.Fits(i), st)):
  match p:
    case Cy.Priced{+ks, +ea, Cy.Cost{+b, +e, _}}:
      +open = Sl.Instance.open(i)
      +eu = units_is(V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t)), k, units, e)
      +hn = units_nat(Wo.Price(ks, open, t), Own.u(ks, t), own_low(t, ks, open), units, eu)
      +hm2 = marked_at(i, t, tt, ks, book_has(i, q, ks, ea))
      whole_go(i, q, t, tt, eg, ks, ea, b, U32.to_nat(units), hn, hm2, st, hs, G, kk)
