import Base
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
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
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

def put_in(b: Bool, -p: S.Position, +more: Names(), +ns: Names(), +k: Name(), hk: Is(Th.Names.has(ns, k)), h: O.In(more, ns)) -> O.In(Fo.Names.put(b, k, more), ns):
  match b:
    case True{}:
      K.and.i(Th.Names.has(ns, k), Th.Names.within(more, ns), hk, h)
    case False{}:
      h

def goal_in(+k: Name(), +c: S.Claim, +t: Contract.Tag, -rest: V.Ask, -ks: Names(), +ns: Names(), g: Fo.Goal<S.Position{k, c}, t, rest, ks>, hk: Is(Th.Names.has(ns, k)), go: @more: Names() -> {rest == V.Ask.goals{more} : V.Ask} -> O.In(more, ns)) -> O.In(ks, ns):
  match g:
    case Fo.Goal{+more, er, es}:
      %Equal.sym(Names(), ks, Fo.Names.put(Fo.Tag.is_goal(S.Position{k, c}, t), k, more), es) : O.In(_, ns)
      put_in(Fo.Tag.is_goal(S.Position{k, c}, t), S.Position{k, c}, more, ns, k, hk, go(more, er))

def strip_e(-looks: Bool, -p: S.Position, -q: S.Question, -rest: V.Ask, -ks: Names(), s: Fo.Strip<looks, p, q, rest, ks>) -> {rest == V.Ask.goals{ks} : V.Ask}:
  match s:
    case Fo.Strip{e, _}:
      e

def asked_in(asked: List<&2, S.Asked>, +q: S.Question, +ks: Names(), +ns: Names(), e: {V.Asked.ask(asked, q) == V.Ask.goals{ks} : V.Ask}, +h: Is(Sl.Asked.Known(asked, ns))) -> O.In(ks, ns):
  match asked:
    case Nil{}:
      %Equal.cong(V.Ask, Names(), x => Fo.Ask.ks(x), V.Ask.goals{Nil{}}, V.Ask.goals{ks}, e) : O.In(_, ns)
      {==}
    case Con{S.Asked{S.Position{+k, +c}, +t}, +rest}:
      goal_in(k, c, t, V.Asked.ask(rest, q), ks, ns,
        Fo.goal(S.Position{k, c}, t, V.Asked.ask(rest, q), ks, strip_e(V.Tag.is_hard(S.Position{k, c}, t), S.Position{k, c}, q, V.Ask.goal(S.Position{k, c}, t, V.Asked.ask(rest, q)), ks, Fo.strip(V.Tag.is_hard(S.Position{k, c}, t), S.Position{k, c}, q, V.Ask.goal(S.Position{k, c}, t, V.Asked.ask(rest, q)), ks, e))),
        K.and.l(Th.Names.has(ns, k), Sl.Asked.Known(rest, ns), h), more => er => asked_in(rest, q, more, ns, er, K.and.r(Th.Names.has(ns, k), Sl.Asked.Known(rest, ns), h)))

def rest_in(m: Maybe<&2, V.Misnamed>, +asked: List<&2, S.Asked>, r: Contract.Tag, +ks: Names(), +ns: Names(), e: {V.Ask.rest(m, asked, r) == V.Ask.goals{ks} : V.Ask}, h: Is(Sl.Asked.Known(asked, ns))) -> O.In(ks, ns):
  match m r:
    case Some{+m} +r:
      Fo.not_goals(O.In(ks, ns), V.Ask.bad{m}, ks, e, {==})
    case None{} Contract.Ignore{}:
      asked_in(asked, S.Question{asked, Contract.Ignore{}}, ks, ns, e, h)
    case None{} Contract.Obey{}:
      Fo.not_goals(O.In(ks, ns), V.Ask.open{V.Asked.other(asked), Contract.Obey{}}, ks, e, {==})
    case None{} Contract.Break{}:
      Fo.not_goals(O.In(ks, ns), V.Ask.open{V.Asked.other(asked), Contract.Break{}}, ks, e, {==})

def names_in(q: S.Question, +i: S.Instance, +ks: Names(), +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, kn: Sl.Question.Known(i, q)) -> O.In(ks, Sl.Defs.names(Old.Instance.book(i))):
  match q:
    case S.Question{+asked, +r}:
      rest_in(V.Asked.bad(asked, Sp.Names.marked(i)), asked, r, ks, Sl.Defs.names(Old.Instance.book(i)), ea, kn)

def known_in(q: S.Question, -i: S.Instance, kn: Sl.Question.Known(i, q)) -> Is(Cs.Asked.known(q, Sl.Defs.names(Old.Instance.book(i)))):
  match q:
    case S.Question{asked, r}:
      kn

# a list that holds the question has its names
def held_in(+q: S.Question, +i: S.Instance, +ks: Names(), +js: Names(), +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, +h: Is(Sl.Question.within(q, js))) -> O.In(ks, js):
  +ns = Sl.Defs.names(Old.Instance.book(i))
  +kn = known_in(q, i, Bo.question_known(q, i, Sp.Names.marked(i), ks, {==}, ea))
  +e = Ka.question_asks(q, js, ns, h, (%Equal.sym(Names(), Ka.Question.names(q), Cs.Question.names(q), En.same_names(q)) : O.In(_, ns); En.known_all(q, ns, kn)))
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

def world_ok(+i: S.Instance, -t: V.Tried, sf: Sp.Shelf.For<V.Tried.x(t), D.Instance.fill(i, V.Tried.world(t))>) -> Sp.Shelf.For<V.Tried.x(t), D.Defs.fill(Old.Instance.book(i), Sl.Instance.open(i), V.Tried.world(t))>:
  match i:
    case S.Instance{_, _}:
      sf

def Fair(+i: S.Instance, +q: S.Question, +units: U32) -> Type:
  Sl.Fair(i, q, units)

def fair_of(+i: S.Instance, +q: S.Question, +t: V.Tried, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t), +ks: Names(), +ea: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}, -units: U32, eu: {V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t)) == units : U32}, b: Cy.Known3<t, ks, Sl.Instance.open(i)>, +js: Names(), h: Sl.Holds(i, q, js)) ->
  {Nat.is_le(U32.to_nat(units), List.length(&2, Bk.Def, D.Defs.keep(Old.Instance.book(i), js))) == True{} : Bool}:
  match b h:
    case Cy.Known3{+ep, _, _} Tuple{+hq, +hc}:
      +book = Old.Instance.book(i)
      +open = Sl.Instance.open(i)
      +n = List.length(&2, Bk.Def, D.Defs.keep(book, js))
      +hk = held_in(q, i, ks, js, ea, hq)
      %eu : Go.Le(U32.to_nat(_), n)
      units_few(Wo.Price(ks, open, t), n, Fa.fair(book, open, t, eg, world_ok(i, t, St.tried_of(i, t, tt)), ks, js, hk, hc),
        some_def(ks, book, js, V.Tried.parts(t), ep, hk, names_in(q, i, ks, ea, Bo.question_known(q, i, Sp.Names.marked(i), ks, {==}, ea))))

def fair(+i: S.Instance, +q: S.Question, +t: V.Tried, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t), -more: List<&2, V.Tried>, -k: Name(), +units: U32, p: Cy.Priced<V.Question.ask(q, Sp.Names.marked(i)), t, i, more, k, units>) -> Fair(i, q, units):
  match p:
    case Cy.Priced{+ks, +ea, Cy.Cost{b, +e, _}}:
      +js => h => fair_of(i, q, t, eg, tt, ks, ea, units, units_is(V.Name.first(ks), V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t)), k, units, e), Cy.blank_is(t, ks, Sl.Instance.open(i), b), js, h)

# The work
# --------

def Asked(+i: S.Instance, q: S.Question) -> V.Ask:
  V.Question.ask(q, Sp.Names.marked(i))

def Work(+n: Nat, +t: V.Tried, +i: S.Instance, +q: S.Question) -> V.Tried:
  Go.All(n, t, i, Sp.Names.marked(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), q, False{})

def marked_at(+i: S.Instance, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +ks: Names(), +hb: O.In(ks, Sl.Defs.names(Old.Instance.book(i)))) -> Sp.And<Go.Part.held(ks, V.Tried.x(t)), Wo.Marked(ks, Sl.Instance.open(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t)>:
  +book = Old.Instance.book(i)
  +open = Sl.Instance.open(i)
  +w = V.Tried.world(t)
  +x = V.Tried.x(t)
  +sf = world_ok(i, t, St.tried_of(i, t, tt))
  +ds = D.Defs.fill(book, open, w)
  Sp.And{En.held(book, open, w, x, sf, ks, hb), Ma.marked(book, open, w, x, sf, ks, Ru.held_in(ds, x, sf, ks, ks, En.held(book, open, w, x, sf, ks, hb)))}

def price_pays(+i: S.Instance, +q: S.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), b: Wo.Blank(ks, Sl.Instance.open(i), t), hm: Wo.Marked(ks, Sl.Instance.open(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t)) ->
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

def blank_none(-A: Type, -x: Sh.Shelf, -ps: List<&2, V.Part>, -fs: List<&2, V.Failed>, -ks: Names(), -open: Names(), b: Wa.Blank<x, ps, fs, ks, open>, h: Wa.Known<x, ps, fs, ks, open>) -> A:
  match b h:
    case Wa.Blank{e, _, _} Wa.Known.all{h}:
      K.ft(A, Equal.trans(Bool, True{}, V.Parts.all(ks, ps), False{}, Equal.sym(Bool, V.Parts.all(ks, ps), True{}, h), e))
    case Wa.Blank{_, e, _} Wa.Known.clear{h}:
      K.ft(A, Equal.trans(Bool, True{}, V.Fails.clear(fs, ks, V.Names.part(ks, x)), False{}, Equal.sym(Bool, V.Fails.clear(fs, ks, V.Names.part(ks, x)), True{}, h), e))
    case Wa.Blank{_, _, e} Wa.Known.told{h}:
      K.ft(A, Equal.trans(Bool, True{}, V.Fails.told(fs, ks, V.Names.part(ks, x), open), False{}, Equal.sym(Bool, V.Fails.told(fs, ks, V.Names.part(ks, x), open), True{}, h), e))

def of_none(-A: Type, t: V.Tried, -ks: Names(), -open: Names(), b: Wo.Blank(ks, open, t), h: Wa.Of(ks, open, t)) -> A:
  match t:
    case V.Tried{_, x, ps, _, fs, _, _}:
      blank_none(A, x, ps, fs, ks, open, b, h)

# after the price is paid no price is said
def priced_none(-A: Type, -a: V.Ask, +t: V.Tried, -i: S.Instance, -more: List<&2, V.Tried>, -j: Name(), -m: U32, +ks: Names(), +ea: {a == V.Ask.goals{ks} : V.Ask}, h: Wa.Of(ks, Sl.Instance.open(i), t), p: Cy.Priced<a, t, i, more, j, m>) -> A:
  match p:
    case Cy.Priced{+ls, +el, Cy.Cost{b, _, _}}:
      +e = Equal.cong(V.Ask, Names(), x => Fo.Ask.ks(x), V.Ask.goals{ks}, V.Ask.goals{ls}, Equal.trans(V.Ask, V.Ask.goals{ks}, a, V.Ask.goals{ls}, Equal.sym(V.Ask, a, V.Ask.goals{ks}, ea), el))
      of_none(A, t, ls, Sl.Instance.open(i), b, (%e : Wa.Of(_, Sl.Instance.open(i), t); h))

def two_t(w: V.Worked) -> {G.Worked.t(w) == Go.Worked.t(w) : V.Tried}:
  match w:
    case V.Worked{_, _}:
      {==}

def grown(+n: Nat, +i: S.Instance, +q: S.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t)) -> G.Grows<t, Work(n, t, i, q)>:
  +y = V.Work.all(n, t, i, Sp.Names.marked(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), [q], False{})
  %two_t(y) : G.Grows<t, _>
  G.all(n, t, i, Sp.Names.marked(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), [q], False{}, tt)

def shelf_work(+n: Nat, +i: S.Instance, +q: S.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t)) -> {V.Tried.x(Work(n, t, i, q)) == V.Tried.x(t) : Sh.Shelf}:
  Co.shelf_is(t, Work(n, t, i, q), grown(n, i, q, t, tt))

def paid_known(+i: S.Instance, +q: S.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), +b: Wo.Blank(ks, Sl.Instance.open(i), t), +n: Nat, hn: Sp.And<Go.Le(1n, n), Go.Le(Wo.Price(ks, Sl.Instance.open(i), t), n)>,
  hm: Sp.And<Go.Part.held(ks, V.Tried.x(t)), Wo.Marked(ks, Sl.Instance.open(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t)>) -> Wa.Of(ks, Sl.Instance.open(i), Work(n, t, i, q)):
  match hn hm:
    case Sp.And{h1, hp} Sp.And{hk, +hm}:
      +open = Sl.Instance.open(i)
      +over = V.Open.over(open, V.Tried.x(t))
      Wa.after(Work(n, t, i, q), ks, open, over, (%Equal.sym(Sh.Shelf, V.Tried.x(Work(n, t, i, q)), V.Tried.x(t), shelf_work(n, i, q, t, tt)) : Wa.Marked(ks, _, open, over); hm),
        Wo.paid(n, t, i, Sp.Names.marked(i), over, q, ks, ea, hk, h1, hp, price_pays(i, q, t, tt, ks, ea, b, hm)))

def book_has(+i: S.Instance, +q: S.Question, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks)) -> O.In(ks, Sl.Defs.names(Old.Instance.book(i))):
  names_in(q, i, ks, ea, Bo.question_known(q, i, Sp.Names.marked(i), ks, {==}, ea))

# whoever pays the price hears no price
def paid(-A: Type, +i: S.Instance, +q: S.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), -more: List<&2, V.Tried>, -k: Name(), +units: U32, p: Cy.Priced<Asked(i, q), t, i, more, k, units>, -more2: List<&2, V.Tried>, -j: Name(), -m: U32,
  p2: Cy.Priced<Asked(i, q), Work(U32.to_nat(units), t, i, q), i, more2, j, m>) -> A:
  match p:
    case Cy.Priced{+ks, +ea, Cy.Cost{+b, +e, _}}:
      +open = Sl.Instance.open(i)
      +eu = units_is(V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t)), k, units, e)
      priced_none(A, Asked(i, q), Work(U32.to_nat(units), t, i, q), i, more2, j, m, ks, ea,
        paid_known(i, q, t, tt, ks, ea, b, U32.to_nat(units), units_nat(Wo.Price(ks, open, t), Own.u(ks, t), own_low(t, ks, open), units, eu), marked_at(i, t, tt, ks, book_has(i, q, ks, ea))), p2)

# Less is paid
# ------------

def blank_runs(t: V.Tried, -ks: Names(), -open: Names(), -rest: List<&2, V.Run>, b: Wo.Blank(ks, open, t)) -> Wo.Blank(ks, open, Go.Runs(t, rest)):
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      b

# the price l is said
def cost_less(-u: V.Tried, +t: V.Tried, -i: S.Instance, -ks: Names(), -more: List<&2, V.Tried>, -k: Name(), +left: U32, +l: Nat, +el: {U32.to_nat(left) == 1n+l : Nat}, ek: {V.Name.first(ks) == k : Name()}, b: Wo.Blank(ks, Sl.Instance.open(i), t), m: {Cy.Has(more, ks) == False{} : Bool},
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

def work_none(t: V.Tried, -i: S.Instance, -q: S.Question) -> {Work(0n, t, i, q) == t : V.Tried}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def same_units(+a: U32, +b: U32, e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b, Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Va.back(a)), Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b, Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), U32.to_nat(b), e), Va.back(b)))

def part_at(n: Nat, +i: S.Instance, +q: S.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +more: List<&2, V.Tried>, +k: Name(), +units: U32, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), +b: Wo.Blank(ks, Sl.Instance.open(i), t),
  +e: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t))} == Sl.Hint.fuel{k, units} : Sl.Hint}, m: {Cy.Has(more, ks) == False{} : Bool}, +left: U32, +l: Nat, +el: {U32.to_nat(left) == 1n+l : Nat}, +h: {U32.to_nat(units) == Nat.add(n, U32.to_nat(left)) : Nat},
  hm: Sp.And<Go.Part.held(ks, V.Tried.x(t)), Wo.Marked(ks, Sl.Instance.open(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t)>) -> Cy.Cost<Work(n, t, i, q), i, ks, more, k, left>:
  match n hm:
    case 0n _:
      %Equal.sym(V.Tried, Work(0n, t, i, q), t, work_none(t, i, q)) : Cy.Cost<_, i, ks, more, k, left>
      %same_units(units, left, h) : Cy.Cost<t, i, ks, more, k, _>
      Cy.Cost{b, e, m}
    case 1n++a Sp.And{_, hm}:
      +open = Sl.Instance.open(i)
      +names = Sp.Names.marked(i)
      +over = V.Open.over(open, V.Tried.x(t))
      +h2 = {(%el : {U32.to_nat(units) == 1n+Nat.add(a, _) : Nat}; h) : {U32.to_nat(units) == 1n+Nat.add(a, 1n+l) : Nat}}
      cost_less(Work(1n+a, t, i, q), t, i, ks, more, k, left, l, el, k_is(V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t)), k, units, e), b, m,
        Wo.part(1n+a, l, t, i, names, over, q, ks, price_is(Wo.Price(ks, open, t), Own.u(ks, t), own_low(t, ks, open), units, units_is(V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t)), k, units, e), a, l, h2), price_pays(i, q, t, tt, ks, ea, b, hm)))

# with less fuel, the price is less by what was paid
def part(+i: S.Instance, +q: S.Question, +t: V.Tried, +tt: Sp.Tried.Ok(i, t), +more: List<&2, V.Tried>, +k: Name(), +units: U32, p: Cy.Priced<Asked(i, q), t, i, more, k, units>, +n: Nat, +left: U32, nz: {U32.is_zero(left) == False{} : Bool}, +h: {U32.to_nat(units) == Nat.add(n, U32.to_nat(left)) : Nat}) ->
  Cy.Priced<Asked(i, q), Work(n, t, i, q), i, more, k, left>:
  match p:
    case Cy.Priced{+ks, +ea, Cy.Cost{b, +e, m}}:
      Cy.Priced{ks, ea, part_at(n, i, q, t, tt, more, k, units, ks, ea, b, e, m, left, U32.to_nat(U32.sub(left, 1)), Cx.pred(left, nz), h, marked_at(i, t, tt, ks, book_has(i, q, ks, ea)))}
