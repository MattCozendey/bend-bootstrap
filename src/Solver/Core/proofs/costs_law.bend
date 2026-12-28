import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nat.bend as Sn
import ../../../Book/impl.bend as Bk
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../search.bend as F
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_state.bend as St
import ./costs_core.bend as Cc
import ./costs_say.bend as Cy
import ./solver_core.bend as Co
import ./solver_free.bend as Fr
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Y
import ./solver_seen.bend as Se
import ./solver_went.bend as Wt
import ./solver_worked.bend as Wd
import ./solver_work.bend as W
import ./solver_laws_st.bend as Ls
import ./solver_adds.bend as Ad

# Law.Costs: what a page says of the price is so
# ==============================================

def Name() -> Data:
  List<&2, Word(8n)>

def Tries() -> Data:
  List<&2, V.Tried>

def Turns() -> Data:
  List<&2, V.Turn>

# The core
# --------

# st: the core that stays
def Worked(c: V.Compiled, +fuel: U32, +q: D.Question, st: V.Stay) -> V.Compiled:
  P.Paid.c(Pair.fst(V.Paid, V.Stay, V.Compiled.work(c, fuel, [q], False{}, st)))

def Fuel(+k: Name(), +n: U32, c: V.Compiled, +q: D.Question, +room: Bool) -> Type:
  Y.Told(Sl.News.cost{k, n}, V.Say.of(c, q, room))

# what the core says after it worked with some fuel, from the core that stays st
type Costs<-c: V.Compiled, -st: V.Stay, -i: D.Instance, -q: D.Question, -k: Name(), -units: U32> is Type:
  Costs{
    fair: Sl.Fair(i, q, units),
    whole: @room: Bool -> @j: Name() -> @more: U32 -> Fuel(j, more, Worked(c, units, q, st), q, room) -> Empty,
    part: @paid: U32 -> @left: U32 -> {U32.is_zero(left) == False{} : Bool} -> {U32.to_nat(units) == Nat.add(U32.to_nat(paid), U32.to_nat(left)) : Nat} -> @room: Bool -> Fuel(k, left, Worked(c, paid, q, st), q, room)}

def With(+i: D.Instance, +t: V.Tried, +u: V.Tried, +more: Tries(), +turns: Turns()) -> V.Compiled:
  V.Compiled{i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), u, more, turns}

def whole_y(y: V.Worked & V.Stay, +i: D.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: D.Question, +k: Name(), +units: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), +room: Bool, +j: Name(), +m: U32,
  ok: W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)), none: Cc.Unpriced(i, q, Go.Worked.t(Pair.fst(V.Worked, V.Stay, y)))) ->
  Fuel(j, m, P.Paid.c(Pair.fst(V.Paid, V.Stay, V.Paid.of(y, i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), more, turns, units))), q, room) -> Empty:
  match y ok none:
    case (V.Worked{+n, +u}, st) ok none:
      l => none(Empty, more, j, m, Cy.says_back(Cc.Asked(i, q), i, Co.Whole(i), u, more, turns, room, j, m, us, ok, l))

def whole_at(+i: D.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: D.Question, +k: Name(), +units: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), p: Cy.Priced<Cc.Asked(i, q), t, i, more, k, units>, st: V.Stay, hs: Sp.Stay.Part<st, i>, +room: Bool, +j: Name(), +m: U32, l: Fuel(j, m, Worked(Co.At(i, t, more, turns), units, q, st), q, room)) -> Empty:
  (Cc.whole_by(i, q, t, tt, eg, more, k, units, p, st, hs, y => Fuel(j, m, P.Paid.c(Pair.fst(V.Paid, V.Stay, V.Paid.of(y, i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), more, turns, units))), q, room) -> Empty,
    y => ok => none => whole_y(y, i, t, more, turns, q, k, units, eg, tt, ts, us, room, j, m, ok, none)))(l)

def part_y(y: V.Worked & V.Stay, +i: D.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: D.Question, +k: Name(), +units: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), +paid: U32, +left: U32, +room: Bool, ok: W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y))) ->
  Cy.Priced<Cc.Asked(i, q), Go.Worked.t(Pair.fst(V.Worked, V.Stay, y)), i, more, k, left> -> Fuel(k, left, P.Paid.c(Pair.fst(V.Paid, V.Stay, V.Paid.of(y, i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), more, turns, paid))), q, room):
  match y ok:
    case (V.Worked{+n, +u}, st) ok:
      pr => Cy.says_in(Cc.Asked(i, q), u, i, Co.Whole(i), more, turns, room, k, left, ok, pr)

def part_at(+i: D.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: D.Question, +k: Name(), +units: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), p: Cy.Priced<Cc.Asked(i, q), t, i, more, k, units>, st: V.Stay, hs: Sp.Stay.Part<st, i>, +paid: U32, +left: U32, nz: {U32.is_zero(left) == False{} : Bool}, e: {U32.to_nat(units) == Nat.add(U32.to_nat(paid), U32.to_nat(left)) : Nat}, +room: Bool) ->
  Fuel(k, left, Worked(Co.At(i, t, more, turns), paid, q, st), q, room):
  Co.with_fits(st, i, hs, Fuel(k, left, Worked(Co.At(i, t, more, turns), paid, q, st), q, room), hs2 => sf =>
    (Wd.all_by(U32.to_nat(paid), t, i, Sp.Names.marked(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), [q], False{}, Co.Fits(i), st, tt, hs2, sf, {==}, eg,
      y => Cy.Priced<Cc.Asked(i, q), Go.Worked.t(Pair.fst(V.Worked, V.Stay, y)), i, more, k, left> -> Fuel(k, left, P.Paid.c(Pair.fst(V.Paid, V.Stay, V.Paid.of(y, i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), more, turns, paid))), q, room),
      y => ok => g => hs2 => part_y(y, i, t, more, turns, q, k, units, eg, tt, ts, us, paid, left, room, ok)))(Cc.part(i, q, t, tt, more, k, units, p, U32.to_nat(paid), left, nz, e, st)))

# The core that stays is linear, so the proofs of each page get a core built again from its commands (Ls.copy)
def costs_from(+i: D.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: D.Question, +k: Name(), +units: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), +room0: Bool, m: Maybe<&2, Ls.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Ad.Closed(i, pk), +read: Ls.Reads(m, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(m, pk, i)), l: Fuel(k, units, Co.At(i, t, more, turns), q, room0)) -> Costs<Co.At(i, t, more, turns), Ad.S0(m, pk, i), i, q, k, units>:
  +m = m
  +p = Cy.says_back(Cc.Asked(i, q), i, Co.Whole(i), t, more, turns, room0, k, units, us, tt, l)
  Costs{Cc.fair(i, q, t, eg, tt, more, k, units, p),
    +room => +j => +mm => l2 => whole_at(i, t, more, turns, q, k, units, eg, tt, ts, us, p, Ad.S0(m, pk, i), Ad.ok_at(m, pk, i, closed, read, fi), room, j, mm, l2),
    +paid => +left => nz => e => +room => part_at(i, t, more, turns, q, k, units, eg, tt, ts, us, p, Ad.S0(m, pk, i), Ad.ok_at(m, pk, i, closed, read, fi), paid, left, nz, e, room)}

def costs_copy(+i: D.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: D.Question, +k: Name(), +units: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), +room0: Bool, -st: V.Stay, x: Ad.Copy<st, i>, l: Fuel(k, units, Co.At(i, t, more, turns), q, room0)) -> Costs<Co.At(i, t, more, turns), st, i, q, k, units>:
  match x:
    case Ad.Copy{+pk, +closed, Ls.Copy{+m, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, Ad.S0(m, pk, i))}
      %Equal.sym(V.Stay, st, Ad.S0(m, pk, i), e) : Costs<Co.At(i, t, more, turns), _, i, q, k, units>
      costs_from(i, t, more, turns, q, k, units, eg, tt, ts, us, room0, m, pk, closed, read, fi, l)

def costs_at(+i: D.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: D.Question, +k: Name(), +units: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), +room0: Bool, st: V.Stay, hs: Sp.Stay.Part<st, i>, l: Fuel(k, units, Co.At(i, t, more, turns), q, room0)) -> Costs<Co.At(i, t, more, turns), st, i, q, k, units>:
  costs_copy(i, t, more, turns, q, k, units, eg, tt, ts, us, room0, st, Ad.copy_of(st, i, hs), l)

def Goal(+i: D.Instance, +q: D.Question, +room: Bool, +k: Name(), +units: U32, st: V.Stay, c: V.Compiled) -> Type:
  Fuel(k, units, c, q, room) -> Costs<c, st, i, q, k, units>

def costs(+i: D.Instance, c: V.Compiled, r: Sp.Represents(c, i), +q: D.Question, +room: Bool, +k: Name(), +units: U32, st: V.Stay, hs: Sp.Stay.Part<st, i>) -> Goal(i, q, room, k, units, st, c):
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, +eg, ew, eo, +tt, +ts, +us}:
      +m = Sp.Names.marked(i)
      %Equal.sym(D.Instance, j, i, ei) : Goal(i, q, room, k, units, st, V.Compiled{_, names, bad, whole, over, t, more, turns})
      %Equal.sym(List<&2, Sl.Hint>, bad, V.Hints.bad(Sl.Instance.book(i), names), eb) : Goal(i, q, room, k, units, st, V.Compiled{i, names, _, whole, over, t, more, turns})
      %Equal.sym(Bool, whole, V.Names.marked(Sl.Instance.open(i), names), ew) : Goal(i, q, room, k, units, st, V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), _, over, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, over, V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), eo) : Goal(i, q, room, k, units, st, V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), V.Names.marked(Sl.Instance.open(i), names), _, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, names, m, en) : Goal(i, q, room, k, units, st, V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t, more, turns})
      l => costs_at(i, t, more, turns, q, k, units, eg, tt, ts, us, room, st, hs, l)

# The first page of the one question
# ----------------------------------

# the first page after the work r of the core, which is split once
def first_r(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, r: V.Paid & V.Stay, -held: P.Held(X), +q: D.Question, +limits: Contract.Limits, -Q: V.Page -> Type,
  h: Q(P.The(P.Seen(P.Paid.c(Pair.fst(V.Paid, V.Stay, r)), [q], limits), [q], 0n, limits))) ->
  Fr.First.Of(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page.paid(~X, ~make, ~edit, ~propose, ~steps, r, held, P.Limits.m(limits), P.Limits.room(limits), [q], [q], 0n, False{}), Q):
  match r limits:
    case (V.Paid{+c2, +f2}, st2) Contract.Limits{+la, +lw, +ln, +lo}:
      +l = {Contract.Limits{la, lw, ln, lo} : Contract.Limits}
      P.after(X, c2, held, f2, False{}, [q], [q], 0n, False{}, l, st2, x => Fr.First.Of(~X, ~make, ~edit, ~propose, ~steps, x, Q),
        P.on_page(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(P.Limits.m(l), [q]), P.Seen(c2, [q], l), held, [q], Nat.add(0n, P.Limits.m(l)), False{}, P.The(P.Seen(c2, [q], l), [q], 0n, l), f2, st2, Q, s => Fr.Nothing(X, s), h))

# with any fuel, the first page lists what the core says after its work
def first(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +q: D.Question, +fuel: U32, +limits: Contract.Limits, st: V.Stay, -Q: V.Page -> Type,
  h: Q(P.The(P.Seen(Worked(c, fuel, q, st), [q], limits), [q], 0n, limits))) -> Fr.First(~X, ~make, ~edit, ~propose, ~steps, c, held, st, q, fuel, limits, Q):
  match limits:
    case Contract.Limits{+la, +lw, +ln, +lo}:
      first_r(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, [q], False{}, st), held, q, Contract.Limits{la, lw, ln, lo}, Q, h)

# what the first page tells, c says
def page_back(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, +q: D.Question, +limits: Contract.Limits, allowed: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits)), +n: Sl.News,
  h: Y.News.On(~X, ~make, ~edit, ~propose, ~steps, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, n)) -> Y.Told(n, V.Say.of(c, q, P.Limits.room(limits))):
  %Se.seen_same(c, P.Limits.m(limits), q, P.Limits.room(limits)) : Y.Told(n, _)
  Fr.on_say(P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, n, V.Say.of(P.Seen(c, [q], limits), q, P.Limits.room(limits)), Fr.one_said(P.Seen(c, [q], limits), q, limits, allowed), Y.tells(~X, ~make, ~edit, ~propose, ~steps, n, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, h))

# and what c says, the page tells
def page_tells(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, +q: D.Question, +limits: Contract.Limits, allowed: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits)), +n: Sl.News,
  h: Y.Told(n, V.Say.of(c, q, P.Limits.room(limits)))) -> Y.News.On(~X, ~make, ~edit, ~propose, ~steps, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, n):
  Y.tell(~X, ~make, ~edit, ~propose, ~steps, n, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, V.Say.of(P.Seen(c, [q], limits), q, P.Limits.room(limits)), Fr.one_said(P.Seen(c, [q], limits), q, limits, allowed),
    (%Equal.sym(V.Say, V.Say.of(P.Seen(c, [q], limits), q, P.Limits.room(limits)), V.Say.of(c, q, P.Limits.room(limits)), Se.seen_same(c, P.Limits.m(limits), q, P.Limits.room(limits))) : Y.Told(n, _); h))

# The law
# -------

def nat_le_refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_le_refl(p)

def u32_le_refl(+x: U32) -> {U32.is_le(x, x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(x, x), Nat.is_le(U32.to_nat(x), U32.to_nat(x)), Sn.le.to(x, x)) : {_ == True{} : Bool}
  nat_le_refl(U32.to_nat(x))

def Says(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +k: Name(), +units: U32, i: D.Instance, q: D.Question, c: F.Kept<X>) -> Type:
  Sigma<
    Sl.Fair(i, q, units),
    _ => Sigma<
      Sl.First(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), c, q, units, page => @j: Name() -> @more: U32 -> Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, page, 0n, Sl.Hint.fuel{j, more}) -> Empty),
      _ => @paid: U32 -> @left: U32 -> {U32.is_zero(left) == False{} : Bool} -> {U32.to_nat(units) == Nat.add(U32.to_nat(paid), U32.to_nat(left)) : Nat} ->
        Sl.First(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), c, q, paid, page => Sl.Cost.Down(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, page, left))>>

# the core that stays built again from its commands m, as often as a proof needs it
def says_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +k: Name(), +units: U32, +i: D.Instance, +q: D.Question, +c: V.Compiled, -held: P.Held(X), +m: Maybe<&2, Ls.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, x: Costs<c, Ad.S0(m, pk, i), i, q, k, units>) ->
  Says(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, F.Kept{c, held, Ad.S0(m, pk, i)}):
  match x:
    case Costs{fair, whole, part}:
      Tuple{fair, Tuple{
        +limits => +allowed => first(~X, ~make, ~edit, ~propose, ~steps, c, held, q, units, limits, Ad.S0(m, pk, i), page => @j: Name() -> @more: U32 -> Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, page, 0n, Sl.Hint.fuel{j, more}) -> Empty,
          +j => +more => h => whole(P.Limits.room(limits), j, more, page_back(~X, ~make, ~edit, ~propose, ~steps, Worked(c, units, q, Ad.S0(m, pk, i)), q, limits, allowed, Sl.News.cost{j, more}, h))),
        +paid => +left => nz => e => +limits => +allowed => first(~X, ~make, ~edit, ~propose, ~steps, c, held, q, paid, limits, Ad.S0(m, pk, i), page => Sl.Cost.Down(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, page, left),
          Inr{Tuple{k, Tuple{left, Tuple{u32_le_refl(left), page_tells(~X, ~make, ~edit, ~propose, ~steps, Worked(c, paid, q, Ad.S0(m, pk, i)), q, limits, allowed, Sl.News.cost{k, left}, part(paid, left, nz, e, P.Limits.room(limits)))}}}})}}

def Kept.st(-X: Type, k: F.Kept<X>) -> V.Stay:
  match k:
    case F.Kept{_, _, st}:
      st

# the session gives back c and the core that stays st, so c is the compiled instance of the page, and st still has the book
type Back<-d: V.Compiled, -c: V.Compiled, -st: V.Stay, -i: D.Instance> is Type:
  Back{ec: {d == c : V.Compiled}, hs: Sp.Stay.Part<st, i>}

def back(~X: Type, s: F.Session<X>, -batch: List<&2, D.Question>, -d: V.Compiled, -c: V.Compiled, -held: P.Held(X), -st: V.Stay, -left: List<&2, D.Question>, -i: D.Instance, nx: Rw.Next(X, batch, d, s), hs: Rw.Stays(X, i, s),
  +e: {F.Solver.end(~X, s) == Tuple{F.Kept{c, held, st}, left} : F.Kept<X> & List<&2, D.Question>}) -> Back<d, c, st, i>:
  match s:
    case F.Session{V.Session{d0, asked, rest, next, again}, held0, st0}:
      Back{Equal.trans(V.Compiled, d, d0, c, Equal.sym(V.Compiled, d0, d, Equal.cong(Fr.Ended(), V.Compiled, x => Fr.Ended.c(x), Tuple{d0, asked}, Tuple{d, batch}, nx)),
          Equal.cong(F.Kept<X> & List<&2, D.Question>, V.Compiled, x => Fr.Both.c(X, x), Tuple{F.Kept{d0, held0, st0}, asked}, Tuple{F.Kept{c, held, st}, left}, e)),
        (%Equal.cong(F.Kept<X> & List<&2, D.Question>, V.Stay, x => Kept.st(X, Pair.fst(F.Kept<X>, List<&2, D.Question>, x)), Tuple{F.Kept{d0, held0, st0}, asked}, Tuple{F.Kept{c, held, st}, left}, e) : Sp.Stay.Part<_, i>; hs)}

def kept_copy(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +d: V.Compiled, r: Sp.Represents(d, i), +c: V.Compiled, -held: P.Held(X), +q: D.Question, +room: Bool, +k: Name(), +units: U32, ec: {d == c : V.Compiled}, -st: V.Stay, x: Ad.Copy<st, i>, l: Fuel(k, units, d, q, room)) ->
  Says(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, F.Kept{c, held, st}):
  match x:
    case Ad.Copy{+pk, +closed, Ls.Copy{+m, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, Ad.S0(m, pk, i))}
      %Equal.sym(V.Stay, st, Ad.S0(m, pk, i), e) : Says(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, F.Kept{c, held, _})
      says_of(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, c, held, m, pk, (%ec : Costs<_, Ad.S0(m, pk, i), i, q, k, units>; costs(i, d, r, q, room, k, units, Ad.S0(m, pk, i), Ad.ok_at(m, pk, i, closed, read, fi))(l)))

def kept_back(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +d: V.Compiled, r: Sp.Represents(d, i), +c: V.Compiled, -held: P.Held(X), st: V.Stay, +q: D.Question, +room: Bool, +k: Name(), +units: U32, b: Back<d, c, st, i>, l: Fuel(k, units, d, q, room)) ->
  Says(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, F.Kept{c, held, st}):
  match b:
    case Back{+ec, hs}:
      kept_copy(~X, ~make, ~edit, ~propose, ~steps, i, d, r, c, held, q, room, k, units, ec, st, Ad.copy_of(st, i, hs), l)

def kept(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -fuel: U32, -fuel2: U32, +i: D.Instance, -c0: V.Compiled, +d: V.Compiled, w: Rw.Went<i, c0, fuel, d, fuel2>, s2: F.Session<X>, +batch: List<&2, D.Question>, nx: Rw.Next(X, batch, d, s2), ss: Rw.Stays(X, i, s2), +next: Nat, +limits: Contract.Limits,
  +at: Nat, +q: D.Question, eq: P.At(batch, at, q), +k: Name(), +units: U32, t: Y.News.On(~X, ~make, ~edit, ~propose, ~steps, P.The(d, D.Questions.drop(next, batch), next, limits), at, Sl.News.cost{k, units}), c: F.Kept<X>, -left: List<&2, D.Question>, e: {F.Solver.end(~X, s2) == Tuple{c, left} : F.Kept<X> & List<&2, D.Question>}) ->
  Says(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, c):
  match w c:
    case Rw.Went{r, _, _} F.Kept{+c, held, st}:
      kept_back(~X, ~make, ~edit, ~propose, ~steps, i, d, r, c, held, st, q, P.Limits.room(limits), k, units, back(X, s2, batch, d, c, held, st, left, i, nx, ss, e),
        Fr.told_back(~X, ~make, ~edit, ~propose, ~steps, d, batch, next, limits, at, q, eq, Sl.News.cost{k, units}, t))

def law_costs(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Costs(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  +k => +units => +i => +batch => implied => s => h => +fuel => +limits => Wt.page(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, h, fuel, limits,
    x => Sl.Said.Then.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, Sl.News.cost{k, units}, batch, x, q => _ => c => Says(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, c)),
    c0 => again => +next => r => _ => +d => fuel2 => w => s2 => done => nx => ss => +at => +q => eq => t => c => left => e =>
      kept(~X, ~make, ~edit, ~propose, ~steps, fuel, fuel2, i, c0, d, w, s2, batch, nx, ss, next, limits, at, q, eq, k, units, t, c, left, e))
