import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../solver_contract/spec.bend as Contract
import ../../../solver_contract/proofs/nums.bend as Nums
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../search.bend as Se
import ../solver_spec.bend as Sp
import ./solver_answers.bend as An
import ./solver_found.bend as F
import ./solver_page.bend as P
import ./solver_reads.bend as Rd
import ./solver_rows.bend as Rw
import ./solver_work.bend as Wk
import ./solver_went.bend as Wt
import ./solver_stay.bend as St
import ./solver_edit.bend as Ed
import ../../../Shared/proofs/split.bend as By

# The solver meets the contract: Law.Meets
# ========================================

def World() -> Data:
  List<&2, Bk.Term>

def Qs() -> Data:
  List<&2, D.Question>

# Numbers
# -------

def lt_zero(n: Nat) -> {Nat.is_lt(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def lt_more(m: Nat, +k: Nat) -> {Nat.is_lt(Nat.add(m, k), m) == False{} : Bool}:
  match m:
    case 0n:
      lt_zero(k)
    case 1n+p:
      lt_more(p, k)

def lt_past(next: Nat, +m: Nat, +k: Nat) -> {Nat.is_lt(Nat.add(next, Nat.add(m, k)), Nat.add(next, m)) == False{} : Bool}:
  match next:
    case 0n:
      lt_more(m, k)
    case 1n+n:
      lt_past(n, m, k)

# a position is before next, or it is the j-th one from next on
type Side<-next: Nat, -at: Nat> is Data:
  Side.low{lt: {Nat.is_lt(at, next) == True{} : Bool}}
  Side.high{j: Nat, e: {at == Nat.add(next, j) : Nat}}

def side(next: Nat, at: Nat) -> Side<next, at>:
  match next at:
    case 0n +at:
      Side.high{at, {==}}
    case 1n+n 0n:
      Side.low{{==}}
    case 1n+n 1n+a:
      {\{Side.low: +w1 => Side.low{w1}; \{Side.high: +j => e => Side.high{j, Equal.cong(Nat, Nat, z => 1n+z, a, Nat.add(n, j), e)}; \{}}} : @x2: Side<n, a> -> Side<1n+n, 1n+a>}(side(n, a))

def drop_add(n: Nat, +m: Nat, +qs: Qs()) -> {D.Questions.drop(m, D.Questions.drop(n, qs)) == D.Questions.drop(Nat.add(n, m), qs) : Qs()}:
  match n qs:
    case 0n +qs:
      Equal.cong(Qs(), Qs(), x => D.Questions.drop(m, x), D.Questions.drop(0n, qs), qs, P.drop_zero(qs))
    case 1n+_ Nil{}:
      By.nat(m, n2 => {D.Questions.drop(n2, Nil{}) == Nil{} : Qs()}, {==}, _ => {==})
    case 1n+p Con{_, rest}:
      drop_add(p, m, rest)

type SomeQ<-m: Maybe<&1, D.Question>> is Data:
  SomeQ{q: D.Question, e: {m == Some{q} : Maybe<&1, D.Question>}}

# The page
# --------

def Answered(p: V.Page, at: Nat) -> Type:
  Sigma<Contract.Verdict, v => Sp.Gives<p, at, v>>

def Range(ys: List<&2, V.Say>, +from: Nat) -> List<&1, Nat>:
  match ys:
    case Nil{}:
      ys
    case Con{_, rest}:
      Con{from, Range(rest, 1n+from)}

def range_le(m: Nat, qs: Qs(), +c: V.Compiled, +room: Bool, +from: Nat) -> {Nat.is_le(List.length(&1, Nat, Range(V.Says.of(m, qs, c, room), from)), m) == True{} : Bool}:
  match m qs:
    case 0n _:
      {==}
    case 1n++m Nil{}:
      {==}
    case 1n++m Con{_, rest}:
      range_le(m, rest, c, room, 1n+from)

def range_in(ys: List<&2, V.Say>, +from: Nat, j: Nat, -y: V.Say, e: {List.get(&2, V.Say, ys, j) == Some{y} : Maybe<&2, V.Say>}) -> Contract.In(Nat, Range(ys, from), Nat.add(from, j)):
  match ys j:
    case Nil{} +j:
      Rd.nothing(Contract.In(Nat, ys, Nat.add(from, j)), y, e)
    case Con{_, _} 0n:
      Inl{Equal.sym(Nat, Nat.add(from, 0n), from, Rd.add_zero(from))}
    case Con{_, +rest} 1n++p:
      %Equal.sym(Nat, Nat.add(from, 1n+p), 1n+Nat.add(from, p), Rd.add_succ(from, p)) : Contract.In(Nat, Range(ys, from), _)
      Inr{range_in(rest, 1n+from, p, y, e)}

def range_all(+ys: List<&2, V.Say>, +from: Nat, +at: Nat, a: Answered(V.Page{from, ys}, at)) -> Contract.In(Nat, Range(ys, from), at):
  match a:
    case Tuple{_, Sp.Gives{+y, e, _}}:
      {\{Rd.Spot: +j => ej => get => (%ej : Contract.In(Nat, Range(ys, from), _); range_in(ys, from, j, y, get)); \{}} : @x2: Rd.Spot<ys, from, at, y> -> Contract.In(Nat, Range(ys, from), at)}(Rd.spot(from, ys, at, y, e))

def The(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +room: Bool) -> V.Page:
  V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}

def gives(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: D.Instance, +room: Bool, r: Sp.Represents(c, i), +at: Nat, -v: Contract.Verdict, g: Sp.Gives<The(m, batch, next, c, room), at, v>) ->
  Contract.Asked(D.domain(), batch, at, q => Contract.Verdict.True(D.domain(), i, q, v)):
  match g:
    case Sp.Gives{+y, e, ev}:
      {\{Rw.Of: +q2 => eq => ey => (%ev : Contract.Asked(D.domain(), batch, at, q2 => Contract.Verdict.True(D.domain(), i, q2, _)); Tuple{q2, Tuple{eq, {\{V.Say.found: +told => e2 => {\{F.Found: +w => +v2 => _ => _ => Tuple{w, ats => F.matches(i, q2, w, v2, ats)}; \{}} : @x2: F.Found<i, q2, room, told> -> Contract.Found(D.domain(), i, q2)}(F.found(c, i, q2, room, told, e2, r)); \{V.Say.unknown: _ => e2 => Unit{}; \{}}} : @y2: V.Say -> @e2: {V.Say.of(c, q2, room) == y2 : V.Say} -> Contract.Verdict.True(D.domain(), i, q2, Sp.Say.verdict(y2))}(y, ey)}}); \{}} : @x3: Rw.Of<batch, c, room, at, y> -> Contract.Asked(D.domain(), batch, at, q3 => Contract.Verdict.True(D.domain(), i, q3, v))}(Rw.of_page(m, batch, next, at, c, room, y, e))

# The witnesses
# -------------

def At.list(m: Maybe<&2, V.Say>) -> List<&1, World()>:
  match m:
    case Some{V.Say.found{Some{w}}}:
      [w]
    case _:
      Nil{}

def told_eq(room: Bool, +w0: World(), -w: World(), e: {V.Told.of(room, w0) == Some{w} : Maybe<&2, World()>}) -> {w0 == w : World()}:
  match room:
    case True{}:
      Equal.cong(Maybe<&2, World()>, World(), x => By.maybe(World(), x, m => World(), w0, x2 => x2), Some{w0}, Some{w}, e)
    case False{}:
      K.ff({w0 == w : World()}, Equal.cong(Maybe<&2, World()>, Bool, x => Maybe.is_some(&2, World(), x), None{}, Some{w}, e))

def one_le(-m: Nat, x: An.Pred<m>) -> {Nat.is_le(1n, m) == True{} : Bool}:
  match x:
    case An.Pred{+k, e}:
      %Equal.sym(Nat, m, 1n+k, e) : {Nat.is_le(1n, _) == True{} : Bool}
      Nums.zero_le(k)

def room_le(+a: U32, h: {Bool.not(U32.is_zero(a)) == True{} : Bool}) -> {Nat.is_le(1n, U32.to_nat(a)) == True{} : Bool}:
  one_le(U32.to_nat(a), An.pred(U32.to_nat(a), a, {==}, By.bool(U32.is_zero(a), b => @h2: {Bool.not(b) == True{} : Bool} -> {b == False{} : Bool}, h2 => K.ff({True{} == False{} : Bool}, h2), h2 => {==})(h)))

def found_room(+i: D.Instance, -q: D.Question, +a: U32, -w: World(), x: F.Found<i, q, Bool.not(U32.is_zero(a)), Some{w}>) -> {Nat.is_le(1n, U32.to_nat(a)) == True{} : Bool}:
  match x:
    case F.Found{+w0, _, _, et}:
      room_le(a, By.bool(Bool.not(U32.is_zero(a)), room => @e: {V.Told.of(room, w0) == Some{w} : Maybe<&2, World()>} -> {room == True{} : Bool}, e => {==}, e => K.ff({False{} == True{} : Bool}, Equal.cong(Maybe<&2, World()>, Bool, x2 => Maybe.is_some(&2, World(), x2), None{}, Some{w}, e)))(et))

def of_room(-batch: Qs(), -at: Nat, +c: V.Compiled, +i: D.Instance, +a: U32, +w: World(), r: Sp.Represents(c, i), x: Rw.Of<batch, c, Bool.not(U32.is_zero(a)), at, V.Say.found{Some{w}}>) -> {Nat.is_le(1n, U32.to_nat(a)) == True{} : Bool}:
  match x:
    case Rw.Of{+q, _, ey}:
      found_room(i, q, a, w, F.found(c, i, q, Bool.not(U32.is_zero(a)), Some{w}, ey, r))

def list_le(x: Maybe<&2, V.Say>, +m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: D.Instance, +a: U32, r: Sp.Represents(c, i), +at: Nat, e: {V.Page.at(The(m, batch, next, c, Bool.not(U32.is_zero(a))), at) == x : Maybe<&2, V.Say>}) ->
  {Nat.is_le(List.length(&1, World(), At.list(x)), U32.to_nat(a)) == True{} : Bool}:
  match x:
    case None{}:
      Nums.zero_le(U32.to_nat(a))
    case Some{V.Say.unknown{_}}:
      Nums.zero_le(U32.to_nat(a))
    case Some{V.Say.found{None{}}}:
      Nums.zero_le(U32.to_nat(a))
    case Some{V.Say.found{Some{+w}}}:
      of_room(batch, at, c, i, a, w, r, Rw.of_page(m, batch, next, at, c, Bool.not(U32.is_zero(a)), V.Say.found{Some{w}}, e))

def list_in(-p: V.Page, -at: Nat, +w: World(), x: Sp.Witnesses<p, at, w>) -> Contract.In(World(), At.list(V.Page.at(p, at)), w):
  match x:
    case Sp.Witnesses{e}:
      %Equal.sym(Maybe<&2, V.Say>, V.Page.at(p, at), Some{V.Say.found{Some{w}}}, e) : Contract.In(World(), At.list(_), w)
      Inl{{==}}

def valid_of(+i: D.Instance, +q: D.Question, -room: Bool, -told: Maybe<&2, World()>, +w: World(), x: F.Found<i, q, room, told>, same: @w0: World() -> {V.Told.of(room, w0) == told : Maybe<&2, World()>} -> {w0 == w : World()}) ->
  Contract.Witness.Valid(D.domain(), i, q, w):
  match x:
    case F.Found{+w0, +v, _, et}:
      +v2 : F.Valid<i, q, w> = (%same(w0, et) : F.Valid<i, q, _>; v)
      Tuple{Tuple{w, {==}}, world => pm => ats => (%pm : Contract.Every(&2, D.Position, at => Contract.Matches.At(D.domain(), i, q, _, at), ats); F.matches(i, q, w, v2, ats))}

def witness_of(-batch: Qs(), -at: Nat, +c: V.Compiled, +i: D.Instance, +room: Bool, +w: World(), r: Sp.Represents(c, i), x: Rw.Of<batch, c, room, at, V.Say.found{Some{w}}>) ->
  Contract.Asked(D.domain(), batch, at, q => Contract.Witness.Valid(D.domain(), i, q, w)):
  match x:
    case Rw.Of{+q, eq, ey}:
      Tuple{q, Tuple{eq, valid_of(i, q, room, Some{w}, w, F.found(c, i, q, room, Some{w}, ey, r), w0 => e => (+x0 = w0; told_eq(room, x0, w, e)))}}

def witness(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: D.Instance, +room: Bool, r: Sp.Represents(c, i), +at: Nat, +w: World(), x: Sp.Witnesses<The(m, batch, next, c, room), at, w>) ->
  Sigma<Sp.Gives<The(m, batch, next, c, room), at, Contract.Verdict.Found{}>, _ => Contract.Asked(D.domain(), batch, at, q => Contract.Witness.Valid(D.domain(), i, q, w))>:
  match x:
    case Sp.Witnesses{+e}:
      Tuple{Sp.Gives{V.Say.found{Some{w}}, e, {==}}, witness_of(batch, at, c, i, room, w, r, Rw.of_page(m, batch, next, at, c, room, V.Say.found{Some{w}}, e))}

def no_cores(-p: V.Page, -at: Nat, +max: U32) -> Contract.AtMost(Unit, core => Sp.Cores(p, at, core), max):
  Tuple{Nil{}, Tuple{Nums.zero_le(U32.to_nat(max)), core => h => h}}

def witnesses(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: D.Instance, +a: U32, +cs: U32, +r: Sp.Represents(c, i), +at: Nat) ->
  Sigma<Contract.AtMost(World(), w => Sp.Witnesses<The(m, batch, next, c, Bool.not(U32.is_zero(a))), at, w>, a), _ => Contract.AtMost(Unit, core => Sp.Cores(The(m, batch, next, c, Bool.not(U32.is_zero(a))), at, core), cs)>:
  +p = The(m, batch, next, c, Bool.not(U32.is_zero(a)))
  Tuple{Tuple{At.list(V.Page.at(p, at)), Tuple{list_le(V.Page.at(p, at), m, batch, next, c, i, a, r, at, {==}), w => x => list_in(p, at, w, x)}}, no_cores(p, at, cs)}

def page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: D.Instance, limits: Contract.Limits, +r: Sp.Represents(c, i)) ->
  Contract.Page.Sound(D.domain(), Sp.solver(~X, ~make, ~edit, ~propose, ~steps), i, batch, limits, The(P.Limits.m(limits), batch, next, c, P.Limits.room(limits))):
  match limits:
    case Contract.Limits{+a, +b, +cs, +ks}:
      +m = U32.to_nat(a)
      +room = Bool.not(U32.is_zero(b))
      Tuple{
        Tuple{Range(V.Says.of(m, D.Questions.drop(next, batch), c, room), next), Tuple{range_le(m, D.Questions.drop(next, batch), c, room, next), at => x => range_all(V.Says.of(m, D.Questions.drop(next, batch), c, room), next, at, x)}},
        Tuple{
          at => v => g => gives(m, batch, next, c, i, room, r, at, v, g),
          Tuple{
            at => witnesses(m, batch, next, c, i, b, cs, r, at),
            Tuple{
              at => w => x => witness(m, batch, next, c, i, room, r, at, w, x),
              at => core => x => Empty.absurd(Sigma<Sp.Gives<The(m, batch, next, c, room), at, Contract.Verdict.None{}>, _ => Contract.Asked(D.domain(), batch, at, q => Contract.Core.Valid(D.domain(), Sp.solver(~X, ~make, ~edit, ~propose, ~steps), i, q, ks, core))>, x)}}}}

# The session after the page
# --------------------------

# a position with a question is before next, or on the page, or after it
type Seen<-m: Nat, -batch: Qs(), -next: Nat, -c: V.Compiled, -room: Bool, -at: Nat> is Type:
  Seen.old{lt: {Nat.is_lt(at, next) == True{} : Bool}}
  Seen.now{a: Answered(The(m, batch, next, c, room), at)}
  Seen.later{k: Nat, -q: D.Question, ea: {at == Nat.add(next, Nat.add(m, k)) : Nat}, e: P.At(D.Questions.drop(m, D.Questions.drop(next, batch)), k, q)}

def seen(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +room: Bool, +at: Nat, asks: Sp.Asks(batch, at)) -> Seen<m, batch, next, c, room, at>:
  {\{Side.low: lt => Seen.old{lt}; \{Side.high: +j => +ea => {\{SomeQ: +q2 => e => {\{P.Turn.here: _ => e2 => Seen.now{(+y2 = V.Say.of(c, q2, room); %Equal.sym(Nat, at, Nat.add(next, j), ea) : Answered(V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, _); Tuple{Sp.Say.verdict(y2), Sp.Gives{y2, Rd.spot_at(next, V.Says.of(m, D.Questions.drop(next, batch), c, room), j, y2, e2), {==}}})}; \{P.Turn.later: +k => ej => e2 => Seen.later{k, q2, (%ej : {at == Nat.add(next, _) : Nat}; ea), e2}; \{}}} : @t2: P.Turn<m, D.Questions.drop(next, batch), j, q2, c, room> -> Seen<m, batch, next, c, room, at>}(P.turn(m, D.Questions.drop(next, batch), j, q2, c, room, e)); \{}} : @x2: SomeQ<D.question_at(D.Questions.drop(next, batch), j)> -> Seen<m, batch, next, c, room, at>}({\{None: h2 => K.ff(SomeQ<None{}>, h2); \{Some: +q => h2 => SomeQ{q, {==}}; \{}}} : @m2: Maybe<&1, D.Question> -> @h2: {Maybe.is_some(&1, D.Question, m2) == True{} : Bool} -> SomeQ<m2>}(D.question_at(D.Questions.drop(next, batch), j), (%Equal.sym(Maybe<&1, D.Question>, D.question_at(D.Questions.drop(next, batch), j), D.question_at(batch, Nat.add(next, j)), Rw.at_drop(next, batch, j)) : {Maybe.is_some(&1, D.Question, _) == True{} : Bool} %ea : Sp.Asks(batch, _) asks))); \{}}} : @x3: Side<next, at> -> Seen<m, batch, next, c, room, at>}(side(next, at))

def Old(c: V.Compiled, +batch: Qs(), +next: Nat, again: Bool) -> V.Session:
  V.Session{c, batch, D.Questions.drop(next, batch), next, again}

def Left(c0: V.Compiled, +batch: Qs(), +next: Nat, again: Bool, p: V.Page, i: D.Instance, implied: Contract.ImpliedVerdict, at: Nat) -> Type:
  Either<Sp.Covers(Old(c0, batch, next, again), at), Either<Answered(p, at), Contract.Asked(D.domain(), batch, at, q => Contract.ImpliedVerdict.True(D.domain(), i, q, implied))>>

def left(again: Bool, -c0: V.Compiled, +m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +room: Bool, -i: D.Instance, -implied: Contract.ImpliedVerdict, -at: Nat, asks: Sp.Asks(batch, at), x: Seen<m, batch, next, c, room, at>,
  no: {again == False{} : Bool} -> @k: Nat -> @-q: D.Question -> {at == Nat.add(next, Nat.add(m, k)) : Nat} -> P.At(D.Questions.drop(m, D.Questions.drop(next, batch)), k, q) -> Empty) ->
  Left(c0, batch, next, again, The(m, batch, next, c, room), i, implied, at):
  match again x:
    case True{} _:
      Inl{Sp.And{asks, {==}}}
    case False{} Seen.old{lt}:
      Inl{Sp.And{asks, lt}}
    case False{} Seen.now{a}:
      Inr{Inl{a}}
    case False{} Seen.later{k, q, ea, e}:
      Empty.absurd(Left(c0, batch, next, again, The(m, batch, next, c, room), i, implied, at), no({==}, k, q, ea, e))

def cover_con(-c0: V.Compiled, +m: Nat, +batch: Qs(), +next: Nat, +again: Bool, +c: V.Compiled, +room: Bool, -i: D.Instance, -implied: Contract.ImpliedVerdict, -rest: Qs(), +at: Nat,
  h: Sp.Covers(V.Session{c, batch, rest, Nat.add(next, m), again}, at)) -> Left(c0, batch, next, again, The(m, batch, next, c, room), i, implied, at):
  match h:
    case Sp.And{+asks, +lt}:
      left(again, c0, m, batch, next, c, room, i, implied, at, asks, seen(m, batch, next, c, room, at, asks), eg => +k => q => ea => e => (+h2 : {Nat.is_lt(at, Nat.add(next, m)) == True{} : Bool} = (%eg : {Bool.or(_, Nat.is_lt(at, Nat.add(next, m))) == True{} : Bool}; lt); +h3 : {Nat.is_lt(Nat.add(next, Nat.add(m, k)), Nat.add(next, m)) == True{} : Bool} = (%ea : {Nat.is_lt(_, Nat.add(next, m)) == True{} : Bool}; h2); K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_lt(Nat.add(next, Nat.add(m, k)), Nat.add(next, m)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(next, Nat.add(m, k)), Nat.add(next, m)), True{}, h3), lt_past(next, m, k)))))

def Out(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, i: D.Instance, batch: Qs(), implied: Contract.ImpliedVerdict, s: Se.Session<X>, fuel: U32, limits: Contract.Limits, x: P.Solved(X)) -> Type:
  Contract.GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound.Of(D.domain(), Sp.solver(~X, ~make, ~edit, ~propose, ~steps), i, batch, implied, s, fuel, limits, x)

def session(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: Qs(), -c0: V.Compiled, -held0: P.Held(X), +batch: Qs(), +next: Nat, +again: Bool, +c: V.Compiled, -held: P.Held(X), +i: D.Instance, -implied: Contract.ImpliedVerdict, -fuel: U32, -spare: U32, +limits: Contract.Limits,
  lf: {U32.is_le(spare, fuel) == True{} : Bool}, +r: Sp.Represents(c, i), +er: {rest == D.Questions.drop(P.Limits.m(limits), D.Questions.drop(next, batch)) : Qs()}, -st0: V.Stay, -st: V.Stay, hs: Sp.Stay.Part<st, i>) ->
  Out(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, Se.Session{Old(c0, batch, next, again), held0, st0}, fuel, limits,
    Se.Solved.held(X, V.Session.of(rest, c, batch, Nat.add(next, P.Limits.m(limits)), again, The(P.Limits.m(limits), batch, next, c, P.Limits.room(limits)), spare), held, st)):
  match rest:
    case Nil{}:
      Tuple{lf, Tuple{Tuple{Sp.Serves.Of{r, {==}, Equal.sym(Qs(), D.Questions.drop(0n, batch), batch, P.drop_zero(batch))}, hs}, Tuple{page(~X, ~make, ~edit, ~propose, ~steps, batch, next, c, i, limits, r), Tuple{
        +at => h => {\{Sp.And: +asks2 => _ => left(again, c0, P.Limits.m(limits), batch, next, c, P.Limits.room(limits), i, implied, at, asks2, seen(P.Limits.m(limits), batch, next, c, P.Limits.room(limits), at, asks2), eg => k => q2 => ea => e => P.no_question(Empty, q2, (%Equal.sym(Qs(), Nil{}, D.Questions.drop(P.Limits.m(limits), D.Questions.drop(next, batch)), er) : P.At(_, k, q2); e))); \{}} : @h2: Sp.Covers(V.Session{c, batch, batch, 0n, True{}}, at) -> Left(c0, batch, next, again, The(P.Limits.m(limits), batch, next, c, P.Limits.room(limits)), i, implied, at)}(h),
        done => at => asks => Sp.And{asks, {==}}}}}}
    case Con{+q, +more}:
      Tuple{lf, Tuple{Tuple{Sp.Serves.Of{r, {==}, Equal.trans(Qs(), rest, D.Questions.drop(P.Limits.m(limits), D.Questions.drop(next, batch)), D.Questions.drop(Nat.add(next, P.Limits.m(limits)), batch), er, drop_add(next, P.Limits.m(limits), batch))}, hs},
        Tuple{page(~X, ~make, ~edit, ~propose, ~steps, batch, next, c, i, limits, r), Tuple{
          at => h => cover_con(c0, P.Limits.m(limits), batch, next, again, c, P.Limits.room(limits), i, implied, rest, at, h),
          done => at => asks => Sp.And{asks, F.or_l(again, Nat.is_lt(at, Nat.add(next, P.Limits.m(limits))), done)}}}}}

# The four laws
# -------------

def page_end(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +batch: Qs(), -implied: Contract.ImpliedVerdict, -c: V.Compiled, -held0: P.Held(X), -st0: V.Stay, +next: Nat, +again: Bool, -fuel: U32, +limits: Contract.Limits, +c2: V.Compiled, -held: P.Held(X), -fuel2: U32, -st: V.Stay, w: Rw.Went<i, c, fuel, c2, fuel2>, hs: Sp.Stay.Part<st, i>) ->
  Out(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, Se.Session{Old(c, batch, next, again), held0, st0}, fuel, limits, P.Given(X, c2, held, batch, D.Questions.drop(next, batch), next, again, limits, fuel2, st)):
  match w:
    case Rw.Went{+r, le, _}:
      session(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(P.Limits.m(limits), D.Questions.drop(next, batch)), c, held0, batch, next, again, c2, held, i, implied, fuel, fuel2, limits, le, r, {==}, st0, st, hs)

# the page after the work z of the core
def page_paid(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, z: V.Paid & V.Stay, -held: P.Held(X), +i: D.Instance, +batch: Qs(), -implied: Contract.ImpliedVerdict, +c: V.Compiled, -st0: V.Stay, +next: Nat, +again: Bool, +fuel: U32, +limits: Contract.Limits,
  hw: Rw.Ran.Ok(~X, ~make, ~edit, ~propose, ~steps, i, c, fuel, held, batch, again, z)) ->
  Out(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, Se.Session{Old(c, batch, next, again), held, st0}, fuel, limits, Se.Solver.page.paid(~X, ~make, ~edit, ~propose, ~steps, z, held, P.Limits.m(limits), P.Limits.room(limits), batch, D.Questions.drop(next, batch), next, again)):
  match z limits hw:
    case Tuple{V.Paid{_, _}, st} Contract.Limits{+a, +b, +x, +y} Tuple{wk, hs}:
      +l : Contract.Limits = limits
      wk(u => Out(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, Se.Session{Old(c, batch, next, again), held, st0}, fuel, l, P.After(X, u, batch, D.Questions.drop(next, batch), next, again, l, st)),
        +c2 => held2 => +fuel2 => more => w => P.after(X, c2, held2, fuel2, more, batch, D.Questions.drop(next, batch), next, again, l, st, u => Out(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, Se.Session{Old(c, batch, next, again), held, st0}, fuel, l, u),
          page_end(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, c, held, st0, next, again, fuel, l, P.Seen(c2, D.Questions.drop(next, batch), l), held2, fuel2, st, Wt.look(i, c, fuel, l, D.Questions.drop(next, batch), c2, fuel2, w), hs)))

def page_law(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +batch: Qs(), -implied: Contract.ImpliedVerdict, s: Se.Session<X>, h: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits) -> Out(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, s, fuel, limits, Se.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, limits)):
  match s h limits:
    case Se.Session{V.Session{+c, +asked, +left, +next, +again}, held, st} Tuple{Sp.Serves.Of{+r, +eb, +el}, hs} Contract.Limits{+a, +b, +x, +y}:
      +l : Contract.Limits = limits
      %Equal.sym(Qs(), left, D.Questions.drop(next, asked), el) : Out(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, Se.Session{V.Session{c, asked, _, next, again}, held, st}, fuel, l, Se.Solver.page(~X, ~make, ~edit, ~propose, ~steps, Se.Session{V.Session{c, asked, _, next, again}, held, st}, fuel, l))
      %Equal.sym(Qs(), asked, batch, eb) : Out(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, Se.Session{V.Session{c, _, D.Questions.drop(next, _), next, again}, held, st}, fuel, l, Se.Solver.page(~X, ~make, ~edit, ~propose, ~steps, Se.Session{V.Session{c, _, D.Questions.drop(next, _), next, again}, held, st}, fuel, l))
      Wt.went(~X, ~make, ~edit, ~propose, ~steps, i, c, fuel, batch, held, again, st, r, hs,
        z => Out(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, Se.Session{Old(c, batch, next, again), held, st}, fuel, l, Se.Solver.page.paid(~X, ~make, ~edit, ~propose, ~steps, z, held, U32.to_nat(a), Bool.not(U32.is_zero(b)), batch, D.Questions.drop(next, batch), next, again)),
        z => hw => page_paid(~X, ~make, ~edit, ~propose, ~steps, z, held, i, batch, implied, c, st, next, again, fuel, l, hw))

def start_none(-c: V.Compiled, -batch: Qs(), +at: Nat, h: Sp.Covers(V.Session{c, batch, batch, 0n, False{}}, at)) -> Empty:
  match h:
    case Sp.And{_, lt}:
      K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_lt(at, 0n), False{}, Equal.sym(Bool, Nat.is_lt(at, 0n), True{}, lt), lt_zero(at)))

def end_law(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -i: D.Instance, -batch: Qs(), -implied: Contract.ImpliedVerdict, s: Se.Session<X>, h: Sp.Session.Serves(X, s, i, batch, implied)) ->
  Contract.GetCompiledInstanceAndQuestionBatchFromSession.Sound.Of(D.domain(), Sp.solver(~X, ~make, ~edit, ~propose, ~steps), i, batch, Se.Solver.end(~X, s)):
  match s h:
    case Se.Session{V.Session{_, asked, _, _, _}, _, _} Tuple{Sp.Serves.Of{r, +eb, _}, hs}:
      Tuple{Tuple{r, hs}, at => Equal.cong(Qs(), Maybe<&1, D.Question>, qs => D.question_at(qs, at), asked, batch, eb)}

def compile_law(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +fuel: U32) -> Contract.GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound.Of(D.domain(), Sp.solver(~X, ~make, ~edit, ~propose, ~steps), i, fuel, Se.Solver.compile(~X, i, fuel)):
  Tuple{Nums.u32_le_refl(fuel), Tuple{Wk.compiled(i), Ed.none_part(i)}}

def start_law(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -i: D.Instance, c: Se.Kept<X>, r: Sp.Kept.Represents(X, c, i), +batch: Qs(), implied: Contract.ImpliedVerdict) ->
  Contract.GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound.Of(D.domain(), Sp.solver(~X, ~make, ~edit, ~propose, ~steps), i, batch, implied, Se.Solver.start(~X, c, batch, implied)):
  match c r:
    case Se.Kept{c, _, _} Tuple{r, hs}:
      Tuple{Tuple{Sp.Serves.Of{r, {==}, Equal.sym(Qs(), D.Questions.drop(0n, batch), batch, P.drop_zero(batch))}, hs}, at => h => start_none(c, batch, at, h)}

# Law.Meets, for any proposer
def law_meets(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Meets(Sp.solver(~X, ~make, ~edit, ~propose, ~steps)):
  Tuple{i => fuel => compile_law(~X, ~make, ~edit, ~propose, ~steps, i, fuel), Tuple{i => c => r => batch => implied => start_law(~X, ~make, ~edit, ~propose, ~steps, i, c, r, batch, implied),
    Tuple{i => batch => implied => s => h => fuel => limits => page_law(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, s, h, fuel, limits), i => batch => implied => s => h => end_law(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, s, h)}}}
