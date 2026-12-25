import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../solver_contract/spec.bend as Contract
import ../../../solver_contract/proofs/nums.bend as Nums
import ../../impl.bend as S
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./part_law.bend as Pl
import ./solver_answers.bend as An
import ./solver_found.bend as F
import ./solver_page.bend as P
import ./solver_reads.bend as Rd
import ./solver_rows.bend as Rw
import ./solver_work.bend as Wk

# The solver meets the contract: Law.Meets
# ========================================

def World() -> Data:
  List<&2, Bk.Term>

def Qs() -> Data:
  List<&2, S.Question>

# Numbers
# -------

def lt_le(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      h

def pick_le(b: Bool, +x: U32, +y: U32, e: {U32.is_lt(x, y) == b : Bool}) -> {U32.is_le(Bool.pick(U32, b, x, y), y) == True{} : Bool}:
  match b:
    case True{}:
      lt_le(U32.cmp(x, y), e)
    case False{}:
      Nums.u32_le_refl(y)

def min_le(a: U32, b: U32) -> {U32.is_le(U32.min(a, b), b) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      pick_le(U32.is_lt(U32{x}, U32{y}), U32{x}, U32{y}, {==})

def paid_le(x: V.Worked, -i: S.Instance, -names: Nm.Trie<Bool>, -whole: Bool, -more: List<&2, V.Tried>, +fuel: U32) -> {U32.is_le(P.Paid.fuel(V.Paid.of(x, i, names, whole, more, fuel)), fuel) == True{} : Bool}:
  match x:
    case V.Worked{n, t}:
      min_le(U32.from_nat(n), fuel)

def work_le(c: V.Compiled, +fuel: U32, +qs: Qs(), +again: Bool) -> {U32.is_le(P.Paid.fuel(V.Compiled.work(c, fuel, qs, again)), fuel) == True{} : Bool}:
  match c:
    case V.Compiled{+i, +names, whole, t, more}:
      paid_le(V.Work.all(U32.to_nat(fuel), t, i, names, qs, again), i, names, whole, more, fuel)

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

def side_succ(-n: Nat, -a: Nat, x: Side<n, a>) -> Side<1n+n, 1n+a>:
  match x:
    case Side.low{lt}:
      Side.low{lt}
    case Side.high{+j, e}:
      Side.high{j, Equal.cong(Nat, Nat, z => 1n+z, a, Nat.add(n, j), e)}

def side(next: Nat, at: Nat) -> Side<next, at>:
  match next at:
    case 0n +at:
      Side.high{at, {==}}
    case 1n+n 0n:
      Side.low{{==}}
    case 1n+n 1n+a:
      side_succ(n, a, side(n, a))

# The questions that are left
# ---------------------------

def drop_nil(n: Nat) -> {S.Questions.drop(n, Nil{}) == Nil{} : Qs()}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def drop_add(n: Nat, +m: Nat, +qs: Qs()) -> {S.Questions.drop(m, S.Questions.drop(n, qs)) == S.Questions.drop(Nat.add(n, m), qs) : Qs()}:
  match n qs:
    case 0n +qs:
      Equal.cong(Qs(), Qs(), x => S.Questions.drop(m, x), S.Questions.drop(0n, qs), qs, P.drop_zero(qs))
    case 1n+_ Nil{}:
      drop_nil(m)
    case 1n+p Con{_, rest}:
      drop_add(p, m, rest)

type SomeQ<-m: Maybe<&1, S.Question>> is Data:
  SomeQ{q: S.Question, e: {m == Some{q} : Maybe<&1, S.Question>}}

def some_q(m: Maybe<&1, S.Question>, h: {Maybe.is_some(&1, S.Question, m) == True{} : Bool}) -> SomeQ<m>:
  match m:
    case None{}:
      K.ff(SomeQ<None{}>, h)
    case Some{+q}:
      SomeQ{q, {==}}

# The page
# --------

def Answered(p: V.Page, at: Nat) -> Type:
  Contract.Answered(D.domain(), Sp.solver(), p, at)

def Range(ys: List<&2, V.Say>, +from: Nat) -> List<&1, Nat>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      Con{from, Range(rest, 1n+from)}

def range_le(m: Nat, qs: Qs(), +c: V.Compiled, +room: Bool, +from: Nat) -> {Nat.is_le(List.length(&1, Nat, Range(V.Says.of(m, qs, c, room), from)), m) == True{} : Bool}:
  match m qs:
    case 0n _:
      {==}
    case 1n++m Nil{}:
      {==}
    case 1n++m Con{q, rest}:
      range_le(m, rest, c, room, 1n+from)

def range_in(ys: List<&2, V.Say>, +from: Nat, j: Nat, -y: V.Say, e: {List.get(&2, V.Say, ys, j) == Some{y} : Maybe<&2, V.Say>}) -> Contract.In(Nat, Range(ys, from), Nat.add(from, j)):
  match ys j:
    case Nil{} +j:
      Rd.nothing(Contract.In(Nat, Nil{}, Nat.add(from, j)), y, e)
    case Con{x, +rest} 0n:
      Inl{Equal.sym(Nat, Nat.add(from, 0n), from, Rd.add_zero(from))}
    case Con{x, +rest} 1n++p:
      %Equal.sym(Nat, Nat.add(from, 1n+p), 1n+Nat.add(from, p), Rd.add_succ(from, p)) : Contract.In(Nat, Range(Con{x, rest}, from), _)
      Inr{range_in(rest, 1n+from, p, y, e)}

def range_spot(+ys: List<&2, V.Say>, +from: Nat, -at: Nat, -y: V.Say, x: Rd.Spot<ys, from, at, y>) -> Contract.In(Nat, Range(ys, from), at):
  match x:
    case Rd.Spot{+j, ej, get}:
      %ej : Contract.In(Nat, Range(ys, from), _)
      range_in(ys, from, j, y, get)

def range_all(+ys: List<&2, V.Say>, +from: Nat, +at: Nat, a: Answered(V.Page{from, ys}, at)) -> Contract.In(Nat, Range(ys, from), at):
  match a:
    case Tuple{v, Sp.Gives{+y, e, ev}}:
      range_spot(ys, from, at, y, Rd.spot(from, ys, at, y, e))

# a found of the page, and the question that it is of
def found_true(~book: L.Law.Book(), ~cut: Pl.Law.Part(), -c: V.Compiled, +i: S.Instance, +q: S.Question, -room: Bool, -told: Maybe<&2, World()>, x: F.Found<i, q, room, told>) -> Contract.Found(D.domain(), i, q):
  match x:
    case F.Found{+w, +v, len, et}:
      Tuple{w, ats => F.matches(book, cut, i, q, w, v, ats)}

def say_true(~book: L.Law.Book(), ~cut: Pl.Law.Part(), y: V.Say, +c: V.Compiled, +i: S.Instance, +q: S.Question, +room: Bool, e: {V.Say.of(c, q, room) == y : V.Say}, r: Sp.Represents(c, i)) -> Contract.Verdict.True(D.domain(), i, q, Sp.Say.verdict(y)):
  match y:
    case V.Say.found{+told}:
      found_true(book, cut, c, i, q, room, told, F.found(c, i, q, room, told, e, r))
    case V.Say.unknown{_}:
      Unit{}

def gives_true(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +c: V.Compiled, +i: S.Instance, -batch: Qs(), +room: Bool, -at: Nat, +y: V.Say, -v: Contract.Verdict, r: Sp.Represents(c, i), ev: {Sp.Say.verdict(y) == v : Contract.Verdict}, x: Rw.Of<batch, c, room, at, y>) ->
  Contract.Asked(D.domain(), batch, at, q => Contract.Verdict.True(D.domain(), i, q, v)):
  match x:
    case Rw.Of{+q, eq, ey}:
      %ev : Contract.Asked(D.domain(), batch, at, q => Contract.Verdict.True(D.domain(), i, q, _))
      Tuple{q, Tuple{eq, say_true(book, cut, y, c, i, q, room, ey, r)}}

def The(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +room: Bool) -> V.Page:
  V.Page{next, V.Says.of(m, S.Questions.drop(next, batch), c, room)}

def gives(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: S.Instance, +room: Bool, r: Sp.Represents(c, i), +at: Nat, -v: Contract.Verdict, g: Sp.Gives<The(m, batch, next, c, room), at, v>) ->
  Contract.Asked(D.domain(), batch, at, q => Contract.Verdict.True(D.domain(), i, q, v)):
  match g:
    case Sp.Gives{+y, e, ev}:
      gives_true(book, cut, c, i, batch, room, at, y, v, r, ev, Rw.of_page(m, batch, next, at, c, room, y, e))

# The witnesses
# -------------

def At.list(m: Maybe<&2, V.Say>) -> List<&1, World()>:
  match m:
    case Some{V.Say.found{Some{w}}}:
      [w]
    case _:
      Nil{}

def told_room(room: Bool, -w0: World(), -w: World(), e: {V.Told.of(room, w0) == Some{w} : Maybe<&2, World()>}) -> {room == True{} : Bool}:
  match room:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, Equal.cong(Maybe<&2, World()>, Bool, x => Maybe.is_some(&2, World(), x), None{}, Some{w}, e))

def World.or(m: Maybe<&2, World()>, w: World()) -> World():
  match m:
    case Some{x}:
      x
    case None{}:
      w

def told_eq(room: Bool, +w0: World(), -w: World(), e: {V.Told.of(room, w0) == Some{w} : Maybe<&2, World()>}) -> {w0 == w : World()}:
  match room:
    case True{}:
      Equal.cong(Maybe<&2, World()>, World(), x => World.or(x, w0), Some{w0}, Some{w}, e)
    case False{}:
      K.ff({w0 == w : World()}, Equal.cong(Maybe<&2, World()>, Bool, x => Maybe.is_some(&2, World(), x), None{}, Some{w}, e))

def one_le(-m: Nat, x: An.Pred<m>) -> {Nat.is_le(1n, m) == True{} : Bool}:
  match x:
    case An.Pred{+k, e}:
      %Equal.sym(Nat, m, 1n+k, e) : {Nat.is_le(1n, _) == True{} : Bool}
      Nums.zero_le(k)

def not_zero(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, h)

def room_le(+a: U32, h: {Bool.not(U32.is_zero(a)) == True{} : Bool}) -> {Nat.is_le(1n, U32.to_nat(a)) == True{} : Bool}:
  one_le(U32.to_nat(a), An.pred(U32.to_nat(a), a, {==}, not_zero(U32.is_zero(a), h)))

def found_room(-i: S.Instance, -q: S.Question, +a: U32, -w: World(), x: F.Found<i, q, Bool.not(U32.is_zero(a)), Some{w}>) -> {Nat.is_le(1n, U32.to_nat(a)) == True{} : Bool}:
  match x:
    case F.Found{+w0, v, len, et}:
      room_le(a, told_room(Bool.not(U32.is_zero(a)), w0, w, et))

def of_room(-batch: Qs(), -at: Nat, +c: V.Compiled, -i: S.Instance, +a: U32, +w: World(), r: Sp.Represents(c, i), x: Rw.Of<batch, c, Bool.not(U32.is_zero(a)), at, V.Say.found{Some{w}}>) -> {Nat.is_le(1n, U32.to_nat(a)) == True{} : Bool}:
  match x:
    case Rw.Of{+q, eq, ey}:
      found_room(i, q, a, w, F.found(c, i, q, Bool.not(U32.is_zero(a)), Some{w}, ey, r))

def list_le(x: Maybe<&2, V.Say>, +m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, -i: S.Instance, +a: U32, r: Sp.Represents(c, i), +at: Nat, e: {V.Page.at(The(m, batch, next, c, Bool.not(U32.is_zero(a))), at) == x : Maybe<&2, V.Say>}) ->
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

def valid_of(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +i: S.Instance, +q: S.Question, -room: Bool, -told: Maybe<&2, World()>, +w: World(), x: F.Found<i, q, room, told>, same: @w0: World() -> {V.Told.of(room, w0) == told : Maybe<&2, World()>} -> {w0 == w : World()}) ->
  Contract.Witness.Valid(D.domain(), i, q, w):
  match x:
    case F.Found{+w0, +v, len, et}:
      +v2 : F.Valid<i, q, w> = (%same(w0, et) : F.Valid<i, q, _>; v)
      Tuple{Tuple{w, {==}}, world => pm => ats => (%pm : Contract.Every(&2, S.Position, at => Contract.Matches.At(D.domain(), i, q, _, at), ats); F.matches(book, cut, i, q, w, v2, ats))}

def witness_of(~book: L.Law.Book(), ~cut: Pl.Law.Part(), -batch: Qs(), -at: Nat, +c: V.Compiled, +i: S.Instance, +room: Bool, +w: World(), r: Sp.Represents(c, i), x: Rw.Of<batch, c, room, at, V.Say.found{Some{w}}>) ->
  Contract.Asked(D.domain(), batch, at, q => Contract.Witness.Valid(D.domain(), i, q, w)):
  match x:
    case Rw.Of{+q, eq, ey}:
      Tuple{q, Tuple{eq, valid_of(book, cut, i, q, room, Some{w}, w, F.found(c, i, q, room, Some{w}, ey, r), w0 => e => (+x0 = w0; told_eq(room, x0, w, e)))}}

def witness(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: S.Instance, +room: Bool, r: Sp.Represents(c, i), +at: Nat, +w: World(), x: Sp.Witnesses<The(m, batch, next, c, room), at, w>) ->
  Sigma<Sp.Gives<The(m, batch, next, c, room), at, Contract.Verdict.Found{}>, _ => Contract.Asked(D.domain(), batch, at, q => Contract.Witness.Valid(D.domain(), i, q, w))>:
  match x:
    case Sp.Witnesses{+e}:
      Tuple{Sp.Gives{V.Say.found{Some{w}}, e, {==}}, witness_of(book, cut, batch, at, c, i, room, w, r, Rw.of_page(m, batch, next, at, c, room, V.Say.found{Some{w}}, e))}

def no_cores(-p: V.Page, -at: Nat, +max: U32) -> Contract.AtMost(Unit, core => Sp.Cores(p, at, core), max):
  Tuple{Nil{}, Tuple{Nums.zero_le(U32.to_nat(max)), core => h => h}}

def witnesses(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +i: S.Instance, +a: U32, +cs: U32, +r: Sp.Represents(c, i), +at: Nat) ->
  Sigma<Contract.AtMost(World(), w => Sp.Witnesses<The(m, batch, next, c, Bool.not(U32.is_zero(a))), at, w>, a), _ => Contract.AtMost(Unit, core => Sp.Cores(The(m, batch, next, c, Bool.not(U32.is_zero(a))), at, core), cs)>:
  +p = The(m, batch, next, c, Bool.not(U32.is_zero(a)))
  Tuple{Tuple{At.list(V.Page.at(p, at)), Tuple{list_le(V.Page.at(p, at), m, batch, next, c, i, a, r, at, {==}), w => x => list_in(p, at, w, x)}}, no_cores(p, at, cs)}

def page(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +batch: Qs(), +next: Nat, +c: V.Compiled, +i: S.Instance, limits: Contract.Limits, +r: Sp.Represents(c, i)) ->
  Contract.Page.Sound(D.domain(), Sp.solver(), i, batch, limits, The(P.Limits.m(limits), batch, next, c, P.Limits.room(limits))):
  match limits:
    case Contract.Limits{+a, +b, +cs, +ks}:
      +m = U32.to_nat(a)
      +room = Bool.not(U32.is_zero(b))
      Tuple{
        Tuple{Range(V.Says.of(m, S.Questions.drop(next, batch), c, room), next), Tuple{range_le(m, S.Questions.drop(next, batch), c, room, next), at => x => range_all(V.Says.of(m, S.Questions.drop(next, batch), c, room), next, at, x)}},
        Tuple{
          at => v => g => gives(book, cut, m, batch, next, c, i, room, r, at, v, g),
          Tuple{
            at => witnesses(m, batch, next, c, i, b, cs, r, at),
            Tuple{
              at => w => x => witness(book, cut, m, batch, next, c, i, room, r, at, w, x),
              at => core => x => Empty.absurd(Sigma<Sp.Gives<The(m, batch, next, c, room), at, Contract.Verdict.None{}>, _ => Contract.Asked(D.domain(), batch, at, q => Contract.Core.Valid(D.domain(), Sp.solver(), i, q, ks, core))>, x)}}}}

# The session after the page
# --------------------------

# a position with a question is before next, or on the page, or after it
type Seen<-m: Nat, -batch: Qs(), -next: Nat, -c: V.Compiled, -room: Bool, -at: Nat> is Type:
  Seen.old{lt: {Nat.is_lt(at, next) == True{} : Bool}}
  Seen.now{a: Answered(The(m, batch, next, c, room), at)}
  Seen.later{k: Nat, -q: S.Question, ea: {at == Nat.add(next, Nat.add(m, k)) : Nat}, e: P.At(S.Questions.drop(m, S.Questions.drop(next, batch)), k, q)}

def seen_turn(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +room: Bool, -at: Nat, +j: Nat, +q: S.Question, +ea: {at == Nat.add(next, j) : Nat}, t: P.Turn<m, S.Questions.drop(next, batch), j, q, c, room>) -> Seen<m, batch, next, c, room, at>:
  match t:
    case P.Turn.here{lt, e}:
      Seen.now{P.answered(V.Says.of(m, S.Questions.drop(next, batch), c, room), next, j, V.Say.of(c, q, room), at, ea, e)}
    case P.Turn.later{+k, ej, e}:
      Seen.later{k, q, (%ej : {at == Nat.add(next, _) : Nat}; ea), e}

def seen_high(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +room: Bool, -at: Nat, +j: Nat, +ea: {at == Nat.add(next, j) : Nat}, x: SomeQ<D.question_at(S.Questions.drop(next, batch), j)>) -> Seen<m, batch, next, c, room, at>:
  match x:
    case SomeQ{+q, e}:
      seen_turn(m, batch, next, c, room, at, j, q, ea, P.turn(m, S.Questions.drop(next, batch), j, q, c, room, e))

def seen_side(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +room: Bool, -at: Nat, asks: Sp.Asks(batch, at), x: Side<next, at>) -> Seen<m, batch, next, c, room, at>:
  match x:
    case Side.low{lt}:
      Seen.old{lt}
    case Side.high{+j, +ea}:
      seen_high(m, batch, next, c, room, at, j, ea, some_q(D.question_at(S.Questions.drop(next, batch), j),
        (%Equal.sym(Maybe<&1, S.Question>, D.question_at(S.Questions.drop(next, batch), j), D.question_at(batch, Nat.add(next, j)), Rw.at_drop(next, batch, j)) : {Maybe.is_some(&1, S.Question, _) == True{} : Bool}
        %ea : Sp.Asks(batch, _)
        asks)))

def seen(+m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +room: Bool, +at: Nat, asks: Sp.Asks(batch, at)) -> Seen<m, batch, next, c, room, at>:
  seen_side(m, batch, next, c, room, at, asks, side(next, at))

def Old(c: V.Compiled, +batch: Qs(), +next: Nat, again: Bool) -> V.Session:
  V.Session{c, batch, S.Questions.drop(next, batch), next, again}

def Left(c0: V.Compiled, +batch: Qs(), +next: Nat, again: Bool, p: V.Page, i: S.Instance, implied: Contract.ImpliedVerdict, at: Nat) -> Type:
  Either<Sp.Covers(Old(c0, batch, next, again), at), Either<Answered(p, at), Contract.Asked(D.domain(), batch, at, q => Contract.ImpliedVerdict.True(D.domain(), i, q, implied))>>

def left(again: Bool, -c0: V.Compiled, +m: Nat, +batch: Qs(), +next: Nat, +c: V.Compiled, +room: Bool, -i: S.Instance, -implied: Contract.ImpliedVerdict, -at: Nat, asks: Sp.Asks(batch, at), x: Seen<m, batch, next, c, room, at>,
  no: {again == False{} : Bool} -> @k: Nat -> @-q: S.Question -> {at == Nat.add(next, Nat.add(m, k)) : Nat} -> P.At(S.Questions.drop(m, S.Questions.drop(next, batch)), k, q) -> Empty) ->
  Left(c0, batch, next, again, The(m, batch, next, c, room), i, implied, at):
  match again x:
    case True{} _:
      Inl{Sp.And{asks, {==}}}
    case False{} Seen.old{lt}:
      Inl{Sp.And{asks, lt}}
    case False{} Seen.now{a}:
      Inr{Inl{a}}
    case False{} Seen.later{k, q, ea, e}:
      Empty.absurd(Left(c0, batch, next, False{}, The(m, batch, next, c, room), i, implied, at), no({==}, k, q, ea, e))

def no_nil(-m: Nat, -batch: Qs(), -next: Nat, er: {Nil{} == S.Questions.drop(m, S.Questions.drop(next, batch)) : Qs()}, -k: Nat, -q: S.Question, e: P.At(S.Questions.drop(m, S.Questions.drop(next, batch)), k, q)) -> Empty:
  P.no_question(Empty, q, (%Equal.sym(Qs(), Nil{}, S.Questions.drop(m, S.Questions.drop(next, batch)), er) : P.At(_, k, q); e))

def no_past(+again: Bool, +m: Nat, +next: Nat, -at: Nat, +k: Nat, ea: {at == Nat.add(next, Nat.add(m, k)) : Nat}, eg: {again == False{} : Bool}, h: {Bool.or(again, Nat.is_lt(at, Nat.add(next, m))) == True{} : Bool}) -> Empty:
  +h2 : {Nat.is_lt(at, Nat.add(next, m)) == True{} : Bool} = (%eg : {Bool.or(_, Nat.is_lt(at, Nat.add(next, m))) == True{} : Bool}; h)
  +h3 : {Nat.is_lt(Nat.add(next, Nat.add(m, k)), Nat.add(next, m)) == True{} : Bool} = (%ea : {Nat.is_lt(_, Nat.add(next, m)) == True{} : Bool}; h2)
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_lt(Nat.add(next, Nat.add(m, k)), Nat.add(next, m)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(next, Nat.add(m, k)), Nat.add(next, m)), True{}, h3), lt_past(next, m, k)))

def cover_nil(-c0: V.Compiled, +m: Nat, +batch: Qs(), +next: Nat, +again: Bool, +c: V.Compiled, +room: Bool, -i: S.Instance, -implied: Contract.ImpliedVerdict, +er: {Nil{} == S.Questions.drop(m, S.Questions.drop(next, batch)) : Qs()}, +at: Nat,
  h: Sp.Covers(V.Session{c, batch, batch, 0n, True{}}, at)) -> Left(c0, batch, next, again, The(m, batch, next, c, room), i, implied, at):
  match h:
    case Sp.And{+asks, _}:
      left(again, c0, m, batch, next, c, room, i, implied, at, asks, seen(m, batch, next, c, room, at, asks), eg => k => q => ea => e => no_nil(m, batch, next, er, k, q, e))

def cover_con(-c0: V.Compiled, +m: Nat, +batch: Qs(), +next: Nat, +again: Bool, +c: V.Compiled, +room: Bool, -i: S.Instance, -implied: Contract.ImpliedVerdict, -rest: Qs(), +at: Nat,
  h: Sp.Covers(V.Session{c, batch, rest, Nat.add(next, m), again}, at)) -> Left(c0, batch, next, again, The(m, batch, next, c, room), i, implied, at):
  match h:
    case Sp.And{+asks, +lt}:
      left(again, c0, m, batch, next, c, room, i, implied, at, asks, seen(m, batch, next, c, room, at, asks), eg => k => q => ea => e => no_past(again, m, next, at, k, ea, eg, lt))

def session(~book: L.Law.Book(), ~cut: Pl.Law.Part(), rest: Qs(), -c0: V.Compiled, +batch: Qs(), +next: Nat, +again: Bool, +c: V.Compiled, +i: S.Instance, -implied: Contract.ImpliedVerdict, -fuel: U32, -spare: U32, +limits: Contract.Limits,
  lf: {U32.is_le(spare, fuel) == True{} : Bool}, +r: Sp.Represents(c, i), +er: {rest == S.Questions.drop(P.Limits.m(limits), S.Questions.drop(next, batch)) : Qs()}) ->
  Contract.GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound.Of(D.domain(), Sp.solver(), i, batch, implied, Old(c0, batch, next, again), fuel, limits,
    V.Session.of(rest, c, batch, Nat.add(next, P.Limits.m(limits)), again, The(P.Limits.m(limits), batch, next, c, P.Limits.room(limits)), spare)):
  match rest:
    case Nil{}:
      Tuple{lf, Tuple{Sp.Serves.Of{r, {==}, Equal.sym(Qs(), S.Questions.drop(0n, batch), batch, P.drop_zero(batch))}, Tuple{page(book, cut, batch, next, c, i, limits, r), Tuple{
        at => h => cover_nil(c0, P.Limits.m(limits), batch, next, again, c, P.Limits.room(limits), i, implied, er, at, h),
        done => at => asks => Sp.And{asks, {==}}}}}}
    case Con{+q, +more}:
      Tuple{lf, Tuple{Sp.Serves.Of{r, {==}, Equal.trans(Qs(), Con{q, more}, S.Questions.drop(P.Limits.m(limits), S.Questions.drop(next, batch)), S.Questions.drop(Nat.add(next, P.Limits.m(limits)), batch), er, drop_add(next, P.Limits.m(limits), batch))},
        Tuple{page(book, cut, batch, next, c, i, limits, r), Tuple{
          at => h => cover_con(c0, P.Limits.m(limits), batch, next, again, c, P.Limits.room(limits), i, implied, Con{q, more}, at, h),
          done => at => asks => Sp.And{asks, F.or_l(again, Nat.is_lt(at, Nat.add(next, P.Limits.m(limits))), done)}}}}}

# The four laws
# -------------

def paid_rep(p: V.Paid, -i: S.Instance, h: Wk.Paid.Ok(i, p)) -> Sp.Represents(P.Paid.c(p), i):
  match p:
    case V.Paid{c, fuel}:
      h

def Out(i: S.Instance, batch: Qs(), implied: Contract.ImpliedVerdict, s: V.Session, fuel: U32, limits: Contract.Limits, x: P.Solved()) -> Type:
  Contract.GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound.Of(D.domain(), Sp.solver(), i, batch, implied, s, fuel, limits, x)

def page_law(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +i: S.Instance, +batch: Qs(), -implied: Contract.ImpliedVerdict, s: V.Session, h: Sp.Serves(s, i, batch, implied), +fuel: U32, +limits: Contract.Limits) -> Out(i, batch, implied, s, fuel, limits, V.Solver.page(s, fuel, limits)):
  match s h:
    case V.Session{+c, +asked, +rest, +next, +again} Sp.Serves.Of{r, eb, +el}:
      %Equal.sym(P.Solved(), V.Solver.page(V.Session{c, asked, rest, next, again}, fuel, limits), P.After(Rw.Work(c, fuel, asked, again), asked, rest, next, again, limits), P.paged(c, asked, rest, next, again, fuel, limits)) :
        Out(i, batch, implied, V.Session{c, asked, rest, next, again}, fuel, limits, _)
      %Equal.sym(Qs(), rest, S.Questions.drop(next, asked), el) : Out(i, batch, implied, V.Session{c, asked, _, next, again}, fuel, limits, P.After(Rw.Work(c, fuel, asked, again), asked, _, next, again, limits))
      %Equal.sym(Qs(), asked, batch, eb) : Out(i, batch, implied, V.Session{c, _, S.Questions.drop(next, _), next, again}, fuel, limits, P.After(Rw.Work(c, fuel, _, again), _, S.Questions.drop(next, _), next, again, limits))
      session(book, cut, S.Questions.drop(P.Limits.m(limits), S.Questions.drop(next, batch)), c, batch, next, again, P.Paid.c(Rw.Work(c, fuel, batch, again)), i, implied, fuel, P.Paid.fuel(Rw.Work(c, fuel, batch, again)), limits,
        work_le(c, fuel, batch, again), paid_rep(Rw.Work(c, fuel, batch, again), i, Wk.keeps(c, fuel, batch, again, i, r)), {==})

def start_none(-c: V.Compiled, -batch: Qs(), +at: Nat, h: Sp.Covers(V.Session{c, batch, batch, 0n, False{}}, at)) -> Empty:
  match h:
    case Sp.And{asks, lt}:
      K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_lt(at, 0n), False{}, Equal.sym(Bool, Nat.is_lt(at, 0n), True{}, lt), lt_zero(at)))

def end_law(-i: S.Instance, -batch: Qs(), -implied: Contract.ImpliedVerdict, s: V.Session, h: Sp.Serves(s, i, batch, implied)) ->
  Contract.GetCompiledInstanceAndQuestionBatchFromSession.Sound.Of(D.domain(), Sp.solver(), i, batch, V.Solver.end(s)):
  match s h:
    case V.Session{c, asked, rest, next, again} Sp.Serves.Of{r, +eb, el}:
      Tuple{r, at => Equal.cong(Qs(), Maybe<&1, S.Question>, qs => D.question_at(qs, at), asked, batch, eb)}

def compile_law(+i: S.Instance, +fuel: U32) -> Contract.GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound.Of(D.domain(), Sp.solver(), i, fuel, V.Solver.compile(i, fuel)):
  Tuple{Nums.u32_le_refl(fuel), Wk.compiled(i)}

def start_law(-i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), +batch: Qs(), implied: Contract.ImpliedVerdict) ->
  Contract.GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound.Of(D.domain(), Sp.solver(), i, batch, implied, V.Solver.start(c, batch, implied)):
  Tuple{Sp.Serves.Of{r, {==}, Equal.sym(Qs(), S.Questions.drop(0n, batch), batch, P.drop_zero(batch))}, at => h => start_none(c, batch, at, h)}

# Law.Meets, from Law.Book and Law.Part
def meets(~book: L.Law.Book(), ~cut: Pl.Law.Part()) -> Sl.Law.Meets(Sp.solver()):
  Tuple{i => fuel => compile_law(i, fuel), Tuple{i => c => r => batch => implied => start_law(i, c, r, batch, implied),
    Tuple{i => batch => implied => s => h => fuel => limits => page_law(book, cut, i, batch, implied, s, h, fuel, limits), i => batch => implied => s => h => end_law(i, batch, implied, s, h)}}}
