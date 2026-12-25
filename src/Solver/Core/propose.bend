import Base
import ../../Book/impl.bend as Bk
import ./store.bend as S
import ./read.bend as R
import ./live.bend as L
import ./impl.bend as C
import ./solver_laws.bend as Sl
import ./proposal.bend as P
import ./search_kit.bend as K
import ./search.bend as Sr
import ./search_out.bend as O
import ./search_book.bend as B

# Propose
# =======
#
# The search as the solver calls it: a value of its own, which is made from a book and follows its changes, gives
# bodies for the holes of the book. A hole is a def whose body is its own name. Nothing here is trusted: the solver
# gives each body to the core.

# A search that is checked
# ------------------------

# says: 0 the steps ended, 1 v was accepted, 2 there is nothing more to try, 3 the steps ended in the check of v.
# bad: how many proposals were refused, and why the first one was: 1 its type, 2 the live check
type Got is Type:
  Got{q: K.Q, uses: Array<U32>, says: U32, v: U32, bad: U32, why: U32, left: U32, x: Sr.Rest}

type Round is Type:
  Round.more{x: Sr.Told, uses: Array<U32>, bad: U32, why: U32}
  Round.end{x: Got}

# a proposal v with what the search needs to go on
type Tried is Type:
  Tried{q: K.Q, uses: Array<U32>, no: U32}

def Tried.live(r: L.Lived, m: Array<U32>) -> Tried:
  match r:
    case L.Lived{s, uses, ok}:
      Tried{K.Q{s, m}, uses, Bool.pick(U32, ok, 0, 2)}

def Tried.typed(q: K.Q, ok: Bool, uses: Array<U32>, self: U32, v: U32) -> Tried:
  match q ok:
    case q False{}:
      Tried{q, uses, 1}
    case K.Q{s, m} True{}:
      Tried.live(L.Live.of(s, uses, self, v), m)

def Tried.of(r: K.Q & U32, uses: Array<U32>, self: U32, v: U32) -> Tried:
  (q, ok) = r
  Tried.typed(q, U32.is_eq(ok, 1), uses, self, v)

def Got.first(+a: U32, b: U32) -> U32:
  Bool.pick(U32, U32.is_zero(a), b, a)

# way: 0 v is accepted, 1 the steps ended, 2 v is refused
def Round.next(way: Nat, q: K.Q, uses: Array<U32>, no: U32, x: Sr.Rest, v: U32, bad: U32, why: U32, left: U32) -> Round:
  match way:
    case 0n:
      Round.end{Got{q, uses, 1, v, bad, why, left, x}}
    case 1n:
      Round.end{Got{q, uses, 3, v, bad, why, 0, x}}
    case _:
      Round.more{Sr.Search.run(Sr.Rest.with(x, q)), uses, U32.inc(bad), Got.first(why, no)}

def Round.left(r: K.Q & U32, uses: Array<U32>, +no: U32, x: Sr.Rest, v: U32, bad: U32, why: U32) -> Round:
  (q, +left) = r
  Round.next(
    Bool.pick(Nat, U32.is_zero(no), 0n, Bool.pick(Nat, U32.is_zero(left), 1n, 2n)), q, uses, no, x, v, bad, why, left)

def Round.tried(x: Tried, rest: Sr.Rest, v: U32, bad: U32, why: U32) -> Round:
  match x:
    case Tried{q, uses, no}:
      Round.left(K.Q.left(q), uses, no, rest, v, bad, why)

def Round.told(r: K.Q & U32, says: U32, x: Sr.Rest, uses: Array<U32>, bad: U32, why: U32) -> Round:
  (q, left) = r
  Round.end{Got{q, uses, says, 0, bad, why, left, x}}

# the search goes on after a refusal, at most n times. The check has the steps that are left
def Round.go(n: Nat, x: Round, +self: U32) -> Got:
  match n x:
    case _ Round.end{x}:
      x
    case 0n Round.more{Sr.Told{Sr.Search{q, go, fs, d, t}, _, _}, uses, bad, why}:
      Got{q, uses, 0, 0, bad, why, 0, Sr.Rest{go, fs, d, t}}
    case 1n+p Round.more{Sr.Told{Sr.Search{q, go, fs, d, +t}, 1, +v}, uses, bad, why}:
      Round.go(p, Round.tried(Tried.of(K.Q.check(K.Q.forget(q), v, t), uses, self, v), Sr.Rest{go, fs, d, t}, v, bad, why), self)
    case 1n+p Round.more{Sr.Told{Sr.Search{q, go, fs, d, t}, says, _}, uses, bad, why}:
      Round.go(p, Round.told(K.Q.left(q), says, Sr.Rest{go, fs, d, t}, uses, bad, why), self)

def Search.checked(x: Sr.Search, uses: Array<U32>, self: U32) -> Got:
  Round.go(64n, Round.more{Sr.Search.run(x), uses, 0, 0}, self)

# One hole
# --------

# what the search tells of one hole. says: as in Got, or 4 the book does not fit, 5 the hole is no law, or not there
type Tell is Type:
  Tell{kept: B.Kept, v: Maybe<&2, Bk.Term>, says: U32, bad: U32, why: U32, d: U32, left: U32}

# whether the type t ends in an equation or in a type with no value: any body for it is as good as another one. A
# body for a program may fit its type and break the laws about it
def Is.law(n: Nat, q: K.Q, +t: U32, +l: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n+p:
      K.On(K.Q & U32, K.Q.weak(q, t), q => +w =>
      K.If(K.Q & U32, S.Ref.is(w, S.K.ALL()), q,
        q => K.Row(K.Q & U32, q, w, q => _ => _ => +b => _ =>
        K.On(K.Q & U32, K.Q.inst(q, b, Con{S.Ref.free(l), Nil{}}), q => +r =>
        Is.law(p, q, r, U32.inc(l)))),
        q => (q, Bool.pick(U32, Bool.or(S.Ref.is(w, S.K.EQL()), U32.is_eq(w, S.EMPTY())), 1, 0))))

# the steps to see that a hole is a law
def LOOK() -> U32:
  256

# the steps that there is room for
def Room.min(r: C.Used, m: Array<U32>, +steps: U32, room: U32) -> K.Q & U32:
  match r:
    case C.Used{s, n, _, _}:
      (K.Q{s, m}, U32.min(steps, U32.sub(U32.sub(room, n), 16)))

def Room.steps(q: K.Q, steps: U32, room: U32) -> K.Q & U32:
  match q:
    case K.Q{s, m}:
      Room.min(C.St.used(s), m, steps, room)

def Body.of(left: U32, v: Bk.Term) -> Maybe<&2, Bk.Term>:
  Bool.pick(Maybe<&2, Bk.Term>, U32.is_zero(left), None{}, Some{v})

def Tell.out(r: O.Out & Bk.Term, some: Bool, m: Array<U32>, uses: Array<U32>, room: U32, top: U32, k: U32, says: U32, bad: U32, why: U32, left: U32, +x: Sr.Rest) -> Tell:
  match r some x:
    case (O.Out{s, ns, inv, +nodes}, v) +some Sr.Rest{_, _, d, _}:
      Tell{
        B.Kept{K.Q{s, m}, uses, O.Names{ns, inv}, room, top, True{}, B.At.on{k, x}},
        Body.of(Bool.pick(U32, some, nodes, 0), v), says, bad, why, d, left}

# says is odd when there is a body
def Tell.got(r: Got, x: O.Names, room: U32, top: U32, k: U32) -> Tell:
  match r x:
    case Got{K.Q{s, m}, uses, +says, v, bad, why, left, rest} O.Names{ns, inv}:
      +some = U32.is_eq(U32.and(says, 1), 1)
      Tell.out(
        O.Out.term(4096n, Bool.not(some), O.Out{s, ns, inv, O.NODES()}, v), some, m, uses, room, top, k, says, bad, why, left, rest)

def Tell.none(q: K.Q, uses: Array<U32>, x: O.Names, room: U32, top: U32, fits: Bool, says: U32) -> Tell:
  Tell{B.Kept{q, uses, x, room, top, fits, B.At.none{}}, None{}, says, 0, 0, 0, 0}

# a new search. The hole is opaque only as a head: its body may not unfold the opaque defs
def Hole.new(r: K.Q & U32, uses: Array<U32>, x: O.Names, +room: U32, top: U32, +k: U32, +place: U32, ty: U32, +steps: U32) -> Tell:
  match r:
    case (q, 0):
      Tell.none(q, uses, x, room, top, True{}, 5)
    case (q, _):
      Tell.got(
        Search.checked(Sr.Search.new(B.Q.begin(q, U32.sub(steps, U32.min(steps, LOOK()))), k, place, ty), uses, place),
        x, room, top, k)

def Hole.def(r: C.Found, m: Array<U32>, uses: Array<U32>, x: O.Names, room: U32, top: U32, +k: U32, steps: U32) -> Tell:
  match r:
    case C.Found{s, S.Def{+i, +ty, _, _}}:
      Hole.new(
        Is.law(Bool.pick(Nat, U32.is_zero(i), 0n, 64n), B.Q.begin(K.Q{R.Def.store(s, k, S.Def{i, ty, 0, 0}), m}, LOOK()), ty, 0),
        uses, x, room, top, k, i, ty, steps)

# the search goes on where it stopped. What the store kept when the steps ended is forgotten
def Hole.on(r: K.Q & U32, uses: Array<U32>, x: O.Names, room: U32, top: U32, k: U32, rest: Sr.Rest) -> Tell:
  (q, steps) = r
  K.On(Tell, K.Q.get(K.Q.forget(K.Q.fuel(q, steps)), K.Reg.place()), q => +place =>
    Tell.got(Search.checked(Sr.Rest.with(rest, q), uses, place), x, room, top, k))

def Hole.pick(same: Bool, rest: Sr.Rest, q: K.Q, uses: Array<U32>, x: O.Names, +room: U32, top: U32, +k: U32, steps: U32) -> Tell:
  match same q:
    case True{} q:
      Hole.on(Room.steps(q, steps, room), uses, x, room, top, k, rest)
    case False{} K.Q{s, m}:
      Hole.def(C.Def.of(s, k), m, uses, x, room, top, k, steps)

def Hole.at(at: B.At, q: K.Q, uses: Array<U32>, x: O.Names, +room: U32, top: U32, +k: U32, steps: U32) -> Tell:
  match at q:
    case B.At.on{j, rest} q:
      Hole.pick(U32.is_eq(j, k), rest, q, uses, x, room, top, k, steps)
    case B.At.none{} K.Q{s, m}:
      Hole.def(C.Def.of(s, k), m, uses, x, room, top, k, steps)

# at most so many steps for a body of the hole
def Hole.named(r: O.Names & U32, at: B.At, q: K.Q, uses: Array<U32>, room: U32, top: U32, steps: U32) -> Tell:
  (x, k) = r
  Hole.at(at, q, uses, x, room, top, k, steps)

def Hole(kept: B.Kept, k: List<&2, Word(8n)>, steps: U32) -> Tell:
  match kept:
    case B.Kept{q, uses, x, room, top, False{}, _}:
      Tell.none(q, uses, x, room, top, False{}, 4)
    case B.Kept{q, uses, x, room, top, True{}, at}:
      Hole.named(O.Names.number(x, k), at, q, uses, room, top, steps)

# The proposer
# ------------

# one fill has all bodies that were found
def Fills.of(cs: List<&2, Sl.Choice>) -> List<&2, P.Proposal>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      [P.Proposal.fill{Con{c, rest}, Nil{}}]

def Choices.put(v: Maybe<&2, Bk.Term>, k: List<&2, Word(8n)>, cs: List<&2, Sl.Choice>) -> List<&2, Sl.Choice>:
  match v:
    case None{}:
      cs
    case Some{v}:
      Con{Sl.Choice{k, v}, cs}

type Asked is Type:
  Asked{kept: B.Kept, cs: List<&2, Sl.Choice>}

def Asked.told(x: Tell, k: List<&2, Word(8n)>, cs: List<&2, Sl.Choice>) -> Asked:
  match x:
    case Tell{kept, v, _, _, _, _, _}:
      Asked{kept, Choices.put(v, k, cs)}

# each hole gets so many steps
def Holes.go(ks: List<&2, List<&2, Word(8n)>>, x: Asked, +steps: U32) -> Asked:
  match ks x:
    case Nil{} x:
      x
    case Con{+k, rest} Asked{kept, cs}:
      Holes.go(rest, Asked.told(Hole(kept, k, steps), k, cs), steps)

def Asked.end(x: Asked) -> B.Kept & List<&2, P.Proposal>:
  match x:
    case Asked{kept, cs}:
      (kept, Fills.of(cs))

# the steps of a turn
def Propose.steps(turn: U32) -> U32:
  U32.shln(1024, U32.to_nat(U32.min(turn, 10)))

# the value that the solver keeps, for the book ds
def Propose.make(ds: List<&2, Bk.Def>) -> B.Kept:
  B.Kept.of(ds)

# the value after one change of its book. ds: the book after the change
def Propose.edit(kept: B.Kept, c: Sl.Change, ds: List<&2, Bk.Def>) -> B.Kept:
  B.Kept.change(kept, c, ds)

# bodies for the holes ks, in the steps of this turn. When nothing changed since the last turn for the same hole, the
# search goes on where it stopped
def Propose(kept: B.Kept, +ks: List<&2, List<&2, Word(8n)>>, turn: U32) -> B.Kept & List<&2, P.Proposal>:
  Asked.end(Holes.go(ks, Asked{kept, Nil{}}, U32.div(Propose.steps(turn), U32.max(1, U32.from_nat(List.length(&2, List<&2, Word(8n)>, ks))))))
