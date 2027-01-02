import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ./store.bend as S
import ./read.bend as R
import ./live.bend as L
import ./impl.bend as C
import ./solver_laws.bend as Sl
import ./proposal.bend as P
import ./search_kit.bend as K
import ./search_goal.bend as G
import ./search_run.bend as Sr
import ./search_cut.bend as Ct
import ./search_way.bend as Wy
import ./search_law.bend as Lw
import ./search_make.bend as M
import ./search_prog.bend as Pg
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

# what the search tells of one hole. says: as in Got, or 4 the book does not fit, 5 the values of the hole are types, or it is not there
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

# a new search, for a hole whose values are no types. The hole is opaque only as a head: its body may not unfold the opaque defs
def Hole.new(r: K.Q & U32, uses: Array<U32>, x: O.Names, +room: U32, top: U32, +k: U32, +place: U32, ty: U32, +steps: U32) -> Tell:
  match r:
    case (q, 1):
      Tell.none(q, uses, x, room, top, True{}, 5)
    case (q, _):
      Tell.got(
        Search.checked(Sr.Search.new(B.Q.begin(q, U32.sub(steps, U32.min(steps, LOOK()))), k, place, ty), uses, place),
        x, room, top, k)

# The name of the def that has an old proof of the hole k: k and .old. When it comes before the hole and has its type, the
# search makes that proof shorter, or gives none (search_cut.bend). Where the old proof calls itself, it calls k
def Name.old(k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), k, [Sd.Byte.from_u32(46), Sd.Byte.from_u32(111), Sd.Byte.from_u32(108), Sd.Byte.from_u32(100)])

# whether the def old has an old proof of the hole
def Short.is(old: S.Def, hole: S.Def) -> Bool:
  match old hole:
    case S.Def{+j, ty2, +v, _} S.Def{i, ty, _, _}:
      Bool.and(Bool.and(U32.is_lt(j, i), U32.is_lt(0, j)), Bool.and(U32.is_eq(ty, ty2), U32.is_lt(0, v)))

# a proof gets at least these steps: with fewer, only its first parts would be looked at
def SHORT() -> U32:
  4000000

# the shorter proof v, when the core takes it, or 0
def Short.got(x: Tried, +v: U32, t: U32) -> Got:
  match x:
    case Tried{q, uses, +no}:
      +ok = Bool.and(U32.is_zero(no), U32.is_lt(0, v))
      K.On(Got, K.Q.left(q), q => left =>
      Got{q, uses, Bool.pick(U32, ok, 1, 2), v, U32.min(no, 1), no, left, Sr.Rest{Sr.Go.fail{}, Nil{}, 0, t}})

def Short.tried(r: K.Q & U32, uses: Array<U32>, place: U32, +t: U32) -> Got:
  (q, +v) = r
  Short.got(
    Bool.pick(K.Q -> Array<U32> -> Tried, U32.is_zero(v),
      q => uses => Tried{q, uses, 0},
      q => uses => Tried.of(K.Q.check(K.Q.forget(q), v, t), uses, place, v))(q, uses), v, t)

# there is nothing to go on with: a next search for a shorter proof begins again
def Short.tell(x: Tell) -> Tell:
  match x:
    case Tell{B.Kept{q, uses, x, room, top, fits, _}, v, says, bad, why, d, left}:
      Tell{B.Kept{q, uses, x, room, top, fits, B.At.none{}}, v, says, bad, why, d, left}

def Hole.def.if(short: Bool, s: S.St, m: Array<U32>, uses: Array<U32>, x: O.Names, +room: U32, top: U32, +k: U32, +i: U32, +ty: U32, +steps: U32, last: U32, old: U32) -> Tell:
  match short:
    case True{}:
      Short.tell(Tell.got(
        Short.tried(Ct.Shorter(B.Q.begin(K.Q{R.Def.store(s, k, S.Def{i, ty, 0, 0}), m}, U32.max(steps, SHORT())), last, ty, old), uses, i, ty),
        x, room, top, k))
    case False{}:
      Hole.new(
        Wy.Is.kind(Bool.pick(Nat, U32.is_zero(i), 0n, 64n), B.Q.begin(K.Q{R.Def.store(s, k, S.Def{i, ty, 0, 0}), m}, LOOK()), ty, 0),
        uses, x, room, top, k, i, ty, steps)

def Hole.def(r: C.Found, old: S.Def, m: Array<U32>, uses: Array<U32>, x: O.Names, room: U32, top: U32, +k: U32, steps: U32) -> Tell:
  match r old:
    case C.Found{s, S.Def{+i, +ty, +w, +f}} S.Def{+j, +ty2, +v, +g}:
      Hole.def.if(Short.is(S.Def{j, ty2, v, g}, S.Def{i, ty, w, f}), s, m, uses, x, room, top, k, i, ty, steps, U32.sub(j, 1), v)

# the search goes on where it stopped. What the store kept when the steps ended is forgotten
def Hole.on(r: K.Q & U32, uses: Array<U32>, x: O.Names, room: U32, top: U32, k: U32, rest: Sr.Rest) -> Tell:
  (q, steps) = r
  K.On(Tell, K.Q.get(K.Q.forget(K.Q.fuel(q, steps)), K.Reg.place()), q => +place =>
    Tell.got(Search.checked(Sr.Rest.with(rest, q), uses, place), x, room, top, k))

def Hole.pick(same: Bool, rest: Sr.Rest, old: S.Def, q: K.Q, uses: Array<U32>, x: O.Names, +room: U32, top: U32, +k: U32, steps: U32) -> Tell:
  match same q:
    case True{} q:
      Hole.on(Room.steps(q, steps, room), uses, x, room, top, k, rest)
    case False{} K.Q{s, m}:
      Hole.def(C.Def.of(s, k), old, m, uses, x, room, top, k, steps)

def Hole.at(at: B.At, old: S.Def, q: K.Q, uses: Array<U32>, x: O.Names, +room: U32, top: U32, +k: U32, steps: U32) -> Tell:
  match at q:
    case B.At.on{j, rest} q:
      Hole.pick(U32.is_eq(j, k), rest, old, q, uses, x, room, top, k, steps)
    case B.At.none{} K.Q{s, m}:
      Hole.def(C.Def.of(s, k), old, m, uses, x, room, top, k, steps)

def Hole.named(r: O.Names & U32, f: C.Found, at: B.At, m: Array<U32>, uses: Array<U32>, room: U32, top: U32, steps: U32) -> Tell:
  match r f:
    case (x, k) C.Found{s, old}:
      Hole.at(at, old, K.Q{s, m}, uses, x, room, top, k, steps)

# at most so many steps for a body of the hole
def Hole.old(r: O.Names & U32, k: List<&2, Word(8n)>, at: B.At, q: K.Q, uses: Array<U32>, room: U32, top: U32, steps: U32) -> Tell:
  match r q:
    case (x, j) K.Q{s, m}:
      Hole.named(O.Names.number(x, k), C.Def.of(s, j), at, m, uses, room, top, steps)

def Hole(kept: B.Kept, +k: List<&2, Word(8n)>, steps: U32) -> Tell:
  match kept:
    case B.Kept{q, uses, x, room, top, False{}, _}:
      Tell.none(q, uses, x, room, top, False{}, 4)
    case B.Kept{q, uses, x, room, top, True{}, at}:
      Hole.old(O.Names.number(x, Name.old(k)), k, at, q, uses, room, top, steps)

# One program
# -----------

# the names of the defs in t, before those of ks
def Refs(n: Nat, q: K.Q, +t: U32, +ks: List<&2, U32>) -> G.Terms:
  match n:
    case 0n:
      G.Terms{q, ks}
    case 1n++p:
      K.If(G.Terms, S.Ref.is(t, S.K.REF()), q,
        q => G.Terms{q, Sr.Put.one(ks, S.Ref.at(t))},
        q => K.If(G.Terms, Bool.or(K.is_call(t), Bool.or(S.Ref.is(t, S.K.TUP()), Bool.or(S.Ref.is(t, S.K.ALL()), S.Ref.is(t, S.K.SIG())))), q,
          q => K.Row(G.Terms, q, t, q => _ => +a => +b => _ =>
          G.Terms.on(G.Terms, Refs(p, q, a, ks), q => +ks =>
          Refs(p, q, b, ks))),
          q => K.If(G.Terms, S.Ref.is(t, S.K.SUC()), q,
            q => K.Row(G.Terms, q, t, q => _ => _ => +b => _ =>
            Refs(p, q, b, ks)),
            q => K.If(G.Terms, S.Ref.is(t, S.K.EQL()), q,
              q => K.Row(G.Terms, q, t, q => _ => +a => +b => +c =>
              G.Terms.on(G.Terms, Refs(p, q, a, ks), q => +ks =>
              G.Terms.on(G.Terms, Refs(p, q, b, ks), q => +ks =>
              Refs(p, q, c, ks)))),
              q => G.Terms{q, ks}))))

def Laws.refs(ls: List<&2, U32>, q: K.Q, +ks: List<&2, U32>) -> G.Terms:
  match ls:
    case Nil{}:
      G.Terms{q, ks}
    case Con{l, rest}:
      K.Type.of(G.Terms, q, l, q => +t =>
      G.Terms.on(G.Terms, Refs(256n, q, t, ks), q => +ks =>
      Laws.refs(rest, q, ks)))

# the type Nat, or 0
def Q.nat(q: K.Q, +k: U32) -> K.Q & U32:
  M.Def.on(K.Q & U32, M.Def.of(q, k), q => _ => _ => +v =>
  (q, Bool.pick(U32, U32.is_zero(v), 0, S.Ref.ref(k))))

def Prog.hole(q: K.Q, uses: Array<U32>, +k: U32, +ls: List<&2, U32>, +nat: U32, +skip: U32, +busy: U32) -> Pg.Found:
  M.Def.on(Pg.Found, M.Def.of(K.Q.set(q, K.Reg.busy(), busy), k), q => +i => +t => _ =>
  G.Terms.on(Pg.Found, Laws.refs(ls, q, Nil{}), q => +ks =>
  G.Terms.on(Pg.Found, M.Calls.of(ks, q, i), q => +calls =>
  K.On(Pg.Found, Q.nat(q, nat), q => +nat =>
  K.On(Pg.Found, K.Q.get(q, K.Reg.free()), q => +base =>
  Pg.Prog.of(q, uses, k, i, t, base, ls, calls, nat, skip))))))

# d: the size of the last program that was tried, why: how many moves there were
def Prog.out(r: O.Out & Bk.Term, some: Bool, m: Array<U32>, uses: Array<U32>, room: U32, top: U32, says: U32, bad: U32, tries: U32, size: U32, left: U32) -> Tell:
  match r:
    case (O.Out{s, ns, inv, +nodes}, v):
      Tell{
        B.Kept{K.Q{s, m}, uses, O.Names{ns, inv}, room, top, True{}, B.At.none{}},
        Body.of(Bool.pick(U32, some, nodes, 0), v), says, bad, tries, size, left}

def Prog.left(r: K.Q & U32, uses: Array<U32>, x: O.Names, room: U32, top: U32, +says: U32, v: U32, bad: U32, tries: U32, size: U32) -> Tell:
  match r x:
    case (K.Q{s, m}, left) O.Names{ns, inv}:
      +some = U32.is_eq(says, 1)
      Prog.out(O.Out.term(4096n, Bool.not(some), O.Out{s, ns, inv, O.NODES()}, v), some, m, uses, room, top, says, bad, tries, size, left)

def Prog.found(r: Pg.Found, x: O.Names, room: U32, top: U32) -> Tell:
  match r:
    case Pg.Found{Pg.Prog{q, _, _, _, size, _, tries, bad, _, _}, uses, says, v}:
      Prog.left(K.Q.left(q), uses, x, room, top, says, v, bad, tries, size)

type Numbers is Type:
  Numbers{x: O.Names, ls: List<&2, U32>}

def Numbers.put(r: O.Names & U32, ls: List<&2, U32>) -> Numbers:
  (x, k) = r
  Numbers{x, Con{k, ls}}

def Numbers.of(ks: List<&2, List<&2, Word(8n)>>, r: Numbers) -> Numbers:
  match ks r:
    case Nil{} r:
      r
    case Con{k, rest} Numbers{x, ls}:
      Numbers.of(rest, Numbers.put(O.Names.number(x, k), ls))

def Prog.named(r: Numbers, q: K.Q, uses: Array<U32>, room: U32, top: U32, skip: U32, busy: U32) -> Tell:
  match r:
    case Numbers{x, Con{nat, Con{k, ls}}}:
      Prog.found(Prog.hole(q, uses, k, ls, nat, skip, busy), x, room, top)
    case Numbers{x, _}:
      Tell.none(q, uses, x, room, top, True{}, 5)

def NAT() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(78), Sd.Byte.from_u32(97), Sd.Byte.from_u32(116)]

# a body for the program k, so that small cases of the laws ks hold: the one after so many others as skip says. busy: 1
# passes over the ones that do nothing
def Program(kept: B.Kept, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, steps: U32, skip: U32, busy: U32) -> Tell:
  match kept:
    case B.Kept{q, uses, x, room, top, False{}, _}:
      Tell.none(q, uses, x, room, top, False{}, 4)
    case B.Kept{q, uses, x, room, top, True{}, _}:
      Prog.named(Numbers.of(List.append(&2, List<&2, Word(8n)>, ks, [k, NAT()]), Numbers{x, Nil{}}), B.Q.begin(q, steps), uses, room, top, skip, busy)

# The holes of a question
# -----------------------

def Refs.has(ks: List<&2, U32>, +k: U32) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(U32.is_eq(j, k), Refs.has(rest, k))

def Refs.any(ks: List<&2, U32>, +js: List<&2, U32>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, rest}:
      Bool.or(Refs.has(js, k), Refs.any(rest, js))

# the holes that are laws, and the ones that are programs
type Parted is Type:
  Parted{kept: B.Kept, laws: List<&2, List<&2, Word(8n)>>, progs: List<&2, List<&2, Word(8n)>>}

# the look began a new check, so that a search that stopped can not go on
def Parted.put(r: K.Q & U32, uses: Array<U32>, x: O.Names, room: U32, top: U32, k: List<&2, Word(8n)>, laws: List<&2, List<&2, Word(8n)>>, progs: List<&2, List<&2, Word(8n)>>) -> Parted:
  match r:
    case (q, 0):
      Parted{B.Kept{q, uses, x, room, top, True{}, B.At.none{}}, laws, Con{k, progs}}
    case (q, _):
      Parted{B.Kept{q, uses, x, room, top, True{}, B.At.none{}}, Con{k, laws}, progs}

# the types of the defs ns say what a program is, so a hole whose type names one of them is a law too, whatever it gives
def Law.is(q: K.Q, +ty: U32, +ns: List<&2, U32>) -> K.Q & U32:
  K.On(K.Q & U32, Is.law(64n, q, ty, 0), q => +ends =>
  K.If(K.Q & U32, U32.is_eq(ends, 1), q,
    q => (q, 1),
    q => G.Terms.on(K.Q & U32, Refs(256n, q, ty, Nil{}), q => +ks =>
    (q, Bool.pick(U32, Refs.any(ns, ks), 1, 0)))))

def Law.look(r: C.Found, m: Array<U32>, ns: List<&2, U32>) -> K.Q & U32:
  match r:
    case C.Found{s, S.Def{+i, ty, _, _}}:
      Law.is(B.Q.begin(K.Q{s, m}, Bool.pick(U32, U32.is_zero(i), 0, LOOK())), ty, ns)

# the hole whose search stopped last is a law
def Parted.at(same: Bool, rest: Sr.Rest, q: K.Q, uses: Array<U32>, x: O.Names, room: U32, top: U32, +n: U32, ns: List<&2, U32>, k: List<&2, Word(8n)>, laws: List<&2, List<&2, Word(8n)>>, progs: List<&2, List<&2, Word(8n)>>) -> Parted:
  match same q:
    case True{} q:
      Parted{B.Kept{q, uses, x, room, top, same, B.At.on{n, rest}}, Con{k, laws}, progs}
    case False{} K.Q{s, m}:
      Parted.put(Law.look(C.Def.of(s, n), m, ns), uses, x, room, top, k, laws, progs)

def Parted.number(r: O.Names & U32, q: K.Q, uses: Array<U32>, room: U32, top: U32, at: B.At, ns: List<&2, U32>, k: List<&2, Word(8n)>, laws: List<&2, List<&2, Word(8n)>>, progs: List<&2, List<&2, Word(8n)>>) -> Parted:
  match r q at:
    case (x, +n) q B.At.on{+j, rest}:
      Parted.at(U32.is_eq(j, n), rest, q, uses, x, room, top, n, ns, k, laws, progs)
    case (x, n) K.Q{s, m} B.At.none{}:
      Parted.put(Law.look(C.Def.of(s, n), m, ns), uses, x, room, top, k, laws, progs)

# a hole that has an old proof is one to make shorter, whatever its type ends in. Each part of it that is no statement stays
def Parted.old.if(short: Bool, r: O.Names & U32, q: K.Q, uses: Array<U32>, room: U32, top: U32, at: B.At, ns: List<&2, U32>, k: List<&2, Word(8n)>, laws: List<&2, List<&2, Word(8n)>>, progs: List<&2, List<&2, Word(8n)>>) -> Parted:
  match short:
    case True{}:
      (x, _) = r
      Parted{B.Kept{q, uses, x, room, top, True{}, B.At.none{}}, Con{k, laws}, progs}
    case False{}:
      Parted.number(r, q, uses, room, top, at, ns, k, laws, progs)

def Parted.old.at(r: C.Found, old: S.Def, x: O.Names, n: U32, m: Array<U32>, uses: Array<U32>, room: U32, top: U32, at: B.At, ns: List<&2, U32>, k: List<&2, Word(8n)>, laws: List<&2, List<&2, Word(8n)>>, progs: List<&2, List<&2, Word(8n)>>) -> Parted:
  match r:
    case C.Found{s, hole}:
      Parted.old.if(Short.is(old, hole), (x, n), K.Q{s, m}, uses, room, top, at, ns, k, laws, progs)

def Parted.old.of(r: O.Names & U32, f: C.Found, m: Array<U32>, uses: Array<U32>, room: U32, top: U32, at: B.At, ns: List<&2, U32>, k: List<&2, Word(8n)>, laws: List<&2, List<&2, Word(8n)>>, progs: List<&2, List<&2, Word(8n)>>) -> Parted:
  match r f:
    case (x, +n) C.Found{s, old}:
      Parted.old.at(C.Def.of(s, n), old, x, n, m, uses, room, top, at, ns, k, laws, progs)

# r: the number of the old proof of k
def Parted.old(r: O.Names & U32, q: K.Q, uses: Array<U32>, room: U32, top: U32, at: B.At, ns: List<&2, U32>, +k: List<&2, Word(8n)>, laws: List<&2, List<&2, Word(8n)>>, progs: List<&2, List<&2, Word(8n)>>) -> Parted:
  match r q:
    case (x, j) K.Q{s, m}:
      Parted.old.of(O.Names.number(x, k), C.Def.of(s, j), m, uses, room, top, at, ns, k, laws, progs)

# ks: the last hole first, so that both lists have the order of the question. ns: the numbers of all holes
def Parted.of(ks: List<&2, List<&2, Word(8n)>>, x: Parted, +ns: List<&2, U32>) -> Parted:
  match ks x:
    case Con{+k, rest} Parted{B.Kept{q, uses, x, room, top, True{}, at}, laws, progs}:
      Parted.of(rest, Parted.old(O.Names.number(x, Name.old(k)), q, uses, room, top, at, ns, k, laws, progs), ns)
    case _ x:
      x

def Parted.numbered(r: Numbers, q: K.Q, uses: Array<U32>, room: U32, top: U32, fits: Bool, at: B.At, ks: List<&2, List<&2, Word(8n)>>) -> Parted:
  match r:
    case Numbers{x, ns}:
      Parted.of(ks, Parted{B.Kept{q, uses, x, room, top, fits, at}, Nil{}, Nil{}}, ns)

def Parted.start(kept: B.Kept, +ks: List<&2, List<&2, Word(8n)>>) -> Parted:
  match kept:
    case B.Kept{q, uses, x, room, top, fits, at}:
      Parted.numbered(Numbers.of(ks, Numbers{x, Nil{}}), q, uses, room, top, fits, at, ks)

# Which laws can test a program
# -----------------------------

# whether the type of the law l names the def k, and none of the defs open
def Law.tests(q: K.Q, +l: U32, +k: U32, +open: List<&2, U32>) -> K.Q & U32:
  K.Type.of(K.Q & U32, q, l, q => +t =>
  G.Terms.on(K.Q & U32, Refs(256n, q, t, Nil{}), q => +ks =>
  (q, Bool.pick(U32, Bool.and(Refs.has(ks, k), Bool.not(Refs.any(open, ks))), 1, 0))))

# the names of a question with their numbers
type Named is Type:
  Named{kept: B.Kept, ls: List<&2, List<&2, Word(8n)>>}

def Named.put(r: K.Q & U32, uses: Array<U32>, x: O.Names, room: U32, top: U32, fits: Bool, l: List<&2, Word(8n)>, ls: List<&2, List<&2, Word(8n)>>) -> Named:
  match r:
    case (q, 0):
      Named{B.Kept{q, uses, x, room, top, fits, B.At.none{}}, ls}
    case (q, _):
      Named{B.Kept{q, uses, x, room, top, fits, B.At.none{}}, Con{l, ls}}

def Named.law(r: Numbers, q: K.Q, uses: Array<U32>, room: U32, top: U32, fits: Bool, l: List<&2, Word(8n)>, ls: List<&2, List<&2, Word(8n)>>) -> Named:
  match r:
    case Numbers{x, Con{n, Con{k, open}}}:
      Named.put(Law.tests(B.Q.begin(q, LOOK()), n, k, open), uses, x, room, top, fits, l, ls)
    case Numbers{x, _}:
      Named{B.Kept{q, uses, x, room, top, fits, B.At.none{}}, ls}

# the laws of ls that test the program k while the programs open have no body. The last one first
def Laws.for(ls: List<&2, List<&2, Word(8n)>>, x: Named, +k: List<&2, Word(8n)>, +open: List<&2, List<&2, Word(8n)>>) -> Named:
  match ls x:
    case Nil{} x:
      x
    case Con{+l, rest} Named{B.Kept{q, uses, x, room, top, fits, _}, out}:
      Laws.for(rest, Named.law(Numbers.of(List.append(&2, List<&2, Word(8n)>, List.reverse(&2, List<&2, Word(8n)>, open), [k, l]), Numbers{x, Nil{}}), q, uses, room, top, fits, l, out), k, open)

# The bodies of one try
# ---------------------

def Choices.put(v: Maybe<&2, Bk.Term>, k: List<&2, Word(8n)>, cs: List<&2, Sl.Choice>) -> List<&2, Sl.Choice>:
  match v:
    case None{}:
      cs
    case Some{v}:
      Con{Sl.Choice{k, v}, cs}

# the bodies cs. all: no hole is left of the ones that were looked at
type Asked is Type:
  Asked{kept: B.Kept, cs: List<&2, Sl.Choice>, all: Bool}

def Asked.told(x: Tell, k: List<&2, Word(8n)>, cs: List<&2, Sl.Choice>, all: Bool) -> Asked:
  match x:
    case Tell{kept, +v, _, _, _, _, _}:
      Asked{kept, Choices.put(v, k, cs), Bool.and(Maybe.is_some(&2, Bk.Term, v), all)}

# each law gets so many steps
def Holes.go(ks: List<&2, List<&2, Word(8n)>>, x: Asked, +steps: U32) -> Asked:
  match ks x:
    case Nil{} x:
      x
    case Con{+k, rest} Asked{kept, cs, all}:
      Holes.go(rest, Asked.told(Hole(kept, k, steps), k, cs, all), steps)

# a program that was found has its body in the book from then on
def Asked.program(x: Tell, +k: List<&2, Word(8n)>, cs: List<&2, Sl.Choice>, all: Bool) -> Asked:
  match x:
    case Tell{kept, Some{+v}, _, _, _, _, _}:
      Asked{B.Kept.body(kept, k, v), Con{Sl.Choice{k, v}, cs}, all}
    case Tell{kept, None{}, _, _, _, _, _}:
      Asked{kept, cs, False{}}

def Asked.tested(x: Named, +k: List<&2, Word(8n)>, cs: List<&2, Sl.Choice>, steps: U32, skip: U32, busy: U32) -> Asked:
  match x:
    case Named{kept, ls}:
      Asked.program(Program(kept, k, List.reverse(&2, List<&2, Word(8n)>, ls), steps, skip, busy), k, cs, True{})

# a body for each program, the first one with skip, until one gets none
def Programs.go(ps: List<&2, List<&2, Word(8n)>>, x: Asked, +laws: List<&2, List<&2, Word(8n)>>, +steps: U32, skip: U32, +busy: U32) -> Asked:
  match ps x:
    case Con{+k, +rest} Asked{kept, cs, True{}}:
      Programs.go(rest, Asked.tested(Laws.for(laws, Named{kept, Nil{}}, k, rest), k, cs, steps, skip, busy), laws, steps, 0, busy)
    case _ x:
      x

# the programs are holes again
def Programs.open(ps: List<&2, List<&2, Word(8n)>>, kept: B.Kept) -> B.Kept:
  match ps:
    case Nil{}:
      kept
    case Con{k, rest}:
      Programs.open(rest, B.Kept.open(kept, k))

# The best of some tries
# ----------------------

# the part of the steps for each one of the holes
def Steps.each(steps: U32, ks: List<&2, List<&2, Word(8n)>>) -> U32:
  U32.div(steps, U32.max(1, U32.from_nat(List.length(&2, List<&2, Word(8n)>, ks))))

# whole: the best one leaves no hole. more: there can be one more try
type Best is Type:
  Best{kept: B.Kept, cs: List<&2, Sl.Choice>, n: Nat, whole: Bool, more: Bool}

def Best.pick(better: Bool, kept: B.Kept, cs: List<&2, Sl.Choice>, n: Nat, old: List<&2, Sl.Choice>, m: Nat, +whole: Bool) -> Best:
  match better:
    case True{}:
      Best{kept, cs, n, whole, Bool.not(whole)}
    case False{}:
      Best{kept, old, m, better, True{}}

def Best.with(x: Asked, +ps: List<&2, List<&2, Word(8n)>>, old: List<&2, Sl.Choice>, +m: Nat) -> Best:
  match x:
    case Asked{kept, +cs, whole}:
      +n = List.length(&2, Sl.Choice, cs)
      Best.pick(Nat.is_lt(m, n), Programs.open(ps, kept), cs, n, old, m, whole)

# the proofs of the laws, when each program has a body. Else there is no other try
def Best.laws(x: Asked, ps: List<&2, List<&2, Word(8n)>>, laws: List<&2, List<&2, Word(8n)>>, steps: U32, old: List<&2, Sl.Choice>, m: Nat) -> Best:
  match x:
    case Asked{_, _, True{}}:
      Best.with(Holes.go(laws, x, steps), ps, old, m)
    case Asked{kept, _, False{}}:
      Best{Programs.open(ps, kept), old, m, False{}, False{}}

# at most n tries, each one with the next body of the first program. A try has steps for its programs, and as many for
# its laws
def Best.go(n: Nat, x: Best, +ps: List<&2, List<&2, Word(8n)>>, +laws: List<&2, List<&2, Word(8n)>>, +steps: U32, +skip: U32) -> Best:
  match n x:
    case 1n+p Best{kept, old, m, _, True{}}:
      Best.go(p,
        Best.laws(Programs.go(ps, Asked{kept, Nil{}, True{}}, laws, Steps.each(steps, ps), skip, 1), ps, laws, Steps.each(steps, laws), old, m),
        ps, laws, steps, U32.inc(skip))
    case _ x:
      x

# x: the try with programs that do nothing. It counts when it leaves no hole, or when there is no other body
def Best.over(x: Best, old: List<&2, Sl.Choice>, +m: Nat) -> Best:
  match x:
    case Best{kept, cs, n, +whole, _}:
      Best.pick(Bool.or(whole, Nat.is_eq(m, 0n)), kept, cs, n, old, m, whole)

# the last try of a late turn: a program that does nothing is a body too
def Best.late(late: Bool, x: Best, +ps: List<&2, List<&2, Word(8n)>>, +laws: List<&2, List<&2, Word(8n)>>, +steps: U32) -> Best:
  match late x:
    case True{} Best{kept, old, m, False{}, _}:
      Best.over(
        Best.laws(Programs.go(ps, Asked{kept, Nil{}, late}, laws, Steps.each(steps, ps), 0, 0), ps, laws, Steps.each(steps, laws), Nil{}, 0n),
        old, m)
    case _ x:
      x

# The proposer
# ------------

# one fill has all bodies of a try. When they leave a law open, the core says how much of it is right
def Fills.of(cs: List<&2, Sl.Choice>) -> List<&2, P.Proposal>:
  match cs:
    case Nil{}:
      cs
    case Con{_, _}:
      [P.Proposal.fill{cs, Nil{}}]

def Asked.end(x: Asked) -> B.Kept & List<&2, P.Proposal>:
  match x:
    case Asked{kept, cs, _}:
      (kept, Fills.of(cs))

def Best.end(x: Best) -> B.Kept & List<&2, P.Proposal>:
  match x:
    case Best{kept, cs, _, _, _}:
      (kept, Fills.of(cs))

# from this turn on a program that does nothing is tried too, after all others
def LATE() -> U32:
  7

# how many programs a turn tries
def Turn.tries(+turn: U32) -> U32:
  U32.min(8, U32.inc(U32.div(turn, 2)))

# late: there is one more try, of a program that does nothing
def Propose.programs(x: Parted, +steps: U32, tries: U32, late: Bool) -> B.Kept & List<&2, P.Proposal>:
  match x:
    case Parted{kept, +laws, +ps}:
      Best.end(Best.late(late, Best.go(U32.to_nat(tries), Best{kept, Nil{}, 0n, False{}, True{}}, ps, laws, steps, 0), ps, laws, steps))

def Propose.parted(x: Parted, steps: U32, +tries: U32, +late: Bool) -> B.Kept & List<&2, P.Proposal>:
  match x:
    case Parted{kept, +laws, Nil{}}:
      Asked.end(Holes.go(laws, Asked{kept, Nil{}, True{}}, Steps.each(steps, laws)))
    case Parted{_, _, Con{_, _}}:
      Propose.programs(x, U32.div(steps, U32.mul(2, U32.add(tries, Bool.pick(U32, late, 1, 0)))), tries, late)

# the steps of a turn
def Propose.steps(turn: U32) -> U32:
  U32.shln(1024, U32.to_nat(U32.min(turn, 10)))

# the value that the solver keeps, for the book ds
def Propose.make(ds: List<&2, Bk.Def>) -> B.Kept:
  B.Kept.of(ds)

# the value after one change of its book. ds: the book after the change
def Propose.edit(kept: B.Kept, c: Sl.Change, ds: List<&2, Bk.Def>) -> B.Kept:
  B.Kept.change(kept, c, ds)

# bodies for the holes ks, in the steps of this turn. When nothing changed since the last turn for the same law, the
# search goes on where it stopped
def Propose(kept: B.Kept, ks: List<&2, List<&2, Word(8n)>>, turn: U32) -> B.Kept & List<&2, P.Proposal>:
  +turn = turn
  Propose.parted(Parted.start(kept, List.reverse(&2, List<&2, Word(8n)>, ks)), Propose.steps(turn), Turn.tries(turn), U32.is_le(LATE(), turn))
