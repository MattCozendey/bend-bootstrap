import Base
import ./store.bend as S
import ./read.bend as R
import ./live.bend as L
import ./search_kit.bend as K
import ./search_goal.bend as G
import ./search_run.bend as Sr
import ./search_make.bend as M
import ../../Shared/ctrl.bend as Ct

# Search: a body for a program from its laws
# ==========================================
#
# The smallest programs first. Each move gives one hole a body, and then all cases of the laws are tried: a case that
# never holds ends this way, and a case that waits for a hole says which hole comes next. So a hole that no case reads
# is not filled before the others hold. Nothing here is trusted (search_kit.bend).

# Types
# -----

# t: the type of a hole under all the variables that it takes. marks: what is known of them, the first one first
# (Mark.of of search_make.bend). call: as in New there; without one it may not be split
type Hole is Data:
  Hole{k: U32, t: U32, marks: List<&2, U32>, call: U32}

# the hole h was filled. ms: the moves that are still to try. n: how many terms there were before. open: the other
# holes that were open then. next: the name of the next hole then. ws: the cases then. free: 0 when a law gave its
# only move, or else 1
type Frame is Data:
  Frame{h: Hole, g: G.Goal, ms: List<&2, M.Move>, n: U32, open: List<&2, Hole>, next: U32, ws: List<&2, M.Due>, free: U32}

# what stays the same. k: the program, t: its type, i: its place in the book, base: the name of its first hole, calls:
# the defs that it may call, laws: its laws, cs: the cases of these, all: more cases, for a program with no hole
type Want is Data:
  Want{k: U32, t: U32, i: U32, base: U32, calls: List<&2, U32>, laws: List<&2, U32>, cs: List<&2, M.Due>, all: List<&2, M.Due>}

# size: how many moves a program has now. skip: so many programs are given over, as they were found before. tries: the
# moves so far. ws: the cases that are not decided. bad: the programs that the core refused. on: the last hole gets its next move, or else the cases are
# tried
type Prog is Type:
  Prog{q: K.Q, open: List<&2, Hole>, fs: List<&2, Frame>, next: U32, size: U32, skip: U32, tries: U32, bad: U32, ws: List<&2, M.Due>, on: Bool}

# says: 0 the steps ended, 1 v is a body, 2 there is nothing more to try
type Found is Type:
  Found{x: Prog, uses: Array<U32>, says: U32, v: U32}

# Terms
# -----

# the def k gets the type t and the body v
def Q.put(q: K.Q, k: U32, i: U32, t: U32, v: U32) -> K.Q:
  match q:
    case K.Q{s, m}:
      K.Q{R.Def.store(s, k, S.Def{i, t, v, 0}), m}

# f on ys, and the body of a hole f comes in its place
def Beta(ys: List<&2, U32>, +us: List<&2, U32>, q: K.Q, +f: U32) -> K.Q & U32:
  match ys us:
    case Con{+y, +rest} Con{+u, +more}:
      K.If(K.Q & U32, S.Ref.is(f, S.K.LAM()), q,
        q => K.Row(K.Q & U32, q, f, q => _ => +b => _ => _ =>
        K.On(K.Q & U32, K.Q.inst(q, b, Con{y, Nil{}}), q => +r =>
        Beta(rest, more, q, r))),
        q => K.On(K.Q & U32, K.Q.app(q, u, f, y), q => +r =>
        Beta(rest, more, q, r)))
    case _ _:
      (q, f)

# a call taken apart: the arguments, the first one first, and their quantities
type Call is Type:
  Call{q: K.Q, f: U32, ys: List<&2, U32>, us: List<&2, U32>}

def Call.on(-R: Type, x: Call, k: K.Q -> U32 -> List<&2, U32> -> List<&2, U32> -> R) -> R:
  match x:
    case Call{q, f, ys, us}:
      k(q, f, ys, us)

def Call.of(n: Nat, q: K.Q, +t: U32, +ys: List<&2, U32>, +us: List<&2, U32>) -> Call:
  match n:
    case 0n:
      Call{q, t, ys, us}
    case 1n++p:
      K.If(Call, K.is_call(t), q,
        q => K.Row(Call, q, t, q => +u => +f => +x => _ =>
        Call.of(p, q, f, Con{x, ys}, Con{u, us})),
        q => Call{q, t, ys, us})

# t with the bodies of the holes, whose names begin at base. l: the level of the next variable
def Flat(n: Nat, q: K.Q, +base: U32, +t: U32, +l: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.If(K.Q & U32, Bool.or(K.is_call(t), S.Ref.is(t, S.K.REF())), q,
        q => Call.on(K.Q & U32, Call.of(64n, q, t, Nil{}, Nil{}), q => +f => +ys => +us =>
        K.If(K.Q & U32, Bool.and(S.Ref.is(f, S.K.REF()), U32.is_le(base, S.Ref.at(f))), q,
          q => K.Body(K.Q & U32, q, S.Ref.at(f), q => +b =>
          K.On(K.Q & U32, Beta(ys, us, q, b), q => +r =>
          Flat(p, q, base, r, l))),
          q => K.If(K.Q & U32, S.Ref.is(t, S.K.REF()), q,
            q => (q, t),
            q => K.Row(K.Q & U32, q, t, q => +u => +g => +x => _ =>
            K.On(K.Q & U32, Flat(p, q, base, g, l), q => +g2 =>
            K.On(K.Q & U32, Flat(p, q, base, x, l), q => +x2 =>
            K.Q.app(q, u, g2, x2))))))),
        q => K.If(K.Q & U32, S.Ref.is(t, S.K.LAM()), q,
          q => K.Row(K.Q & U32, q, t, q => +u => +f => _ => _ =>
          +y = S.Ref.free(l)
          K.On(K.Q & U32, K.Q.inst(q, f, Con{y, Nil{}}), q => +b =>
          K.On(K.Q & U32, Flat(p, q, base, b, U32.inc(l)), q => +r =>
          K.Q.abst(q, u, r, y)))),
          q => K.If(K.Q & U32, S.Ref.is(t, S.K.PRJ()), q,
            q => K.Row(K.Q & U32, q, t, q => _ => +f => _ => _ =>
            K.On(K.Q & U32, Flat(p, q, base, f, l), q => +r =>
            K.Q.prj(q, r))),
            q => K.If(K.Q & U32, S.Ref.is(t, S.K.MAT()), q,
              q => K.Row(K.Q & U32, q, t, q => _ => +k => +f => +g =>
              K.On(K.Q & U32, Flat(p, q, base, f, l), q => +f2 =>
              K.On(K.Q & U32, Flat(p, q, base, g, l), q => +g2 =>
              K.Q.mat(q, k, f2, g2)))),
              q => K.If(K.Q & U32, S.Ref.is(t, S.K.TUP()), q,
                q => K.Row(K.Q & U32, q, t, q => +u => +a => +b => _ =>
                K.On(K.Q & U32, Flat(p, q, base, a, l), q => +a2 =>
                K.On(K.Q & U32, Flat(p, q, base, b, l), q => +b2 =>
                K.Q.tup(q, u, a2, b2)))),
                q => K.If(K.Q & U32, S.Ref.is(t, S.K.SUC()), q,
                  q => K.Row(K.Q & U32, q, t, q => _ => +k => +x => _ =>
                  K.On(K.Q & U32, Flat(p, q, base, x, l), q => +y =>
                  K.Q.suc(q, k, y))),
                  q => (q, t)))))))

# Holes
# -----

def Hole.none() -> Hole:
  Hole{0, 0, Nil{}, 0}

def Hole.name(h: Hole) -> U32:
  match h:
    case Hole{k, _, _, _}:
      k

def Holes.get.go(hs: List<&2, Hole>, eq: Bool, h: Hole, +k: U32) -> Hole:
  match hs eq:
    case _ True{}: h
    case Nil{} False{}: Hole.none()
    case Con{Hole{+j, t, marks, call}, rest} False{}: Holes.get.go(rest, U32.is_eq(j, k), Hole{j, t, marks, call}, k)

def Holes.get(hs: List<&2, Hole>, +k: U32) -> Hole:
  Holes.get.go(hs, False{}, Hole.none(), k)

def Holes.first(hs: List<&2, Hole>) -> Hole:
  match hs:
    case Nil{}:
      Hole.none()
    case Con{h, _}:
      h

def Holes.less.go(hs: List<&2, Hole>, eq: Bool, h: Hole, +k: U32) -> List<&2, Hole>:
  match hs eq:
    case _ True{}: hs
    case Nil{} False{}: Con{h, Nil{}}
    case Con{Hole{+j, t, marks, call}, rest} False{}: Con{h, Holes.less.go(rest, U32.is_eq(j, k), Hole{j, t, marks, call}, k)}

def Holes.less(hs: List<&2, Hole>, +k: U32) -> List<&2, Hole>:
  match hs:
    case Nil{}: Nil{}
    case Con{Hole{+j, t, marks, call}, rest}: Holes.less.go(rest, U32.is_eq(j, k), Hole{j, t, marks, call}, k)

# the new holes, which have the names from k down; they have no body yet
type Opened is Type:
  Opened{q: K.Q, hs: List<&2, Hole>}

def Opened.on(-R: Type, x: Opened, k: K.Q -> List<&2, Hole> -> R) -> R:
  match x:
    case Opened{q, hs}:
      k(q, hs)

def Holes.open(ns: List<&2, M.New>, q: K.Q, +k: U32, +i: U32, +hs: List<&2, Hole>) -> Opened:
  match ns:
    case Nil{}:
      Opened{q, hs}
    case Con{M.New{+t, +marks, +call}, rest}:
      Holes.open(rest, Q.put(q, k, i, t, 0), U32.sub(k, 1), i, Con{Hole{k, t, List.reverse(&2, U32, marks), call}, hs})

# The search
# ----------

def Want.place(w: Want) -> U32:
  match w:
    case Want{_, _, i, _, _, _, _, _}:
      i

# the steps for one case
def CASE() -> U32:
  2000

# how many of the holes take a move for sure: a law may give the others
def Holes.cost(hs: List<&2, Hole>) -> U32:
  match hs:
    case Nil{}:
      0
    case Con{Hole{_, _, _, call}, rest}:
      U32.add(Bool.pick(U32, U32.is_zero(call), 1, 0), Holes.cost(rest))

# what comes next: 0 this way is over, 1 it is a program with no hole that holds, or else the hole that gets a body. ws:
# the cases that are not decided
type Next is Type:
  Next{q: K.Q, to: U32, ws: List<&2, M.Due>}

def Next.on(-R: Type, x: Next, k: K.Q -> U32 -> List<&2, M.Due> -> R) -> R:
  match x:
    case Next{q, to, ws}:
      k(q, to, ws)

def Dues.first.go(ws: List<&2, M.Due>, ok: Bool, h: U32) -> U32:
  match ws ok:
    case _ True{}: h
    case Nil{} False{}: 0
    case Con{M.Due{_, _, +h2}, rest} False{}: Dues.first.go(rest, U32.is_lt(2, h2), h2)

# the hole that the first case that waits for one waits for
def Dues.first(ws: List<&2, M.Due>) -> U32:
  Dues.first.go(ws, False{}, 0)

def Holes.cost.if(z: Bool, open: List<&2, Hole>) -> U32:
  match z:
    case True{}: 0
    case False{}: Holes.cost(open)

# k: the hole that got a body last, or 0 at the start
def Next.of(q: K.Q, +w: Want, +open: List<&2, Hole>, +ws: List<&2, M.Due>, +some: U32, +size: U32, +k: U32) -> Next:
  match w:
    case Want{_, _, _, _, _, _, _, +all}:
      +more = Holes.cost.if(U32.is_zero(k), open)
      +none = List.is_empty(&2, Hole, open)
      K.If(Next, Bool.or(U32.is_lt(size, U32.add(some, more)), Bool.and(none, U32.is_lt(some, size))), q,
        q => Next{q, 0, Nil{}},
        q => M.Dues.on(Next, M.Cases.say(ws, q, CASE(), k), q => +ok => +ws =>
        K.If(Next, Bool.not(ok), q,
          q => Next{q, 0, Nil{}},
          q => K.If(Next, none, q,
            q => M.Dues.on(Next, M.Cases.say(all, K.Q.set(q, K.Reg.count(), 0), CASE(), k), q => +ok => _ =>
            K.On(Next, K.Q.get(q, K.Reg.count()), q => +held =>
            q = Bool.pick(K.Q -> K.Q, ok, q => K.Q.set(q, K.Reg.held(), held), q => q)(q)
            Next{q, Bool.pick(U32, ok, 1, 0), ws})),
            q => +h = Hole.name(Holes.get(open, Dues.first(ws)))
            Next{q, Bool.pick(U32, U32.is_zero(h), Hole.name(Holes.first(open)), h), ws}))))

# a program that holds, with the check of the core
type Tried is Type:
  Tried{q: K.Q, uses: Array<U32>, ok: U32, v: U32}

def Tried.on(-R: Type, x: Tried, k: K.Q -> Array<U32> -> U32 -> U32 -> R) -> R:
  match x:
    case Tried{q, uses, ok, v}:
      k(q, uses, ok, v)

def Tried.live(r: L.Lived, m: Array<U32>, v: U32) -> Tried:
  match r:
    case L.Lived{s, uses, ok}:
      Tried{K.Q{s, m}, uses, Bool.pick(U32, ok, 1, 0), v}

def Tried.typed(q: K.Q, ok: Bool, uses: Array<U32>, i: U32, +v: U32) -> Tried:
  match q ok:
    case q False{}:
      Tried{q, uses, 0, v}
    case K.Q{s, m} True{}:
      Tried.live(L.Live.of(s, uses, i, v), m, v)

def Tried.is(r: K.Q & U32, uses: Array<U32>, i: U32, v: U32) -> Tried:
  (q, ok) = r
  Tried.typed(q, U32.is_eq(ok, 1), uses, i, v)

# What the arms of a body end in: 0 it has no arm, 1 different things, or one that is made of the arguments, 2 a call of
# the program itself, 3 and more an argument, and the number of a term, which has its kind above 24 bits, is this constant
def Leaf.both(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, Bool.or(U32.is_eq(a, b), U32.is_zero(b)), a,
    Bool.pick(U32, Bool.or(U32.is_zero(a), Bool.and(U32.is_eq(a, 2), U32.is_le(16777216, b))), b,
      Bool.pick(U32, Bool.and(U32.is_eq(b, 2), U32.is_le(16777216, a)), a, 1)))

# d: how many binders t is under, from the arguments of the program on, whose number is self
def Leaf(n: Nat, q: K.Q, +t: U32, +d: U32, +self: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 1)
    case 1n++p:
      K.If(K.Q & U32, S.Ref.is(t, S.K.EFQ()), q,
        q => (q, 0),
        q => K.If(K.Q & U32, S.Ref.is(t, S.K.MAT()), q,
          q => K.Row(K.Q & U32, q, t, q => _ => _ => +f => +g =>
          K.On(K.Q & U32, Leaf(p, q, f, d, self), q => +a =>
          K.On(K.Q & U32, Leaf(p, q, g, d, self), q => +b =>
          (q, Leaf.both(a, b))))),
          q => K.If(K.Q & U32, S.Ref.is(t, S.K.PRJ()), q,
            q => K.Row(K.Q & U32, q, t, q => _ => +f => _ => _ =>
            Leaf(p, q, f, d, self)),
            q => K.If(K.Q & U32, S.Ref.is(t, S.K.LAM()), q,
              q => K.Row(K.Q & U32, q, t, q => _ => +f => _ => _ =>
              Leaf(p, q, f, U32.inc(d), self)),
              q => K.If(K.Q & U32, S.Ref.is(t, S.K.VAR()), q,
                q => (q, Bool.pick(U32, U32.is_le(d, S.Ref.at(t)), U32.add(3, U32.sub(S.Ref.at(t), d)), 1)),
                q => K.If(K.Q & U32, K.is_call(t), q,
                  q => Call.on(K.Q & U32, Call.of(64n, q, t, Nil{}, Nil{}), q => +f => _ => _ =>
                  K.If(K.Q & U32, U32.is_eq(f, S.Ref.ref(self)), q,
                    q => (q, 2),
                    q => K.If(K.Q & U32, Bool.or(S.Ref.is(f, S.K.PRJ()), S.Ref.is(f, S.K.MAT())), q,
                      q => Leaf(p, q, f, d, self),
                      q => (q, Bool.pick(U32, S.Ref.is_closed(t), t, 1))))),
                  q => (q, Bool.pick(U32, S.Ref.is_closed(t), t, 1))))))))

# whether the body v of the type t does nothing: all its arms end in one constant, or in one of its arguments. under: it
# has one. It fits nearly each type and often holds small laws, so it comes first, and says nothing
def Idle(n: Nat, q: K.Q, +t: U32, +v: U32, +under: U32, +self: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.If(K.Q & U32, Bool.and(S.Ref.is(t, S.K.ALL()), S.Ref.is(v, S.K.LAM())), q,
        q => K.Row(K.Q & U32, q, v, q => _ => +f => _ => _ =>
        K.Row(K.Q & U32, q, t, q => _ => _ => +b => _ =>
        Idle(p, q, b, f, 1, self))),
        q => K.If(K.Q & U32, Bool.or(S.Ref.is(t, S.K.ALL()), U32.is_zero(under)), q,
          q => (q, 0),
          q => K.On(K.Q & U32, Leaf(4096n, q, v, 0, self), q => +x =>
          (q, Bool.pick(U32, U32.is_lt(2, x), 1, 0)))))

# ok: 0 the core refuses it, 1 a body, 2 a body that does nothing, when these are passed over
def Tried.of(q: K.Q, uses: Array<U32>, w: Want) -> Tried:
  match w:
    case Want{+k, +t, +i, +base, _, _, _, _}:
      K.Body(Tried, q, k, q => +b =>
      K.On(Tried, Flat(4096n, q, base, b, 0), q => +v =>
      Tried.on(Tried, Tried.is(K.Q.check(K.Q.forget(Q.put(q, k, i, t, 0)), v, t), uses, i, v), q => uses => +ok => +v =>
      K.On(Tried, Idle(64n, q, t, v, 0, k), q => +idle =>
      K.On(Tried, K.Q.get(q, K.Reg.busy()), q => +busy =>
      Tried{Q.put(q, k, i, t, b), uses, Bool.pick(U32, U32.is_eq(3, U32.add(ok, U32.add(idle, busy))), 2, ok), v})))))

def Moves.free(ms: List<&2, M.Move>) -> U32:
  match ms:
    case Con{M.Move.law{_, _}, _}:
      0
    case _:
      1

# the hole h with its moves on top of the others
def Prog.turn(q: K.Q, +w: Want, +h: Hole, +open: List<&2, Hole>, +fs: List<&2, Frame>, +next: U32, size: U32, skip: U32, tries: U32, bad: U32, +ws: List<&2, M.Due>) -> Prog:
  match w h:
    case Want{+root, _, _, _, +calls, +laws, _, _} Hole{+k, +t, +marks, +call}:
      M.Under.on(Prog, M.Goal.hole(q, t, marks, call), q => +g =>
      K.On(Prog, K.Q.used(q), q => +n =>
      M.Moves.on(Prog, M.Moves.of(q, g, calls, laws, Bool.or(List.is_empty(&2, Frame, fs), Bool.not(U32.is_zero(call))), root), q => +ms =>
      Prog{q, open, Con{Frame{Hole{k, t, marks, call}, g, ms, n, Holes.less(open, k), next, ws, Moves.free(ms)}, fs}, next, size, skip, tries, bad, ws, True{}})))

# a new start with programs of this size
def Prog.start(q: K.Q, w: Want, size: U32, skip: U32, tries: U32, bad: U32) -> Prog:
  match w:
    case Want{+k, t, _, +base, _, _, +cs, _}:
      Prog{q, [Hole{k, t, M.Marks.own(64n, 1), 0}], Nil{}, base, size, skip, tries, bad, cs, False{}}

# the move m for the hole of the frame
def Prog.move(q: K.Q, +w: Want, +h: Hole, +g: G.Goal, m: M.Move, +ms: List<&2, M.Move>, +n: U32, +rest: List<&2, Hole>, +fs: List<&2, Frame>, +next: U32, +size: U32, +skip: U32, +tries: U32, +bad: U32, +ws: List<&2, M.Due>, +free: U32) -> Prog:
  match w h:
    case Want{+root, +rt, +i, _, _, _, _, _} Hole{+k, +t, +marks, +call}:
      M.Made.on(Prog, M.Move.made(K.Q.back(Q.put(q, k, i, t, 0), n), m, g, root, rt, next), q => +b => +news => +next2 =>
      +fs: List<&2, Frame> = Con{Frame{Hole{k, t, marks, call}, g, ms, n, rest, next, ws, free}, fs}
      K.If(Prog, U32.is_zero(b), q,
        q => Prog{q, rest, fs, next, size, skip, U32.inc(tries), bad, ws, True{}},
        q => Opened.on(Prog, Holes.open(news, Q.put(q, k, i, t, b), U32.sub(next2, 1), i, rest), q => +open =>
        Prog{q, open, fs, next2, size, skip, U32.inc(tries), bad, ws, False{}})))

# the greatest size
def SIZE() -> U32:
  40

# what one step gave: the search goes on, or it is over (says is as in Found), or a program holds
type Act is Type:
  Act.on{x: Prog}
  Act.end{x: Prog, says: U32}
  Act.try{x: Prog}

# how many moves there were a choice for
def Frames.cost(fs: List<&2, Frame>) -> U32:
  match fs:
    case Nil{}:
      0
    case Con{Frame{_, _, _, _, _, _, _, free}, rest}:
      U32.add(free, Frames.cost(rest))

# the hole that was filled last
def Frames.hole(fs: List<&2, Frame>) -> U32:
  match fs:
    case Con{Frame{h, _, _, _, _, _, _, _}, _}:
      Hole.name(h)
    case _:
      0

def Prog.step(x: Prog, +w: Want) -> Act:
  match x:
    # the next move of the last hole
    case Prog{q, _, Nil{}, _, +size, +skip, +tries, +bad, +ws, True{}}:
      K.If(Act, U32.is_le(SIZE(), size), q,
        q => Act.end{Prog{q, Nil{}, Nil{}, 0, size, skip, tries, bad, ws, True{}}, 2},
        q => Act.on{Prog.start(q, w, U32.inc(size), skip, tries, bad)})
    case Prog{q, _, Con{Frame{h, g, Con{m, ms}, n, rest, next, ws, free}, fs}, _, size, skip, tries, bad, _, True{}}:
      Act.on{Prog.move(q, w, h, g, m, ms, n, rest, fs, next, size, skip, tries, bad, ws, free)}
    case Prog{q, _, Con{Frame{Hole{k, t, _, _}, _, Nil{}, _, _, next, _, _}, fs}, _, size, skip, tries, bad, ws, True{}}:
      Act.on{Prog{Q.put(q, k, Want.place(w), t, 0), Nil{}, fs, next, size, skip, tries, bad, ws, True{}}}
    # the cases
    case Prog{q, +open, +fs, +next, +size, +skip, +tries, +bad, +ws, False{}}:
      Next.on(Act, Next.of(K.Q.tick(q), w, open, ws, Frames.cost(fs), size, Frames.hole(fs)), q => +to => +ws =>
      K.On(Act, K.Q.left(q), q => +left =>
      K.If(Act, U32.is_zero(left), q,
        q => Act.end{Prog{q, open, fs, next, size, skip, tries, bad, ws, False{}}, 0},
        q => K.If(Act, U32.is_zero(to), q,
          q => Act.on{Prog{q, open, fs, next, size, skip, tries, bad, ws, True{}}},
          q => K.If(Act, U32.is_lt(1, to), q,
            q => Act.on{Prog.turn(q, w, Holes.get(open, to), open, fs, next, size, skip, tries, bad, ws)},
            q => Act.try{Prog{q, open, fs, next, size, skip, tries, bad, ws, True{}}})))))

type Round is Type:
  Round.on{a: Act, uses: Array<U32>}
  Round.end{x: Found}

# ok: it is a body, last: no more are given over, idle: it is passed over
def Round.tried(ok: Bool, last: Bool, idle: Bool, x: Prog, uses: Array<U32>, v: U32) -> Round:
  match ok last idle x:
    case True{} True{} _ x:
      Round.end{Found{x, uses, 1, v}}
    case True{} False{} _ Prog{q, open, fs, next, size, skip, tries, bad, ws, on}:
      Round.on{Act.on{Prog{q, open, fs, next, size, U32.sub(skip, 1), tries, bad, ws, on}}, uses}
    case False{} _ True{} x:
      Round.on{Act.on{x}, uses}
    case False{} _ False{} Prog{q, open, fs, next, size, skip, tries, bad, ws, on}:
      Round.on{Act.on{Prog{q, open, fs, next, size, skip, tries, U32.inc(bad), ws, on}}, uses}

def Round.try(x: Tried, open: List<&2, Hole>, fs: List<&2, Frame>, next: U32, size: U32, +skip: U32, tries: U32, bad: U32, ws: List<&2, M.Due>, on: Bool) -> Round:
  match x:
    case Tried{q, uses, +ok, v}:
      Round.tried(U32.is_eq(ok, 1), U32.is_zero(skip), U32.is_eq(ok, 2), Prog{q, open, fs, next, size, skip, tries, bad, ws, on}, uses, v)

def Round.go(n: Nat, x: Round, +w: Want) -> Found:
  match n x:
    case _ Round.end{x}:
      x
    case _ Round.on{Act.end{x, says}, uses}:
      Found{x, uses, says, 0}
    case 0n Round.on{Act.on{x}, uses}:
      Found{x, uses, 0, 0}
    case 0n Round.on{Act.try{x}, uses}:
      Found{x, uses, 0, 0}
    case 1n+p Round.on{Act.on{x}, uses}:
      Round.go(p, Round.on{Prog.step(x, w), uses}, w)
    case 1n+p Round.on{Act.try{Prog{q, open, fs, next, size, skip, tries, bad, ws, on}}, uses}:
      Round.go(p, Round.try(Tried.of(q, uses, w), open, fs, next, size, skip, tries, bad, ws, on), w)

# What is asked
# -------------

# the cases of all laws, at most most for each. low: no more when so few steps are left
def Laws.cases(ks: List<&2, U32>, q: K.Q, +most: U32, +low: U32, +nat: U32, +cs: List<&2, M.Case>) -> M.Cases:
  match ks:
    case Nil{}:
      M.Cases{q, cs}
    case Con{k, +rest}:
      K.On(M.Cases, K.Q.left(q), q => +left =>
      K.If(M.Cases, U32.is_lt(left, low), q,
        q => M.Cases{q, cs},
        q => K.Type.of(M.Cases, q, k, q => +t =>
        M.Cases.on(M.Cases, M.Cases.of(Nat.mul(3n, U32.to_nat(most)), q, t, 0, most, nat, Nil{}), q => +cs2 =>
        Laws.cases(rest, q, most, low, nat, List.append(&2, M.Case, List.reverse(&2, M.Case, cs2), cs))))))

# how many cases each of n laws has
def Laws.most(+n: U32, most: U32, all: U32) -> U32:
  U32.max(2, U32.min(most, U32.div(all, U32.max(1, n))))

# a body for the def k of the place i and the type t, from its laws. base: names from here on have no def
def Prog.of(q: K.Q, uses: Array<U32>, +k: U32, +i: U32, +t: U32, +base: U32, +laws: List<&2, U32>, +calls: List<&2, U32>, +nat: U32, +skip: U32) -> Found:
  K.On(Found, K.Q.left(q), q => +left =>
  +n = U32.from_nat(List.length(&2, U32, laws))
  M.Cases.on(Found, Laws.cases(laws, Q.put(q, k, i, t, 0), Laws.most(n, 8, 64), U32.mul(U32.shrn(left, 2n), 3), nat, Nil{}), q => +cs =>
  M.Cases.on(Found, Laws.cases(laws, q, Laws.most(n, 60, 400), U32.shrn(left, 1n), nat, Nil{}), q => +all =>
  +w: Want = Want{k, t, i, base, calls, laws, M.Dues.of(cs), M.Dues.of(all)}
  Round.go(4194304n, Round.on{Act.on{Prog.start(q, w, 0, skip, 0, 0)}, uses}, w))))
