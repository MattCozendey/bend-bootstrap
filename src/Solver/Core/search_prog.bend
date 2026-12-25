import Base
import ./store.bend as S
import ./read.bend as R
import ./live.bend as L
import ./search_kit.bend as K
import ./search_goal.bend as G
import ./search.bend as Sr
import ./search_make.bend as M

# Search: a body for a program from its laws
# ==========================================
#
# The smallest programs first. Each move gives one hole a body, and then all cases of the laws are tried: a case that
# never holds ends this way, and a case that waits for a hole says which hole comes next. So a hole that no case reads
# is not filled before the others hold. Nothing here is trusted (search_kit.bend).

# Types
# -----

# t: the type of a hole under all the variables that it takes. marks: what is known of them, the first one first
# (Mark.of of search_make.bend). deep: it may be split
type Hole is Data:
  Hole{k: U32, t: U32, marks: List<&2, U32>, deep: Bool}

# the hole h was filled. ms: the moves that are still to try. n: how many terms there were before. open: the other
# holes that were open then. next: the name of the next hole then
type Frame is Data:
  Frame{h: Hole, g: G.Goal, ms: List<&2, M.Move>, n: U32, open: List<&2, Hole>, next: U32}

# what stays the same. k: the program, t: its type, i: its place in the book, base: the name of its first hole, calls:
# the defs that it may call, cs: the cases of its laws, all: more cases, for a program with no hole
type Want is Data:
  Want{k: U32, t: U32, i: U32, base: U32, calls: List<&2, U32>, cs: List<&2, M.Case>, all: List<&2, M.Case>}

# size: how many moves a program has now. skip: so many programs are given over, as they were found before. tries: the
# moves so far. bad: the programs that the core refused. on: the last hole gets its next move, or else the cases are
# tried
type Prog is Type:
  Prog{q: K.Q, open: List<&2, Hole>, fs: List<&2, Frame>, next: U32, size: U32, skip: U32, tries: U32, bad: U32, on: Bool}

# says: 0 the steps ended, 1 v is a body, 2 there is nothing more to try
type Found is Type:
  Found{x: Prog, uses: Array<U32>, says: U32, v: U32}

# Terms
# -----

def Q.used(q: K.Q) -> K.Q & U32:
  match q:
    case K.Q{S.St{rows, heads, mask, weak, +n, g, new, left, w}, m}:
      (K.Q{S.St{rows, heads, mask, weak, n, g, new, left, w}, m}, n)

def Q.back.ask(r: K.Q & U32) -> K.Q:
  (q, _) = r
  K.On(K.Q, K.Q.get(q, K.Reg.ask()), q => +ask =>
  K.Q.set(q, K.Reg.ask(), U32.inc(ask)))

# only the first n terms stay, and nothing that was known of them: a hole may have another body now
def Q.back(q: K.Q, n: U32) -> K.Q:
  match q:
    case K.Q{S.St{rows, heads, _, weak, _, g, new, left, w}, m}:
      Q.back.ask(K.Q.of(K.St.forget(S.World.mark(w), rows, heads, weak, n, g, new, left), m))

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
  Hole{0, 0, Nil{}, False{}}

def Hole.name(h: Hole) -> U32:
  match h:
    case Hole{k, _, _, _}:
      k

def Holes.get(hs: List<&2, Hole>, +k: U32) -> Hole:
  match hs:
    case Nil{}:
      Hole.none()
    case Con{Hole{+j, t, marks, deep}, rest}:
      Bool.pick(Hole, U32.is_eq(j, k), Hole{j, t, marks, deep}, Holes.get(rest, k))

def Holes.first(hs: List<&2, Hole>) -> Hole:
  match hs:
    case Nil{}:
      Hole.none()
    case Con{h, _}:
      h

def Holes.less(hs: List<&2, Hole>, +k: U32) -> List<&2, Hole>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{Hole{+j, +t, +marks, +deep}, +rest}:
      Bool.pick(List<&2, Hole>, U32.is_eq(j, k), rest, Con{Hole{j, t, marks, deep}, Holes.less(rest, k)})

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
    case Con{M.New{+t, +marks, +deep}, rest}:
      Holes.open(rest, Q.put(q, k, i, t, 0), U32.sub(k, 1), i, Con{Hole{k, t, List.reverse(&2, U32, marks), deep}, hs})

# The search
# ----------

def Want.place(w: Want) -> U32:
  match w:
    case Want{_, _, i, _, _, _, _}:
      i

# the steps for one case
def CASE() -> U32:
  2000

def U32.len(hs: List<&2, Hole>) -> U32:
  U32.from_nat(List.length(&2, Hole, hs))

# what comes next: 0 this way is over, 1 it is a program with no hole that holds, or else the hole that gets a body
def Next(q: K.Q, +w: Want, +open: List<&2, Hole>, +some: U32, +size: U32) -> K.Q & U32:
  match w:
    case Want{_, _, _, _, _, +cs, +all}:
      +more = U32.len(open)
      K.If(K.Q & U32, U32.is_lt(size, U32.add(some, more)), q,
        q => (q, 0),
        q => K.If(K.Q & U32, U32.is_zero(more), q,
          q => K.If(K.Q & U32, U32.is_lt(some, size), q,
            q => (q, 0),
            q => K.On(K.Q & U32, M.Cases.say(cs, q, CASE(), 0), q => +says =>
            K.If(K.Q & U32, U32.is_eq(says, 1), q,
              q => (q, 0),
              q => K.On(K.Q & U32, M.Cases.say(all, q, CASE(), 0), q => +says =>
              (q, Bool.pick(U32, U32.is_eq(says, 1), 0, 1)))))),
          q => K.On(K.Q & U32, M.Cases.say(cs, q, CASE(), 0), q => +says =>
          K.If(K.Q & U32, U32.is_eq(says, 1), q,
            q => (q, 0),
            q => +k = Hole.name(Holes.get(open, S.Ref.at(says)))
            (q, Bool.pick(U32, U32.is_zero(k), Hole.name(Holes.first(open)), k))))))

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

def Tried.of(q: K.Q, uses: Array<U32>, w: Want) -> Tried:
  match w:
    case Want{+k, +t, +i, +base, _, _, _}:
      K.Body(Tried, q, k, q => +b =>
      K.On(Tried, Flat(4096n, q, base, b, 0), q => +v =>
      Tried.on(Tried, Tried.is(K.Q.check(K.Q.forget(Q.put(q, k, i, t, 0)), v, t), uses, i, v), q => uses => +ok => +v =>
      Tried{Q.put(q, k, i, t, b), uses, ok, v})))

# the hole h with its moves on top of the others
def Prog.turn(q: K.Q, +w: Want, +h: Hole, +open: List<&2, Hole>, fs: List<&2, Frame>, +next: U32, size: U32, skip: U32, tries: U32, bad: U32) -> Prog:
  match w h:
    case Want{_, _, _, _, +calls, _, _} Hole{+k, +t, +marks, +deep}:
      M.Under.on(Prog, M.Goal.under(64n, q, G.Goal{Nil{}, t, Nil{}, 0}, marks, 0), q => +g =>
      K.On(Prog, Q.used(q), q => +n =>
      M.Moves.on(Prog, M.Moves.of(q, g, calls, deep), q => +ms =>
      Prog{q, open, Con{Frame{Hole{k, t, marks, deep}, g, ms, n, Holes.less(open, k), next}, fs}, next, size, skip, tries, bad, True{}})))

# a new start with programs of this size
def Prog.start(q: K.Q, w: Want, size: U32, skip: U32, tries: U32, bad: U32) -> Prog:
  match w:
    case Want{+k, t, _, +base, _, _, _}:
      Prog{q, [Hole{k, t, M.Marks.own(64n, 1), True{}}], Nil{}, base, size, skip, tries, bad, False{}}

# the move m for the hole of the frame
def Prog.move(q: K.Q, +w: Want, +h: Hole, +g: G.Goal, m: M.Move, +ms: List<&2, M.Move>, +n: U32, +rest: List<&2, Hole>, +fs: List<&2, Frame>, +next: U32, +size: U32, +skip: U32, +tries: U32, +bad: U32) -> Prog:
  match w h:
    case Want{+root, +rt, +i, _, _, _, _} Hole{+k, +t, +marks, +deep}:
      M.Made.on(Prog, M.Move.made(Q.back(Q.put(q, k, i, t, 0), n), m, g, root, rt, next), q => +b => +news => +next2 =>
      +fs: List<&2, Frame> = Con{Frame{Hole{k, t, marks, deep}, g, ms, n, rest, next}, fs}
      K.If(Prog, U32.is_zero(b), q,
        q => Prog{q, rest, fs, next, size, skip, U32.inc(tries), bad, True{}},
        q => Opened.on(Prog, Holes.open(news, Q.put(q, k, i, t, b), U32.sub(next2, 1), i, rest), q => +open =>
        Prog{q, open, fs, next2, size, skip, U32.inc(tries), bad, False{}})))

# the greatest size, and the most holes that a program under way has
def SIZE() -> U32:
  40

def HOLES() -> U32:
  448

# what one step gave: the search goes on, or it is over (says is as in Found), or a program holds
type Act is Type:
  Act.on{x: Prog}
  Act.end{x: Prog, says: U32}
  Act.try{x: Prog}

def Prog.step(x: Prog, +w: Want) -> Act:
  match x:
    # the next move of the last hole
    case Prog{q, _, Nil{}, _, +size, +skip, +tries, +bad, True{}}:
      K.If(Act, U32.is_le(SIZE(), size), q,
        q => Act.end{Prog{q, Nil{}, Nil{}, 0, size, skip, tries, bad, True{}}, 2},
        q => Act.on{Prog.start(q, w, U32.inc(size), skip, tries, bad)})
    case Prog{q, _, Con{Frame{h, g, Con{m, ms}, n, rest, next}, fs}, _, size, skip, tries, bad, True{}}:
      Act.on{Prog.move(q, w, h, g, m, ms, n, rest, fs, next, size, skip, tries, bad)}
    case Prog{q, _, Con{Frame{Hole{k, t, _, _}, _, Nil{}, _, _, next}, fs}, _, size, skip, tries, bad, True{}}:
      Act.on{Prog{Q.put(q, k, Want.place(w), t, 0), Nil{}, fs, next, size, skip, tries, bad, True{}}}
    # the cases
    case Prog{q, +open, +fs, +next, +size, +skip, +tries, +bad, False{}}:
      K.On(Act, Next(K.Q.tick(q), w, open, U32.from_nat(List.length(&2, Frame, fs)), size), q => +to =>
      K.On(Act, K.Q.left(q), q => +left =>
      K.If(Act, U32.is_zero(left), q,
        q => Act.end{Prog{q, open, fs, next, size, skip, tries, bad, False{}}, 0},
        q => K.If(Act, U32.is_zero(to), q,
          q => Act.on{Prog{q, open, fs, next, size, skip, tries, bad, True{}}},
          q => K.If(Act, U32.is_lt(1, to), q,
            q => Act.on{Prog.turn(q, w, Holes.get(open, to), open, fs, next, size, skip, tries, bad)},
            q => K.If(Act, U32.is_lt(0, skip), q,
              q => Act.on{Prog{q, open, fs, next, size, U32.sub(skip, 1), tries, bad, True{}}},
              q => Act.try{Prog{q, open, fs, next, size, skip, tries, bad, True{}}}))))))

type Round is Type:
  Round.on{a: Act, uses: Array<U32>}
  Round.end{x: Found}

def Round.tried(ok: Bool, x: Prog, uses: Array<U32>, v: U32) -> Round:
  match ok x:
    case True{} x:
      Round.end{Found{x, uses, 1, v}}
    case False{} Prog{q, open, fs, next, size, skip, tries, bad, on}:
      Round.on{Act.on{Prog{q, open, fs, next, size, skip, tries, U32.inc(bad), on}}, uses}

def Round.try(x: Tried, open: List<&2, Hole>, fs: List<&2, Frame>, next: U32, size: U32, skip: U32, tries: U32, bad: U32, on: Bool) -> Round:
  match x:
    case Tried{q, uses, ok, v}:
      Round.tried(U32.is_eq(ok, 1), Prog{q, open, fs, next, size, skip, tries, bad, on}, uses, v)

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
    case 1n+p Round.on{Act.try{Prog{q, open, fs, next, size, skip, tries, bad, on}}, uses}:
      Round.go(p, Round.try(Tried.of(q, uses, w), open, fs, next, size, skip, tries, bad, on), w)

# What is asked
# -------------

# the cases of all laws, at most most for each
def Laws.cases(ks: List<&2, U32>, q: K.Q, +most: U32, +nat: U32, +cs: List<&2, M.Case>) -> M.Cases:
  match ks:
    case Nil{}:
      M.Cases{q, cs}
    case Con{k, +rest}:
      K.Type.of(M.Cases, q, k, q => +t =>
      M.Cases.on(M.Cases, M.Cases.of(Nat.mul(3n, U32.to_nat(most)), q, t, 0, most, nat, Nil{}), q => +cs2 =>
      Laws.cases(rest, q, most, nat, List.append(&2, M.Case, List.reverse(&2, M.Case, cs2), cs))))

# a body for the def k of the place i and the type t, from its laws. base: names from here on have no def
def Prog.of(q: K.Q, uses: Array<U32>, +k: U32, +i: U32, +t: U32, +base: U32, +laws: List<&2, U32>, +calls: List<&2, U32>, +nat: U32, +skip: U32) -> Found:
  M.Cases.on(Found, Laws.cases(laws, Q.put(q, k, i, t, 0), 8, nat, Nil{}), q => +cs =>
  M.Cases.on(Found, Laws.cases(laws, q, 60, nat, Nil{}), q => +all =>
  +w: Want = Want{k, t, i, base, calls, cs, all}
  Round.go(4194304n, Round.on{Act.on{Prog.start(q, w, 1, skip, 0, 0)}, uses}, w)))
