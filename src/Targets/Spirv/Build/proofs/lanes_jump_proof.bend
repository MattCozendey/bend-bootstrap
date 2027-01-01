# At each jump the lanes still do what the program does: the proof of Jump.law
# ============================================================================
#
# All is taken apart at the task of the jump, this task goes on by itself (lanes_jump_fine.bend, lanes_jump_late.bend), and is put back (lanes_jump_lists.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ./lanes_state.bend as T
import ../../../../Compiler/Select/proofs/lanes_calls.bend as C
import ./lanes_tasks.bend as Tk
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_blank.bend as Bl
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_waits.bend as Tw
import ./lanes_tasks_gets.bend as Tg
import ./lanes_far.bend as Fr
import ./lanes_wrong.bend as Wr
import ./lanes_all.bend as S
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as P
import ./lanes_all_more.bend as M
import ./lanes_offer_real.bend as Of
import ./lanes_small.bend as Sm
import ../../../../Compiler/Select/proofs/walk_fast.bend as Wf
import ./lanes_live.bend as V
import ./lanes_now.bend as N
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_lists.bend as Li
import ./lanes_jump_fine.bend as Fi
import ./lanes_jump_late.bend as Lt
import ./lanes_jump_held.bend as H
import ./lanes_jump_pass.bend as Pa
import ./lanes_there_gives.bend as Gv

# All, apart at one task
# ----------------------

def Ok(+bs: T.Blocks(), +s: Fl.Step, +t: T.Task) -> Type:
  T.Task.fine(bs, s, t) & Of.Task.real(bs, s, t)

def Oks(+bs: T.Blocks(), +s: Fl.Step, +ts: P.Ts()) -> Type:
  T.Tasks.fine(ts, bs, s) & N.Owns.real(ts, bs, s)

# the checkpoint
def Back(+bs: T.Blocks(), +s: Fl.Step, +ck: Maybe<&2, Ss.Call>) -> Type:
  T.Check.comes(bs, s, ck) & Of.Check.real(bs, s, ck)

# the tasks around it, the values and the checkpoint
def Rest(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>) -> Type:
  Oks(bs, s, xs) & Oks(bs, s, ys) & T.Said.fine(ss, bs) & Back(bs, s, ck)

def oks.con(+x: T.Task, +rest: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, a: Ok(bs, s, x), b: Oks(bs, s, rest)) -> Oks(bs, s, Con{x, rest}):
  (a1, a2) = a
  (b1, b2) = b
  ((a1, b1), (a2, b2))

def oks.un.if(+x: T.Task, +rest: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, a: T.Task.fine(bs, s, x), b: T.Tasks.fine(rest, bs, s), r: Gc.And(Of.Task.real(bs, s, x), N.Owns.real(rest, bs, s))) -> Ok(bs, s, x) & Oks(bs, s, rest):
  (r1, r2) = r
  ((a, r1), (b, r2))

def oks.un(+x: T.Task, +rest: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, h: Oks(bs, s, Con{x, rest})) -> Ok(bs, s, x) & Oks(bs, s, rest):
  ((a, b), r) = h
  oks.un.if(x, rest, bs, s, a, b, r)

def Split(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +t: T.Task, +ys: P.Ts()) -> Type:
  Oks(bs, s, xs) & Ok(bs, s, t) & Oks(bs, s, ys)

def split.nil(+t: T.Task, +ys: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, h: Ok(bs, s, t) & Oks(bs, s, ys)) -> Split(bs, s, Nil{}, t, ys):
  (a, b) = h
  ((Unit{}, Unit{}), (a, b))

def split.more(+x: T.Task, +rest: P.Ts(), +t: T.Task, +ys: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, a: Ok(bs, s, x), h: Split(bs, s, rest, t, ys)) -> Split(bs, s, Con{x, rest}, t, ys):
  (b, (c, d)) = h
  (oks.con(x, rest, bs, s, a, b), (c, d))

def split.con(+x: T.Task, +rest: P.Ts(), +t: T.Task, +ys: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, h: Ok(bs, s, x) & Oks(bs, s, S.Tasks.at(rest, t, ys)), f: Oks(bs, s, S.Tasks.at(rest, t, ys)) -> Split(bs, s, rest, t, ys)) -> Split(bs, s, Con{x, rest}, t, ys):
  (a, b) = h
  split.more(x, rest, t, ys, bs, s, a, f(b))

def split(xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, h: Oks(bs, s, S.Tasks.at(xs, t, ys))) -> Split(bs, s, xs, t, ys):
  match xs:
    case Nil{}:
      split.nil(t, ys, bs, s, oks.un(t, ys, bs, s, h))
    case Con{+x, +rest}:
      split.con(x, rest, t, ys, bs, s, oks.un(x, S.Tasks.at(rest, t, ys), bs, s, h), k => split(rest, t, ys, bs, s, k))

def join.con(+x: T.Task, +rest: P.Ts(), +zs: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, h: Ok(bs, s, x) & Oks(bs, s, rest), f: Oks(bs, s, rest) -> Oks(bs, s, P.Join(rest, zs))) -> Oks(bs, s, Con{x, P.Join(rest, zs)}):
  (a, b) = h
  oks.con(x, P.Join(rest, zs), bs, s, a, f(b))

def join(xs: P.Ts(), +zs: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, a: Oks(bs, s, xs), b: Oks(bs, s, zs)) -> Oks(bs, s, P.Join(xs, zs)):
  match xs:
    case Nil{}:
      b
    case Con{+x, +rest}:
      join.con(x, rest, zs, bs, s, oks.un(x, rest, bs, s, a), k => join(rest, zs, bs, s, k, b))

# what all of them do, as the parts
def Open(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>) -> Type:
  Ok(bs, s, t) & Rest(bs, s, xs, ys, ss, ck) & Li.Nice(S.Tasks.at(xs, t, ys), ss, ck)

def open.with(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: Split(bs, s, xs, t, ys), a: T.Said.fine(ss, bs), b: Back(bs, s, ck), n: Li.Nice(S.Tasks.at(xs, t, ys), ss, ck)) -> Open(bs, s, xs, t, ys, ss, ck):
  (x, (k, y)) = h
  (k, ((x, (y, (a, b))), n))

def open(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: J.Means(bs, s, T.All{S.Tasks.at(xs, t, ys), ss, ck})) -> Open(bs, s, xs, t, ys, ss, ck):
  ((f, (v, (o, (n, c)))), (r, z)) = h
  open.with(bs, s, xs, t, ys, ss, ck, split(xs, t, ys, bs, s, (f, r)), v, (c, z), (o, P.text.of(S.Tasks.at(xs, t, ys), ss, n)))

def means.of(+bs: T.Blocks(), +s: Fl.Step, +ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: Oks(bs, s, ts), a: T.Said.fine(ss, bs), b: Back(bs, s, ck), n: Li.Nice(ts, ss, ck)) -> J.Means(bs, s, T.All{ts, ss, ck}):
  (f, r) = h
  (c, z) = b
  (o, m) = n
  ((f, (a, (o, (P.text.to(ts, ss, m), c)))), (r, z))

def close(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +u: T.Task, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, k: Ok(bs, s, u), r: Rest(bs, s, xs, ys, ss, ck), n: Li.Nice(S.Tasks.at(xs, u, ys), ss, ck)) -> J.Means(bs, s, T.All{S.Tasks.at(xs, u, ys), ss, ck}):
  (x, (y, (a, b))) = r
  means.of(bs, s, S.Tasks.at(xs, u, ys), ss, ck, join(xs, Con{u, ys}, bs, s, x, oks.con(u, ys, bs, s, k, y)), a, b, n)

# without the task
def close.less(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, r: Rest(bs, s, xs, ys, ss, ck), n: Li.Nice(P.Join(xs, ys), ss, ck)) -> J.Means(bs, s, T.All{P.Join(xs, ys), ss, ck}):
  (x, (y, (a, b))) = r
  means.of(bs, s, P.Join(xs, ys), ss, ck, join(xs, ys, bs, s, x, y), a, b, n)

# Nothing is wrong
# ----------------

def never(-X: Type, own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, r: V.Right(bs, s), o: Of.Own.real(bs, s, own), w: Wr.Wrong(bs, s, own)) -> X:
  match own:
    case None{}:
      (a, _) = r
      (+n, q) = w
      Empty.absurd(X, a(n)(q))
    case Some{T.Own{_, +u, +fs}}:
      (_, (b, _)) = r
      (f, z) = w
      Empty.absurd(X, b(u)(Of.waited.real(bs, s, u, G.fine.to(bs, u, f), o))(z))

# Things that are needed twice
# ----------------------------

def comes.two(+bs: T.Blocks(), +s: Fl.Step, +t: Fl.Step, h: T.Comes(bs, s, t)) -> T.Comes(bs, s, t) & T.Comes(bs, s, t):
  (+n, +q) = h
  ((n, q), (n, q))

def TwoIn(+bs: T.Blocks(), +o: T.Offer, +fs: T.Frames(), +p: T.Point) -> Type:
  G.OwnIn(bs, o, fs, p) & G.OwnIn(bs, o, fs, p)

def in.two.if(+bs: T.Blocks(), +o: T.Offer, +fs: T.Frames(), +p: T.Point, +f: G.Fine(bs, o), e: Either<{p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))>) -> TwoIn(bs, o, fs, p):
  match e:
    case Inl{+q}:
      ((G.fine.to(bs, o, f), Inl{q}), (G.fine.to(bs, o, f), Inl{q}))
    case Inr{Tuple{a, b}}:
      +c = {E.up.of(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs), a) : E.Up(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs))}
      +d = {B.on.over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs), b) : Ph.Over(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))}
      ((G.fine.to(bs, o, f), Inr{(E.up.to(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs), c), B.over.on(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs), d))}),
        (G.fine.to(bs, o, f), Inr{(E.up.to(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs), c), B.over.on(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs), d))}))

def in.two(+bs: T.Blocks(), +o: T.Offer, +fs: T.Frames(), +p: T.Point, h: G.OwnIn(bs, o, fs, p)) -> TwoIn(bs, o, fs, p):
  (f, e) = h
  in.two.if(bs, o, fs, p, G.fine.of(bs, o, f), e)

def own.two(+bs: T.Blocks(), +o: T.Offer, +fs: T.Frames(), +p: T.Point, h: TwoIn(bs, o, fs, p)) -> Either<Bl.Bare(bs, o, fs, p), G.OwnIn(bs, o, fs, p)> & Either<Bl.Bare(bs, o, fs, p), G.OwnIn(bs, o, fs, p)>:
  (a, b) = h
  (Inr{a}, Inr{b})

def either.two(+bs: T.Blocks(), +o: T.Offer, +fs: T.Frames(), +p: T.Point, h: Either<Bl.Bare(bs, o, fs, p), G.OwnIn(bs, o, fs, p)>) -> Either<Bl.Bare(bs, o, fs, p), G.OwnIn(bs, o, fs, p)> & Either<Bl.Bare(bs, o, fs, p), G.OwnIn(bs, o, fs, p)>:
  match h:
    case Inl{+b}:
      (Inl{b}, Inl{b})
    case Inr{w}:
      own.two(bs, o, fs, p, in.two(bs, o, fs, p, w))

def task.two(own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, h: T.Task.comes(bs, s, own, p)) -> T.Task.comes(bs, s, own, p) & T.Task.comes(bs, s, own, p):
  match own:
    case None{}:
      comes.two(bs, s, T.Point.step(bs, p), h)
    case Some{T.Own{_, +o, +fs}}:
      either.two(bs, o, fs, p, h)

# The task is of the program
# --------------------------

# as Of.Task.real, for a task with the own work own and the frames fs
def Real(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +fs: T.Frames()) -> Data:
  Gc.And(Of.Own.real(bs, s, own), Of.Held(fs, own, bs, s))

def real.first(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +fs: T.Frames(), w: Real(own, bs, s, fs)) -> Of.Own.real(bs, s, own):
  (a, _) = w
  a

# a call that gives a value to these frames
def real.give(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +fs: T.Frames(), +v: Fl.Val, w: Real(own, bs, s, fs)) -> Real(own, bs, s, T.Call.frames(Ss.Give.call(v, fs))):
  %Equal.sym(T.Frames(), T.Call.frames(Ss.Give.call(v, fs)), fs, B.give.frames(v, fs)) : Real(own, bs, s, _)
  w

def real.down(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +fs: T.Frames(), +gs: T.Frames(), w: Real(own, bs, s, fs), +o: Ph.Over(fs, gs)) -> Real(own, bs, s, gs):
  (a, +b) = w
  (a, Of.held.down(fs, gs, own, bs, s, o, b))

def real.with(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +fs: T.Frames(), +gs: T.Frames(), w: Real(own, bs, s, fs), h: Of.Held(gs, own, bs, s)) -> Real(own, bs, s, gs):
  (a, _) = w
  (a, h)

# the task goes on from its call beside to the call d
def Kept(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +fs: T.Frames()) -> Type:
  T.Task.fine(bs, s, T.Task{own, h, p, es}) & Of.Held(fs, own, bs, s)

def makes.if(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +d: Ss.Call, a: T.Task.comes(bs, s, own, T.Point.waits{id, o, r, fs}) & T.Task.comes(bs, s, own, T.Point.waits{id, o, r, fs}),
  g: T.Point.suits(bs, T.Point.waits{id, o, r, fs}, h), e: T.Entries.fine(es, bs, T.Task.start(bs, s, own), T.Point.waits{id, o, r, fs}, T.Own.depth(own)), m: N.Makes(bs, r, fs, d)) -> Kept(bs, s, own, h, T.Point.waits{id, o, r, fs}, es, T.Call.frames(d)):
  (a1, a2) = a
  ((a1, (g, e)), H.makes(bs, s, own, id, o, r, fs, d, a2, m))

def makes(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +d: Ss.Call, k: T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), m: N.Makes(bs, r, fs, d)) ->
  Kept(bs, s, own, h, T.Point.waits{id, o, r, fs}, es, T.Call.frames(d)):
  (a, (g, e)) = k
  makes.if(bs, s, own, h, id, o, r, fs, es, d, task.two(own, bs, s, T.Point.waits{id, o, r, fs}, a), g, e, m)

# The jumps
# ---------

def Tasks(+xs: P.Ts(), +t: T.Task, +ys: P.Ts()) -> P.Ts():
  S.Tasks.at(xs, t, ys)

def At(+own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: J.Entries()) -> T.Task:
  T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}

# as Ok, without the words of the call
def Ran(+bs: T.Blocks(), +s: Fl.Step, t: T.Task) -> Type:
  match t:
    case T.Task{+own, +h, +p, +es}:
      T.Task.fine(bs, s, T.Task{own, h, p, es}) & Real(own, bs, s, Of.Point.all(p))

def full(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), k: Ran(bs, s, T.Task{own, h, p, es}), m: Of.Small.at(own, p, bs, s)) -> Ok(bs, s, T.Task{own, h, p, es}):
  (f, (a, b)) = k
  (f, (a, (b, m)))

def small.waits(own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames()) -> Of.Small.at(own, T.Point.waits{id, o, r, fs}, bs, s):
  match own:
    case None{}:
      Unit{}
    case Some{_}:
      Unit{}

# a state that the run of the program comes to makes the call d
def small.runs(own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, a: T.Task.comes(bs, s, own, T.Point.call{c}), +h: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), +g: T.Call.suits(bs, d)) -> Of.Small.at(own, T.Point.call{d}, bs, s):
  match own a h g:
    case None{} Tuple{+n, +q} Tuple{Tuple{+e, _}, Tuple{_, +m}} Tuple{+good, _}:
      Sm.next(bs, s, d, Nat.add(n, i), u, Wf.run.back(n, i, bs, s, Ss.Call.step(bs, c), Fl.Step.next{u}, q, e), m, good)
    case Some{_} a h g:
      Unit{}

def comes.out.if(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: J.Entries(), a: T.Task.comes(bs, s, own, T.Point.call{c}) & T.Task.comes(bs, s, own, T.Point.call{c}), b: T.Point.suits(bs, T.Point.call{c}, T.Hand.runs{l}) & T.Entries.fine(es, bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Own.depth(own))) -> T.Task.comes(bs, s, own, T.Point.call{c}) & T.Task.fine(bs, s, At(own, l, c, es)):
  (a1, a2) = a
  (a1, (a2, b))

def comes.out(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: J.Entries(), k: T.Task.fine(bs, s, At(own, l, c, es))) -> T.Task.comes(bs, s, own, T.Point.call{c}) & T.Task.fine(bs, s, At(own, l, c, es)):
  (a, b) = k
  comes.out.if(bs, s, own, l, c, es, task.two(own, bs, s, T.Point.call{c}, a), b)

def runs.if(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +more: J.Entries(), a: T.Task.comes(bs, s, own, T.Point.call{c}) & T.Task.comes(bs, s, own, T.Point.call{c}), g0: T.Call.suits(bs, c),
  b: Fi.Nested(List.append(&2, T.Entry, es, more), T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{c}), w: Real(own, bs, s, T.Call.frames(c)), +h: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), +g: T.Call.suits(bs, d), +p: J.Runs.past(bs, own, c, es, more)) -> Ran(bs, s, At(own, l, d, es)):
  (a1, a2) = a
  (b1, n) = b
  (Fi.runs(bs, s, own, l, c, d, i, u, es, more, (a1, (g0, b1)), (h, (g, p))), real.with(own, bs, s, T.Call.frames(c), T.Call.frames(d), w, H.runs(bs, s, own, c, d, i, u, es, more, a2, n, h, p)))

def runs.one(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +more: J.Entries(), k: T.Task.fine(bs, s, At(own, l, c, List.append(&2, T.Entry, es, more))), w: Real(own, bs, s, T.Call.frames(c)),
  a: Gc.And(Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), Gc.And(T.Call.suits(bs, d), J.Runs.past(bs, own, c, es, more)))) -> Ran(bs, s, At(own, l, d, es)):
  (c0, (g0, e)) = k
  (h, (g, p)) = a
  runs.if(bs, s, own, l, c, d, i, u, es, more, task.two(own, bs, s, T.Point.call{c}, c0), g0, Fi.nested(List.append(&2, T.Entry, es, more), T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{c}, e), w, h, g, p)

def runs.close(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +more: J.Entries(), k: T.Task.comes(bs, s, own, T.Point.call{c}) & T.Task.fine(bs, s, At(own, l, c, List.append(&2, T.Entry, es, more))), w: Real(own, bs, s, T.Call.frames(c)),
  +a: Gc.And(Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), Gc.And(T.Call.suits(bs, d), J.Runs.past(bs, own, c, es, more))), r: Rest(bs, s, xs, ys, ss, ck), n: Li.Nice(S.Tasks.at(xs, At(own, l, d, es), ys), ss, ck)) -> J.Becomes(bs, s, xs, At(own, l, d, es), ys, ss, ck):
  (a0, k0) = k
  (+h, (+g, _)) = a
  close(bs, s, xs, At(own, l, d, es), ys, ss, ck, full(bs, s, own, T.Hand.runs{l}, T.Point.call{d}, es, runs.one(bs, s, own, l, c, d, i, u, es, more, k0, w, a), small.runs(own, bs, s, c, d, i, u, a0, h, g)), r, n)

def runs(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +more: J.Entries(),
  o: Open(bs, s, xs, At(own, l, c, List.append(&2, T.Entry, es, more)), ys, ss, ck), a: J.Jump.asks(J.Jump.runs{own, l, c, d, i, u, es, more}, bs, S.Tasks.at(xs, At(own, l, c, List.append(&2, T.Entry, es, more)), ys), ss)) -> J.Becomes(bs, s, xs, At(own, l, d, es), ys, ss, ck):
  ((k, (w1, (w2, _))), (r, n)) = o
  runs.close(bs, s, xs, ys, ss, ck, own, l, c, d, i, u, es, more, comes.out(bs, s, own, l, c, List.append(&2, T.Entry, es, more), k), (w1, w2), a, r, Li.nice.runs(xs, own, l, c, d, es, more, ys, ss, ck, n))

# only the call is another one
def nice.call(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: Li.Nice(S.Tasks.at(xs, At(own, l, c, es), ys), ss, ck)) -> Li.Nice(S.Tasks.at(xs, At(own, l, d, es), ys), ss, ck):
  Li.nice.runs(xs, own, l, c, d, es, Nil{}, ys, ss, ck, (%Equal.sym(J.Entries(), List.append(&2, T.Entry, es, Nil{}), es, K.app.nil(T.Entry, es)) : Li.Nice(S.Tasks.at(xs, At(own, l, c, _), ys), ss, ck); h))

def values(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +v: Fl.Val, +es: J.Entries(),
  o: Open(bs, s, xs, At(own, l, c, es), ys, ss, ck), a: J.Jump.asks(J.Jump.values{own, l, c, v, es}, bs, S.Tasks.at(xs, At(own, l, c, es), ys), ss), +m: Of.Small.at(own, T.Point.call{Ss.Give.call(v, T.Call.frames(c))}, bs, s)) -> J.Becomes(bs, s, xs, At(own, l, Ss.Give.call(v, T.Call.frames(c)), es), ys, ss, ck):
  ((k, (w1, (w2, _))), (r, n)) = o
  close(bs, s, xs, At(own, l, Ss.Give.call(v, T.Call.frames(c)), es), ys, ss, ck, full(bs, s, own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(v, T.Call.frames(c))}, es, (Fi.values(bs, s, own, l, c, v, es, k, a), real.give(own, bs, s, T.Call.frames(c), v, (w1, w2))), m), r, nice.call(xs, own, l, c, Ss.Give.call(v, T.Call.frames(c)), es, ys, ss, ck, n))

# a call goes over into another one
def passes.with(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(), k: T.Task.fine(bs, s, At(own, l, c, es)), w: Of.Own.real(bs, s, own), +a: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, +n: {J.Call.gives(c) == False{} : Bool},
  g: T.Call.suits(bs, d), h: Pa.Kept(own, bs, s, c, d)) -> Ran(bs, s, At(own, l, d, es)):
  (+b, r) = h
  (Pa.fine(bs, s, own, l, c, d, es, k, a, b, n, g), (w, r))

def passes.close(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(), o: Open(bs, s, xs, At(own, l, c, es), ys, ss, ck),
  +a: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, +n: {J.Call.gives(c) == False{} : Bool}, +g: T.Call.suits(bs, d), t: J.Rt.there(bs), +sm: Of.Small.at(own, T.Point.call{d}, bs, s),
  f: Gc.Alt({T.Call.frames(d) == T.Call.frames(c) : Ph.Fs()}, Hp.Ex(Bool, t => Hp.Ex(Fl.Val, v => {T.Call.frames(d) == Con{Pa.Rest(t, v), T.Call.frames(c)} : Ph.Fs()})))) -> J.Becomes(bs, s, xs, At(own, l, d, es), ys, ss, ck):
  ((k, (w, (w2, _))), (r, m)) = o
  close(bs, s, xs, At(own, l, d, es), ys, ss, ck, full(bs, s, own, T.Hand.runs{l}, T.Point.call{d}, es, passes.with(bs, s, own, l, c, d, es, k, w, a, n, g, Pa.kept(own, bs, s, c, d, t, w2, f)), sm), r, nice.call(xs, own, l, c, d, es, ys, ss, ck, m))

def passes.if(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(), o: Open(bs, s, xs, At(own, l, c, es), ys, ss, ck),
  +a: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, +n: {J.Call.gives(c) == False{} : Bool}, +g: T.Call.suits(bs, d), t: J.Rt.there(bs), +m: Of.Small.at(own, T.Point.call{d}, bs, s), f: Pa.Fits(T.Call.frames(c), d)) -> J.Becomes(bs, s, xs, At(own, l, d, es), ys, ss, ck):
  match f:
    case Inl{Tuple{+v, +e}}:
      +e2 = {Equal.sym(Ss.Call, d, Ss.Give.call(v, T.Call.frames(c)), e) : {Ss.Give.call(v, T.Call.frames(c)) == d : Ss.Call}}
      (%e2 : J.Becomes(bs, s, xs, At(own, l, _, es), ys, ss, ck);
        values(bs, s, xs, ys, ss, ck, own, l, c, v, es, o, (Equal.trans(Fl.Step, Ss.Call.step(bs, c), Ss.Call.step(bs, Ss.Give.call(v, T.Call.frames(c))), Fl.Step.ret(bs, v, T.Call.frames(c)), (%e : {Ss.Call.step(bs, c) == Ss.Call.step(bs, _) : Fl.Step}; a), C.give.step(bs, v, T.Call.frames(c))),
          (n, (%e : {Ss.Call.is_good(_) == True{} : Bool}; K.p2.fst({Ss.Call.is_good(d) == True{} : Bool}, T.There(bs, d), g)))), (%e : Of.Small.at(own, T.Point.call{_}, bs, s); m)))
    case Inr{f}:
      passes.close(bs, s, xs, ys, ss, ck, own, l, c, d, es, o, a, n, g, t, m, f)

# the call d has no more words than c
def small.passes(own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +c: Ss.Call, +d: Ss.Call, +o: Th.Goes.over(c, d), +g: T.Call.suits(bs, c), h: Of.Small.at(own, T.Point.call{c}, bs, s)) -> Of.Small.at(own, T.Point.call{d}, bs, s):
  match own g h:
    case None{} Tuple{+good, _} h:
      Sm.pass(bs, s, c, d, o, good, h)
    case Some{_} _ _:
      Unit{}

def small.out(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(), +h: Th.Goes.over(c, d), o: Open(bs, s, xs, At(own, l, c, es), ys, ss, ck)) -> Of.Small.at(own, T.Point.call{d}, bs, s) & Open(bs, s, xs, At(own, l, c, es), ys, ss, ck):
  (((a, (+g, e)), (w1, (w2, +sm))), r) = o
  (small.passes(own, bs, s, c, d, h, g, sm), (((a, (g, e)), (w1, (w2, sm))), r))

def passes.on(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(), k: Of.Small.at(own, T.Point.call{d}, bs, s) & Open(bs, s, xs, At(own, l, c, es), ys, ss, ck), +q: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, +n: {J.Call.gives(c) == False{} : Bool}, +g: T.Call.suits(bs, d), t: J.Rt.there(bs), f: Pa.Fits(T.Call.frames(c), d)) -> J.Becomes(bs, s, xs, At(own, l, d, es), ys, ss, ck):
  (+m, o) = k
  passes.if(bs, s, xs, ys, ss, ck, own, l, c, d, es, o, q, n, g, t, m, f)

def passes(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(),
  o: Open(bs, s, xs, At(own, l, c, es), ys, ss, ck), a: J.Jump.asks(J.Jump.passes{own, l, c, d, es}, bs, S.Tasks.at(xs, At(own, l, c, es), ys), ss)) -> J.Becomes(bs, s, xs, At(own, l, d, es), ys, ss, ck):
  (+q, (+h, (+g, t))) = a
  passes.on(bs, s, xs, ys, ss, ck, own, l, c, d, es, small.out(bs, s, xs, ys, ss, ck, own, l, c, d, es, h, o), q, Pa.gives(c, d, h), g, t, Pa.fits(c, d, h))

def enter.makes(o: T.Offer, +bs: T.Blocks(), +fs: T.Frames(), +d: Ss.Call, +i: Nat, +u: Fl.State, f: G.Fine(bs, o), +h: G.Jump(bs, i, u, Ss.Call.step(bs, T.Offer.enter(o, fs)), d)) -> N.Makes(bs, T.Offer.beside(o), fs, d):
  match o:
    case T.Offer{+g, +b}:
      (+k, +at) = f
      H.jumps.makes(bs, b, fs, u, d, G.inside(k, bs, g, Fl.Val.opq{}, b, fs, i, u, d, at, h))

def enters.if(+bs: T.Blocks(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), f: T.Offer.comes(bs, o),
  +h: J.Hop(bs, i, u, T.Offer.enter(o, fs), d), w: Real(Some{T.Own{id, o, fs}}, bs, s, T.Call.frames(T.Offer.enter(o, fs)))) -> Real(Some{T.Own{id, o, fs}}, bs, s, T.Call.frames(d)):
  real.with(Some{T.Own{id, o, fs}}, bs, s, T.Call.frames(T.Offer.enter(o, fs)), T.Call.frames(d), w, H.enters(bs, s, id, o, fs, d, enter.makes(o, bs, fs, d, i, u, G.fine.of(bs, o, f), G.jump.of(bs, i, u, T.Offer.enter(o, fs), d, Fi.hop.of(bs, i, u, T.Offer.enter(o, fs), d, h)))))

def enters.two(+bs: T.Blocks(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), c: T.Task.comes(bs, s, Some{T.Own{id, o, fs}}, T.Point.call{T.Offer.enter(o, fs)}), g0: T.Call.suits(bs, T.Offer.enter(o, fs)),
  e: T.Entries.fine(es, bs, T.Task.start(bs, s, Some{T.Own{id, o, fs}}), T.Point.call{T.Offer.enter(o, fs)}, T.Own.depth(Some{T.Own{id, o, fs}})), +a: Gc.And(T.Offer.comes(bs, o), Gc.And(J.Hop(bs, i, u, T.Offer.enter(o, fs), d), T.Call.suits(bs, d))), w: Real(Some{T.Own{id, o, fs}}, bs, s, T.Call.frames(T.Offer.enter(o, fs)))) ->
  Ran(bs, s, At(Some{T.Own{id, o, fs}}, l, d, es)):
  (f, (h, _)) = a
  (Fi.enters(bs, s, id, o, fs, l, d, i, u, es, (c, (g0, e)), a), enters.if(bs, s, id, o, fs, l, d, i, u, es, f, h, w))

def enters.one(+bs: T.Blocks(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), k: T.Task.fine(bs, s, At(Some{T.Own{id, o, fs}}, l, T.Offer.enter(o, fs), es)), w: Real(Some{T.Own{id, o, fs}}, bs, s, T.Call.frames(T.Offer.enter(o, fs))),
  +a: Gc.And(T.Offer.comes(bs, o), Gc.And(J.Hop(bs, i, u, T.Offer.enter(o, fs), d), T.Call.suits(bs, d)))) -> Ran(bs, s, At(Some{T.Own{id, o, fs}}, l, d, es)):
  (c, (g0, e)) = k
  enters.two(bs, s, id, o, fs, l, d, i, u, es, c, g0, e, a, w)

def enters(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(),
  op: Open(bs, s, xs, At(Some{T.Own{id, o, fs}}, l, T.Offer.enter(o, fs), es), ys, ss, ck), a: J.Jump.asks(J.Jump.enters{id, o, fs, l, d, i, u, es}, bs, S.Tasks.at(xs, At(Some{T.Own{id, o, fs}}, l, T.Offer.enter(o, fs), es), ys), ss)) -> J.Becomes(bs, s, xs, At(Some{T.Own{id, o, fs}}, l, d, es), ys, ss, ck):
  ((k, (w1, (w2, _))), (r, n)) = op
  close(bs, s, xs, At(Some{T.Own{id, o, fs}}, l, d, es), ys, ss, ck, full(bs, s, Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{d}, es, enters.one(bs, s, id, o, fs, l, d, i, u, es, k, (w1, w2), a), Unit{}), r, nice.call(xs, Some{T.Own{id, o, fs}}, l, T.Offer.enter(o, fs), d, es, ys, ss, ck, n))

def offers(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +fs: T.Frames(),
  op: Open(bs, s, xs, At(own, l, c, es), ys, ss, ck), a: J.Jump.asks(J.Jump.offers{own, l, c, es, id, o, fs}, bs, S.Tasks.at(xs, At(own, l, c, es), ys), ss)) -> J.Becomes(bs, s, xs, At(own, l, c, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.open{}, fs}])), ys, ss, ck):
  ((k, w), (r, n)) = op
  (f, (b, m)) = a
  close(bs, s, xs, At(own, l, c, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.open{}, fs}])), ys, ss, ck, (Fi.offers(bs, s, own, l, c, es, id, o, fs, k, f, b), w), r,
    Li.nice.offers(xs, own, T.Hand.runs{l}, T.Point.call{c}, es, id, o, T.Phase.open{}, fs, ys, ss, ck, n, L.has.none(J.Numbers(S.Tasks.at(xs, At(own, l, c, es), ys), ss), id, m)))

def closes(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: J.Entries(), +f: Fl.Frame, +fs: T.Frames(),
  op: Open(bs, s, xs, At(own, l, c, es), ys, ss, ck), a: J.Frame.waits(own, c, es, f, fs)) -> J.Becomes(bs, s, xs, At(own, l, c, List.append(&2, T.Entry, es, [T.Entry.closed{f, fs}])), ys, ss, ck):
  ((k, w), (r, n)) = op
  close(bs, s, xs, At(own, l, c, List.append(&2, T.Entry, es, [T.Entry.closed{f, fs}])), ys, ss, ck, (Fi.closes(bs, s, own, l, c, es, f, fs, k, a), w), r, Li.nice.closes(xs, own, T.Hand.runs{l}, T.Point.call{c}, es, f, fs, ys, ss, ck, n))

def given(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +z: T.Phase, +fs: T.Frames(), +more: J.Entries(),
  op: Open(bs, s, xs, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}, ys, ss, ck), a: Gc.And({Tk.Phase.is_self(q) == False{} : Bool}, {Tk.Phase.is_self(z) == False{} : Bool})) ->
  J.Becomes(bs, s, xs, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, z, fs}, more})}, ys, ss, ck):
  ((k, w), (r, n)) = op
  (a1, a2) = a
  close(bs, s, xs, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, z, fs}, more})}, ys, ss, ck, (Fi.given(bs, s, own, h, p, es, id, o, q, z, fs, more, a1, a2, k), w), r, Li.nice.given(xs, own, h, p, es, id, o, q, z, fs, more, ys, ss, ck, n))

def left(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(),
  op: Open(bs, s, xs, T.Task{own, T.Hand.leaves{l}, T.Point.waits{id, o, r, fs}, es}, ys, ss, ck)) -> J.Jump.gives(J.Jump.left{own, l, id, o, r, fs, es}, bs, s, xs, ys, ss, ck):
  ((k, w), (m, +n)) = op
  +t : T.Task = T.Task{own, T.Hand.leaves{l}, T.Point.waits{id, o, r, fs}, es}
  +u : T.Task = T.Task{own, T.Hand.left{}, T.Point.waits{id, o, r, fs}, es}
  (close(bs, s, xs, u, ys, ss, ck, (Fi.left(bs, s, own, l, id, o, r, fs, es, k), w), m, Li.nice.left(xs, own, l, T.Point.waits{id, o, r, fs}, es, ys, ss, ck, n)), Li.lane.away(xs, t, u, ys, l, {==}, {==}, Li.nice.lanes(S.Tasks.at(xs, t, ys), ss, ck, n)))

def alone.fine(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +d: Ss.Call, k: T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), m: N.Makes(bs, r, fs, d), +g: T.Call.suits(bs, d)) ->
  T.Task.fine(bs, s, At(own, 0n, d, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}]))):
  (a, (b, _)) = m
  Tg.alone.whole(bs, s, own, h, id, o, r, fs, es, d, k, g, E.up.to(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs), a), B.over.on(T.Call.frames(d), Nc.Beside.frames(r, fs), b))

def alone.one(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +d: Ss.Call, k: Kept(bs, s, own, h, T.Point.waits{id, o, r, fs}, es, T.Call.frames(d)), m: N.Makes(bs, r, fs, d), +g: T.Call.suits(bs, d),
  w: Real(own, bs, s, Nc.Beside.frames(r, fs))) -> Ran(bs, s, At(own, 0n, d, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}]))):
  (a, b) = k
  (alone.fine(bs, s, own, h, id, o, r, fs, es, d, a, m, g), real.with(own, bs, s, Nc.Beside.frames(r, fs), T.Call.frames(d), w, b))

def alone(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +d: Ss.Call,
  op: Open(bs, s, xs, T.Task{None{}, h, T.Point.waits{id, o, r, fs}, es}, ys, ss, ck), a: J.Jump.asks(J.Jump.alone{h, id, o, r, fs, es, d}, bs, S.Tasks.at(xs, T.Task{None{}, h, T.Point.waits{id, o, r, fs}, es}, ys), ss), +sm: Sm.Small(bs, s, d)) -> J.Becomes(bs, s, xs, At(None{}, 0n, d, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])), ys, ss, ck):
  ((k, (w1, (w2, _))), (m, n)) = op
  (+a1, (+a3, a4)) = a
  close(bs, s, xs, At(None{}, 0n, d, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])), ys, ss, ck, full(bs, s, None{}, T.Hand.runs{0n}, T.Point.call{d}, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}]), alone.one(bs, s, None{}, h, id, o, r, fs, es, d, makes(bs, s, None{}, h, id, o, r, fs, es, d, k, a1), a1, a3, (w1, w2)), sm), m,
    Li.nice.alone(xs, h, id, o, r, fs, es, d, ys, ss, ck, n, a4))

# the call beside again, in the lane l, with no entry for it
def again.fine(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +d: Ss.Call, +es: J.Entries(), +more: J.Entries(), k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{0n}, T.Point.call{d}, List.append(&2, T.Entry, es, more)})) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}):
  (a, (b, c)) = k
  (a, (b, Fi.first.part(es, more, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{d}, c)))

def again.one(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +d: Ss.Call, +es: J.Entries(), +more: J.Entries(), k: Ran(bs, s, At(own, 0n, d, List.append(&2, T.Entry, es, more)))) -> Ran(bs, s, At(own, l, d, es)):
  (a, b) = k
  (again.fine(bs, s, own, l, d, es, more, a), b)

def again(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +d: Ss.Call,
  op: Open(bs, s, xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, ss, ck), a: J.Jump.asks(J.Jump.again{own, h, id, o, r, fs, es, l, d}, bs, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), ss), +sm: Of.Small.at(own, T.Point.call{d}, bs, s)) -> J.Becomes(bs, s, xs, At(own, l, d, es), ys, ss, ck):
  ((k, (w1, (w2, _))), (m, n)) = op
  (+a1, (+a3, (a4, a5))) = a
  close(bs, s, xs, At(own, l, d, es), ys, ss, ck, full(bs, s, own, T.Hand.runs{l}, T.Point.call{d}, es, again.one(bs, s, own, l, d, es, [T.Entry{id, o, T.Phase.self{r}, fs}], alone.one(bs, s, own, h, id, o, r, fs, es, d, makes(bs, s, own, h, id, o, r, fs, es, d, k, a1), a1, a3, (w1, w2))), sm), m,
    Li.nice.gets(xs, own, h, id, o, r, fs, es, l, d, ys, ss, ck, n, a4, a5))

# A value that is there
# ---------------------

def said.con(+x: T.Said, +rest: J.Saids(), +bs: T.Blocks(), +q: T.Offer, +y: Fl.Val, a: T.Said.fine([x], bs), h: T.Said.one(bs, q, y) & T.Said.fine(rest, bs)) -> T.Said.one(bs, q, y) & T.Said.fine(Con{x, rest}, bs):
  match x:
    case T.Said{_, _, _}:
      (b, _) = a
      (c, d) = h
      (c, (b, d))

# the value y of the offer id, and the others
def said.pick(vs: J.Saids(), +id: Nat, +q: T.Offer, +y: Fl.Val, +ws: J.Saids(), +bs: T.Blocks(), h: T.Said.fine(J.Saids.at(vs, T.Said{id, q, y}, ws), bs)) -> T.Said.one(bs, q, y) & T.Said.fine(List.append(&2, T.Said, vs, ws), bs):
  match vs:
    case Nil{}:
      h
    case Con{T.Said{+j, +p, +z}, +rest}:
      (a, b) = h
      said.con(T.Said{j, p, z}, List.append(&2, T.Said, rest, ws), bs, q, y, (a, Unit{}), said.pick(rest, id, q, y, ws, bs, b))

# the tasks around it and the checkpoint
def Around(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>) -> Type:
  Oks(bs, s, xs) & Oks(bs, s, ys) & Back(bs, s, ck)

def around(-bs: T.Blocks(), -s: Fl.Step, -xs: P.Ts(), -ys: P.Ts(), -ss: J.Saids(), -ck: Maybe<&2, Ss.Call>, r: Rest(bs, s, xs, ys, ss, ck)) -> Around(bs, s, xs, ys, ck) & T.Said.fine(ss, bs):
  (a, (b, (c, d))) = r
  ((a, (b, d)), c)

def Got(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +y: Fl.Val, +id: Nat, +ss: J.Saids()) -> Type:
  J.Becomes(bs, s, xs, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es), ys, ss, ck) & J.Ids.none(T.Tasks.wants(S.Tasks.at(xs, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es), ys)), id)

def got.if(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +y: Fl.Val, +id: Nat, +ss: J.Saids(), right: V.Right(bs, s), +sm: Of.Small.at(own, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, bs, s), +w: Real(own, bs, s, Nc.Beside.frames(r, fs)),
  k: Either<Wr.Wrong(bs, s, own), T.Task.fine(bs, s, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es))>, a: Around(bs, s, xs, ys, ck), v: T.Said.fine(ss, bs),
  n: Li.Nice(S.Tasks.at(xs, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es), ys), ss, ck), z: J.Ids.none(T.Tasks.wants(S.Tasks.at(xs, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es), ys)), id)) -> Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, ss):
  match k:
    case Inl{e}:
      never(Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, ss), own, bs, s, right, real.first(own, bs, s, Nc.Beside.frames(r, fs), w), e)
    case Inr{f}:
      (a1, (a2, a3)) = a
      (close(bs, s, xs, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es), ys, ss, ck, full(bs, s, own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es, (f, real.give(own, bs, s, Nc.Beside.frames(r, fs), y, w)), sm), (a1, (a2, (v, a3))), n), z)

def gets.said(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: V.Right(bs, s), +sm: Of.Small.at(own, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, bs, s),
  k: T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), +w: Real(own, bs, s, Nc.Beside.frames(r, fs)), a: Around(bs, s, xs, ys, ck), v: T.Said.one(bs, q, y) & T.Said.fine(List.append(&2, T.Said, vs, ws), bs), +e: {o == q : T.Offer},
  +n: Li.Nice(S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck), +a2: J.Lane.suits(own, l), +a3: J.Lane.goes(h, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), l)) -> Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (v1, v2) = v
  +t : T.Task = T.Task{own, h, T.Point.waits{id, o, r, fs}, es}
  +u : T.Task = At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es)
  got.if(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, List.append(&2, T.Said, vs, ws), right, sm, w, Wr.gets.whole(bs, s, own, h, id, o, r, fs, es, l, y, k, (%Equal.sym(T.Offer, o, q, e) : T.Said.one(bs, _, y); v1)), a, v2, Li.nice.used(S.Tasks.at(xs, u, ys), vs, id, q, y, ws, ck, Li.nice.gets(xs, own, h, id, o, r, fs, es, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck, n, a2, a3)),
    Li.wanted.not(xs, t, u, ys, id, Nil{}, T.Entries.ids(es), {==}, Li.few.refl(T.Entries.ids(es)), Li.nice.wants(S.Tasks.at(xs, t, ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck, n)))

def gets.parts(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: V.Right(bs, s), +sm: Of.Small.at(own, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, bs, s),
  k: T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), +w: Real(own, bs, s, Nc.Beside.frames(r, fs)), a: Around(bs, s, xs, ys, ck) & T.Said.fine(J.Saids.at(vs, T.Said{id, q, y}, ws), bs),
  +n: Li.Nice(S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck), +a2: J.Lane.suits(own, l), +a3: J.Lane.goes(h, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), l)) -> Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (b, v) = a
  gets.said(bs, s, xs, ys, ck, own, h, id, o, r, fs, es, l, q, y, vs, ws, right, sm, k, w, b, said.pick(vs, id, q, y, ws, bs, v), Li.same(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, vs, id, o, q, y, ws, ck, P.waits.name(own, h, id, o, r, fs, es), n), n, a2, a3)

def gets.open(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: V.Right(bs, s), +sm: Of.Small.at(own, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, bs, s),
  op: Open(bs, s, xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck), +a2: J.Lane.suits(own, l), +a3: J.Lane.goes(h, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), l)) -> Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  ((k, (+w1, (+w2, _))), (m, n)) = op
  gets.parts(bs, s, xs, ys, ck, own, h, id, o, r, fs, es, l, q, y, vs, ws, right, sm, k, (w1, w2), around(bs, s, xs, ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck, m), n, a2, a3)

def gets(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: V.Right(bs, s), +sm: Of.Small.at(own, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, bs, s),
  op: Open(bs, s, xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, ss, ck), a: J.Jump.asks(J.Jump.gets{own, h, id, o, r, fs, es, l, q, y, vs, ws}, bs, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), ss)) -> Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (+e, (a2, a3)) = a
  gets.open(bs, s, xs, ys, ck, own, h, id, o, r, fs, es, l, q, y, vs, ws, right, sm, (%e : Open(bs, s, xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, _, ck); op), a2, a3)

# A value that comes late
# -----------------------

def LateTask(+c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries()) -> T.Task:
  At(None{}, 0n, c, List.append(&2, T.Entry, es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}))

def late.name(+c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries()) -> S.Has(S.Task.names(LateTask(c, es, id, o, r, fs, more)), T.Named{id, o}):
  %Equal.sym(L.Names(), S.Entries.names(List.append(&2, T.Entry, es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more})), L.Join(S.Entries.names(es), Con{T.Named{id, o}, S.Entries.names(more)}), Li.names.app(es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more})) : S.Has(_, T.Named{id, o})
  L.has.r(S.Entries.names(es), Con{T.Named{id, o}, S.Entries.names(more)}, T.Named{id, o}, Inl{{==}})

def late.said(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: V.Right(bs, s), +sm: Sm.Small(bs, s, Ss.Give.call(y, Nc.Beside.frames(r, fs))),
  k: T.Task.fine(bs, s, LateTask(c, es, id, o, r, fs, more)), +w: Real(None{}, bs, s, Nc.Beside.frames(r, fs)), a: Around(bs, s, xs, ys, ck), v: T.Said.one(bs, q, y) & T.Said.fine(List.append(&2, T.Said, vs, ws), bs), +e: {o == q : T.Offer}, +n: Li.Nice(S.Tasks.at(xs, LateTask(c, es, id, o, r, fs, more), ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck)) ->
  Got(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (v1, v2) = v
  +e1 : T.Entry = T.Entry{id, o, T.Phase.self{r}, fs}
  +d = Ss.Give.call(y, Nc.Beside.frames(r, fs))
  got.if(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws), right, sm, w, Lt.late(bs, s, c, id, o, r, fs, y, es, more, k, (%Equal.sym(T.Offer, o, q, e) : T.Said.one(bs, _, y); v1)), a, v2, Li.nice.used(S.Tasks.at(xs, At(None{}, 0n, d, es), ys), vs, id, q, y, ws, ck, Li.nice.runs(xs, None{}, 0n, c, d, es, Con{e1, more}, ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck, n)),
    Li.wanted.not(xs, LateTask(c, es, id, o, r, fs, more), At(None{}, 0n, d, es), ys, id, T.Entries.ids(es), T.Entries.ids(more), Li.ids.app(es, Con{e1, more}), Li.few.first(T.Entries.ids(es), T.Entries.ids(more)), Li.nice.wants(S.Tasks.at(xs, LateTask(c, es, id, o, r, fs, more), ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck, n)))

def late.parts(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: V.Right(bs, s), +sm: Sm.Small(bs, s, Ss.Give.call(y, Nc.Beside.frames(r, fs))),
  k: T.Task.fine(bs, s, LateTask(c, es, id, o, r, fs, more)), +w: Real(None{}, bs, s, Nc.Beside.frames(r, fs)), a: Around(bs, s, xs, ys, ck) & T.Said.fine(J.Saids.at(vs, T.Said{id, q, y}, ws), bs), +n: Li.Nice(S.Tasks.at(xs, LateTask(c, es, id, o, r, fs, more), ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck)) ->
  Got(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (b, v) = a
  late.said(bs, s, xs, ys, ck, c, es, id, o, r, fs, more, q, y, vs, ws, right, sm, k, w, b, said.pick(vs, id, q, y, ws, bs, v), Li.same(xs, LateTask(c, es, id, o, r, fs, more), ys, vs, id, o, q, y, ws, ck, late.name(c, es, id, o, r, fs, more), n), n)

# the frames of the call beside wait below the call c
def late.first(+js: T.Frames(), +n: Nat, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), h: Fi.Nest(Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}, n, js)) -> Ph.Over(js, Nc.Beside.frames(r, fs)):
  (_, (a, _)) = h
  a

def late.nest(+js: T.Frames(), +n: Nat, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), h: Gc.And(Fi.Nest(es, n, js), Fi.Nest(Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}, J.Entries.deep(es, n), js))) -> Ph.Over(js, Nc.Beside.frames(r, fs)):
  (_, a) = h
  late.first(js, J.Entries.deep(es, n), id, o, r, fs, more, a)

def late.with(+bs: T.Blocks(), +s: Fl.Step, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), a: T.Task.comes(bs, s, None{}, T.Point.call{c}), g: T.Call.suits(bs, c),
  e: Fi.Nested(List.append(&2, T.Entry, es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}), 0n, bs, s, T.Point.call{c})) -> T.Task.fine(bs, s, LateTask(c, es, id, o, r, fs, more)) & Ph.Over(T.Call.frames(c), Nc.Beside.frames(r, fs)):
  (e1, n) = e
  ((a, (g, e1)), late.nest(T.Call.frames(c), 0n, es, id, o, r, fs, more, Fi.nest.first(es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}, 0n, T.Call.frames(c), n)))

def late.over(+bs: T.Blocks(), +s: Fl.Step, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), k: T.Task.fine(bs, s, LateTask(c, es, id, o, r, fs, more))) -> T.Task.fine(bs, s, LateTask(c, es, id, o, r, fs, more)) & Ph.Over(T.Call.frames(c), Nc.Beside.frames(r, fs)):
  (a, (g, e)) = k
  late.with(bs, s, c, es, id, o, r, fs, more, a, g, Fi.nested(List.append(&2, T.Entry, es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}), 0n, bs, s, T.Point.call{c}, e))

def late.kept(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: V.Right(bs, s), +sm: Sm.Small(bs, s, Ss.Give.call(y, Nc.Beside.frames(r, fs))),
  k: T.Task.fine(bs, s, LateTask(c, es, id, o, r, fs, more)) & Ph.Over(T.Call.frames(c), Nc.Beside.frames(r, fs)), w: Real(None{}, bs, s, T.Call.frames(c)), a: Around(bs, s, xs, ys, ck) & T.Said.fine(J.Saids.at(vs, T.Said{id, q, y}, ws), bs), +n: Li.Nice(S.Tasks.at(xs, LateTask(c, es, id, o, r, fs, more), ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck)) ->
  Got(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (k0, +v) = k
  late.parts(bs, s, xs, ys, ck, c, es, id, o, r, fs, more, q, y, vs, ws, right, sm, k0, real.down(None{}, bs, s, T.Call.frames(c), Nc.Beside.frames(r, fs), w, v), a, n)

def late.open(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: V.Right(bs, s), +sm: Sm.Small(bs, s, Ss.Give.call(y, Nc.Beside.frames(r, fs))),
  op: Open(bs, s, xs, LateTask(c, es, id, o, r, fs, more), ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck)) -> Got(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  ((k, (w1, (w2, _))), (m, n)) = op
  late.kept(bs, s, xs, ys, ck, c, es, id, o, r, fs, more, q, y, vs, ws, right, sm, late.over(bs, s, c, es, id, o, r, fs, more, k), (w1, w2), around(bs, s, xs, ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck, m), n)

def late(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: V.Right(bs, s), +sm: Sm.Small(bs, s, Ss.Give.call(y, Nc.Beside.frames(r, fs))),
  op: Open(bs, s, xs, LateTask(c, es, id, o, r, fs, more), ys, ss, ck), +e: {ss == J.Saids.at(vs, T.Said{id, q, y}, ws) : J.Saids()}) -> Got(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  late.open(bs, s, xs, ys, ck, c, es, id, o, r, fs, more, q, y, vs, ws, right, sm, (%e : Open(bs, s, xs, LateTask(c, es, id, o, r, fs, more), ys, _, ck); op))

# The value of the last frame is there, and another lane has the call beside
# --------------------------------------------------------------------------

def away.of(own: Maybe<&2, T.Own>, +l: Nat) -> {Tk.Hand.is_away(J.Hand.waits(own, l)) == True{} : Bool}:
  match own:
    case None{}:
      {==}
    case Some{_}:
      {==}

def less.if(b: Bool, +e: T.Entry, +rest: J.Entries(), +zs: J.Entries(), n: {Bool.or(b, False{}) == False{} : Bool}, ih: {zs == rest : J.Entries()}) -> {Bool.pick(J.Entries(), b, zs, Con{e, zs}) == Con{e, rest} : J.Entries()}:
  match b:
    case True{}:
      K.ft({zs == Con{e, rest} : J.Entries()}, n)
    case False{}:
      Equal.cong(J.Entries(), J.Entries(), z => Con{e, z}, zs, rest, ih)

def or.no(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> Gc.And({Bool.or(a, False{}) == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(Gc.And({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

def eq.swap(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      eq.swap(p, q)

def less.con(+j: Nat, +o: T.Offer, +p: T.Phase, +fs: T.Frames(), +rest: J.Entries(), +id: Nat, h: Gc.And({Bool.or(Nat.is_eq(id, j), False{}) == False{} : Bool}, {T.Nats.has(T.Entries.ids(rest), id) == False{} : Bool}), ih: {T.Nats.has(T.Entries.ids(rest), id) == False{} : Bool} -> {T.Entries.less(rest, id) == rest : J.Entries()}) ->
  {T.Entries.less(Con{T.Entry{j, o, p, fs}, rest}, id) == Con{T.Entry{j, o, p, fs}, rest} : J.Entries()}:
  (a, b) = h
  less.if(Nat.is_eq(j, id), T.Entry{j, o, p, fs}, rest, T.Entries.less(rest, id), (%eq.swap(id, j) : {Bool.or(_, False{}) == False{} : Bool}; a), ih(b))

# no entry has this number
def less.none(es: J.Entries(), +id: Nat, h: {T.Nats.has(T.Entries.ids(es), id) == False{} : Bool}) -> {T.Entries.less(es, id) == es : J.Entries()}:
  match es:
    case Nil{}:
      {==}
    case Con{T.Entry.closed{+f, +fs}, +rest}:
      Equal.cong(J.Entries(), J.Entries(), z => Con{T.Entry.closed{f, fs}, z}, T.Entries.less(rest, id), rest, less.none(rest, id, h))
    case Con{T.Entry{+j, +o, +p, +fs}, +rest}:
      less.con(j, o, p, fs, rest, id, or.no(Nat.is_eq(id, j), T.Nats.has(T.Entries.ids(rest), id), h), k => less.none(rest, id, k))

# the last entry goes, and only this one
def less.last(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +es: J.Entries(), +ys: P.Ts(), a: L.Once(T.Tasks.wants(S.Tasks.at(xs, At(own, l, c, List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])), ys)))) ->
  {T.Entries.less(List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}]), id) == es : J.Entries()}:
  +x = T.Tasks.wants(xs)
  +w = T.Entries.ids(es)
  +z = T.Tasks.wants(ys)
  +k = {(%M.last.shift(x, w, id, z) : L.Once(_); Li.wants.eq(xs, At(own, l, c, List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])), ys, L.On(w, [id]), Li.ids.app(es, [T.Entry{id, o, q, fs}]), a)) : L.Once(L.On(L.On(x, w), Con{id, z}))}
  Equal.trans(J.Entries(), T.Entries.less(List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}]), id), T.Entries.less(es, id), es, E.less.last(es, id, o, q, fs),
    less.none(es, id, L.none.has(w, id, M.zero.r(x, w, id, M.zero.l(L.On(x, w), z, id, L.rest.none(L.On(x, w), id, z, k))))))

def Waited(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +x: Fl.Val, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries()) -> Type:
  J.Jump.gives(J.Jump.waits{own, l, x, id, o, q, fs, d, i, u, es}, bs, s, xs, ys, ss, ck)

def away.none(own: Maybe<&2, T.Own>, +xs: P.Ts(), +l: Nat, +p: T.Point, +es: J.Entries(), +c: Ss.Call, +e1: J.Entries(), +ys: P.Ts(), s: S.Hand.suits(own, T.Hand.runs{l}), +a: L.Once(T.Tasks.lanes(S.Tasks.at(xs, At(own, l, c, e1), ys)))) -> J.Hand.away(own, S.Tasks.at(xs, T.Task{own, J.Hand.waits(own, l), p, es}, ys)):
  match own:
    case None{}:
      %s : J.Lane.none(S.Tasks.at(xs, T.Task{None{}, T.Hand.parks{}, p, es}, ys), _)
      Li.lane.away(xs, At(None{}, l, c, e1), T.Task{None{}, T.Hand.parks{}, p, es}, ys, l, {==}, {==}, a)
    case Some{+w}:
      Unit{}

def waits.kept(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +gs: T.Frames(), +d: Ss.Call, m: N.Makes(bs, r, fs, d), w: Real(own, bs, s, gs), k: Kept(bs, s, own, h, T.Point.waits{id, o, r, fs}, es, T.Call.frames(d))) ->
  Ran(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}):
  (_, (+v, _)) = m
  (a, +b) = k
  (a, real.with(own, bs, s, gs, Nc.Beside.frames(r, fs), w, Of.held.down(T.Call.frames(d), Nc.Beside.frames(r, fs), own, bs, s, v, b)))

def waits.real(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +gs: T.Frames(), +d: Ss.Call, +m: N.Makes(bs, r, fs, d), w: Real(own, bs, s, gs), k: T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es})) ->
  Ran(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}):
  waits.kept(bs, s, own, h, id, o, r, fs, es, gs, d, m, w, makes(bs, s, own, h, id, o, r, fs, es, d, k, m))

def waits.if(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +x: Fl.Val, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), right: V.Right(bs, s), w: Real(own, bs, s, T.Call.frames(Ss.Give.call(x, Con{T.Offer.frame(o), fs}))), m: Rest(bs, s, xs, ys, ss, ck),
  +n: Li.Nice(S.Tasks.at(xs, At(own, l, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])), ys), ss, ck), +h: J.Hop(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d), k: Either<Wr.Wrong(bs, s, own), Tw.Waiting(bs, s, own, J.Hand.waits(own, l), id, o, fs, es, q, d, x)>) -> Waited(bs, s, xs, ys, ss, ck, own, l, x, id, o, q, fs, d, i, u, es):
  match k:
    case Inl{e}:
      never(Waited(bs, s, xs, ys, ss, ck, own, l, x, id, o, q, fs, d, i, u, es), own, bs, s, right, real.first(own, bs, s, T.Call.frames(Ss.Give.call(x, Con{T.Offer.frame(o), fs})), w), e)
    case Inr{Tuple{+r, Tuple{f, Tuple{_, Tuple{_, Tuple{+j, +e}}}}}}:
      +e1 = List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])
      +c = Ss.Give.call(x, Con{T.Offer.frame(o), fs})
      +mk = {H.jumps.makes(bs, r, fs, u, d, G.inside(j, bs, T.Offer.frame(o), x, r, fs, i, u, d, e, G.jump.of(bs, i, u, c, d, Fi.hop.of(bs, i, u, c, d, h)))) : N.Makes(bs, r, fs, d)}
      (r, (close(bs, s, xs, T.Task{own, J.Hand.waits(own, l), T.Point.waits{id, o, r, fs}, es}, ys, ss, ck, full(bs, s, own, J.Hand.waits(own, l), T.Point.waits{id, o, r, fs}, es, waits.real(bs, s, own, J.Hand.waits(own, l), id, o, r, fs, es, T.Call.frames(c), d, mk, w, (%less.last(xs, own, l, c, id, o, q, fs, es, ys, Li.nice.wants(S.Tasks.at(xs, At(own, l, c, e1), ys), ss, ck, n)) : T.Task.fine(bs, s, T.Task{own, J.Hand.waits(own, l), T.Point.waits{id, o, r, fs}, _}); f)), small.waits(own, bs, s, id, o, r, fs)), m, Li.nice.waits(xs, own, l, c, id, o, q, r, fs, es, ys, ss, ck, n)),
        (mk, ((j, e),
          away.none(own, xs, l, T.Point.waits{id, o, r, fs}, es, c, e1, ys, Li.suits(xs, own, T.Hand.runs{l}, T.Point.call{c}, e1, ys, ss, ck, n), Li.nice.lanes(S.Tasks.at(xs, At(own, l, c, e1), ys), ss, ck, n))))))

def waits(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +x: Fl.Val, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), right: V.Right(bs, s),
  op: Open(bs, s, xs, At(own, l, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])), ys, ss, ck),
  a: Gc.And(T.Offer.comes(bs, o), Gc.And(J.Hop(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d), Gc.And(T.Call.suits(bs, d), {Tk.Phase.is_self(q) == False{} : Bool})))) -> Waited(bs, s, xs, ys, ss, ck, own, l, x, id, o, q, fs, d, i, u, es):
  ((k, (w1, (w2, _))), (m, n)) = op
  (f, (+h, (g, _))) = a
  waits.if(bs, s, xs, ys, ss, ck, own, l, x, id, o, q, fs, d, i, u, es, right, (w1, w2), m, n, h,
    Wr.waits.whole(bs, s, own, l, x, fs, es, id, o, q, i, u, d, J.Hand.waits(own, l), G.fine.of(bs, o, f), away.of(own, l), k, G.jump.of(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d, Fi.hop.of(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d, h)), g))

# A free lane takes an offer
# --------------------------

# what a frame that waits says, as data
def Open.is(+bs: T.Blocks(), +p: T.Point, +o: T.Offer, +fs: T.Frames()) -> Data:
  Gc.And(T.Offer.fine(bs, o), Ph.Over(T.Point.stay(p), Con{T.Offer.frame(o), fs}))

def is.of(q: T.Phase, +id: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +o: T.Offer, +fs: T.Frames(), w: {Tk.Phase.is_self(q) == False{} : Bool}, h: T.Entry.fine(bs, s, p, T.Entry{id, o, q, fs})) -> Open.is(bs, p, o, fs):
  match q:
    case T.Phase.open{}:
      (a, b) = h
      (a, B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, b))
    case T.Phase.given{}:
      (a, b) = h
      (a, B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, b))
    case T.Phase.self{+r}:
      K.ft(Open.is(bs, p, o, fs), w)

def is.to(q: T.Phase, +id: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +o: T.Offer, +fs: T.Frames(), w: {Tk.Phase.is_self(q) == False{} : Bool}, h: Open.is(bs, p, o, fs)) -> T.Entry.fine(bs, s, p, T.Entry{id, o, q, fs}):
  match q:
    case T.Phase.open{}:
      (a, b) = h
      (a, B.over.on(T.Point.stay(p), Con{T.Offer.frame(o), fs}, b))
    case T.Phase.given{}:
      (a, b) = h
      (a, B.over.on(T.Point.stay(p), Con{T.Offer.frame(o), fs}, b))
    case T.Phase.self{+r}:
      K.ft(T.Entry.fine(bs, s, p, T.Entry{id, o, T.Phase.self{r}, fs}), w)

def Seen(+bs: T.Blocks(), +p: T.Point, +o: T.Offer, +fs: T.Frames(), +n: Nat) -> Data:
  Gc.And(Gc.Le(n, E.Len(fs)), Open.is(bs, p, o, fs))

def mid.nil(+more: J.Entries(), +n: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +w: {Tk.Phase.is_self(q) == False{} : Bool}, +a: Gc.Le(n, E.Len(fs)), +b: Open.is(bs, p, o, fs), c: T.Entries.fine(more, bs, s, p, T.Entry.depth(T.Entry{id, o, q, fs}))) ->
  T.Entries.fine(Con{T.Entry{id, o, q, fs}, more}, bs, s, p, n) & Seen(bs, p, o, fs, n):
  ((a, (is.to(q, id, bs, s, p, o, fs, w, b), c)), (a, b))

def mid.con(+x: T.Entry, +zs: J.Entries(), +n: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +o: T.Offer, +fs: T.Frames(), +a: Gc.Le(n, E.Len(T.Entry.under(x))), b: T.Entry.fine(bs, s, p, x), ih: T.Entries.fine(zs, bs, s, p, T.Entry.depth(x)) & Seen(bs, p, o, fs, T.Entry.depth(x))) ->
  T.Entries.fine(Con{x, zs}, bs, s, p, n) & Seen(bs, p, o, fs, n):
  (c, (d, e)) = ih
  ((a, (b, c)), (K.le.trans(n, E.Len(T.Entry.under(x)), E.Len(fs), a, K.le.trans(E.Len(T.Entry.under(x)), T.Entry.depth(x), E.Len(fs), E.le.pred(E.Len(T.Entry.under(x)), T.Entry.depth(x), E.under.depth(x)), d)), e))

def mid(es: J.Entries(), +more: J.Entries(), +n: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +w: {Tk.Phase.is_self(q) == False{} : Bool}, h: T.Entries.fine(List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more}), bs, s, p, n)) ->
  T.Entries.fine(List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more}), bs, s, p, n) & Seen(bs, p, o, fs, n):
  match es:
    case Nil{}:
      (a, (b, c)) = h
      mid.nil(more, n, bs, s, p, id, o, q, fs, w, a, is.of(q, id, bs, s, p, o, fs, w, b), c)
    case Con{+x, +rest}:
      (a, (b, c)) = h
      mid.con(x, List.append(&2, T.Entry, rest, Con{T.Entry{id, o, q, fs}, more}), n, bs, s, p, o, fs, a, b, mid(rest, more, T.Entry.depth(x), bs, s, p, id, o, q, fs, w, c))

# the frames that stay are good
def good.waits(-bs: T.Blocks(), -o: T.Offer, -r: Nc.Beside, +fs: T.Frames(), +r1: Nc.Beside, h: T.Offer.comes(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & G.Good(Nc.Beside.frames(r1, fs))) -> (T.Offer.comes(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & G.Good(Nc.Beside.frames(r1, fs))) & G.Good(fs):
  (a, (b, +g)) = h
  ((a, (b, g)), G.good.over(Nc.Beside.frames(r1, fs), fs, g, G.beside.over(r1, fs)))

def good.call(+bs: T.Blocks(), +c: Ss.Call, +h: T.Call.suits(bs, c)) -> T.Call.suits(bs, c) & G.Good(T.Call.frames(c)):
  (h, G.good.frames(c, K.p2.fst({Ss.Call.is_good(c) == True{} : Bool}, T.There(bs, c), h)))

def good.keep(p: T.Point, h: T.Hand, +bs: T.Blocks(), k: T.Point.suits(bs, p, h)) -> T.Point.suits(bs, p, h) & G.Good(T.Point.stay(p)):
  match p h:
    case T.Point.call{+c} T.Hand.runs{+l}:
      good.call(bs, c, k)
    case T.Point.call{+c} T.Hand.parks{}:
      Empty.absurd(Empty & G.Good(T.Call.frames(c)), k)
    case T.Point.call{+c} T.Hand.leaves{+l}:
      Empty.absurd(Empty & G.Good(T.Call.frames(c)), k)
    case T.Point.call{+c} T.Hand.left{}:
      Empty.absurd(Empty & G.Good(T.Call.frames(c)), k)
    case T.Point.waits{+id, +o, +r, +fs} T.Hand.runs{+l}:
      Empty.absurd(Empty & G.Good(fs), k)
    case T.Point.waits{+id, +o, +r, +fs} T.Hand.parks{}:
      good.waits(bs, o, r, fs, r, k)
    case T.Point.waits{+id, +o, +r, +fs} T.Hand.leaves{+l}:
      good.waits(bs, o, r, fs, r, k)
    case T.Point.waits{+id, +o, +r, +fs} T.Hand.left{}:
      good.waits(bs, o, r, fs, r, k)

# the task, and the new one
def Both(+bs: T.Blocks(), +s: Fl.Step, +t: T.Task, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat) -> Type:
  Ok(bs, s, t) & Ok(bs, s, T.Task.new(id, o, fs, l))

def both.sure(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +us: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +l: Nat, +z: {Tk.Phase.is_self(q) == False{} : Bool},
  c: T.Task.comes(bs, s, own, p) & Bl.Sure(own, bs), g: T.Point.suits(bs, p, h) & G.Good(T.Point.stay(p)), e: T.Entries.fine(us, bs, T.Task.start(bs, s, own), p, T.Own.depth(own)) & Seen(bs, p, o, fs, T.Own.depth(own)), +r: Real(own, bs, s, Of.Point.all(p)), +sm: Of.Small.at(own, p, bs, s)) -> Both(bs, s, T.Task{own, h, p, us}, id, o, fs, l):
  (c1, +c2) = c
  (g1, +g2) = g
  (e1, (+e2, +e3)) = e
  (+e4, +e5) = e3
  +s0 = T.Task.start(bs, s, own)
  (full(bs, s, own, h, p, us, ((c1, (g1, e1)), r), sm), (G.new.of(q, bs, s0, s, p, id, o, fs, l, z, g2, is.to(q, id, bs, s0, p, o, fs, z, e3)), Of.new()(bs)(s)(l)(id)(o)(fs)(Of.real.of(own, bs, s, p, o, fs, e4, e5, e2, c2, r))))

def seen.deep(+bs: T.Blocks(), +p: T.Point, +o: T.Offer, +fs: T.Frames(), +n: Nat, h: Seen(bs, p, o, fs, n)) -> Gc.Le(n, E.Len(T.Point.stay(p))):
  (+m, (_, +v)) = h
  Bl.deep(p, T.Offer.frame(o), fs, n, m, v)

def both.of(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +us: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +l: Nat, +z: {Tk.Phase.is_self(q) == False{} : Bool},
  c: T.Task.comes(bs, s, own, p), g: T.Point.suits(bs, p, h) & G.Good(T.Point.stay(p)), e: T.Entries.fine(us, bs, T.Task.start(bs, s, own), p, T.Own.depth(own)) & Seen(bs, p, o, fs, T.Own.depth(own)), +r: Real(own, bs, s, Of.Point.all(p)), +sm: Of.Small.at(own, p, bs, s)) -> Both(bs, s, T.Task{own, h, p, us}, id, o, fs, l):
  (e1, +e2) = e
  both.sure(bs, s, own, h, p, us, id, o, q, fs, l, z, Bl.sure(own, bs, s, p, seen.deep(bs, p, o, fs, T.Own.depth(own), e2), c), g, (e1, e2), r, sm)

def both(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +more: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +l: Nat, +z: {Tk.Phase.is_self(q) == False{} : Bool}, k: Ok(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})})) ->
  Both(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}, id, o, fs, l):
  ((c, (g, e)), (r1, (r2, +sm))) = k
  both.of(bs, s, own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more}), id, o, q, fs, l, z, c, good.keep(p, h, bs, g), mid(es, more, T.Own.depth(own), bs, T.Task.start(bs, s, own), p, id, o, q, fs, z, e), (r1, r2), sm)

def add.oks.con(+x: T.Task, +rest: P.Ts(), +t: T.Task, +ys: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, a: Ok(bs, s, x) & Oks(bs, s, rest), b: Both(bs, s, t, id, o, fs, l), c: Oks(bs, s, ys)) -> Oks(bs, s, Con{x, Con{T.Task.new(id, o, fs, l), S.Tasks.at(rest, t, ys)}}):
  (a1, a2) = a
  (b1, b2) = b
  oks.con(x, Con{T.Task.new(id, o, fs, l), S.Tasks.at(rest, t, ys)}, bs, s, a1, oks.con(T.Task.new(id, o, fs, l), S.Tasks.at(rest, t, ys), bs, s, b2, join(rest, Con{t, ys}, bs, s, a2, oks.con(t, ys, bs, s, b1, c))))

def add.oks(xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, a: Oks(bs, s, xs), b: Both(bs, s, t, id, o, fs, l), c: Oks(bs, s, ys)) -> Oks(bs, s, J.Tasks.add(S.Tasks.at(xs, t, ys), T.Task.new(id, o, fs, l))):
  match xs:
    case Nil{}:
      (b1, b2) = b
      oks.con(t, Con{T.Task.new(id, o, fs, l), ys}, bs, s, b1, oks.con(T.Task.new(id, o, fs, l), ys, bs, s, b2, c))
    case Con{+x, +rest}:
      add.oks.con(x, rest, t, ys, bs, s, id, o, fs, l, oks.un(x, rest, bs, s, a), b, c)

def add.nice(ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, a: Li.Nice(ts, ss, ck), h: S.Has(S.Tasks.names(ts), T.Named{id, o}), +n: J.Lane.none(ts, l), +m: J.Ids.none(L.On(T.Tasks.owns(ts), T.Said.ids(ss)), id)) -> Li.Nice(J.Tasks.add(ts, T.Task.new(id, o, fs, l)), ss, ck):
  match ts:
    case Nil{}:
      Empty.absurd(Li.Nice(Nil{}, ss, ck), h)
    case Con{+t, +rest}:
      Li.nice.add(t, rest, ss, ck, id, o, fs, l, a, h, L.has.none(T.Tasks.lanes(Con{t, rest}), l, n), L.has.none(L.On(T.Tasks.owns(Con{t, rest}), T.Said.ids(ss)), id, m))

def entry.name(+own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +more: J.Entries()) -> S.Has(S.Task.names(T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}), T.Named{id, o}):
  +e = List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})
  L.has.r(S.Own.names(own), L.Join(S.Point.names(p), S.Entries.names(e)), T.Named{id, o}, L.has.r(S.Point.names(p), S.Entries.names(e), T.Named{id, o},
    (%Equal.sym(L.Names(), S.Entries.names(e), L.Join(S.Entries.names(es), Con{T.Named{id, o}, S.Entries.names(more)}), Li.names.app(es, Con{T.Entry{id, o, q, fs}, more})) : S.Has(_, T.Named{id, o}); L.has.r(S.Entries.names(es), Con{T.Named{id, o}, S.Entries.names(more)}, T.Named{id, o}, Inl{{==}}))))

def takes.close(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, b: Both(bs, s, t, id, o, fs, l), r: Rest(bs, s, xs, ys, ss, ck), n: Li.Nice(J.Tasks.add(S.Tasks.at(xs, t, ys), T.Task.new(id, o, fs, l)), ss, ck)) ->
  J.Means(bs, s, T.All{J.Tasks.add(S.Tasks.at(xs, t, ys), T.Task.new(id, o, fs, l)), ss, ck}):
  (x, (y, (v, c))) = r
  means.of(bs, s, J.Tasks.add(S.Tasks.at(xs, t, ys), T.Task.new(id, o, fs, l)), ss, ck, add.oks(xs, t, ys, bs, s, id, o, fs, l, x, b, y), v, c, n)

def takes(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +more: J.Entries(), +l: Nat,
  op: Open(bs, s, xs, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}, ys, ss, ck), a: J.Jump.asks(J.Jump.takes{own, h, p, es, id, o, q, fs, more, l}, bs, S.Tasks.at(xs, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}, ys), ss)) ->
  J.Jump.gives(J.Jump.takes{own, h, p, es, id, o, q, fs, more, l}, bs, s, xs, ys, ss, ck):
  (k, (m, n)) = op
  (a1, (a2, a3)) = a
  +t : T.Task = T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}
  takes.close(bs, s, xs, t, ys, ss, ck, id, o, fs, l, both(bs, s, own, h, p, es, more, id, o, q, fs, l, a1, k), m, add.nice(S.Tasks.at(xs, t, ys), ss, ck, id, o, fs, l, n,
    (%Equal.sym(L.Names(), S.Tasks.names(S.Tasks.at(xs, t, ys)), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), S.Tasks.names(ys))), P.names.app(xs, Con{t, ys})) : S.Has(_, T.Named{id, o}); L.has.r(S.Tasks.names(xs), L.Join(S.Task.names(t), S.Tasks.names(ys)), T.Named{id, o}, L.has.l(S.Task.names(t), S.Tasks.names(ys), T.Named{id, o}, entry.name(own, h, p, es, id, o, q, fs, more)))),
    a2, a3))

# A task ends
# -----------

# the walk of the lane from the call beside to the call that gives its value
def walk.above(+bs: T.Blocks(), +o: T.Offer, +fs: T.Frames(), +c: Ss.Call, h: N.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))) ->
  T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)):
  (+n, (e, a)) = h
  (n, (e, a))

def Ended(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +l: Nat, +y: Fl.Val) -> Type:
  J.Means(bs, s, T.All{P.Join(xs, ys), Con{T.Said{id, o, y}, ss}, ck}) & J.Lane.none(P.Join(xs, ys), l)

def said.nice(xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +c: Ss.Call, +es: J.Entries(), +y: Fl.Val, a: Li.Nice(S.Tasks.at(xs, At(Some{T.Own{id, o, fs}}, l, c, es), ys), ss, ck)) -> Li.Nice(P.Join(xs, ys), Con{T.Said{id, o, y}, ss}, ck):
  match xs:
    case Nil{}:
      ((c1, _), _) = a
      Empty.absurd(Li.Nice(ys, Con{T.Said{id, o, y}, ss}, ck), c1)
    case Con{+t, +rest}:
      Li.nice.said(t, rest, ys, ss, ck, id, o, fs, T.Hand.runs{l}, T.Point.call{c}, es, y, a)

def takes.run(+bs: T.Blocks(), +o: T.Offer, +fs: T.Frames(), +y: Fl.Val, a: T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), Nc.Beside.frames(T.Offer.beside(o), fs))) ->
  T.Comes(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.ret(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs))):
  %C.give.step(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs)) : T.Comes(bs, T.Beside.go(T.Offer.beside(o), fs), _)
  B.above.comes(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), Nc.Beside.frames(T.Offer.beside(o), fs), a)

def takes.of(-bs: T.Blocks(), -s: Fl.Step, +o: T.Offer, +fs: T.Frames(), +y: Fl.Val, r: V.Right(bs, s), w: V.Real(bs, s, o), c: T.Comes(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.ret(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs)))) -> Wr.Takes(bs, o):
  (_, (_, t)) = r
  t(o)(fs)(y)(w)(c)

def said.close(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +l: Nat, +y: Fl.Val, v: T.Said.one(bs, o, y), m: Rest(bs, s, xs, ys, ss, ck),
  n: Li.Nice(P.Join(xs, ys), Con{T.Said{id, o, y}, ss}, ck), z: J.Lane.none(P.Join(xs, ys), l)) -> Ended(bs, s, xs, ys, ss, ck, id, o, l, y):
  (a, (b, (c, d))) = m
  (close.less(bs, s, xs, ys, Con{T.Said{id, o, y}, ss}, ck, (a, (b, ((v, c), d))), n), z)

def said.two(+bs: T.Blocks(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +y: Fl.Val, +es: J.Entries(), +n: N.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), Nc.Beside.frames(T.Offer.beside(o), fs)),
  right: V.Right(bs, s), w: V.Waited(bs, s, T.Offer.frame(o)), c: TwoIn(bs, o, fs, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}), g: T.Call.suits(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))),
  e: T.Entries.fine(es, bs, T.Task.start(bs, s, Some{T.Own{id, o, fs}}), T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}, T.Own.depth(Some{T.Own{id, o, fs}}))) -> T.Said.one(bs, o, y):
  ((f, _), c2) = c
  +us = Nc.Beside.frames(T.Offer.beside(o), fs)
  +d = Ss.Give.call(y, us)
  +up = {E.up.of(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, d), us, walk.above(bs, o, fs, d, n)) : E.Up(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, d), us)}
  Wr.said.whole(bs, s, id, o, fs, l, y, es, takes.of(bs, s, o, fs, y, right, Of.waited.real(bs, s, o, f, w), takes.run(bs, o, fs, y, E.up.to(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, d), us, up))), E.up.to(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, d), us, up), (Inr{c2}, (g, e)))

def said(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +y: Fl.Val, +es: J.Entries(), right: V.Right(bs, s),
  op: Open(bs, s, xs, At(Some{T.Own{id, o, fs}}, l, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs)), es), ys, ss, ck), +a: N.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), Nc.Beside.frames(T.Offer.beside(o), fs))) -> Ended(bs, s, xs, ys, ss, ck, id, o, l, y):
  (((c, (g, e)), (w, _)), (m, +n)) = op
  +d = Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))
  +t : T.Task = At(Some{T.Own{id, o, fs}}, l, d, es)
  said.close(bs, s, xs, ys, ss, ck, id, o, l, y, said.two(bs, s, id, o, fs, l, y, es, a, right, w, in.two(bs, o, fs, T.Point.call{d}, Bl.works(bs, o, fs, T.Point.call{d}, +q => Bl.gives.not(bs, o, fs, y, q), c)), g, e), m, said.nice(xs, ys, ss, ck, id, o, fs, l, d, es, y, n), Li.lane.free(xs, t, ys, l, {==}, Li.nice.lanes(S.Tasks.at(xs, t, ys), ss, ck, n)))

def drop.none(h: T.Hand, +own: T.Own, +p: T.Point, +es: J.Entries(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, a: T.Tasks.lead(Con{T.Task{Some{own}, h, p, es}, ys})) -> Li.Nice(ys, ss, ck):
  match h:
    case T.Hand.runs{+l}:
      Empty.absurd(Li.Nice(ys, ss, ck), a)
    case T.Hand.parks{}:
      Empty.absurd(Li.Nice(ys, ss, ck), a)
    case T.Hand.leaves{+l}:
      Empty.absurd(Li.Nice(ys, ss, ck), a)
    case T.Hand.left{}:
      Empty.absurd(Li.Nice(ys, ss, ck), a)

def drop.nice(xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: T.Own, +h: T.Hand, +p: T.Point, +es: J.Entries(), a: Li.Nice(S.Tasks.at(xs, T.Task{Some{own}, h, p, es}, ys), ss, ck)) -> Li.Nice(P.Join(xs, ys), ss, ck):
  match xs:
    case Nil{}:
      ((c1, _), _) = a
      drop.none(h, own, p, es, ys, ss, ck, c1)
    case Con{+t, +rest}:
      Li.nice.drop(t, rest, T.Task{Some{own}, h, p, es}, ys, ss, ck, a)

def drop.lanes(h: T.Hand, +xs: P.Ts(), +own: Maybe<&2, T.Own>, +p: T.Point, +es: J.Entries(), +ys: P.Ts(), a: L.Once(T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)))) -> J.Lanes.none(T.Hand.lane(h), P.Join(xs, ys)):
  match h:
    case T.Hand.runs{+l}:
      (Li.lane.free(xs, T.Task{own, T.Hand.runs{l}, p, es}, ys, l, {==}, a), Unit{})
    case T.Hand.leaves{+l}:
      (Li.lane.free(xs, T.Task{own, T.Hand.leaves{l}, p, es}, ys, l, {==}, a), Unit{})
    case T.Hand.parks{}:
      Unit{}
    case T.Hand.left{}:
      Unit{}

def drops(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: T.Own, +h: T.Hand, +p: T.Point, +es: J.Entries(), op: Open(bs, s, xs, T.Task{Some{own}, h, p, es}, ys, ss, ck)) -> J.Jump.gives(J.Jump.drops{own, h, p, es}, bs, s, xs, ys, ss, ck):
  (_, (m, +n)) = op
  (close.less(bs, s, xs, ys, ss, ck, m, drop.nice(xs, ys, ss, ck, own, h, p, es, n)), drop.lanes(h, xs, Some{own}, p, es, ys, Li.nice.lanes(S.Tasks.at(xs, T.Task{Some{own}, h, p, es}, ys), ss, ck, n)))

# THE LAW
# -------

def whole(k: J.Jump, +bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, right: V.Right(bs, s), op: Open(bs, s, xs, J.Jump.task(k), ys, ss, ck), a: J.Jump.asks(k, bs, S.Tasks.at(xs, J.Jump.task(k), ys), ss), m: J.Jump.words(k, bs, s)) -> J.Jump.gives(k, bs, s, xs, ys, ss, ck):
  match k m:
    case J.Jump.runs{+own, +l, +c, +d, +i, +u, +es, +more} _:
      runs(bs, s, xs, ys, ss, ck, own, l, c, d, i, u, es, more, op, a)
    case J.Jump.values{+own, +l, +c, +v, +es} +m:
      values(bs, s, xs, ys, ss, ck, own, l, c, v, es, op, a, m)
    case J.Jump.passes{+own, +l, +c, +d, +es} _:
      passes(bs, s, xs, ys, ss, ck, own, l, c, d, es, op, a)
    case J.Jump.enters{+id, +o, +fs, +l, +d, +i, +u, +es} _:
      enters(bs, s, xs, ys, ss, ck, id, o, fs, l, d, i, u, es, op, a)
    case J.Jump.waits{+own, +l, +x, +id, +o, +q, +fs, +d, +i, +u, +es} _:
      waits(bs, s, xs, ys, ss, ck, own, l, x, id, o, q, fs, d, i, u, es, right, op, a)
    case J.Jump.gets{+own, +h, +id, +o, +r, +fs, +es, +l, +q, +y, +vs, +ws} +m:
      gets(bs, s, xs, ys, ss, ck, own, h, id, o, r, fs, es, l, q, y, vs, ws, right, m, op, a)
    case J.Jump.alone{+h, +id, +o, +r, +fs, +es, +d} +m:
      alone(bs, s, xs, ys, ss, ck, h, id, o, r, fs, es, d, op, a, m)
    case J.Jump.again{+own, +h, +id, +o, +r, +fs, +es, +l, +d} +m:
      again(bs, s, xs, ys, ss, ck, own, h, id, o, r, fs, es, l, d, op, a, m)
    case J.Jump.late{+c, +es, +id, +o, +r, +fs, +more, +q, +y, +vs, +ws} +m:
      late(bs, s, xs, ys, ss, ck, c, es, id, o, r, fs, more, q, y, vs, ws, right, m, op, a)
    case J.Jump.offers{+own, +l, +c, +es, +id, +o, +fs} _:
      offers(bs, s, xs, ys, ss, ck, own, l, c, es, id, o, fs, op, a)
    case J.Jump.closes{+own, +l, +c, +es, +f, +fs} _:
      closes(bs, s, xs, ys, ss, ck, own, l, c, es, f, fs, op, a)
    case J.Jump.given{+own, +h, +p, +es, +id, +o, +q, +z, +fs, +more} _:
      given(bs, s, xs, ys, ss, ck, own, h, p, es, id, o, q, z, fs, more, op, a)
    case J.Jump.left{+own, +l, +id, +o, +r, +fs, +es} _:
      left(bs, s, xs, ys, ss, ck, own, l, id, o, r, fs, es, op)
    case J.Jump.takes{+own, +h, +p, +es, +id, +o, +q, +fs, +more, +l} _:
      takes(bs, s, xs, ys, ss, ck, own, h, p, es, id, o, q, fs, more, l, op, a)
    case J.Jump.said{+id, +o, +fs, +l, +y, +es} _:
      said(bs, s, xs, ys, ss, ck, id, o, fs, l, y, es, right, op, a)
    case J.Jump.drops{+own, +h, +p, +es} _:
      drops(bs, s, xs, ys, ss, ck, own, h, p, es, op)

# LAW: AT EACH JUMP THE LANES STILL DO WHAT THE PROGRAM DOES
def jump() -> J.Jump.law():
  +bs => +s => +k => +xs => +ys => +ss => +ck => r => h => a => m => whole(k, bs, s, xs, ys, ss, ck, r, open(bs, s, xs, J.Jump.task(k), ys, ss, ck, h), a, m)

# A stop, the way back and a new checkpoint
# -----------------------------------------

def stop.real(ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +bs: T.Blocks(), +s: Fl.Step, r: N.All.real(T.All{ts, ss, ck}, bs, s)) -> N.All.real(T.All.stop(T.All{ts, ss, ck}), bs, s):
  match ts:
    case Nil{}:
      r
    case Con{T.Task{+own, +h, +p, +es}, +rest}:
      ((a, _), _) = r
      ((a, Unit{}), Unit{})

def stop.with(+bs: T.Blocks(), +s: Fl.Step, +ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: J.Means(bs, s, T.All{ts, ss, ck}), f: S.Stop.fine()) -> J.Means(bs, s, T.All.stop(T.All{ts, ss, ck})):
  (a, r) = h
  (f(bs)(s)(T.All{ts, ss, ck})(a), stop.real(ts, ss, ck, bs, s, r))

def stop.any(a: T.All, +bs: T.Blocks(), +s: Fl.Step, h: J.Means(bs, s, a)) -> J.Means(bs, s, T.All.stop(a)):
  match a:
    case T.All{+ts, +ss, +ck}:
      stop.with(bs, s, ts, ss, ck, h, P.stop())

def stop() -> J.Stop.law():
  +bs => +s => +a => h => stop.any(a, bs, s, h)

def back.real(ck: Maybe<&2, Ss.Call>, +ts: P.Ts(), +ss: J.Saids(), +bs: T.Blocks(), +s: Fl.Step, r: N.All.real(T.All{ts, ss, ck}, bs, s)) -> N.All.real(T.All.back(T.All{ts, ss, ck}), bs, s):
  match ck:
    case None{}:
      r
    case Some{+c}:
      (_, a) = r
      (((Unit{}, a), Unit{}), Unit{})

def back.with(+bs: T.Blocks(), +s: Fl.Step, +ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: J.Means(bs, s, T.All{ts, ss, ck}), f: S.Back.fine()) -> J.Means(bs, s, T.All.back(T.All{ts, ss, ck})):
  (a, r) = h
  (f(bs)(s)(T.All{ts, ss, ck})(a), back.real(ck, ts, ss, bs, s, r))

def back.any(a: T.All, +bs: T.Blocks(), +s: Fl.Step, h: J.Means(bs, s, a)) -> J.Means(bs, s, T.All.back(a)):
  match a:
    case T.All{+ts, +ss, +ck}:
      back.with(bs, s, ts, ss, ck, h, P.back())

def back() -> J.Back.law():
  +bs => +s => +a => h => back.any(a, bs, s, h)

def check.real(+bs: T.Blocks(), +s: Fl.Step, +c: Ss.Call, +es: J.Entries(), +ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, r: N.All.real(T.All{Con{At(None{}, 0n, c, es), ts}, ss, ck}, bs, s)) -> N.All.real(T.All{Con{At(None{}, 0n, c, es), ts}, ss, Some{c}}, bs, s):
  (((_, +a), b), _) = r
  (((Unit{}, a), b), a)

def check.with(+bs: T.Blocks(), +s: Fl.Step, +c: Ss.Call, +es: J.Entries(), +ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: J.Means(bs, s, T.All{Con{At(None{}, 0n, c, es), ts}, ss, ck}), f: S.Check.fine()) -> J.Means(bs, s, T.All{Con{At(None{}, 0n, c, es), ts}, ss, Some{c}}):
  (a, r) = h
  (f(bs)(s)(0n)(c)(es)(ts)(ss)(ck)(a), check.real(bs, s, c, es, ts, ss, ck, r))

def check() -> J.Check.law():
  +bs => +s => +c => +es => +ts => +ss => +ck => h => check.with(bs, s, c, es, ts, ss, ck, h, P.check())
