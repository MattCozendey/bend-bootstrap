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
import ./lanes_state.bend as T
import ./lanes_tasks.bend as Tk
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_waits.bend as Tw
import ./lanes_tasks_gets.bend as Tg
import ./lanes_wrong.bend as Wr
import ./lanes_all.bend as S
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as P
import ./lanes_all_more.bend as M
import ./lanes_offer_real.bend as Of
import ./lanes_now.bend as N
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_lists.bend as Li
import ./lanes_jump_fine.bend as Fi
import ./lanes_jump_late.bend as Lt

# All, apart at one task
# ----------------------

def Ok(+bs: T.Blocks(), +s: Fl.Step, +t: T.Task) -> Type:
  T.Task.fine(bs, s, t) & Of.Own.real(bs, s, S.Task.own(t))

def Oks(+bs: T.Blocks(), +s: Fl.Step, +ts: P.Ts()) -> Type:
  T.Tasks.fine(ts, bs, s) & N.Owns.real(ts, bs, s)

# the tasks around it, the values and the checkpoint
def Rest(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>) -> Type:
  Oks(bs, s, xs) & Oks(bs, s, ys) & T.Said.fine(ss, bs) & T.Check.comes(bs, s, ck)

def real.con(x: T.Task, +rest: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, h: N.Owns.real(Con{x, rest}, bs, s)) -> Of.Own.real(bs, s, S.Task.own(x)) & N.Owns.real(rest, bs, s):
  match x:
    case T.Task{_, _, _, _}:
      h

def real.of(x: T.Task, +rest: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, a: Of.Own.real(bs, s, S.Task.own(x)), b: N.Owns.real(rest, bs, s)) -> N.Owns.real(Con{x, rest}, bs, s):
  match x:
    case T.Task{_, _, _, _}:
      (a, b)

def oks.con(+x: T.Task, +rest: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, a: Ok(bs, s, x), b: Oks(bs, s, rest)) -> Oks(bs, s, Con{x, rest}):
  (a1, a2) = a
  (b1, b2) = b
  ((a1, b1), real.of(x, rest, bs, s, a2, b2))

def oks.un.if(+x: T.Task, +rest: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, a: T.Task.fine(bs, s, x), b: T.Tasks.fine(rest, bs, s), r: Of.Own.real(bs, s, S.Task.own(x)) & N.Owns.real(rest, bs, s)) -> Ok(bs, s, x) & Oks(bs, s, rest):
  (r1, r2) = r
  ((a, r1), (b, r2))

def oks.un(+x: T.Task, +rest: P.Ts(), +bs: T.Blocks(), +s: Fl.Step, h: Oks(bs, s, Con{x, rest})) -> Ok(bs, s, x) & Oks(bs, s, rest):
  ((a, b), r) = h
  oks.un.if(x, rest, bs, s, a, b, real.con(x, rest, bs, s, r))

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

def open.with(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: Split(bs, s, xs, t, ys), a: T.Said.fine(ss, bs), b: T.Check.comes(bs, s, ck), n: Li.Nice(S.Tasks.at(xs, t, ys), ss, ck)) -> Open(bs, s, xs, t, ys, ss, ck):
  (x, (k, y)) = h
  (k, ((x, (y, (a, b))), n))

def open(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: J.Means(bs, s, T.All{S.Tasks.at(xs, t, ys), ss, ck})) -> Open(bs, s, xs, t, ys, ss, ck):
  ((f, (v, (o, (n, c)))), r) = h
  open.with(bs, s, xs, t, ys, ss, ck, split(xs, t, ys, bs, s, (f, r)), v, c, (o, P.text.of(S.Tasks.at(xs, t, ys), ss, n)))

def means.of(+bs: T.Blocks(), +s: Fl.Step, +ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: Oks(bs, s, ts), a: T.Said.fine(ss, bs), b: T.Check.comes(bs, s, ck), n: Li.Nice(ts, ss, ck)) -> J.Means(bs, s, T.All{ts, ss, ck}):
  (f, r) = h
  (o, m) = n
  ((f, (a, (o, (P.text.to(ts, ss, m), b)))), r)

def close(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +u: T.Task, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, k: Ok(bs, s, u), r: Rest(bs, s, xs, ys, ss, ck), n: Li.Nice(S.Tasks.at(xs, u, ys), ss, ck)) -> J.Means(bs, s, T.All{S.Tasks.at(xs, u, ys), ss, ck}):
  (x, (y, (a, b))) = r
  means.of(bs, s, S.Tasks.at(xs, u, ys), ss, ck, join(xs, Con{u, ys}, bs, s, x, oks.con(u, ys, bs, s, k, y)), a, b, n)

# without the task
def close.less(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, r: Rest(bs, s, xs, ys, ss, ck), n: Li.Nice(P.Join(xs, ys), ss, ck)) -> J.Means(bs, s, T.All{P.Join(xs, ys), ss, ck}):
  (x, (y, (a, b))) = r
  means.of(bs, s, P.Join(xs, ys), ss, ck, join(xs, ys, bs, s, x, y), a, b, n)

# Nothing is wrong
# ----------------

def never(-X: Type, own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, r: J.Right(bs, s), o: Of.Own.real(bs, s, own), w: Wr.Wrong(bs, s, own)) -> X:
  match own:
    case None{}:
      (a, _) = r
      (+n, q) = w
      Empty.absurd(X, a(n)(q))
    case Some{T.Own{_, +u, +fs}}:
      (_, (b, _)) = r
      Empty.absurd(X, b(u)(o)(w))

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

def task.two(own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, h: T.Task.comes(bs, s, own, p)) -> T.Task.comes(bs, s, own, p) & T.Task.comes(bs, s, own, p):
  match own:
    case None{}:
      comes.two(bs, s, T.Point.step(bs, p), h)
    case Some{T.Own{_, +o, +fs}}:
      in.two(bs, o, fs, p, h)

def waits.two(+bs: T.Blocks(), +t: Fl.Step, +under: T.Frames(), +f: Fl.Frame, h: Of.Waits(bs, t, under, f)) -> Of.Waits(bs, t, under, f) & Of.Waits(bs, t, under, f):
  (+p, (+gs, ((+n, +a), ((+us, +b), (+vs, +c))))) = h
  ((p, (gs, ((n, a), ((us, b), (vs, c))))), (p, (gs, ((n, a), ((us, b), (vs, c))))))

def waits.above.two(+bs: T.Blocks(), +t: Fl.Step, +under: T.Frames(), +f: Fl.Frame, h: Of.Waits.above(bs, t, under, f)) -> Of.Waits.above(bs, t, under, f) & Of.Waits.above(bs, t, under, f):
  (+p, (+gs, ((+n, (+a, +d)), ((+us, +b), (+vs, +c))))) = h
  ((p, (gs, ((n, (a, d)), ((us, b), (vs, c))))), (p, (gs, ((n, (a, d)), ((us, b), (vs, c))))))

def real.zero(+bs: T.Blocks(), +s: Fl.Step, +o: T.Offer, +f: G.Fine(bs, o), w: Of.Waits(bs, s, Nil{}, T.Offer.frame(o)) & Of.Waits(bs, s, Nil{}, T.Offer.frame(o))) -> Of.Is.real(0n, bs, s, o) & Of.Is.real(0n, bs, s, o):
  (a, b) = w
  ((G.fine.to(bs, o, f), a), (G.fine.to(bs, o, f), b))

def real.succ(+m: Nat, +bs: T.Blocks(), +s: Fl.Step, +o: T.Offer, +u: T.Offer, +fs: T.Frames(), +f: G.Fine(bs, o), r: Of.Is.real(m, bs, s, u) & Of.Is.real(m, bs, s, u),
  w: Of.Waits.above(bs, T.Beside.go(T.Offer.beside(u), fs), Nc.Beside.frames(T.Offer.beside(u), fs), T.Offer.frame(o)) & Of.Waits.above(bs, T.Beside.go(T.Offer.beside(u), fs), Nc.Beside.frames(T.Offer.beside(u), fs), T.Offer.frame(o))) -> Of.Is.real(1n+m, bs, s, o) & Of.Is.real(1n+m, bs, s, o):
  (a, b) = r
  (c, d) = w
  ((G.fine.to(bs, o, f), (u, (fs, (a, c)))), (G.fine.to(bs, o, f), (u, (fs, (b, d)))))

def is.two(k: Nat, +bs: T.Blocks(), +s: Fl.Step, +o: T.Offer, h: Of.Is.real(k, bs, s, o)) -> Of.Is.real(k, bs, s, o) & Of.Is.real(k, bs, s, o):
  match k:
    case 0n:
      (f, w) = h
      real.zero(bs, s, o, G.fine.of(bs, o, f), waits.two(bs, s, Nil{}, T.Offer.frame(o), w))
    case 1n+(+m):
      (f, (+u, (+fs, (r, w)))) = h
      real.succ(m, bs, s, o, u, fs, G.fine.of(bs, o, f), is.two(m, bs, s, u, r), waits.above.two(bs, T.Beside.go(T.Offer.beside(u), fs), Nc.Beside.frames(T.Offer.beside(u), fs), T.Offer.frame(o), w))

def real.pair(+k: Nat, +bs: T.Blocks(), +s: Fl.Step, +o: T.Offer, h: Of.Is.real(k, bs, s, o) & Of.Is.real(k, bs, s, o)) -> Of.Real(bs, s, o) & Of.Real(bs, s, o):
  (a, b) = h
  ((k, a), (k, b))

def real.some(+bs: T.Blocks(), +s: Fl.Step, +o: T.Offer, h: Of.Real(bs, s, o)) -> Of.Real(bs, s, o) & Of.Real(bs, s, o):
  (+k, r) = h
  real.pair(k, bs, s, o, is.two(k, bs, s, o, r))

def real.two(own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, h: Of.Own.real(bs, s, own)) -> Of.Own.real(bs, s, own) & Of.Own.real(bs, s, own):
  match own:
    case None{}:
      (Unit{}, Unit{})
    case Some{T.Own{_, +o, _}}:
      real.some(bs, s, o, h)

# The jumps
# ---------

def Tasks(+xs: P.Ts(), +t: T.Task, +ys: P.Ts()) -> P.Ts():
  S.Tasks.at(xs, t, ys)

def At(+own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: J.Entries()) -> T.Task:
  T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}

def runs(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +more: J.Entries(),
  o: Open(bs, s, xs, At(own, l, c, List.append(&2, T.Entry, es, more)), ys, ss, ck), a: J.Jump.asks(J.Jump.runs{own, l, c, d, i, u, es, more}, bs, S.Tasks.at(xs, At(own, l, c, List.append(&2, T.Entry, es, more)), ys), ss)) -> J.Becomes(bs, s, xs, At(own, l, d, es), ys, ss, ck):
  ((k, w), (r, n)) = o
  close(bs, s, xs, At(own, l, d, es), ys, ss, ck, (Fi.runs(bs, s, own, l, c, d, i, u, es, more, k, a), w), r, Li.nice.runs(xs, own, l, c, d, es, more, ys, ss, ck, n))

# only the call is another one
def nice.call(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: Li.Nice(S.Tasks.at(xs, At(own, l, c, es), ys), ss, ck)) -> Li.Nice(S.Tasks.at(xs, At(own, l, d, es), ys), ss, ck):
  Li.nice.runs(xs, own, l, c, d, es, Nil{}, ys, ss, ck, (%Equal.sym(J.Entries(), List.append(&2, T.Entry, es, Nil{}), es, K.app.nil(T.Entry, es)) : Li.Nice(S.Tasks.at(xs, At(own, l, c, _), ys), ss, ck); h))

def values(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +v: Fl.Val, +es: J.Entries(),
  o: Open(bs, s, xs, At(own, l, c, es), ys, ss, ck), a: J.Jump.asks(J.Jump.values{own, l, c, v, es}, bs, S.Tasks.at(xs, At(own, l, c, es), ys), ss)) -> J.Becomes(bs, s, xs, At(own, l, Ss.Give.call(v, T.Call.frames(c)), es), ys, ss, ck):
  ((k, w), (r, n)) = o
  close(bs, s, xs, At(own, l, Ss.Give.call(v, T.Call.frames(c)), es), ys, ss, ck, (Fi.values(bs, s, own, l, c, v, es, k, a), w), r, nice.call(xs, own, l, c, Ss.Give.call(v, T.Call.frames(c)), es, ys, ss, ck, n))

def enters(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(),
  op: Open(bs, s, xs, At(Some{T.Own{id, o, fs}}, l, T.Offer.enter(o, fs), es), ys, ss, ck), a: J.Jump.asks(J.Jump.enters{id, o, fs, l, d, i, u, es}, bs, S.Tasks.at(xs, At(Some{T.Own{id, o, fs}}, l, T.Offer.enter(o, fs), es), ys), ss)) -> J.Becomes(bs, s, xs, At(Some{T.Own{id, o, fs}}, l, d, es), ys, ss, ck):
  ((k, w), (r, n)) = op
  close(bs, s, xs, At(Some{T.Own{id, o, fs}}, l, d, es), ys, ss, ck, (Fi.enters(bs, s, id, o, fs, l, d, i, u, es, k, a), w), r, nice.call(xs, Some{T.Own{id, o, fs}}, l, T.Offer.enter(o, fs), d, es, ys, ss, ck, n))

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

def alone(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +d: Ss.Call,
  op: Open(bs, s, xs, T.Task{None{}, h, T.Point.waits{id, o, r, fs}, es}, ys, ss, ck), a: J.Jump.asks(J.Jump.alone{h, id, o, r, fs, es, d}, bs, S.Tasks.at(xs, T.Task{None{}, h, T.Point.waits{id, o, r, fs}, es}, ys), ss)) -> J.Becomes(bs, s, xs, At(None{}, 0n, d, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])), ys, ss, ck):
  ((k, w), (m, n)) = op
  (a1, (a2, (+a3, a4))) = a
  close(bs, s, xs, At(None{}, 0n, d, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])), ys, ss, ck, (Tg.alone.whole(bs, s, None{}, h, id, o, r, fs, es, d, k, a3, E.up.to(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs), a1), B.over.on(T.Call.frames(d), Nc.Beside.frames(r, fs), a2)), w), m,
    Li.nice.alone(xs, h, id, o, r, fs, es, d, ys, ss, ck, n, a4))

# the call beside again, in the lane l, with no entry for it
def again.fine(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +d: Ss.Call, +es: J.Entries(), +more: J.Entries(), k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{0n}, T.Point.call{d}, List.append(&2, T.Entry, es, more)})) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}):
  (a, (b, c)) = k
  (a, (b, Fi.first.part(es, more, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{d}, c)))

def again(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +d: Ss.Call,
  op: Open(bs, s, xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, ss, ck), a: J.Jump.asks(J.Jump.again{own, h, id, o, r, fs, es, l, d}, bs, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), ss)) -> J.Becomes(bs, s, xs, At(own, l, d, es), ys, ss, ck):
  ((k, w), (m, n)) = op
  (a1, (a2, (+a3, (a4, a5)))) = a
  close(bs, s, xs, At(own, l, d, es), ys, ss, ck, (again.fine(bs, s, own, l, d, es, [T.Entry{id, o, T.Phase.self{r}, fs}], Tg.alone.whole(bs, s, own, h, id, o, r, fs, es, d, k, a3, E.up.to(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs), a1), B.over.on(T.Call.frames(d), Nc.Beside.frames(r, fs), a2))), w), m,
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
  Oks(bs, s, xs) & Oks(bs, s, ys) & T.Check.comes(bs, s, ck)

def around(-bs: T.Blocks(), -s: Fl.Step, -xs: P.Ts(), -ys: P.Ts(), -ss: J.Saids(), -ck: Maybe<&2, Ss.Call>, r: Rest(bs, s, xs, ys, ss, ck)) -> Around(bs, s, xs, ys, ck) & T.Said.fine(ss, bs):
  (a, (b, (c, d))) = r
  ((a, (b, d)), c)

def Got(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +y: Fl.Val, +id: Nat, +ss: J.Saids()) -> Type:
  J.Becomes(bs, s, xs, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es), ys, ss, ck) & J.Ids.none(T.Tasks.wants(S.Tasks.at(xs, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es), ys)), id)

def got.if(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +y: Fl.Val, +id: Nat, +ss: J.Saids(), right: J.Right(bs, s), w: Of.Own.real(bs, s, own),
  k: Either<Wr.Wrong(bs, s, own), T.Task.fine(bs, s, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es))>, a: Around(bs, s, xs, ys, ck), v: T.Said.fine(ss, bs),
  n: Li.Nice(S.Tasks.at(xs, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es), ys), ss, ck), z: J.Ids.none(T.Tasks.wants(S.Tasks.at(xs, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es), ys)), id)) -> Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, ss):
  match k:
    case Inl{e}:
      never(Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, ss), own, bs, s, right, w, e)
    case Inr{f}:
      (a1, (a2, a3)) = a
      (close(bs, s, xs, At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es), ys, ss, ck, (f, w), (a1, (a2, (v, a3))), n), z)

def gets.said(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: J.Right(bs, s),
  k: T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), w: Of.Own.real(bs, s, own), a: Around(bs, s, xs, ys, ck), v: T.Said.one(bs, q, y) & T.Said.fine(List.append(&2, T.Said, vs, ws), bs), +e: {o == q : T.Offer},
  +n: Li.Nice(S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck), +a2: J.Lane.suits(own, l), +a3: J.Lane.goes(h, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), l)) -> Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (v1, v2) = v
  +t : T.Task = T.Task{own, h, T.Point.waits{id, o, r, fs}, es}
  +u : T.Task = At(own, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), es)
  got.if(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, List.append(&2, T.Said, vs, ws), right, w, Wr.gets.whole(bs, s, own, h, id, o, r, fs, es, l, y, k, (%Equal.sym(T.Offer, o, q, e) : T.Said.one(bs, _, y); v1)), a, v2, Li.nice.used(S.Tasks.at(xs, u, ys), vs, id, q, y, ws, ck, Li.nice.gets(xs, own, h, id, o, r, fs, es, l, Ss.Give.call(y, Nc.Beside.frames(r, fs)), ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck, n, a2, a3)),
    Li.wanted.not(xs, t, u, ys, id, Nil{}, T.Entries.ids(es), {==}, Li.few.refl(T.Entries.ids(es)), Li.nice.wants(S.Tasks.at(xs, t, ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck, n)))

def gets.parts(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: J.Right(bs, s),
  k: T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), w: Of.Own.real(bs, s, own), a: Around(bs, s, xs, ys, ck) & T.Said.fine(J.Saids.at(vs, T.Said{id, q, y}, ws), bs),
  +n: Li.Nice(S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck), +a2: J.Lane.suits(own, l), +a3: J.Lane.goes(h, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), l)) -> Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (b, v) = a
  gets.said(bs, s, xs, ys, ck, own, h, id, o, r, fs, es, l, q, y, vs, ws, right, k, w, b, said.pick(vs, id, q, y, ws, bs, v), Li.same(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, vs, id, o, q, y, ws, ck, P.waits.name(own, h, id, o, r, fs, es), n), n, a2, a3)

def gets.open(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: J.Right(bs, s),
  op: Open(bs, s, xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck), +a2: J.Lane.suits(own, l), +a3: J.Lane.goes(h, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), l)) -> Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  ((k, w), (m, n)) = op
  gets.parts(bs, s, xs, ys, ck, own, h, id, o, r, fs, es, l, q, y, vs, ws, right, k, w, around(bs, s, xs, ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck, m), n, a2, a3)

def gets(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: J.Right(bs, s),
  op: Open(bs, s, xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, ss, ck), a: J.Jump.asks(J.Jump.gets{own, h, id, o, r, fs, es, l, q, y, vs, ws}, bs, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), ss)) -> Got(bs, s, xs, ys, ck, own, l, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (+e, (a2, a3)) = a
  gets.open(bs, s, xs, ys, ck, own, h, id, o, r, fs, es, l, q, y, vs, ws, right, (%e : Open(bs, s, xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, _, ck); op), a2, a3)

# A value that comes late
# -----------------------

def LateTask(+c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries()) -> T.Task:
  At(None{}, 0n, c, List.append(&2, T.Entry, es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more}))

def late.name(+c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries()) -> S.Has(S.Task.names(LateTask(c, es, id, o, r, fs, more)), T.Named{id, o}):
  %Equal.sym(L.Names(), S.Entries.names(List.append(&2, T.Entry, es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more})), L.Join(S.Entries.names(es), Con{T.Named{id, o}, S.Entries.names(more)}), Li.names.app(es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more})) : S.Has(_, T.Named{id, o})
  L.has.r(S.Entries.names(es), Con{T.Named{id, o}, S.Entries.names(more)}, T.Named{id, o}, Inl{{==}})

def late.said(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: J.Right(bs, s),
  k: T.Task.fine(bs, s, LateTask(c, es, id, o, r, fs, more)), a: Around(bs, s, xs, ys, ck), v: T.Said.one(bs, q, y) & T.Said.fine(List.append(&2, T.Said, vs, ws), bs), +e: {o == q : T.Offer}, +n: Li.Nice(S.Tasks.at(xs, LateTask(c, es, id, o, r, fs, more), ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck)) ->
  Got(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (v1, v2) = v
  +e1 : T.Entry = T.Entry{id, o, T.Phase.self{r}, fs}
  +d = Ss.Give.call(y, Nc.Beside.frames(r, fs))
  got.if(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws), right, Unit{}, Lt.late(bs, s, c, id, o, r, fs, y, es, more, k, (%Equal.sym(T.Offer, o, q, e) : T.Said.one(bs, _, y); v1)), a, v2, Li.nice.used(S.Tasks.at(xs, At(None{}, 0n, d, es), ys), vs, id, q, y, ws, ck, Li.nice.runs(xs, None{}, 0n, c, d, es, Con{e1, more}, ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck, n)),
    Li.wanted.not(xs, LateTask(c, es, id, o, r, fs, more), At(None{}, 0n, d, es), ys, id, T.Entries.ids(es), T.Entries.ids(more), Li.ids.app(es, Con{e1, more}), Li.few.first(T.Entries.ids(es), T.Entries.ids(more)), Li.nice.wants(S.Tasks.at(xs, LateTask(c, es, id, o, r, fs, more), ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck, n)))

def late.parts(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: J.Right(bs, s),
  k: T.Task.fine(bs, s, LateTask(c, es, id, o, r, fs, more)), a: Around(bs, s, xs, ys, ck) & T.Said.fine(J.Saids.at(vs, T.Said{id, q, y}, ws), bs), +n: Li.Nice(S.Tasks.at(xs, LateTask(c, es, id, o, r, fs, more), ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck)) ->
  Got(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  (b, v) = a
  late.said(bs, s, xs, ys, ck, c, es, id, o, r, fs, more, q, y, vs, ws, right, k, b, said.pick(vs, id, q, y, ws, bs, v), Li.same(xs, LateTask(c, es, id, o, r, fs, more), ys, vs, id, o, q, y, ws, ck, late.name(c, es, id, o, r, fs, more), n), n)

def late.open(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: J.Right(bs, s),
  op: Open(bs, s, xs, LateTask(c, es, id, o, r, fs, more), ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck)) -> Got(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  ((k, _), (m, n)) = op
  late.parts(bs, s, xs, ys, ck, c, es, id, o, r, fs, more, q, y, vs, ws, right, k, around(bs, s, xs, ys, J.Saids.at(vs, T.Said{id, q, y}, ws), ck, m), n)

def late(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +es: J.Entries(), +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +more: J.Entries(), +q: T.Offer, +y: Fl.Val, +vs: J.Saids(), +ws: J.Saids(), right: J.Right(bs, s),
  op: Open(bs, s, xs, LateTask(c, es, id, o, r, fs, more), ys, ss, ck), +e: {ss == J.Saids.at(vs, T.Said{id, q, y}, ws) : J.Saids()}) -> Got(bs, s, xs, ys, ck, None{}, 0n, r, fs, es, y, id, List.append(&2, T.Said, vs, ws)):
  late.open(bs, s, xs, ys, ck, c, es, id, o, r, fs, more, q, y, vs, ws, right, (%e : Open(bs, s, xs, LateTask(c, es, id, o, r, fs, more), ys, _, ck); op))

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

def waits.if(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +x: Fl.Val, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), right: J.Right(bs, s), w: Of.Own.real(bs, s, own), m: Rest(bs, s, xs, ys, ss, ck),
  +n: Li.Nice(S.Tasks.at(xs, At(own, l, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])), ys), ss, ck), k: Either<Wr.Wrong(bs, s, own), Tw.Waiting(bs, s, own, J.Hand.waits(own, l), id, o, fs, es, q, d, x)>) -> Waited(bs, s, xs, ys, ss, ck, own, l, x, id, o, q, fs, d, i, u, es):
  match k:
    case Inl{e}:
      never(Waited(bs, s, xs, ys, ss, ck, own, l, x, id, o, q, fs, d, i, u, es), own, bs, s, right, w, e)
    case Inr{Tuple{+r, Tuple{f, Tuple{a, Tuple{b, Tuple{+j, +e}}}}}}:
      +e1 = List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])
      +c = Ss.Give.call(x, Con{T.Offer.frame(o), fs})
      (r, (close(bs, s, xs, T.Task{own, J.Hand.waits(own, l), T.Point.waits{id, o, r, fs}, es}, ys, ss, ck, ((%less.last(xs, own, l, c, id, o, q, fs, es, ys, Li.nice.wants(S.Tasks.at(xs, At(own, l, c, e1), ys), ss, ck, n)) : T.Task.fine(bs, s, T.Task{own, J.Hand.waits(own, l), T.Point.waits{id, o, r, fs}, _}); f), w), m, Li.nice.waits(xs, own, l, c, id, o, q, r, fs, es, ys, ss, ck, n)),
        (E.up.of(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs), a), (B.on.over(T.Call.frames(d), Nc.Beside.frames(r, fs), b), ((j, e),
          away.none(own, xs, l, T.Point.waits{id, o, r, fs}, es, c, e1, ys, Li.suits(xs, own, T.Hand.runs{l}, T.Point.call{c}, e1, ys, ss, ck, n), Li.nice.lanes(S.Tasks.at(xs, At(own, l, c, e1), ys), ss, ck, n)))))))

def waits(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +x: Fl.Val, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), right: J.Right(bs, s),
  op: Open(bs, s, xs, At(own, l, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])), ys, ss, ck),
  a: Gc.And(J.Hop(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d), Gc.And({Ss.Call.is_good(d) == True{} : Bool}, {Tk.Phase.is_self(q) == False{} : Bool}))) -> Waited(bs, s, xs, ys, ss, ck, own, l, x, id, o, q, fs, d, i, u, es):
  ((k, w), (m, n)) = op
  (h, (g, z)) = a
  waits.if(bs, s, xs, ys, ss, ck, own, l, x, id, o, q, fs, d, i, u, es, right, w, m, n,
    Wr.waits.whole(bs, s, own, l, x, fs, es, id, o, q, i, u, d, J.Hand.waits(own, l), z, away.of(own, l), k, G.jump.of(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d, Fi.hop.of(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d, h)), g))

# A free lane takes an offer
# --------------------------

# what a frame that waits says, as data
def Open.is(+bs: T.Blocks(), +p: T.Point, +o: T.Offer, +fs: T.Frames()) -> Data:
  Gc.And(G.Fine(bs, o), Ph.Over(T.Point.stay(p), Con{T.Offer.frame(o), fs}))

def is.of(q: T.Phase, +id: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +o: T.Offer, +fs: T.Frames(), w: {Tk.Phase.is_self(q) == False{} : Bool}, h: T.Entry.fine(bs, s, p, T.Entry{id, o, q, fs})) -> Open.is(bs, p, o, fs):
  match q:
    case T.Phase.open{}:
      (a, b) = h
      (G.fine.of(bs, o, a), B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, b))
    case T.Phase.given{}:
      (a, b) = h
      (G.fine.of(bs, o, a), B.on.over(T.Point.stay(p), Con{T.Offer.frame(o), fs}, b))
    case T.Phase.self{+r}:
      K.ft(Open.is(bs, p, o, fs), w)

def is.to(q: T.Phase, +id: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +o: T.Offer, +fs: T.Frames(), w: {Tk.Phase.is_self(q) == False{} : Bool}, h: Open.is(bs, p, o, fs)) -> T.Entry.fine(bs, s, p, T.Entry{id, o, q, fs}):
  match q:
    case T.Phase.open{}:
      (a, b) = h
      (G.fine.to(bs, o, a), B.over.on(T.Point.stay(p), Con{T.Offer.frame(o), fs}, b))
    case T.Phase.given{}:
      (a, b) = h
      (G.fine.to(bs, o, a), B.over.on(T.Point.stay(p), Con{T.Offer.frame(o), fs}, b))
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
def good.waits(-bs: T.Blocks(), -o: T.Offer, -r: Nc.Beside, +fs: T.Frames(), +r1: Nc.Beside, h: T.Offer.fine(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & G.Good(Nc.Beside.frames(r1, fs))) -> (T.Offer.fine(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & G.Good(Nc.Beside.frames(r1, fs))) & G.Good(fs):
  (a, (b, +g)) = h
  ((a, (b, g)), G.good.over(Nc.Beside.frames(r1, fs), fs, g, G.beside.over(r1, fs)))

def good.call(+c: Ss.Call, +h: {Ss.Call.is_good(c) == True{} : Bool}) -> {Ss.Call.is_good(c) == True{} : Bool} & G.Good(T.Call.frames(c)):
  (h, G.good.frames(c, h))

def good.keep(p: T.Point, h: T.Hand, +bs: T.Blocks(), k: T.Point.suits(bs, p, h)) -> T.Point.suits(bs, p, h) & G.Good(T.Point.stay(p)):
  match p h:
    case T.Point.call{+c} T.Hand.runs{+l}:
      good.call(c, k)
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

def both.of(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +us: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +l: Nat, +z: {Tk.Phase.is_self(q) == False{} : Bool}, +z2: {Of.Phase.waits(q) == True{} : Bool},
  c: T.Task.comes(bs, s, own, p) & T.Task.comes(bs, s, own, p), g: T.Point.suits(bs, p, h) & G.Good(T.Point.stay(p)), e: T.Entries.fine(us, bs, T.Task.start(bs, s, own), p, T.Own.depth(own)) & Seen(bs, p, o, fs, T.Own.depth(own)), r: Of.Own.real(bs, s, own) & Of.Own.real(bs, s, own)) -> Both(bs, s, T.Task{own, h, p, us}, id, o, fs, l):
  (c1, c2) = c
  (g1, +g2) = g
  (e1, (e2, +e3)) = e
  (r1, r2) = r
  +s0 = T.Task.start(bs, s, own)
  (((c1, (g1, e1)), r1), (G.new.of(q, bs, s0, s, p, id, o, fs, l, z, g2, is.to(q, id, bs, s0, p, o, fs, z, e3)), Of.parts(own, bs, s, p, id, o, q, fs, z2, c2, (e2, is.to(q, id, bs, s0, p, o, fs, z, e3)), r2)))

def waits.phase(q: T.Phase, h: {Tk.Phase.is_self(q) == False{} : Bool}) -> {Of.Phase.waits(q) == True{} : Bool}:
  match q:
    case T.Phase.open{}:
      {==}
    case T.Phase.given{}:
      {==}
    case T.Phase.self{+r}:
      Equal.sym(Bool, True{}, False{}, h)

def both(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +more: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +l: Nat, +z: {Tk.Phase.is_self(q) == False{} : Bool}, k: Ok(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})})) ->
  Both(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}, id, o, fs, l):
  ((c, (g, e)), r) = k
  both.of(bs, s, own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more}), id, o, q, fs, l, z, waits.phase(q, z), task.two(own, bs, s, p, c), good.keep(p, h, bs, g), mid(es, more, T.Own.depth(own), bs, T.Task.start(bs, s, own), p, id, o, q, fs, z, e), real.two(own, bs, s, r))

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

def own.enters(o: T.Offer, +own: T.Own, +fs: T.Frames()) -> {T.Call.is_own(Some{own}, T.Offer.enter(o, fs)) == True{} : Bool}:
  match o own:
    case T.Offer{Fl.Frame{_, _}, _} T.Own{_, _, _}:
      {==}

def above.if(+bs: T.Blocks(), +id: Nat, +o: T.Offer, +fs: T.Frames(), +c: Ss.Call, +n: {T.Call.is_own(Some{T.Own{id, o, fs}}, c) == False{} : Bool},
  e: Either<{T.Point.call{c} == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Call.frames(c), Nc.Beside.frames(T.Offer.beside(o), fs))>) -> T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)):
  match e:
    case Inl{+q}:
      K.ft(T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), (%own.enters(o, T.Own{id, o, fs}, fs) : {_ == False{} : Bool}; %Fi.call.eq(c, T.Offer.enter(o, fs), q) : {T.Call.is_own(Some{T.Own{id, o, fs}}, _) == False{} : Bool}; n))
    case Inr{Tuple{a, _}}:
      a

def above.in(+bs: T.Blocks(), +id: Nat, +o: T.Offer, +fs: T.Frames(), +c: Ss.Call, +n: {T.Call.is_own(Some{T.Own{id, o, fs}}, c) == False{} : Bool}, k: G.OwnIn(bs, o, fs, T.Point.call{c})) -> T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)):
  (_, e) = k
  above.if(bs, id, o, fs, c, n, e)

def Ended(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +l: Nat, +y: Fl.Val) -> Type:
  J.Means(bs, s, T.All{P.Join(xs, ys), Con{T.Said{id, o, y}, ss}, ck}) & J.Lane.none(P.Join(xs, ys), l)

def said.nice(xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +c: Ss.Call, +es: J.Entries(), +y: Fl.Val, a: Li.Nice(S.Tasks.at(xs, At(Some{T.Own{id, o, fs}}, l, c, es), ys), ss, ck)) -> Li.Nice(P.Join(xs, ys), Con{T.Said{id, o, y}, ss}, ck):
  match xs:
    case Nil{}:
      ((c1, _), _) = a
      Empty.absurd(Li.Nice(ys, Con{T.Said{id, o, y}, ss}, ck), c1)
    case Con{+t, +rest}:
      Li.nice.said(t, rest, ys, ss, ck, id, o, fs, T.Hand.runs{l}, T.Point.call{c}, es, y, a)

def takes.of(-bs: T.Blocks(), -s: Fl.Step, +o: T.Offer, r: J.Right(bs, s), w: Of.Real(bs, s, o)) -> Wr.Takes(bs, o):
  (_, (_, c)) = r
  c(o)(w)

def said.close(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +l: Nat, +y: Fl.Val, v: T.Said.one(bs, o, y), m: Rest(bs, s, xs, ys, ss, ck),
  n: Li.Nice(P.Join(xs, ys), Con{T.Said{id, o, y}, ss}, ck), z: J.Lane.none(P.Join(xs, ys), l)) -> Ended(bs, s, xs, ys, ss, ck, id, o, l, y):
  (a, (b, (c, d))) = m
  (close.less(bs, s, xs, ys, Con{T.Said{id, o, y}, ss}, ck, (a, (b, ((v, c), d))), n), z)

def said.two(+bs: T.Blocks(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +y: Fl.Val, +es: J.Entries(), +n: {T.Call.is_own(Some{T.Own{id, o, fs}}, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))) == False{} : Bool},
  +t0: Wr.Takes(bs, o), c: TwoIn(bs, o, fs, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}), g: {Ss.Call.is_good(Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))) == True{} : Bool},
  e: T.Entries.fine(es, bs, T.Task.start(bs, s, Some{T.Own{id, o, fs}}), T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}, T.Own.depth(Some{T.Own{id, o, fs}}))) -> T.Said.one(bs, o, y):
  (c1, c2) = c
  Wr.said.whole(bs, s, id, o, fs, l, y, es, t0, above.in(bs, id, o, fs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs)), n, c1), (c2, (g, e)))

def said(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +y: Fl.Val, +es: J.Entries(), right: J.Right(bs, s),
  op: Open(bs, s, xs, At(Some{T.Own{id, o, fs}}, l, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs)), es), ys, ss, ck), +a: {T.Call.is_own(Some{T.Own{id, o, fs}}, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))) == False{} : Bool}) -> Ended(bs, s, xs, ys, ss, ck, id, o, l, y):
  (((c, (g, e)), w), (m, +n)) = op
  +d = Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))
  +t : T.Task = At(Some{T.Own{id, o, fs}}, l, d, es)
  said.close(bs, s, xs, ys, ss, ck, id, o, l, y, said.two(bs, s, id, o, fs, l, y, es, a, takes.of(bs, s, o, right, w), in.two(bs, o, fs, T.Point.call{d}, c), g, e), m, said.nice(xs, ys, ss, ck, id, o, fs, l, d, es, y, n), Li.lane.free(xs, t, ys, l, {==}, Li.nice.lanes(S.Tasks.at(xs, t, ys), ss, ck, n)))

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

def whole(k: J.Jump, +bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, right: J.Right(bs, s), op: Open(bs, s, xs, J.Jump.task(k), ys, ss, ck), a: J.Jump.asks(k, bs, S.Tasks.at(xs, J.Jump.task(k), ys), ss)) -> J.Jump.gives(k, bs, s, xs, ys, ss, ck):
  match k:
    case J.Jump.runs{+own, +l, +c, +d, +i, +u, +es, +more}:
      runs(bs, s, xs, ys, ss, ck, own, l, c, d, i, u, es, more, op, a)
    case J.Jump.values{+own, +l, +c, +v, +es}:
      values(bs, s, xs, ys, ss, ck, own, l, c, v, es, op, a)
    case J.Jump.enters{+id, +o, +fs, +l, +d, +i, +u, +es}:
      enters(bs, s, xs, ys, ss, ck, id, o, fs, l, d, i, u, es, op, a)
    case J.Jump.waits{+own, +l, +x, +id, +o, +q, +fs, +d, +i, +u, +es}:
      waits(bs, s, xs, ys, ss, ck, own, l, x, id, o, q, fs, d, i, u, es, right, op, a)
    case J.Jump.gets{+own, +h, +id, +o, +r, +fs, +es, +l, +q, +y, +vs, +ws}:
      gets(bs, s, xs, ys, ss, ck, own, h, id, o, r, fs, es, l, q, y, vs, ws, right, op, a)
    case J.Jump.alone{+h, +id, +o, +r, +fs, +es, +d}:
      alone(bs, s, xs, ys, ss, ck, h, id, o, r, fs, es, d, op, a)
    case J.Jump.again{+own, +h, +id, +o, +r, +fs, +es, +l, +d}:
      again(bs, s, xs, ys, ss, ck, own, h, id, o, r, fs, es, l, d, op, a)
    case J.Jump.late{+c, +es, +id, +o, +r, +fs, +more, +q, +y, +vs, +ws}:
      late(bs, s, xs, ys, ss, ck, c, es, id, o, r, fs, more, q, y, vs, ws, right, op, a)
    case J.Jump.offers{+own, +l, +c, +es, +id, +o, +fs}:
      offers(bs, s, xs, ys, ss, ck, own, l, c, es, id, o, fs, op, a)
    case J.Jump.closes{+own, +l, +c, +es, +f, +fs}:
      closes(bs, s, xs, ys, ss, ck, own, l, c, es, f, fs, op, a)
    case J.Jump.given{+own, +h, +p, +es, +id, +o, +q, +z, +fs, +more}:
      given(bs, s, xs, ys, ss, ck, own, h, p, es, id, o, q, z, fs, more, op, a)
    case J.Jump.left{+own, +l, +id, +o, +r, +fs, +es}:
      left(bs, s, xs, ys, ss, ck, own, l, id, o, r, fs, es, op)
    case J.Jump.takes{+own, +h, +p, +es, +id, +o, +q, +fs, +more, +l}:
      takes(bs, s, xs, ys, ss, ck, own, h, p, es, id, o, q, fs, more, l, op, a)
    case J.Jump.said{+id, +o, +fs, +l, +y, +es}:
      said(bs, s, xs, ys, ss, ck, id, o, fs, l, y, es, right, op, a)
    case J.Jump.drops{+own, +h, +p, +es}:
      drops(bs, s, xs, ys, ss, ck, own, h, p, es, op)

# LAW: AT EACH JUMP THE LANES STILL DO WHAT THE PROGRAM DOES
def jump() -> J.Jump.law():
  +bs => +s => +k => +xs => +ys => +ss => +ck => r => h => a => whole(k, bs, s, xs, ys, ss, ck, r, open(bs, s, xs, J.Jump.task(k), ys, ss, ck, h), a)

# A stop, the way back and a new checkpoint
# -----------------------------------------

def stop.real(ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +bs: T.Blocks(), +s: Fl.Step, r: N.Owns.real(ts, bs, s)) -> N.Owns.real(N.All.tasks(T.All.stop(T.All{ts, ss, ck})), bs, s):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Task{+own, +h, +p, +es}, +rest}:
      (a, _) = r
      (a, Unit{})

def stop.with(+bs: T.Blocks(), +s: Fl.Step, +ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: J.Means(bs, s, T.All{ts, ss, ck}), f: S.Stop.fine()) -> J.Means(bs, s, T.All.stop(T.All{ts, ss, ck})):
  (a, r) = h
  (f(bs)(s)(T.All{ts, ss, ck})(a), stop.real(ts, ss, ck, bs, s, r))

def stop.any(a: T.All, +bs: T.Blocks(), +s: Fl.Step, h: J.Means(bs, s, a)) -> J.Means(bs, s, T.All.stop(a)):
  match a:
    case T.All{+ts, +ss, +ck}:
      stop.with(bs, s, ts, ss, ck, h, P.stop())

def stop() -> J.Stop.law():
  +bs => +s => +a => h => stop.any(a, bs, s, h)

def back.real(ck: Maybe<&2, Ss.Call>, +ts: P.Ts(), +ss: J.Saids(), +bs: T.Blocks(), +s: Fl.Step, r: N.Owns.real(ts, bs, s)) -> N.Owns.real(N.All.tasks(T.All.back(T.All{ts, ss, ck})), bs, s):
  match ck:
    case None{}:
      r
    case Some{+c}:
      (Unit{}, Unit{})

def back.with(+bs: T.Blocks(), +s: Fl.Step, +ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: J.Means(bs, s, T.All{ts, ss, ck}), f: S.Back.fine()) -> J.Means(bs, s, T.All.back(T.All{ts, ss, ck})):
  (a, r) = h
  (f(bs)(s)(T.All{ts, ss, ck})(a), back.real(ck, ts, ss, bs, s, r))

def back.any(a: T.All, +bs: T.Blocks(), +s: Fl.Step, h: J.Means(bs, s, a)) -> J.Means(bs, s, T.All.back(a)):
  match a:
    case T.All{+ts, +ss, +ck}:
      back.with(bs, s, ts, ss, ck, h, P.back())

def back() -> J.Back.law():
  +bs => +s => +a => h => back.any(a, bs, s, h)

def check.with(+bs: T.Blocks(), +s: Fl.Step, +c: Ss.Call, +es: J.Entries(), +ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: J.Means(bs, s, T.All{Con{At(None{}, 0n, c, es), ts}, ss, ck}), f: S.Check.fine()) -> J.Means(bs, s, T.All{Con{At(None{}, 0n, c, es), ts}, ss, Some{c}}):
  (a, r) = h
  (f(bs)(s)(0n)(c)(es)(ts)(ss)(ck)(a), r)

def check() -> J.Check.law():
  +bs => +s => +c => +es => +ts => +ss => +ck => h => check.with(bs, s, c, es, ts, ss, ck, h, P.check())
