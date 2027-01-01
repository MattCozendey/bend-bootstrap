# The order of the entries of a lane, from the meaning of the state
# =================================================================
#
# LEMMA nests: the state keeps its meaning, and the entries of the task that runs the call c hold frames of c, each one above the entry before it (Nest of ./lanes_jump_fine.bend, as data).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_all.bend as Tl
import ./lanes_inside_step.bend as St
import ./lanes_jump_fine.bend as F
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_state.bend as S

def Es() -> Data:
  List<&2, S.Entry>

def Nest(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es()) -> Data:
  F.Nest(es, S.Own.depth(own), S.Call.frames(c))

def task.of(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), a: S.Task.comes(bs, s, own, S.Point.call{c}), b: S.Point.suits(bs, S.Point.call{c}, S.Hand.runs{l}), h: F.Nested(es, S.Own.depth(own), bs, S.Task.start(bs, s, own), S.Point.call{c})) -> S.Task.fine(bs, s, Nc.Runs(l, own, c, es)) & Nest(own, c, es):
  (f, n) = h
  ((a, (b, f)), n)

def task(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), h: S.Task.fine(bs, s, Nc.Runs(l, own, c, es))) -> S.Task.fine(bs, s, Nc.Runs(l, own, c, es)) & Nest(own, c, es):
  (a, (b, d)) = h
  task.of(bs, s, own, l, c, es, a, b, F.nested(es, S.Own.depth(own), bs, S.Task.start(bs, s, own), S.Point.call{c}, d))

def first(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +ys: St.Ts(), h: S.Task.fine(bs, s, Nc.Runs(l, own, c, es)) & Nest(own, c, es), r: S.Tasks.fine(ys, bs, s)) -> S.Tasks.fine(Con{Nc.Runs(l, own, c, es), ys}, bs, s) & Nest(own, c, es):
  (a, t) = h
  ((a, r), t)

def more(+x: S.Task, +rest: St.Ts(), +bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), a: S.Task.fine(bs, s, x), h: S.Tasks.fine(rest, bs, s) & Nest(own, c, es)) -> S.Tasks.fine(Con{x, rest}, bs, s) & Nest(own, c, es):
  (b, t) = h
  ((a, b), t)

def at(xs: St.Ts(), +ys: St.Ts(), +bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), h: S.Tasks.fine(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), bs, s)) -> S.Tasks.fine(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), bs, s) & Nest(own, c, es):
  match xs:
    case Nil{}:
      (a, b) = h
      first(bs, s, own, l, c, es, ys, task(bs, s, own, l, c, es, a), b)
    case Con{+x, +rest}:
      (a, b) = h
      more(x, Tl.Tasks.at(rest, Nc.Runs(l, own, c, es), ys), bs, s, own, c, es, a, at(rest, ys, bs, s, own, l, c, es, b))

def all(+bs: S.Blocks(), +s: Fl.Step, +ts: St.Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), h: S.Tasks.fine(ts, bs, s) & Nest(own, c, es), r: S.Said.fine(ss, bs) & S.All.once(S.All{ts, ss, ck}) & S.Named.agree(S.Tasks.named(ts, S.Saids.named(ss))) & S.Check.comes(bs, s, ck), o: N.All.real(S.All{ts, ss, ck}, bs, s)) ->
  (S.All.fine(bs, s, S.All{ts, ss, ck}) & N.All.real(S.All{ts, ss, ck}, bs, s)) & Nest(own, c, es):
  (a, t) = h
  (((a, r), o), t)

# LEMMA
def nests(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, a: S.All, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +eq: {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : St.Ts()}, me: N.Means(N.Turn{g, q, s, r, e, wd}, a)) -> N.Means(N.Turn{g, q, s, r, e, wd}, a) & Nest(own, c, es):
  match a eq me:
    case S.All{+ts, +ss, +ck} +eq Tuple{Tuple{t, u}, o}:
      all(N.Prog.blocks(g), s, ts, ss, ck, own, c, es, (%Equal.sym(St.Ts(), ts, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), eq) : S.Tasks.fine(_, N.Prog.blocks(g), s) & Nest(own, c, es); at(xs, ys, N.Prog.blocks(g), s, own, l, c, es, (%eq : S.Tasks.fine(_, N.Prog.blocks(g), s); t))), u, o)
