# Before the first lane of a dispatch
# ===================================
#
# UNFINISHED: Open.law of lanes_main.bend, but for the offers of the board. The state between two dispatches is the state after the first 0 lanes of the next one, with the same tasks (same). A lane that was
# not in the last dispatch and a lane that has not had its turn may have said their words in one bank only: so all lanes may now. What is left is that each offer of the board gets its lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M

# The two banks
# -------------

def Two(+r: U32) -> Data:
  Gc.Alt({r == 0 : U32}, {r == 1 : U32})

def back(+r: U32, h: Two(r)) -> {N.Other(N.Other(r)) == r : U32}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, r, 0, e) : {N.Other(N.Other(_)) == _ : U32}
      {==}
    case Inr{e}:
      %Equal.sym(U32, r, 1, e) : {N.Other(N.Other(_)) == _ : U32}
      {==}

def small(+r: U32, h: Two(r)) -> S.Yes(U32.is_lt(r, 2)):
  match h:
    case Inl{e}:
      %Equal.sym(U32, r, 0, e) : S.Yes(U32.is_lt(_, 2))
      {==}
    case Inr{e}:
      %Equal.sym(U32, r, 1, e) : S.Yes(U32.is_lt(_, 2))
      {==}

# Words that a lane from o on has still to write
# ----------------------------------------------

def waits.all(+bs: Mm.Buffers, +two: Nat, +e: U32, +o: Nat, +id: Nat, +i: U32, +x: U32, h: N.Word.comes(bs, two, e, o, id, i, x)) -> N.Word.comes(bs, two, e, 0n, id, i, x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{(+l, (_, rest))}:
      Inr{(l, (K.le.of_zero(l), rest))}

def said(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +two: {N.Other(N.Other(r)) == r : U32}, +cs: S.Cells, +bs: Mm.Buffers, x: S.Said, h: N.Said.now(N.Turn{g, q, s, N.Other(r), e, w0}, w0, cs, bs, x)) ->
  N.Said.now(N.Turn{g, q, s, r, e, w}, 0n, cs, bs, x):
  match cs x h:
    case S.Cells{+m, +shown, _, _} S.Said{+id, _, +y} Tuple{a, Tuple{b, c}}:
      ((%two : N.Word.comes(bs, N.Prog.two(g), e, 0n, id, U32.add(2, _), 2); b), (waits.all(bs, N.Prog.two(g), e, w0, id, U32.add(2, N.Other(r)), 2, a), c))

def saids(ss: List<&2, S.Said>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +two: {N.Other(N.Other(r)) == r : U32}, +cs: S.Cells, +bs: Mm.Buffers, h: N.Saids.now(ss, N.Turn{g, q, s, N.Other(r), e, w0}, w0, cs, bs)) ->
  N.Saids.now(ss, N.Turn{g, q, s, r, e, w}, 0n, cs, bs):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{x, rest} Tuple{a, b}:
      (said(g, q, s, r, e, w, w0, two, cs, bs, x, a), saids(rest, g, q, s, r, e, w, w0, two, cs, bs, b))

# Tasks
# -----

def no.less(l: Nat, h: Gc.Le(1n+l, l)) -> S.Yes(Nat.is_lt(0n, 0n)):
  match l:
    case 0n:
      h
    case 1n+p:
      no.less(p, h)

# no lane from w0 on is one of the first w0
def due.none(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w0: Nat, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, h: N.Task.due(N.Turn{g, q, s, r, e, w0}, w0, cs, bs, u)) -> Empty:
  match u h:
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.runs{+l}, _, _} Tuple{Tuple{a, b}, _}:
      K.lt.zero(Empty, 0n, no.less(l, K.le.trans(1n+l, w0, l, b, a)))
    case S.Task{None{}, S.Hand.runs{_}, _, _} z:
      z
    case S.Task{None{}, S.Hand.parks{}, _, _} z:
      z
    case S.Task{None{}, S.Hand.leaves{_}, _, _} z:
      z
    case S.Task{None{}, S.Hand.left{}, _, _} z:
      z
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} z:
      z
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} z:
      z
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} z:
      z

# a lane that said it leaves
def away(+g: N.Prog, +b: U32, +e: U32, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, h: N.Task.leaves(g, b, e, cs, bs, u)) -> N.Task.away(0n, u):
  match u h:
    case S.Task{_, S.Hand.leaves{+l}, S.Point.waits{_, _, _, _}, _} _:
      K.le.of_zero(l)
    case S.Task{_, S.Hand.leaves{+l}, S.Point.call{_}, _} _:
      K.le.of_zero(l)
    case S.Task{_, S.Hand.runs{_}, _, _} z:
      z
    case S.Task{_, S.Hand.parks{}, _, _} z:
      z
    case S.Task{_, S.Hand.left{}, _, _} z:
      z

def task(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +two: {N.Other(N.Other(r)) == r : U32}, +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, h: N.Task.now(N.Turn{g, q, s, N.Other(r), e, w0}, w0, cs, bs, u)) ->
  N.Task.now(N.Turn{g, q, s, r, e, w}, 0n, cs, bs, u):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Empty.absurd(N.Task.now(N.Turn{g, q, s, r, e, w}, 0n, cs, bs, u), due.none(g, q, s, N.Other(r), e, w0, cs, bs, u, a))
    case Inr{Inr{Inl{+a}}}:
      Inr{Inr{Inr{Inl{(away(g, N.Other(r), e, cs, bs, u, a), a)}}}}
    case Inr{Inr{Inr{Inl{(_, a)}}}}:
      Inr{Inr{Inl{(%two : N.Task.leaves(g, _, e, cs, bs, u); a)}}}
    case Inr{Inr{Inr{Inr{Inl{(a, b)}}}}}:
      Inr{Inr{Inr{Inr{Inl{((%two : N.Task.left(_, cs, bs, u); b), a)}}}}}
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Inr{Inr{Inr{Inr{Inr{a}}}}}

def tasks(ts: List<&2, S.Task>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +two: {N.Other(N.Other(r)) == r : U32}, +cs: S.Cells, +bs: Mm.Buffers, h: N.Tasks.now(ts, N.Turn{g, q, s, N.Other(r), e, w0}, w0, cs, bs)) ->
  N.Tasks.now(ts, N.Turn{g, q, s, r, e, w}, 0n, cs, bs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, rest} Tuple{a, b}:
      (task(g, q, s, r, e, w, w0, two, cs, bs, u, a), tasks(rest, g, q, s, r, e, w, w0, two, cs, bs, b))

# Lanes
# -----

def free(+two: Nat, +w0: Nat, +l: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +wants: List<&2, Nat>, +vs: List<&2, Nat>, h: N.Lane.free(two, w0, l, v, bs, notes, wants, vs)) -> N.Lane.free(two, 0n, l, v, bs, notes, wants, vs):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{(_, a)}:
      Inr{(K.le.of_zero(l), a)}

def has(+g: N.Prog, +e: U32, +w0: Nat, +ts: List<&2, S.Task>, +vs: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +n: U32, +c: U32, +l: Nat, h: N.Lane.has(g, e, w0, ts, vs, cs, bs, v, p, n, c, l)) -> N.Lane.has(g, e, 0n, ts, vs, cs, bs, v, p, n, c, l):
  match h:
    case (a, (Inl{b}, d)):
      (a, (Inl{b}, d))
    case (a, (Inr{b}, d)):
      (a, (Inr{free(N.Prog.two(g), w0, 1n+l, v, bs, N.Cells.notes(cs), S.Tasks.wants(ts), vs, b)}, d))

def lanes(k: Nat, +g: N.Prog, +e: U32, +w0: Nat, +ts: List<&2, S.Task>, +vs: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: N.Lanes.now(k, g, e, w0, ts, vs, cs, bs, p, n, c)) -> N.Lanes.now(k, g, e, 0n, ts, vs, cs, bs, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++l Tuple{Tuple{+v, Tuple{a, Inl{b}}}, rest}:
      ((v, (a, Inl{b})), lanes(l, g, e, w0, ts, vs, cs, bs, p, n, c, rest))
    case 1n++l Tuple{Tuple{+v, Tuple{a, Inr{Tuple{b, d}}}}, rest}:
      ((v, (a, Inr{(b, has(g, e, w0, ts, vs, cs, bs, v, p, n, c, l, d))})), lanes(l, g, e, w0, ts, vs, cs, bs, p, n, c, rest))

# The bank that each lane reads
# -----------------------------

# a number is less than another one, or not
def either(l: Nat, w: Nat) -> {Bool.or(Nat.is_lt(l, w), Nat.is_le(w, l)) == True{} : Bool}:
  match l w:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      either(a, b)

def next.read(+r: U32, +w0: Nat, +l: Nat, +o: Gc.Le(1n, w0)) -> {N.Bank.next(N.Other(r), w0, w0, l) == N.Other(r) : U32}:
  %Equal.sym(Bool, Bool.and(Nat.is_le(1n, w0), Bool.or(Nat.is_lt(l, w0), Nat.is_le(w0, l))), True{}, K.and.i(Nat.is_le(1n, w0), Bool.or(Nat.is_lt(l, w0), Nat.is_le(w0, l)), o, either(l, w0))) : {Bool.pick(U32, _, N.Other(r), N.Other(N.Other(r))) == N.Other(r) : U32}
  {==}

def banks(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), h: N.Banks.next(k, bs, two, N.Other(r), w0, w0)) -> N.Banks.next(k, bs, two, r, 0n, w):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, b}:
      ((%next.read(r, w0, 1n+p, o) : S.Bank.of(bs, two, _, 1n+p); a), banks(p, bs, two, r, w, w0, o, b))

def banks.now(+bs: Mm.Buffers, +two: Nat, +r: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +h: Two(r), b: N.Banks.now(bs, two, N.Other(r), w0, w0)) -> N.Banks.now(bs, two, r, 0n, w):
  match b:
    case (_, (p, rest)):
      (small(r, h), ((%next.read(r, w0, 0n, o) : S.Link.is(bs, two, G.At.parity(), _); p), banks(Nat.sub(N.Lanes.most(), 1n), bs, two, r, w, w0, o, rest)))

def offers(n: Nat, +l: Nat, +ts: List<&2, S.Task>) -> N.Offers.same(n, l, ts, ts):
  match n:
    case 0n:
      Unit{}
    case 1n+k:
      ({==}, offers(k, 1n+l, ts))

# The state
# ---------

def mode(+bs: Mm.Buffers, +two: Nat, +r: U32, +b: U32, +e: U32, +ts: List<&2, S.Task>, +w0: Nat, +m: U32, h: N.Mode.now(bs, two, b, e, ts, w0, m)) -> N.Mode.now(bs, two, r, e, ts, 0n, m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{(a, _)}:
      Inr{(a, Unit{})}

def works(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +h2: Two(r), +a: S.All, +bs: Mm.Buffers, h: N.Works.now(N.Turn{g, q, s, N.Other(r), e, w0}, a, bs)) -> N.Mid.on(N.Turn{g, q, s, r, e, w}, 0n, w0, a, bs):
  match h:
    case (+cs, (+m, (+p, (+k, (+c, (((cells, (ts, (ss, (quiet, ls)))), (boards, (md, rest))), (firsts, bk))))))):
      +two = back(r, h2)
      (cs, (m, (p, (k, (c,
        (((cells, (tasks(N.All.tasks(a), g, q, s, r, e, w, w0, two, cs, bs, ts), (saids(N.All.said(a), g, q, s, r, e, w, w0, two, cs, bs, ss), (quiet, lanes(Nat.sub(N.Lanes.most(), 1n), g, e, w0, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, bs, p, k, c, ls))))),
            (Unit{}, (mode(bs, N.Prog.two(g), r, N.Other(r), e, N.All.tasks(a), w0, m, md), rest))),
          (((m, (p, (k, (c, firsts)))), (N.All.tasks(a), (boards, offers(Nat.sub(w, 0n), 0n, N.All.tasks(a))))), (Inl{{==}}, banks.now(bs, N.Prog.two(g), r, w, w0, o, h2, bk)))))))))

def stops(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +h2: Two(r), +a: S.All, +bs: Mm.Buffers, h: N.Stops.now(N.Turn{g, q, s, N.Other(r), e, w0}, a, bs)) -> N.Mid.stop(N.Turn{g, q, s, r, e, w}, 0n, w0, a, bs):
  match h:
    case ((root, (ls, (quiet, rest))), (firsts, bk)):
      ((root, (lanes(Nat.sub(N.Lanes.most(), 1n), g, e, w0, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0, ls), (Unit{}, rest))), ((firsts, quiet), (Inl{{==}}, banks.now(bs, N.Prog.two(g), r, w, w0, o, h2, bk))))

# LEMMA: the state between two dispatches is the one before the first lane of the next one, with the same tasks. r: the bank that this dispatch writes; w0: how many lanes the last one had
def same(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +h2: Two(r), +a: S.All, +bs: Mm.Buffers, h: N.Between(N.Turn{g, q, s, N.Other(r), e, w0}, a, bs)) -> N.Within(N.Turn{g, q, s, r, e, w}, 0n, w0, a, bs):
  match h:
    case Inl{x}:
      Inl{works(g, q, s, r, e, w, w0, o, h2, a, bs, x)}
    case Inr{x}:
      Inr{Inr{stops(g, q, s, r, e, w, w0, o, h2, a, bs, x)}}
