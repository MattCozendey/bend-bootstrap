# The first module leaves a state of all lanes
# ============================================
#
# A program with forks starts in the module of one lane (Wait of ../../Machine/group.bend), and goes on in the module of many lanes. Between two dispatches of the first one, the state
# is one of all lanes: the program is the only task, no lane but the first one has a memory, the mode is Mode.none, the epoch is 0, and no lane was in the last dispatch.
# The words behind the machine of each slice are all 0, as the host gave them: the first module does not touch them (../../Machine/proofs/wait.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sv
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# the first n words behind the machine are 0
def Zero(n: Nat, +v: Mm.Buffers, +two: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(S.Link.is(v, two, U32.from_nat(p), 0), Zero(p, v, two))

# the lanes from 1 to k have a slice, with 0 in all these words
def Silent(k: Nat, +bs: Mm.Buffers, +two: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 1n+p, two, v), Zero(128n, v, two))), Silent(p, bs, two))

def One(+m: List<&2, Nt.Wd>, +x: S.Space) -> S.Cells:
  S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}

# THE LANE of the view v RUNS the program alone: some steps ago it was at the call c, with the memory m. As N.Lane.goes without the words that only many lanes have
def Solo(+n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +c: Ss.Call, +m: List<&2, Nt.Wd>, +s: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, x => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Hp.Ex(List<&2, Nt.Wd>, k => Hp.Ex(Nat, j => Hp.Ex(Nat, more =>
    Gc.And(S.Call.at(n, top, 0n, c, x, u, S.Cells.with(One(m, s), k), s), Gc.And(N.Steps(j, two, x, u, z, w), Gc.And(S.Cpu.saved(z, v), Gc.And(S.View.same(0n, w, v, two),
      S.Wrote(k, S.Mem.of(0n, m), N.Lane.places(0n, y, s, more)))))))))))))

# Words that are 0
# ----------------

def lt.less(i: Nat, n: Nat, h: {Nat.is_lt(i, 1n+n) == True{} : Bool}, e: {Nat.is_eq(i, n) == False{} : Bool}) -> {Nat.is_lt(i, n) == True{} : Bool}:
  match i n:
    case 0n 0n:
      K.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, e)
    case 0n 1n+_:
      {==}
    case 1n++a 0n:
      K.lt.zero({Nat.is_lt(1n+a, 0n) == True{} : Bool}, 1n+a, h)
    case 1n+a 1n+b:
      lt.less(a, b, h, e)

def zero.if(b: Bool, +n: Nat, +v: Mm.Buffers, +two: Nat, +i: Nat, +e: {Nat.is_eq(i, n) == b : Bool}, a: S.Link.is(v, two, U32.from_nat(n), 0), h: {Nat.is_lt(i, 1n+n) == True{} : Bool}, r: {Nat.is_lt(i, n) == True{} : Bool} -> S.Link.is(v, two, U32.from_nat(i), 0)) ->
  S.Link.is(v, two, U32.from_nat(i), 0):
  match b:
    case True{}:
      %Equal.sym(Nat, i, n, K.eq.nat(i, n, e)) : S.Link.is(v, two, U32.from_nat(_), 0)
      a
    case False{}:
      r(lt.less(i, n, h, e))

def zero.at(n: Nat, +v: Mm.Buffers, +two: Nat, +i: Nat, z: Zero(n, v, two), h: {Nat.is_lt(i, n) == True{} : Bool}) -> S.Link.is(v, two, U32.from_nat(i), 0):
  match n z:
    case 0n _:
      K.lt.zero(S.Link.is(v, two, U32.from_nat(i), 0), i, h)
    case 1n++p Tuple{a, rest}:
      zero.if(Nat.is_eq(i, p), p, v, two, i, {==}, a, h, l => zero.at(p, v, two, i, rest, l))

# the word that the first lane has for all lanes of the class of l
def Classes(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++p:
      Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))), 128n) && Classes(p)

def class(+l: Nat, +bs: Mm.Buffers, +two: Nat, +zbs: Zero(128n, bs, two), h: S.Yes(Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(l))), 128n))) -> S.Link.is(bs, two, U32.add(G.At.away(), S.Class(l)), 0):
  %U321.back(U32.add(G.At.away(), S.Class(l))) : S.Link.is(bs, two, _, 0)
  zero.at(128n, bs, two, U32.to_nat(U32.add(G.At.away(), S.Class(l))), zbs, h)

def banks(k: Nat, +bs: Mm.Buffers, +two: Nat, +zbs: Zero(128n, bs, two), +h: S.Yes(Classes(k)), o: Silent(k, bs, two)) -> N.Banks.next(k, bs, two, 1, 0n, 0n):
  match k o:
    case 0n _:
      Unit{}
    case 1n++p Tuple{(+v, (+f, +zv)), rest}:
      +small = Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))), 128n)
      ((v, (f, (0, (0, (zero.at(128n, v, two, 48n, zv, {==}), (class(1n+p, bs, two, zbs, K.and.l(small, Classes(p), h)), {==})))))), banks(p, bs, two, zbs, K.and.r(small, Classes(p), h), rest))

# The lanes without work
# ----------------------

def Program(+c: Ss.Call) -> List<&2, S.Task>:
  [S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}]

def lanes(k: Nat, +g: S.Prog, +c: Ss.Call, +m: List<&2, Nt.Wd>, +s: S.Space, +bs: Mm.Buffers, o: Silent(k, bs, N.Prog.two(g))) -> N.Lanes.now(k, g, 0, 0n, Program(c), Nil{}, One(m, s), bs, 0, 0, 0):
  match k o:
    case 0n _:
      Unit{}
    case 1n++p Tuple{(+v, (+f, +zv)), rest}:
      +two = N.Prog.two(g)
      ((v, (f, Inr{(zero.at(128n, v, two, 47n, zv, {==}), (Inl{zero.at(128n, v, two, 104n, zv, {==})}, (Inr{Inl{zero.at(128n, v, two, 17n, zv, {==})}}, Inr{((0, (zero.at(128n, v, two, 86n, zv, {==}), {==})), ({==}, Inl{K.le.of_zero(p)}))})))})), lanes(p, g, c, m, s, bs, rest))

# The first lane
# --------------

def goes(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +c: Ss.Call, +m: List<&2, Nt.Wd>, +s: S.Space, +v: Mm.Buffers, +zv: Zero(128n, v, two), h: Solo(n, y, top, two, c, m, s, v)) ->
  N.Lane.goes(S.Prog{ps, n, y, top, two}, 0n, None{}, c, Nil{}, One(m, s), s, v):
  match h:
    case (+x, (+z, (+u, (+w, (+k, (+j, (+more, (+h1, (+h2, (+h3, (+h4, +h5))))))))))):
      (x, (z, (u, (w, (k, (j, (more, (h1, (h2, (h3, (h4, (h5, (Nil{}, (Unit{}, (zero.at(128n, v, two, 44n, zv, {==}), (zero.at(128n, v, two, 20n, zv, {==}), (Unit{}, (Unit{}, Unit{}))))))))))))))))))

# LEMMA B2. t: the bank 1 is the one that the next dispatch reads, by the count of the lanes in the module of many lanes: 0 is the parity now. c: the last call of the program.
# room: the first lane has all the memory. own, first, others: the words behind the machine of each slice are 0. runs: the machine of one lane runs the program
def works(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +q: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: List<&2, Nt.Wd>, +x: S.Space, +v: Mm.Buffers, +bs: Mm.Buffers,
  +room: S.Cells.fine(y, One(m, x)), +view: S.View.of(bs, 0n, two, v), +zv: Zero(128n, v, two), +zbs: Zero(128n, bs, two), +others: Silent(63n, bs, two), +runs: Solo(n, y, top, two, c, m, x, v)) ->
  N.Works.now(N.Turn{S.Prog{ps, n, y, top, two}, q, s, 1, 0, 0n}, N.Alone(c), bs):
  +g : S.Prog = S.Prog{ps, n, y, top, two}
  +task : N.Task.now(N.Turn{g, q, s, 1, 0, 0n}, 0n, One(m, x), bs, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}) =
    Inl{(Unit{}, (v, (view, (zero.at(128n, v, two, 47n, zv, {==}), (zero.at(128n, v, two, 17n, zv, {==}), (x, ({==}, goes(ps, n, y, top, two, c, m, x, v, zv, runs))))))))}
  (One(m, x), (0, (0, (0, (0, (
    ((room, ((task, Unit{}), (Unit{}, (Unit{}, lanes(63n, g, c, m, x, bs, others))))), (Unit{}, (Inr{(Unit{}, Unit{})}, (Unit{}, (zero.at(128n, bs, two, 47n, zbs, {==}), (zero.at(128n, bs, two, 49n, zbs, {==}), (Inr{({==}, {==})}, {==}))))))),
    ((zero.at(128n, bs, two, 51n, zbs, {==}), (zero.at(128n, bs, two, 83n, zbs, {==}), zero.at(128n, bs, two, 53n, zbs, {==}))), ({==}, (zero.at(128n, bs, two, 48n, zbs, {==}), banks(63n, bs, two, zbs, {==}, others))))))))))

def means(+ps: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +good: {Ss.Call.is_good(c) == True{} : Bool}, comes: S.Comes(ps, s, Ss.Call.step(ps, c))) -> S.All.fine(ps, s, N.Alone(c)):
  (((comes, (good, Unit{})), Unit{}), (Unit{}, (({==}, (Unit{}, ({==}, ({==}, {==})))), (Unit{}, Unit{}))))

# LEMMA B2
def state(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +q: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: List<&2, Nt.Wd>, +x: S.Space, +v: Mm.Buffers, +bs: Mm.Buffers,
  comes: S.Comes(ps, s, Ss.Call.step(ps, c)), +good: {Ss.Call.is_good(c) == True{} : Bool},
  +room: S.Cells.fine(y, One(m, x)), +view: S.View.of(Mm.Buffers.settle(bs), 0n, two, v), +zv: Zero(128n, v, two), +zbs: Zero(128n, Mm.Buffers.settle(bs), two), +others: Silent(63n, Mm.Buffers.settle(bs), two),
  +runs: Solo(n, y, top, two, c, m, x, v)) -> N.State(N.Turn{S.Prog{ps, n, y, top, two}, q, s, 1, 0, 0n}, bs):
  (N.Alone(c), (means(ps, s, c, good, comes), Inl{works(ps, n, y, top, two, q, s, c, m, x, v, Mm.Buffers.settle(bs), room, view, zv, zbs, others, runs)}))
