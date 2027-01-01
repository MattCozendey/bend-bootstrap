# The first module leaves a state of all lanes
# ============================================
#
# A program with forks starts in the module of one lane (Wait of ../../Machine/group.bend), and goes on in the module of many lanes. Between two dispatches of the first one, the state
# is one of all lanes: the program is the only task, no lane but the first one has a memory, the mode is Mode.new, the epoch is 0, and only the first lane was in the last dispatch.
# The words behind the machine of each slice are all 0, as the host gave them: the first module does not touch them (../../Machine/proofs/wait.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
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
import ../../Link/proofs/frames.bend as Fr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sv
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_words.bend as Lw
import ./lanes_offer_real.bend as Of
import ./lanes_spares.bend as Np
import ./lanes_now.bend as N
import ./lanes_calm.bend as Cm
import ./lanes_sees.bend as Se
import ./lanes_used.bend as Us
import ./lanes_sole.bend as Ow
import ./lanes_sole_start.bend as Oo

# the first n words behind the machine are 0
def Zero(n: Nat, +v: Mm.Buffers, +two: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(S.Link.is(v, two, U32.from_nat(p), 0), Zero(p, v, two))

# the halves of its registers that Fresh of ../../Machine/group.bend does not write are 0
def Halves(+v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.And(Cc.Read(v, 30, 0), Cc.Read(v, 31, 0)), Gc.And(Gc.And(Cc.Read(v, 44, 0), Cc.Read(v, 45, 0)), Gc.And(Gc.And(Cc.Read(v, 17, 0), Gc.And(Cc.Read(v, 19, 0), Gc.And(Cc.Read(v, 21, 0), Gc.And(Cc.Read(v, 23, 0), Gc.And(Cc.Read(v, 25, 0), Cc.Read(v, 27, 0)))))),
    Gc.And(Cc.Read(v, 29, 0), Gc.And(Cc.Read(v, 41, 0), Gc.And(Cc.Read(v, 43, 0), Gc.And(Cc.Read(v, 51, 0), Cc.Read(v, 55, 0)))))))), Fc.Clear(v))

def blank(n: Lr.Nums, +v: Mm.Buffers, h: Halves(v)) -> Fc.Helper(n, v):
  match n h:
    case Lr.Nums{_, _, _} Tuple{Tuple{Tuple{a, b}, Tuple{Tuple{c, d}, x}}, k}:
      (((0, (0, (Unit{}, (a, b)))), ((0, (0, ((({==}, Unit{}), ({==}, {==})), (c, d)))), x)), k)

# the lanes from 1 to k have a slice, with 0 in all these words and in the first one
def Silent(k: Nat, +bs: Mm.Buffers, +two: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(Gc.And(S.View.of(bs, 1n+p, two, v), Gc.And(S.Control.is(v, 0, 0), Halves(v))), Zero(128n, v, two))), Silent(p, bs, two))

def One(+m: List<&2, Nt.Wd>, +x: S.Space) -> S.Cells:
  S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}

# THE LANE of the view v RUNS the program alone: some steps ago it was at the call c, with the memory m. As N.Lane.goes without the words that only many lanes have
def Solo(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +m: List<&2, Nt.Wd>, +s: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, x => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Hp.Ex(List<&2, Nt.Wd>, k => Hp.Ex(Nat, j => Hp.Ex(N.Halfs(), hs => Hp.Ex(Nt.Wd, a => Hp.Ex(Bool, last =>
    Gc.And(Gc.And(N.Calls.in(u, two), N.Call.at(n, ms, top, 0n, c, a, x, u, Se.Cells.seen(One(m, s), k, Nil{}), s)), Gc.And(N.Since(j, 0n, N.Prog{ps, n, y, top, two, ms}, x, u, z, w, last, hs), Gc.And(Gc.And(S.Cpu.stands(z, v), Gc.And(Gc.And(S.Control.is(w, 0, 0), S.Control.is(v, 0, 0)), N.Unread(last, w, v))), Gc.And(Gc.And(Se.Lane.held(0n, y, Nil{}, One(m, s), s, k, w, v, two), N.Scan.same(w, v, two)), N.Room.now(k, s, 0n))))))))))))))

# Words that are 0
# ----------------

def zero.if(b: Bool, +n: Nat, +v: Mm.Buffers, +two: Nat, +i: Nat, +e: {Nat.is_eq(i, n) == b : Bool}, a: S.Link.is(v, two, U32.from_nat(n), 0), h: {Nat.is_lt(i, 1n+n) == True{} : Bool}, r: {Nat.is_lt(i, n) == True{} : Bool} -> S.Link.is(v, two, U32.from_nat(i), 0)) ->
  S.Link.is(v, two, U32.from_nat(i), 0):
  match b:
    case True{}:
      %Equal.sym(Nat, i, n, K.eq.nat(i, n, e)) : S.Link.is(v, two, U32.from_nat(_), 0)
      a
    case False{}:
      r(K.lt.before(i, n, h, e))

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

# the bank 0 is the one that the last dispatch wrote, also for the lanes that were not in it
def next.zero(p: Nat) -> {0 == N.Bank.next(0, 1n, 1n, 1n+p) : U32}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def banks(k: Nat, +bs: Mm.Buffers, +two: Nat, +zbs: Zero(128n, bs, two), +h: S.Yes(Classes(k)), o: Silent(k, bs, two)) -> N.Banks.next(k, bs, two, 0, 1n, 1n):
  match k o:
    case 0n _:
      Unit{}
    case 1n++p Tuple{(+v, ((+f, _), +zv)), rest}:
      +small = Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))), 128n)
      ((v, (f, (0, (0, (zero.at(128n, v, two, 48n, zv, {==}), (class(1n+p, bs, two, zbs, K.and.l(small, Classes(p), h)), next.zero(p))))))), banks(p, bs, two, zbs, K.and.r(small, Classes(p), h), rest))

# The lanes without work
# ----------------------

def Program(+c: Ss.Call) -> List<&2, S.Task>:
  [S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}]

def lanes(k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: List<&2, Nt.Wd>, +x: S.Space, +bs: Mm.Buffers, o: Silent(k, bs, N.Prog.two(g))) -> N.Lanes.now(k, N.Turn{g, q, s, 0, 0, 1n}, g, 0, 1n, Program(c), Nil{}, One(m, x), bs, 0, 0, 0):
  match k o:
    case 0n _:
      Unit{}
    case 1n++p Tuple{(+v, ((+f, (+st, +hv)), +zv)), rest}:
      +two = N.Prog.two(g)
      ((v, ((f, (st, blank(N.Prog.nums(g), v, hv))), Inr{(zero.at(128n, v, two, 47n, zv, {==}), (Inl{zero.at(128n, v, two, 87n, zv, {==})}, (Inl{zero.at(128n, v, two, 104n, zv, {==})}, (Inr{Inl{(zero.at(128n, v, two, 17n, zv, {==}), (zero.at(128n, v, two, 44n, zv, {==}), zero.at(128n, v, two, 45n, zv, {==})))}}, Inr{((0, (zero.at(128n, v, two, 86n, zv, {==}), {==})), ({==}, Inl{K.le.of_zero(p)}))}))))})), lanes(p, g, q, s, c, m, x, bs, rest))

# The first lane
# --------------

def goes(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +m: List<&2, Nt.Wd>, +s: S.Space, +v: Mm.Buffers, +zv: Zero(128n, v, two), h: Solo(ps, n, y, top, two, ms, c, m, s, v)) ->
  N.Lane.goes(N.Prog{ps, n, y, top, two, ms}, 0n, None{}, c, Nil{}, One(m, s), s, v):
  match h:
    case (+x, (+z, (+u, (+w, (+k, (+j, (+hs, (+a, (+last, ((+hq, +ha), (+h2, ((+h3, ((+o0, +v0), +h7)), (+h5, +h6))))))))))))):
      +count : N.Entries.count(v, two, 0n, Nil{}) = (Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, ({==}, (zero.at(128n, v, two, 44n, zv, {==}), (0, (zero.at(128n, v, two, 45n, zv, {==}), Inl{{==}})))))))))
      (x, (z, (u, (w, (k, (Nil{}, (j, (hs, (a, (last, (((hq, Unit{}), ha), (h2, ((h3, ((Inl{(o0, Inl{v0})}, h7), Unit{})), (Nil{}, (Nil{}, (w, (Unit{}, ((hs, {==}), (({==}, {==}), (h5,
        (count, (zero.at(128n, v, two, 20n, zv, {==}), (Unit{}, (Unit{}, ((Inr{(zero.at(128n, v, two, 21n, zv, {==}), ({==}, Np.spares(c)))}, Inl{zero.at(128n, v, two, 21n, zv, {==})}), (h6, Unit{}))))))))))))))))))))))))))

# at the last call of a turn the mode may be new
def done(c: Ss.Call) -> N.Done.mode(Program(c), 0):
  match c:
    case Ss.Call.done{_}:
      Inr{{==}}
    case Ss.Call.block{_, _, _, _}:
      Unit{}
    case Ss.Call.eval{_, _}:
      Unit{}
    case Ss.Call.apply{_, _, _, _}:
      Unit{}
    case Ss.Call.call{_, _, _, _, _}:
      Unit{}

# no lane owes a word
def calm(k: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +z: Zero(128n, bs, two), h: Silent(k, bs, two)) -> Oo.Calm(1n+k, bs, two, e):
  match k h:
    case 0n _:
      (Oo.first(bs, two, e, zero.at(128n, bs, two, 104n, z, {==})), Unit{})
    case 1n++p Tuple{Tuple{+v, Tuple{Tuple{+w, _}, +zv}}, r}:
      (Oo.free(bs, 1n+p, two, v, e, w, zero.at(128n, v, two, 104n, zv, {==})), calm(p, bs, two, e, z, r))

def sole(+bs: Mm.Buffers, +two: Nat, +z: Zero(128n, bs, two), h: Silent(63n, bs, two)) -> Ow.Sole(bs, two, 0):
  Oo.sole(bs, two, 0, calm(63n, bs, two, 0, z, h))

# LEMMA B2. The last dispatch, of one lane, wrote the bank 0, by the count of the lanes in the module of many lanes: 0 is the parity now. c: the last call of the program.
# room: the first lane has all the memory. real: it is there, and says what m says. own, first, others: the words behind the machine of each slice are 0. runs: the machine of one lane runs the program
def works(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: List<&2, Nt.Wd>, +x: S.Space, +v: Mm.Buffers, +bs: Mm.Buffers,
  +room: S.Cells.fine(y, One(m, x)), +real: Gc.And(N.Cells.real(y, bs, One(m, x)), Se.Cells.told(n, ms, bs, One(m, x))), +order: N.Spaces.order([S.Lane{0n, x}], y), +pages: N.Spaces.pages([S.Lane{0n, x}], y), +limits: N.Root.limits([S.Lane{0n, x}], y, q, None{}), +rested: N.Rested(y, None{}, 0n, 0, x), +spare: N.Spare.kept(y, m, 0), +view: S.View.of(bs, 0n, two, v), +zv: Zero(128n, v, two), +zbs: Zero(128n, bs, two), +others: Silent(63n, bs, two), +runs: Solo(ps, n, y, top, two, ms, c, m, x, v)) ->
  N.Works.now(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, 0, 0, 1n}, N.Alone(c, None{}), bs):
  +g : N.Prog = N.Prog{ps, n, y, top, two, ms}
  +task : N.Task.now(N.Turn{g, q, s, 0, 0, 1n}, 1n, Nil{}, One(m, x), bs, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}) =
    Inl{(Unit{}, (v, (view, (zero.at(128n, v, two, 47n, zv, {==}), ((zero.at(128n, v, two, 17n, zv, {==}), (zero.at(128n, v, two, 119n, zv, {==}), (0, (zero.at(128n, v, two, 103n, zv, {==}), (Unit{}, {==}))))),
      (x, ({==}, Inl{goes(ps, n, y, top, two, ms, c, m, x, v, zv, runs)})))))))}
  +rest : N.Lanes.now(63n, N.Turn{g, q, s, 0, 0, 1n}, g, 0, 1n, Program(c), Nil{}, One(m, x), bs, 0, 0, 0) = lanes(63n, g, q, s, c, m, x, bs, others)
  +inside : N.Others.now(N.Turn{g, q, s, 0, 0, 1n}, 1n, N.Alone(c, None{}), Program(c), One(m, x), bs, 0, 0, 0) =
    (((room, real), ((order, ({==}, Unit{})), ({==}, (Unit{}, ({==}, ({==}, {==})))))), ((task, Unit{}), ((sole(bs, two, zbs, others), Unit{}), (((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{}))), (Inl{zero.at(128n, bs, two, 104n, zbs, {==})}, rest)))))
  +root : N.Root.now(bs, two) = ((0, (zero.at(128n, bs, two, 123n, zbs, {==}), {==})), ((0, (zero.at(128n, bs, two, 100n, zbs, {==}), {==})), ((0, (zero.at(128n, bs, two, 57n, zbs, {==}), {==})), Us.used.none(two, bs, 0, zero.at(128n, bs, two, 49n, zbs, {==}), zero.at(128n, bs, two, 80n, zbs, {==}), zero.at(128n, bs, two, 84n, zbs, {==})))))
  +board : N.Board.now(bs, two, 0, 0, Program(c), 0n) = (v, (view, (0, (zero.at(128n, v, two, 109n, zv, {==}), Inr{({==}, (S.Board{False{}, Nil{}, False{}, 0}, ({==}, (((({==}, (Nil{}, {==})), Inl{{==}}), {==}), Unit{}))))}))))
  +quiet : N.Board.quiet(bs, two, 0, 0, 0n) = (v, (view, (0, (zero.at(128n, v, two, 109n, zv, {==}), Inr{({==}, {==})}))))
  +line : N.Lined(bs, two, 0, 0, 0n) = (v, (view, (0, (zero.at(128n, v, two, 109n, zv, {==}), Inr{(Inl{{==}}, ((0n, (zero.at(128n, v, two, 44n, zv, {==}), Unit{})), {==}))}))))
  +memory : N.Memory.now(g, q, One(m, x), bs, 0, None{}) = ((0n, (zero.at(128n, bs, two, 124n, zbs, {==}), (({==}, ({==}, {==})), ((0n, (zero.at(128n, bs, two, 125n, zbs, {==}), Inl{{==}})), (zero.at(128n, bs, two, 127n, zbs, {==}), (Inr{(0, (zero.at(128n, bs, two, 100n, zbs, {==}), rested))}, (Unit{}, spare))))))), (pages, limits))
  (One(m, x), (0, (0, (0, (0, (
    (inside, ((((board, Unit{}), (line, Unit{})), Unit{}), ((Inr{((Unit{}, {==}), ((quiet, Unit{}), Cm.start(63n, N.Turn{g, q, s, 0, 0, 1n}, g, 0, 1n, Program(c), Nil{}, m, Nil{}, [S.Lane{0n, x}], bs, 0, 0, 0, Inr{(Unit{}, {==})}, rest)))}, (done(c), (Inr{(zero.at(128n, bs, two, 124n, zbs, {==}), ((zero.at(128n, bs, two, 20n, zbs, {==}), zero.at(128n, bs, two, 21n, zbs, {==})), (zero.at(128n, bs, two, 44n, zbs, {==}), zero.at(128n, bs, two, 45n, zbs, {==}))))}, Inl{{==}}))), (memory, (((zero.at(128n, bs, two, 47n, zbs, {==}), root), (Inl{{==}}, Inl{zero.at(128n, bs, two, 104n, zbs, {==})})), (zero.at(128n, bs, two, 49n, zbs, {==}), (Inr{({==}, ({==}, (x, {==})))}, {==}))))))),
    ((zero.at(128n, bs, two, 50n, zbs, {==}), (Inl{({==}, (0, (zero.at(128n, bs, two, 82n, zbs, {==}), {==})))}, zero.at(128n, bs, two, 52n, zbs, {==}))), (({==}, (zero.at(128n, bs, two, 48n, zbs, {==}), banks(63n, bs, two, zbs, {==}, others))), Inr{({==}, Unit{})}))))))))

def means(+ps: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +good: S.Call.suits(ps, c), comes: S.Comes(ps, s, Ss.Call.step(ps, c)), held: Of.Held(S.Call.frames(c), None{}, ps, s)) -> S.All.fine(ps, s, N.Alone(c, None{})) & N.All.real(N.Alone(c, None{}), ps, s):
  ((((comes, (good, Unit{})), Unit{}), (Unit{}, (({==}, (Unit{}, ({==}, ({==}, {==})))), (Unit{}, Unit{})))), (((Unit{}, held), Unit{}), Unit{}))

# LEMMA B2
def state(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: List<&2, Nt.Wd>, +x: S.Space, +v: Mm.Buffers, +bs: Mm.Buffers,
  comes: S.Comes(ps, s, Ss.Call.step(ps, c)), +good: S.Call.suits(ps, c), held: Of.Held(S.Call.frames(c), None{}, ps, s),
  +room: S.Cells.fine(y, One(m, x)), +real: Gc.And(N.Cells.real(y, Mm.Buffers.settle(bs), One(m, x)), Se.Cells.told(n, ms, Mm.Buffers.settle(bs), One(m, x))), +order: N.Spaces.order([S.Lane{0n, x}], y), +pages: N.Spaces.pages([S.Lane{0n, x}], y), +limits: N.Root.limits([S.Lane{0n, x}], y, q, None{}), +rested: N.Rested(y, None{}, 0n, 0, x), +spare: N.Spare.kept(y, m, 0), +view: S.View.of(Mm.Buffers.settle(bs), 0n, two, v), +zv: Zero(128n, v, two), +zbs: Zero(128n, Mm.Buffers.settle(bs), two), +others: Silent(63n, Mm.Buffers.settle(bs), two),
  +runs: Solo(ps, n, y, top, two, ms, c, m, x, v), +loaded: N.Loaded(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, 0, 0, 1n}, Mm.Buffers.settle(bs)), +asks: N.Asks.fit(N.Stuck(N.Prog{ps, n, y, top, two, ms}, s), two, N.Alone(c, None{}), Mm.Buffers.settle(bs))) -> N.State(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, 0, 0, 1n}, bs):
  (N.Alone(c, None{}), (means(ps, s, c, good, comes, held), (Inl{works(ps, n, y, top, two, ms, q, s, c, m, x, v, Mm.Buffers.settle(bs), room, real, order, pages, limits, rested, spare, view, zv, zbs, others, runs)}, (loaded, asks))))

# From the words of control
# -------------------------

# each word of control from lo on below n is 0
def Blank(n: Nat, +lo: Nat, +bs: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Gc.Alt({Nat.is_lt(p, lo) == True{} : Bool}, {Me.Read(bs, 0, Gr.U(p)) == Some{0} : Maybe<&2, U32>}), Blank(p, lo, bs))

def IsZero(+bs: Mm.Buffers, +i: Nat) -> Data:
  {Me.Read(bs, 0, Gr.U(i)) == Some{0} : Maybe<&2, U32>}

def clash(-G: Type, a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}, g: Gc.Le(b, a)) -> G:
  match a b:
    case 0n 0n:
      K.ff(G, h)
    case 0n 1n+_:
      K.ff(G, g)
    case 1n++p 0n:
      K.lt.zero(G, 1n+p, h)
    case 1n+p 1n+q:
      clash(G, p, q, h, g)

def blank.of(+lo: Nat, +bs: Mm.Buffers, +i: Nat, +g: Gc.Le(lo, i), h: Gc.Alt({Nat.is_lt(i, lo) == True{} : Bool}, IsZero(bs, i))) -> IsZero(bs, i):
  match h:
    case Inl{l}:
      clash(IsZero(bs, i), i, lo, l, g)
    case Inr{z}:
      z

def blank.if(b: Bool, +p: Nat, +lo: Nat, +bs: Mm.Buffers, +i: Nat, +e: {Nat.is_eq(i, p) == b : Bool}, +g: Gc.Le(lo, i), a: Gc.Alt({Nat.is_lt(p, lo) == True{} : Bool}, IsZero(bs, p)), +h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, r: {Nat.is_lt(i, p) == True{} : Bool} -> IsZero(bs, i)) -> IsZero(bs, i):
  match b:
    case True{}:
      blank.of(lo, bs, i, g, (%Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : Gc.Alt({Nat.is_lt(_, lo) == True{} : Bool}, IsZero(bs, _)); a))
    case False{}:
      r(K.lt.before(i, p, h, e))

def blank.at(n: Nat, +lo: Nat, +bs: Mm.Buffers, +i: Nat, z: Blank(n, lo, bs), +h: {Nat.is_lt(i, n) == True{} : Bool}, +g: Gc.Le(lo, i)) -> IsZero(bs, i):
  match n z:
    case 0n _:
      K.lt.zero(IsZero(bs, i), i, h)
    case 1n++p Tuple{a, rest}:
      blank.if(Nat.is_eq(i, p), p, lo, bs, i, {==}, g, a, h, l => blank.at(p, lo, bs, i, rest, l, g))

def le.right(a: Nat, +b: Nat) -> Gc.Le(b, Nat.add(a, b)):
  match a:
    case 0n:
      K.le.refl(b)
    case 1n++p:
      K.le.succ(b, Nat.add(p, b), le.right(p, b))

def le.times(a: Nat, b: Nat, +s: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, s), Nat.mul(b, s)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.mul(b0, s))
    case 1n++p 0n:
      K.ff(Gc.Le(Nat.mul(1n+p, s), Nat.mul(0n, s)), h)
    case 1n++p 1n++q:
      K.le.mono(s, Nat.mul(p, s), Nat.mul(q, s), le.times(p, q, s, h))

# the word p of the slice of the lane l is in control
def inside(+l: Nat, +p: Nat, +s: Nat, +hl: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, s)) -> Gc.Le(1n+Nat.add(Nat.mul(l, s), p), Nat.mul(64n, s)):
  K.le.trans(1n+Nat.add(Nat.mul(l, s), p), Nat.mul(1n+l, s), Nat.mul(64n, s),
    (%K.add.succ(Nat.mul(l, s), p) : Gc.Le(_, Nat.mul(1n+l, s));
     %Equal.sym(Nat, Nat.add(s, Nat.mul(l, s)), Nat.add(Nat.mul(l, s), s), K.add.comm(s, Nat.mul(l, s))) : Gc.Le(Nat.add(Nat.mul(l, s), 1n+p), _);
     K.le.mono(Nat.mul(l, s), 1n+p, s, hp)), le.times(1n+l, 64n, s, hl))

def Fine(+bs: Mm.Buffers, +two: Nat, +z: U32) -> Data:
  Gc.And({W.Size(bs, 0) == Some{z} : Maybe<&2, U32>}, Gc.And(Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(z)), {Nm.fits(Nu.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}))

def read.of(b: Maybe<&2, Mm.Buffer>, +z: U32, +i: Nat, +s: {W.Size.of(b) == Some{z} : Maybe<&2, U32>}, +h: {U32.is_lt(Gr.U(i), z) == True{} : Bool}, +g: {U32.is_lt(Gr.U(i), 1073741824) == True{} : Bool}) ->
  Sigma<&2, &2, U32, x => {Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, Gr.U(i))) == Some{x} : Maybe<&2, U32>}>:
  match b:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, U32, x => {None{} == Some{x} : Maybe<&2, U32>}>, z, s)
    case Some{+c}:
      (U32{Mm.Buffer.word(c, Gr.U(i))}, (%Equal.sym(Bool, Me.Has(c, Gr.U(i)), True{}, K.and.i(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), Mm.Buffer.size(c)), g,
        (%Equal.sym(U32, Mm.Buffer.size(c), z, K.some.inj(U32, Mm.Buffer.size(c), z, s)) : {U32.is_lt(Gr.U(i), _) == True{} : Bool}; h))) :
          {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(c, Gr.U(i))}}, None{}) == Some{U32{Mm.Buffer.word(c, Gr.U(i))}} : Maybe<&2, U32>}; {==}))

def read(+bs: Mm.Buffers, +two: Nat, +z: U32, +i: Nat, +f: Fine(bs, two, z), +h: Gc.Le(1n+i, Nat.mul(64n, Sl.Slice.size(two)))) -> Sigma<&2, &2, U32, x => {Me.Read(bs, 0, Gr.U(i)) == Some{x} : Maybe<&2, U32>}>:
  match f:
    case Tuple{+s, Tuple{+le, +small}}:
      +n = Nat.mul(64n, Sl.Slice.size(two))
      +fi = Nm.fits.le(Nu.n30(), i, n, K.lt.weak(i, n, K.le.lt(i, n, h)), small)
      +e : {U32.to_nat(Gr.U(i)) == i : Nat} = Nm.fits.eq(Nu.n32(), i, Nm.fits.more(Nu.n30(), 2n, i, fi))
      read.of(Mm.Buffers.at(bs, 0), z, i, s, (%Equal.sym(Bool, U32.is_lt(Gr.U(i), z), Nat.is_lt(U32.to_nat(Gr.U(i)), U32.to_nat(z)), Na.lt.to(Gr.U(i), z)) : {_ == True{} : Bool};
        %Equal.sym(Nat, U32.to_nat(Gr.U(i)), i, e) : {Nat.is_lt(_, U32.to_nat(z)) == True{} : Bool}; K.le.lt(i, U32.to_nat(z), K.le.trans(1n+i, n, U32.to_nat(z), h, le))), Fr.lt.pow30(i, fi))

# where the slice of the lane l starts
def At(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(two)))

def there(n: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +z: U32, +f: Fine(bs, two, z), +hl: Gc.Le(1n+l, 64n), +hn: Gc.Le(n, Sl.Slice.size(two))) -> Sv.Words.there(n, bs, At(l, two)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +o = Nat.mul(l, Sl.Slice.size(two))
      ((%Equal.sym(U32, U32.add(Gr.U(o), Gr.U(p)), Gr.U(Nat.add(o, p)), Gr.add.nat(o, p)) : Sigma<&2, &2, U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}>; read(bs, two, z, Nat.add(o, p), f, inside(l, p, Sl.Slice.size(two), hl, hn))),
        there(p, l, bs, two, z, f, hl, K.lt.weak(p, Sl.Slice.size(two), K.le.lt(p, Sl.Slice.size(two), hn))))

def size.fits(+w: Nat, +two: Nat, h: {Nm.fits(w, Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}) -> {Nm.fits(w, Sl.Slice.size(two)) == True{} : Bool}:
  Nm.fits.le(w, Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), h)

def Slice(+bs: Mm.Buffers, +l: Nat, +two: Nat) -> Mm.Buffers:
  Sv.Of(bs, At(l, two), Sl.Slice.size(two))

def view(+l: Nat, +bs: Mm.Buffers, +two: Nat, +z: U32, +f: Fine(bs, two, z), +hl: Gc.Le(1n+l, 64n)) -> S.View.of(bs, l, two, Slice(bs, l, two)):
  +small = size.fits(Nu.n30(), two, K.p2.snd(Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(z)), {Nm.fits(Nu.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool},
    K.p2.snd({W.Size(bs, 0) == Some{z} : Maybe<&2, U32>}, Gc.And(Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(z)), {Nm.fits(Nu.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}), f)))
  Sv.view(bs, At(l, two), Sl.Slice.size(two), Nm.fits.more(Nu.n30(), 2n, Sl.Slice.size(two), small), small, there(Sl.Slice.size(two), l, bs, two, z, f, hl, K.le.refl(Sl.Slice.size(two))))

# the word p behind the machine is before the end of the slice
def link.lt(+p: Nat, +two: Nat, h: Gc.Le(1n+p, 128n)) -> Gc.Le(1n+Nat.add(Sl.Slice.links(two), p), Sl.Slice.size(two)):
  %K.add.succ(Sl.Slice.links(two), p) : Gc.Le(_, Sl.Slice.size(two))
  %Equal.sym(Nat, Nat.add(128n, Sl.Slice.links(two)), Nat.add(Sl.Slice.links(two), 128n), K.add.comm(128n, Sl.Slice.links(two))) : Gc.Le(Nat.add(Sl.Slice.links(two), 1n+p), _)
  K.le.mono(Sl.Slice.links(two), 1n+p, 128n, h)

def link.word(+v: Mm.Buffers, +two: Nat, +p: Nat, h: IsZero(v, Nat.add(Sl.Slice.links(two), p))) -> S.Link.is(v, two, U32.from_nat(p), 0):
  %Equal.sym(U32, U32.from_nat(p), Gr.U(p), Nm.u32.from(p)) : S.Link.is(v, two, _, 0)
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(p)), Gr.U(Nat.add(Sl.Slice.links(two), p)), Gr.add.nat(Sl.Slice.links(two), p)) : {Me.Read(v, 0, _) == Some{0} : Maybe<&2, U32>}
  h

def Behind(+bs: Mm.Buffers, +two: Nat) -> Data:
  Blank(Nat.mul(64n, Sl.Slice.size(two)), Sl.Slice.links(two), bs)

def zero.slice(n: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +w: S.View.of(bs, l, two, v), +z: Behind(bs, two), +hl: Gc.Le(1n+l, 64n), +hn: Gc.Le(n, 128n)) -> Zero(n, v, two):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +o = Nat.mul(l, Sl.Slice.size(two))
      +i = Nat.add(Sl.Slice.links(two), p)
      +hi = link.lt(p, two, hn)
      +same = Sc.words.at(Sl.Slice.size(two), v, bs, At(l, two), i, K.le.lt(i, Sl.Slice.size(two), hi), K.p2.fst(Sc.Words.same(Sl.Slice.size(two), v, bs, At(l, two)), K.P2({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, Sc.Shared.same(v, bs)), w))
      (link.word(v, two, p, (%Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(i)), Me.Read(bs, 0, U32.add(At(l, two), Gr.U(i))), same) : {_ == Some{0} : Maybe<&2, U32>};
        %Equal.sym(U32, U32.add(Gr.U(o), Gr.U(i)), Gr.U(Nat.add(o, i)), Gr.add.nat(o, i)) : {Me.Read(bs, 0, _) == Some{0} : Maybe<&2, U32>};
        blank.at(Nat.mul(64n, Sl.Slice.size(two)), Sl.Slice.links(two), bs, Nat.add(o, i), z, K.le.lt(Nat.add(o, i), Nat.mul(64n, Sl.Slice.size(two)), inside(l, i, Sl.Slice.size(two), hl, hi)), K.le.trans(Sl.Slice.links(two), i, Nat.add(o, i), K.le.add(Sl.Slice.links(two), p), le.right(o, i))))),
        zero.slice(p, l, bs, two, v, w, z, hl, K.lt.weak(p, 128n, K.le.lt(p, 128n, hn))))

# the word i of the machine of a lane that is not the first one
def zero.word(+i: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +w: S.View.of(bs, l, two, v), +z: Behind(bs, two), +hl: Gc.Le(1n+l, 64n), +one: Gc.Le(1n, l), +some: Gc.Le(1n+i, Sl.Slice.size(two))) -> S.Control.is(v, Gr.U(i), 0):
  +n = Sl.Slice.size(two)
  +o = Nat.mul(l, n)
  +same = Sc.words.at(n, v, bs, At(l, two), i, K.le.lt(i, n, some), K.p2.fst(Sc.Words.same(n, v, bs, At(l, two)), K.P2({W.Size(v, 0) == Some{Gr.U(n)} : Maybe<&2, U32>}, Sc.Shared.same(v, bs)), w))
  (%Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(i)), Me.Read(bs, 0, U32.add(At(l, two), Gr.U(i))), same) : {_ == Some{0} : Maybe<&2, U32>};
    %Equal.sym(U32, U32.add(Gr.U(o), Gr.U(i)), Gr.U(Nat.add(o, i)), Gr.add.nat(o, i)) : {Me.Read(bs, 0, _) == Some{0} : Maybe<&2, U32>};
    blank.at(Nat.mul(64n, n), Sl.Slice.links(two), bs, Nat.add(o, i), z, K.le.lt(Nat.add(o, i), Nat.mul(64n, n), inside(l, i, n, hl, some)),
      K.le.trans(Sl.Slice.links(two), Nat.mul(1n, n), Nat.add(o, i), K.le.trans(Sl.Slice.links(two), n, Nat.mul(1n, n), le.right(128n, Sl.Slice.links(two)), K.le.add(n, 0n)), K.le.trans(Nat.mul(1n, n), o, Nat.add(o, i), le.times(1n, l, n, one), K.le.add(o, i)))))

def halves(+l: Nat, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +w: S.View.of(bs, l, two, v), +z: Behind(bs, two), +hl: Gc.Le(1n+l, 64n), +one: Gc.Le(1n, l)) -> Halves(v):
  (((zero.word(30n, l, bs, two, v, w, z, hl, one, {==}), zero.word(31n, l, bs, two, v, w, z, hl, one, {==})), ((zero.word(44n, l, bs, two, v, w, z, hl, one, {==}), zero.word(45n, l, bs, two, v, w, z, hl, one, {==})), ((zero.word(17n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(19n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(21n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(23n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(25n, l, bs, two, v, w, z, hl, one, {==}), zero.word(27n, l, bs, two, v, w, z, hl, one, {==})))))), (zero.word(29n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(41n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(43n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(51n, l, bs, two, v, w, z, hl, one, {==}), zero.word(55n, l, bs, two, v, w, z, hl, one, {==})))))))),
    (zero.word(57n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(64n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(65n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(32n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(33n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(34n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(35n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(36n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(37n, l, bs, two, v, w, z, hl, one, {==}), (zero.word(38n, l, bs, two, v, w, z, hl, one, {==}), zero.word(39n, l, bs, two, v, w, z, hl, one, {==}))))))))))))

def zero.first(n: Nat, +bs: Mm.Buffers, +two: Nat, +z: Behind(bs, two), +hn: Gc.Le(n, 128n)) -> Zero(n, bs, two):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +i = Nat.add(Sl.Slice.links(two), p)
      (link.word(bs, two, p, blank.at(Nat.mul(64n, Sl.Slice.size(two)), Sl.Slice.links(two), bs, i, z, K.le.lt(i, Nat.mul(64n, Sl.Slice.size(two)), inside(0n, i, Sl.Slice.size(two), {==}, link.lt(p, two, hn))), K.le.add(Sl.Slice.links(two), p))), zero.first(p, bs, two, z, K.lt.weak(p, 128n, K.le.lt(p, 128n, hn))))

def silent(k: Nat, +bs: Mm.Buffers, +two: Nat, +z: U32, +f: Fine(bs, two, z), +b: Behind(bs, two), +hk: Gc.Le(k, 63n)) -> Silent(k, bs, two):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      +w = view(1n+p, bs, two, z, f, hk)
      ((Slice(bs, 1n+p, two), ((w, (zero.word(0n, 1n+p, bs, two, Slice(bs, 1n+p, two), w, b, hk, K.le.of_zero(p), {==}), halves(1n+p, bs, two, Slice(bs, 1n+p, two), w, b, hk, K.le.of_zero(p)))), zero.slice(128n, 1n+p, bs, two, Slice(bs, 1n+p, two), w, b, hk, {==}))), silent(p, bs, two, z, f, b, K.lt.weak(p, 63n, K.le.lt(p, 63n, hk))))

# LEMMA B2, from the words of control alone. fine: control has a slice for each of the 64 lanes that there can be, in less than 2^30 words. behind: all its words behind the machine of the
# first lane are 0. runs: the machine of one lane runs the program, on the slice of the first lane. loaded: it is this program. asks: what the host is asked for
def first(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: List<&2, Nt.Wd>, +x: S.Space, +bs: Mm.Buffers, +z: U32,
  comes: S.Comes(ps, s, Ss.Call.step(ps, c)), +good: S.Call.suits(ps, c), held: Of.Held(S.Call.frames(c), None{}, ps, s), +room: S.Cells.fine(y, One(m, x)), +real: Gc.And(N.Cells.real(y, Mm.Buffers.settle(bs), One(m, x)), Se.Cells.told(n, ms, Mm.Buffers.settle(bs), One(m, x))), +order: N.Spaces.order([S.Lane{0n, x}], y), +pages: N.Spaces.pages([S.Lane{0n, x}], y), +limits: N.Root.limits([S.Lane{0n, x}], y, q, None{}), +rested: N.Rested(y, None{}, 0n, 0, x), +spare: N.Spare.kept(y, m, 0),
  +fine: Fine(Mm.Buffers.settle(bs), two, z), +behind: Behind(Mm.Buffers.settle(bs), two), +runs: Solo(ps, n, y, top, two, ms, c, m, x, Slice(Mm.Buffers.settle(bs), 0n, two)), +loaded: N.Loaded(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, 0, 0, 1n}, Mm.Buffers.settle(bs)), +asks: N.Asks.fit(N.Stuck(N.Prog{ps, n, y, top, two, ms}, s), two, N.Alone(c, None{}), Mm.Buffers.settle(bs))) ->
  N.State(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, 0, 0, 1n}, bs):
  +us = Mm.Buffers.settle(bs)
  +w = view(0n, us, two, z, fine, {==})
  state(ps, n, y, top, two, ms, q, s, c, m, x, Slice(us, 0n, two), bs, comes, good, held, room, real, order, pages, limits, rested, spare, w, zero.slice(128n, 0n, us, two, Slice(us, 0n, two), w, behind, {==}, {==}), zero.first(128n, us, two, behind, {==}), silent(63n, us, two, z, fine, behind, {==}), runs, loaded, asks)
