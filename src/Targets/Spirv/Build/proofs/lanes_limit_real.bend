# The words of a call of the run
# ==============================
#
# For ./lanes_limit.bend. The state of the lanes says of a call c that the run of the program comes to the step of c (Ss.Call.step). That does not bound the words that c itself holds (FACT drops, FACT many), so a collection at such a call keeps more than the limit counts. Small is what the
# calls of a run have: no more words than the states of the run, but for the numbers of Rg.Load.
# LEMMA next, LEMMA pass: from such a call the next one is so too. LEMMA load: then its words are in the limit.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/run_goes.bend as Rg
import ../../../../Compiler/Select/proofs/run_memory.bend as Rm
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ./alone_words.bend as Wo
import ./lanes_bound.bend as Bo
import ./lanes_now.bend as N
import ./lanes_state.bend as S

# A call with more words than its run
# ------------------------------------

def F() -> Nt.Fn:
  Nt.Fn.rt{100n}

# a block that does not look at its value
def Blocks() -> S.Blocks():
  [Fl.Block{F(), Fl.Way.run{}, 1n, Fl.Code.ret{Fl.Atom.imm{Fl.Val.nat{0n}}}}]

def List.of(n: Nat) -> Fl.Val:
  match n:
    case 0n:
      Fl.Val.nil{}
    case 1n+m:
      Fl.Val.ctor{Nil{}, Fl.Val.con{Fl.Val.nat{0n}, Fl.Val.con{List.of(m), Fl.Val.nil{}}}}

def Holds(+v: Fl.Val) -> Ss.Call:
  Ss.Call.block{F(), Fl.Way.run{}, Fl.Val.con{v, Fl.Val.nil{}}, Nil{}}

def First(+v: Fl.Val) -> Fl.Step:
  Ss.Call.step(Blocks(), Holds(v))

# FACT: the run from the step of the call has no words, whatever the call holds: Flow counts the words of a state at the end of a block, and there the value is gone. And this run ends
def drops(+v: Fl.Val) -> Gc.And({Fs.Run.words(2n, Blocks(), First(v)) == 0n : Nat}, {Fl.State.run(1n, Blocks(), First(v)) == Fl.Step.done{Fl.Val.nat{0n}} : Fl.Step}):
  ({==}, {==})

# FACT: so the limit l = 0 is one of this run
def lives.none(+v: Fl.Val) -> Bo.Lives(Blocks(), First(v), 0n):
  (1n, (Unit{}, {==}))

# FACT: but the call can have many
def many() -> Gc.Le(100n, Rd.Call.words(Holds(List.of(50n)))):
  {==}

# The words of a call
# -------------------

# no more words than the states of some steps of the run
def Small(+bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call) -> Data:
  Hp.Ex(Nat, n => Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), Fs.Run.words(n, bs, s))))

def more(a: Nat, +x: Nat, +y: Nat, h: Gc.Le(x, y)) -> Gc.Le(Nat.add(a, x), Nat.add(a, y)):
  match a:
    case 0n:
      h
    case 1n+(+b):
      K.le.both(Nat.add(b, x), Nat.add(b, y), more(b, x, y, h))

# a call that has few words at all
def few(+bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, h: Gc.Le(Rg.Load(c), Nu.n36())) -> Small(bs, s, c):
  (0n, K.le.trans(Rg.Load(c), Nu.n36(), Nat.add(Nu.n36(), Fs.Run.words(0n, bs, s)), h, K.le.add(Nu.n36(), Fs.Run.words(0n, bs, s))))

# LEMMA: the run comes to the state u, which makes the call d
def next(+bs: S.Blocks(), +s: Fl.Step, +d: Ss.Call, +i: Nat, +u: Fl.State, +e: {Fl.State.run(i, bs, s) == Fl.Step.next{u} : Fl.Step}, +m: Th.Ends.in(u, d), +good: {Ss.Call.is_good(d) == True{} : Bool}) -> Small(bs, s, d):
  +w = {Fs.Run.words(Nat.add(i, 1n), bs, s) : Nat}
  (Nat.add(i, 1n), Rg.few.next(w, d, Fs.State.words(u), Wo.in(u, d, m, good), K.p2.fst(Gc.Le(Fs.State.words(u), w), Gc.Le(Fs.Run.words(0n, bs, Fl.State.step(bs, u)), w), Rf.within(i, 0n, bs, s, u, e))))

# LEMMA: a call that stands for the call c
def pass(+bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +d: Ss.Call, +o: Th.Goes.over(c, d), +lt: Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)), +good: {Ss.Call.is_good(c) == True{} : Bool}, h: Small(bs, s, c)) -> Small(bs, s, d):
  (+n, +le) = h
  (n, Rg.few.pass(Fs.Run.words(n, bs, s), c, d, lt, Wo.over(c, d, o, good), le))

# In the limit
# ------------

def both(+a: Nat, +x: Nat, +y: Nat, +h: Gc.Le(x, y)) -> Gc.Le(Nat.max(a, x), Nat.max(a, y)):
  Rm.max.le(a, x, Nat.max(a, y), Rf.max.l(a, y), K.le.trans(x, y, Nat.max(a, y), h, Rf.max.r(a, y)))

# the run ends after e steps: no more steps have more words
def words.end(n: Nat, e: Nat, +bs: S.Blocks(), t: Fl.Step, h: Bo.Ends(Fl.State.run(e, bs, t))) -> Gc.Le(Fs.Run.words(n, bs, t), Fs.Run.words(e, bs, t)):
  match n e t h:
    case 0n +e0 +t0 _:
      K.le.add(0n, Fs.Run.words(e0, bs, t0))
    case 1n+_ +e0 Fl.Step.done{+v} _:
      K.le.add(0n, Fs.Run.words(e0, bs, Fl.Step.done{v}))
    case 1n+_ +e0 Fl.Step.stuck{} _:
      K.le.add(0n, Fs.Run.words(e0, bs, Fl.Step.stuck{}))
    case 1n+_ +e0 Fl.Step.wrong{} _:
      K.le.add(0n, Fs.Run.words(e0, bs, Fl.Step.wrong{}))
    case 1n+(+m) 0n Fl.Step.next{+u} h:
      Empty.absurd(Gc.Le(Fs.Run.words(1n+m, bs, Fl.Step.next{u}), Fs.Run.words(0n, bs, Fl.Step.next{u})), h)
    case 1n+(+p) 1n+(+q) Fl.Step.next{+u} h:
      both(Fs.State.words(u), Fs.Run.words(p, bs, Fl.State.step(bs, u)), Fs.Run.words(q, bs, Fl.State.step(bs, u)), words.end(p, q, bs, Fl.State.step(bs, u), h))

# LEMMA
def load(+bs: S.Blocks(), +s: Fl.Step, +l: Nat, +c: Ss.Call, v: Bo.Lives(bs, s, l), h: Small(bs, s, c)) -> Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), l)):
  (+e, (en, le)) = v
  (+n, +few) = h
  K.le.trans(Rg.Load(c), Nat.add(Nu.n36(), Fs.Run.words(n, bs, s)), Nat.add(Nu.n36(), l), few, more(Nu.n36(), Fs.Run.words(n, bs, s), l, K.le.trans(Fs.Run.words(n, bs, s), Fs.Run.words(e, bs, s), l, words.end(n, e, bs, s, en), le)))
