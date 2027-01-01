# The words of a call of the run
# ==============================
#
# The state of the lanes says of a call c that the run of the program comes to the step of c (Ss.Call.step). That does not bound the words that c itself holds: a value that the block of c drops is in no state of Flow (FACT drops of ./lanes_limit_real.bend). Small is what the calls of a run
# have: no more words than the states of the run, but for the numbers of Rg.Load.
# LEMMA next, LEMMA pass: from such a call the next one is so too. LEMMA few: a call with few words is so.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/run_goes.bend as Rg
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_reval.bend as Re
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Code/impl.bend as Cd
import ./alone_words.bend as Wo
import ./lanes_state.bend as S

# no more words than the states of some steps of the run
def Small(+bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call) -> Data:
  Hp.Ex(Nat, n => Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), Fs.Run.words(n, bs, s))))

# a call that has few words at all
def few(+bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, h: Gc.Le(Rg.Load(c), Nu.n36())) -> Small(bs, s, c):
  (0n, K.le.trans(Rg.Load(c), Nu.n36(), Nat.add(Nu.n36(), Fs.Run.words(0n, bs, s)), h, K.le.add(Nu.n36(), Fs.Run.words(0n, bs, s))))

# LEMMA: the run comes to the state u, which makes the call d
def next(+bs: S.Blocks(), +s: Fl.Step, +d: Ss.Call, +i: Nat, +u: Fl.State, +e: {Fl.State.run(i, bs, s) == Fl.Step.next{u} : Fl.Step}, +m: Th.Ends.in(u, d), +good: {Ss.Call.is_good(d) == True{} : Bool}) -> Small(bs, s, d):
  +w = {Fs.Run.words(Nat.add(i, 1n), bs, s) : Nat}
  (Nat.add(i, 1n), Rg.few.next(w, d, Fs.State.words(u), Wo.in(u, d, m, good), K.p2.fst(Gc.Le(Fs.State.words(u), w), Gc.Le(Fs.Run.words(0n, bs, Fl.State.step(bs, u)), w), Rf.within(i, 0n, bs, s, u, e))))

# what a call goes over into has a lower rank
def Low(t: Th.Then, +n: Nat) -> Data:
  match t:
    case Th.Then.pass{+d}:
      Gc.Lt(Rd.Call.rank(d), n)
    case _:
      Unit

def low.give(+v: Fl.Val, +fs: Th.Fms(), +n: Nat) -> Low(Th.Then.pass{Ss.Give.call(v, fs)}, 1n+n):
  %Equal.sym(Nat, Rd.Call.rank(Ss.Give.call(v, fs)), 0n, Re.give.zero(v, fs)) : Gc.Lt(_, 1n+n)
  {==}

def low.pair(d: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: Th.Fms(), +n: Nat) -> Low(Th.Pair.then(d, q, a, b, fs), n):
  match d:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def low.two(t: Maybe<&2, Fl.Two>, +v: Fl.Val, +fs: Th.Fms(), +n: Nat) -> Low(Th.Two.then(t, v, fs), 1n+n):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      low.pair(Cd.Quan.is_dead(q), q, a, b, fs, 1n+n)
    case None{}:
      low.give(v, fs, n)

def low.not(v: Fl.Val, +fs: Th.Fms(), +n: Nat) -> Low(Th.Not.then(v, fs), 1n+n):
  match v:
    case Fl.Val.exp{+f, +vs}:
      {==}
    case Fl.Val.lab{+k}:
      low.two(Fl.Val.two(Fl.Val.lab{k}), Fl.Val.lab{k}, fs, n)
    case Fl.Val.rfl{}:
      low.two(Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, fs, n)
    case Fl.Val.opq{}:
      low.two(Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, fs, n)
    case Fl.Val.tup{+q, +a, +b}:
      low.two(Fl.Val.two(Fl.Val.tup{q, a, b}), Fl.Val.tup{q, a, b}, fs, n)
    case Fl.Val.ctor{+k, +vs}:
      low.two(Fl.Val.two(Fl.Val.ctor{k, vs}), Fl.Val.ctor{k, vs}, fs, n)
    case Fl.Val.nat{+n0}:
      low.two(Fl.Val.two(Fl.Val.nat{n0}), Fl.Val.nat{n0}, fs, n)
    case Fl.Val.u32{+x0}:
      low.two(Fl.Val.two(Fl.Val.u32{x0}), Fl.Val.u32{x0}, fs, n)
    case Fl.Val.word{+n0, +w0}:
      low.two(Fl.Val.two(Fl.Val.word{n0, w0}), Fl.Val.word{n0, w0}, fs, n)
    case Fl.Val.odd{+k}:
      low.two(Fl.Val.two(Fl.Val.odd{k}), Fl.Val.odd{k}, fs, n)
    case Fl.Val.fun{+f0, +vs}:
      low.two(Fl.Val.two(Fl.Val.fun{f0, vs}), Fl.Val.fun{f0, vs}, fs, n)
    case Fl.Val.nil{}:
      low.two(Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, fs, n)
    case Fl.Val.con{+a, +b}:
      low.two(Fl.Val.two(Fl.Val.con{a, b}), Fl.Val.con{a, b}, fs, n)

def low.eval(b: Bool, +v: Fl.Val, +fs: Th.Fms(), +n: Nat) -> Low(Th.Eval.then(b, v, fs), 1n+n):
  match b:
    case True{}:
      low.give(v, fs, n)
    case False{}:
      low.not(v, fs, n)

def low.app(+d: Bool, f: Fl.Val, +x: Fl.Val, +fs: Th.Fms()) -> Low(Th.App.then(d, f, x, fs), 1n):
  match f:
    case Fl.Val.lab{+k}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q, +a, +b}:
      Unit{}
    case Fl.Val.ctor{+k, +vs}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k}:
      Unit{}
    case Fl.Val.fun{+f0, +vs}:
      {==}
    case Fl.Val.exp{+f0, +vs}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a, +b}:
      Unit{}

def low.apply(dead: Bool, t: Bool, +f: Fl.Val, +x: Fl.Val, +fs: Th.Fms()) -> Low(Th.Apply.then(dead, t, f, x, fs), 1n):
  match dead t:
    case True{} True{}:
      low.app(True{}, f, x, fs)
    case True{} False{}:
      low.app(True{}, f, x, fs)
    case False{} False{}:
      low.app(False{}, f, x, fs)
    case False{} True{}:
      Unit{}

def low.list.two(b: Fl.Val, +q: List<&2, Word(8n)>, +t: Bool, +f: Fl.Val, +fs: Th.Fms()) -> Low(Th.List.then(t, f, Fl.Val.con{Fl.Val.lab{q}, b}, fs), 2n):
  match b:
    case Fl.Val.lab{+k}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q, +a, +b}:
      Unit{}
    case Fl.Val.ctor{+k, +vs}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k}:
      Unit{}
    case Fl.Val.fun{+f0, +vs}:
      Unit{}
    case Fl.Val.exp{+f0, +vs}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a, +b}:
      {==}

def low.list.one(a: Fl.Val, +b: Fl.Val, +t: Bool, +f: Fl.Val, +fs: Th.Fms()) -> Low(Th.List.then(t, f, Fl.Val.con{a, b}, fs), 2n):
  match a:
    case Fl.Val.lab{+k}:
      low.list.two(b, k, t, f, fs)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q, +a, +b}:
      Unit{}
    case Fl.Val.ctor{+k, +vs}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k}:
      Unit{}
    case Fl.Val.fun{+f0, +vs}:
      Unit{}
    case Fl.Val.exp{+f0, +vs}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a, +b}:
      Unit{}

def low.list(xs: Fl.Val, +t: Bool, +f: Fl.Val, +fs: Th.Fms()) -> Low(Th.List.then(t, f, xs, fs), 2n):
  match xs:
    case Fl.Val.lab{+k}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q, +a, +b}:
      Unit{}
    case Fl.Val.ctor{+k, +vs}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k}:
      Unit{}
    case Fl.Val.fun{+f0, +vs}:
      Unit{}
    case Fl.Val.exp{+f0, +vs}:
      Unit{}
    case Fl.Val.nil{}:
      low.give(f, fs, 1n)
    case Fl.Val.con{+a, +b}:
      low.list.one(a, b, t, f, fs)

def rank.some(v: Fl.Val) -> Hp.Ex(Nat, n => {1n+n == Rd.Eval.rank(v) : Nat}):
  match v:
    case Fl.Val.lab{+k}:
      (0n, {==})
    case Fl.Val.rfl{}:
      (0n, {==})
    case Fl.Val.opq{}:
      (0n, {==})
    case Fl.Val.tup{+q, +a, +b}:
      (0n, {==})
    case Fl.Val.ctor{+k, +vs}:
      (1n, {==})
    case Fl.Val.nat{+n0}:
      (0n, {==})
    case Fl.Val.u32{+x0}:
      (0n, {==})
    case Fl.Val.word{+n0, +w0}:
      (0n, {==})
    case Fl.Val.odd{+k}:
      (0n, {==})
    case Fl.Val.fun{+f0, +vs}:
      (0n, {==})
    case Fl.Val.exp{+f0, +vs}:
      (0n, {==})
    case Fl.Val.nil{}:
      (0n, {==})
    case Fl.Val.con{+a, +b}:
      (0n, {==})

def low.some(+v: Fl.Val, +b: Bool, +w: Fl.Val, +fs: Th.Fms(), h: Hp.Ex(Nat, n => {1n+n == Rd.Eval.rank(v) : Nat})) -> Low(Th.Eval.then(b, w, fs), Rd.Eval.rank(v)):
  (+n, +e) = h
  %e : Low(Th.Eval.then(b, w, fs), _)
  low.eval(b, w, fs, n)

def low(c: Ss.Call) -> Low(Th.Call.then(c), Rd.Call.rank(c)):
  match c:
    case Ss.Call.eval{+v, +fs}:
      low.some(v, Fl.Val.is_data(v), v, fs, rank.some(v))
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      low.list(xs, t, f, fs)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      low.apply(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, fs)
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.block{_, _, _, _}:
      Unit{}

def falls(+c: Ss.Call, +d: Ss.Call, o: Th.Goes.over(c, d)) -> Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)):
  match o:
    case Inl{+e}:
      %e : Low(_, Rd.Call.rank(c))
      low(c)
    case Inr{Tuple{+k, Tuple{+vs, Tuple{+fs, Tuple{+e, Tuple{+e2, _}}}}}}:
      %Equal.sym(Ss.Call, c, Ss.Call.eval{Fl.Val.ctor{k, vs}, fs}, e) : Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(_))
      %Equal.sym(Ss.Call, d, Ss.Call.eval{Th.Pair.val(k, vs), fs}, e2) : Gc.Lt(Rd.Call.rank(_), 2n)
      {==}

# LEMMA: a call that stands for the call c
def pass(+bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +d: Ss.Call, +o: Th.Goes.over(c, d), +good: {Ss.Call.is_good(c) == True{} : Bool}, h: Small(bs, s, c)) -> Small(bs, s, d):
  (+n, +le) = h
  (n, Rg.few.pass(Fs.Run.words(n, bs, s), c, d, falls(c, d, o), Wo.over(c, d, o, good), le))
