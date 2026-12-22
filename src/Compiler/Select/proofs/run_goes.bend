# selection: a turn of Flow that ends, from one call to the next
# ==============================================================
#
# For run_calls.bend. Flow's run from a call on ends within m steps. Then the run in the low
# language ends in the same way, or for want of memory, when it has steps enough (Bound). The
# words of each call stay below what is known of the memory (Lim.room).

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ./sim_spec.bend as Ss
import ./sim_good.bend as Sg
import ./sim_round.bend as Rd
import ./done_spec.bend as Ds
import ./run_flow.bend as Rf
import ./run_says.bend as Rs

# What is counted
# ---------------

# how many calls can follow c, when Flow has m steps left
def Need(c: Ss.Call, +m: Nat) -> Nat:
  Nat.add(Rd.Call.rank(c), Nat.add(m, Nat.add(m, m)))

# the words of c, and of those calls that can follow with no step of Flow between them
def Load(+c: Ss.Call) -> Nat:
  Nat.add(Rd.Call.words(c), Nat.mul(Rd.Call.rank(c), 17n))

# the steps of the last round, where Flow ends with e
def Last(+x: Ss.Fix, e: Fl.Step) -> Nat:
  match e:
    case Fl.Step.done{v}:
      Nat.add(Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Ds.Done.steps(Ss.Fix.max(x), v))
    case _:
      Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))

# enough steps for u calls
def Bound(+x: Ss.Fix, +u: Nat, e: Fl.Step) -> Nat:
  Nat.add(Nat.add(u, Nat.add(u, u)), Last(x, e))

# the run r of n steps ends as Flow does, with e
def Goes(+x: Ss.Fix, +e: Fl.Step, +n: Nat, +u: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({r == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, Bound(x, u, e))), Gc.Alt(Ds.Ends.full(x, r), Rs.Final(x, e, r)))

# the most room that a call of a program with the blocks bs asks for
def Room(bs: List<&2, Fl.Block>) -> Nat:
  Nat.max(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(bs))

# what is known of the memory allows for w words in each state of Flow
def Lim.room(x: Ss.Fix, +w: Nat) -> Data:
  match x:
    case Ss.Fix{_, Gc.Lim.none{}, _, _, _}:
      Unit
    case Ss.Fix{_, Gc.Lim.most{l, k}, _, st, ps}:
      Gc.And(Gc.Le(Nat.add(36n, w), l), Gc.And(Gc.Le(Room(Fs.Prog.blocks(Fs.Prog{st, ps})), k), Ss.T(Nt.Nat.fits(w))))

# Ranks and words
# ---------------

def eval.two(v: Fl.Val) -> Gc.Le(Rd.Eval.rank(v), 2n):
  match v:
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.ctor{+k1, +vs1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def rank.two(c: Ss.Call) -> Gc.Le(Rd.Call.rank(c), 2n):
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{+v, _}:
      eval.two(v)
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def mul.le(a: Nat, b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, 17n), Nat.mul(b, 17n)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.mul(b0, 17n))
    case 1n+(+p) 0n:
      K.ff(Gc.Le(Nat.mul(1n+p, 17n), Nat.mul(0n, 17n)), h)
    case 1n+p 1n+q:
      mul.le(p, q, h)

def mul.lt(+a: Nat, +b: Nat, h: Gc.Lt(a, b)) -> Gc.Le(Nat.add(17n, Nat.mul(a, 17n)), Nat.mul(b, 17n)):
  mul.le(1n+a, b, K.lt.le(a, b, h))

# Room
# ----

def find.if(hit: Bool, +b: Fl.Block, +rest: List<&2, Fl.Block>, +f: Nt.Fn, +m: Nat, +le: Gc.Le(Ss.Find.room(Fl.Block.find(rest, f)), m)) -> Gc.Le(Ss.Find.room(Fl.Block.find.if(hit, b, u => Fl.Block.find(rest, f))), Nat.max(Fs.Block.room(b), m)):
  match hit:
    case True{}:
      Rf.max.l(Fs.Block.room(b), m)
    case False{}:
      K.le.trans(Ss.Find.room(Fl.Block.find(rest, f)), m, Nat.max(Fs.Block.room(b), m), le, Rf.max.r(Fs.Block.room(b), m))

def find.room(bs: List<&2, Fl.Block>, +f: Nt.Fn) -> Gc.Le(Ss.Find.room(Fl.Block.find(bs, f)), Fs.Blocks.room(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      find.if(Fl.Block.is_at(b, f), b, rest, f, Fs.Blocks.room(rest), find.room(rest, f))

def call.room(c: Ss.Call, +bs: List<&2, Fl.Block>) -> Gc.Le(Ss.Call.room(bs, c), Room(bs)):
  match c:
    case Ss.Call.done{_}:
      K.le.of_zero(Room(bs))
    case Ss.Call.block{+f, _, _, _}:
      K.le.trans(Ss.Find.room(Fl.Block.find(bs, f)), Fs.Blocks.room(bs), Room(bs), find.room(bs, f), Rf.max.r(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(bs)))
    case Ss.Call.eval{_, _}:
      Rf.max.l(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(bs))
    case Ss.Call.apply{_, _, _, _}:
      K.le.trans(3n, Nat.add(3n, Fl.Split.room()), Room(bs), {==}, Rf.max.l(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(bs)))
    case Ss.Call.call{_, _, _, _, _}:
      K.le.trans(3n, Nat.add(3n, Fl.Split.room()), Room(bs), {==}, Rf.max.l(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(bs)))

# LAW: what each call asks for is known
def asks(x: Ss.Fix, +w: Nat, lim: Lim.room(x, w), +c: Ss.Call, few: Gc.Le(Load(c), Nat.add(36n, w))) -> Ss.Call.asks(x, c):
  match x lim:
    case Ss.Fix{+y, Gc.Lim.none{}, +max, +st, +ps} _:
      Unit{}
    case Ss.Fix{+y, Gc.Lim.most{+l, +k}, +max, +st, +ps} Tuple{le, Tuple{room, _}}:
      (K.le.trans(Rd.Call.words(c), Load(c), l, K.le.add(Rd.Call.words(c), Nat.mul(Rd.Call.rank(c), 17n)), K.le.trans(Load(c), Nat.add(36n, w), l, few, le)),
        K.le.trans(Ss.Call.room(Fs.Prog.blocks(Fs.Prog{st, ps}), c), Room(Fs.Prog.blocks(Fs.Prog{st, ps})), k, call.room(c, Fs.Prog.blocks(Fs.Prog{st, ps})), room))

# From one call to the next
# -------------------------

# n steps, of which p are left
def goes.up(+x: Ss.Fix, +e: Fl.Step, +n: Nat, +p: Nat, +u: Nat, +u2: Nat, +r: Nt.Res, +less: Gc.Lt(u2, u), +le: Gc.Le(n, Nat.add(3n, p)), h: Goes(x, e, p, u2, r)) -> Goes(x, e, n, u, r):
  match h:
    case Inl{Tuple{more, +few}}:
      Inl{(more, K.le.lt(n, Bound(x, u, e), L.lin([n, p, u, u2, Last(x, e)], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, [L.F{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}],
        (le, (K.lt.le(p, Bound(x, u2, e), few), (K.lt.le(u2, u, less), (K.lt.le(u2, u, less), (K.lt.le(u2, u, less), Unit{}))))), {==})))}
    case Inr{g}:
      Inr{g}

def goes.eq(-x: Ss.Fix, -e: Fl.Step, -e2: Fl.Step, -n: Nat, -u: Nat, -r: Nt.Res, q: {e == e2 : Fl.Step}, h: Goes(x, e, n, u, r)) -> Goes(x, e2, n, u, r):
  %q : Goes(x, _, n, u, r)
  h

# a call that is made: r is the run of the function
def goes.made(+x: Ss.Fix, +w: Nat, +c: Ss.Call, +m: Nat, +d: Ss.Call, +j: Nat, +p: Nat, +r: Nt.Res, less: Gc.Lt(Need(d, j), Need(c, m)), over: {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool}, ww: Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w), few: Gc.Le(Load(d), Nat.add(36n, w)), mk: Ss.Is.call(x, d, p, r), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(36n, w)) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), r):
  match mk:
    case Tuple{+o2, Tuple{+ws2, Tuple{+h2, Tuple{e, Tuple{Tuple{names2, suits2}, Tuple{live2, Tuple{all2, good2}}}}}}}:
      %Equal.sym(Nt.Res, r, Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)), e) : Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), _)
      ih(d, j, p, o2, ws2, h2, less, over, ww, few, good2, live2, all2, names2, suits2)

def next.not(e: Fl.Step, h: {Rs.Over.is(e) == True{} : Bool}) -> {Rf.is_next(e) == False{} : Bool}:
  match e:
    case Fl.Step.next{+s}:
      K.ff({Rf.is_next(Fl.Step.next{s}) == False{} : Bool}, h)
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

# Flow makes a step
# -----------------

def less.next(+c: Ss.Call, +d: Ss.Call, +m: Nat, +i: Nat, +j: Nat, q: {m == Nat.add(i, 1n+j) : Nat}) -> Gc.Lt(Need(d, j), Need(c, m)):
  %Equal.sym(Nat, m, Nat.add(i, 1n+j), q) : Gc.Lt(Need(d, j), Need(c, _))
  K.le.lt(Need(d, j), Need(c, Nat.add(i, 1n+j)), L.lin([Rd.Call.rank(c), Rd.Call.rank(d), i, j], L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}, L.P{L.V{0n}, L.P{L.P{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}, L.P{L.P{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}, L.P{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}}}}, [L.F{L.V{1n}, L.C{2n}}], (rank.two(d), Unit{}), {==}))

def few.next(+w: Nat, +d: Ss.Call, +s: Nat, le: Gc.Le(Rd.Call.words(d), 2n+s), g: Gc.Le(s, w)) -> Gc.Le(Load(d), Nat.add(36n, w)):
  L.lin([Rd.Call.words(d), Nat.mul(Rd.Call.rank(d), 17n), s, w], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{36n}, L.V{3n}}, [L.F{L.V{0n}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{1n}, L.C{34n}}], (le, (g, (mul.le(Rd.Call.rank(d), 2n, rank.two(d)), Unit{}))), {==})

# the words of the state s on the way to e, and of the rest
def rest.words(+x: Ss.Fix, +w: Nat, +m: Nat, +i: Nat, +j: Nat, +t: Fl.Step, +s: Fl.State, e: {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.next{s} : Fl.Step}, q: {m == Nat.add(i, 1n+j) : Nat}, +ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), t), w)) -> Rf.Within(w, j, Ss.Fix.bs(x), s):
  +le = {(%q : Gc.Le(Fs.Run.words(_, Ss.Fix.bs(x), t), w); ww) : Gc.Le(Fs.Run.words(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), w)}
  (a, b) = Rf.within(i, j, Ss.Fix.bs(x), t, s, e)
  (K.le.trans(Fs.State.words(s), Fs.Run.words(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), w, a, le), K.le.trans(Fs.Run.words(j, Ss.Fix.bs(x), Fl.State.step(Ss.Fix.bs(x), s)), Fs.Run.words(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), w, b, le))
