# selection: a turn of Flow that ends, from one call to the next
# ==============================================================
#
# For run_calls.bend. Flow's run from a call on ends within m steps. Then the run in the low
# language ends in the same way, or for want of memory, when it has steps enough (Bound). The
# words of each call stay below what is known of the memory (Lim.room).

import Base
import ../../../Shared/proofs/kit.bend as K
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
import ../../../Shared/proofs/nums.bend as Nu

# What is counted
# ---------------

# how many calls can follow c, when Flow has m steps left
def Need(c: Ss.Call, +m: Nat) -> Nat:
  Nat.add(Rd.Call.rank(c), Nat.add(m, Nat.add(m, m)))

# the words of c, and of those calls that can follow with no step of Flow between them
def Load(+c: Ss.Call) -> Nat:
  Nat.add(Rd.Call.words(c), Nat.mul(Rd.Call.rank(c), Nu.n17()))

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
      Gc.And(Gc.Le(Nat.add(Nu.n36(), w), l), Gc.And(Gc.Le(Room(Fs.Prog.blocks(Fs.Prog{st, ps})), k), Ss.T(Nt.Nat.fits(w))))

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

def mul.le(a: Nat, b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, Nu.n17()), Nat.mul(b, Nu.n17())):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.mul(b0, Nu.n17()))
    case 1n+(+p) 0n:
      K.ff(Gc.Le(Nat.mul(1n+p, Nu.n17()), Nat.mul(0n, Nu.n17())), h)
    case 1n+p 1n+q:
      mul.le(p, q, h)

def mul.lt(+a: Nat, +b: Nat, h: Gc.Lt(a, b)) -> Gc.Le(Nat.add(Nu.n17(), Nat.mul(a, Nu.n17())), Nat.mul(b, Nu.n17())):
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
def asks(x: Ss.Fix, +w: Nat, lim: Lim.room(x, w), +c: Ss.Call, few: Gc.Le(Load(c), Nat.add(Nu.n36(), w))) -> Ss.Call.asks(x, c):
  match x lim:
    case Ss.Fix{+y, Gc.Lim.none{}, +max, +st, +ps} _:
      Unit{}
    case Ss.Fix{+y, Gc.Lim.most{+l, +k}, +max, +st, +ps} Tuple{le, Tuple{room, _}}:
      (K.le.trans(Rd.Call.words(c), Load(c), l, K.le.add(Rd.Call.words(c), Nat.mul(Rd.Call.rank(c), Nu.n17())), K.le.trans(Load(c), Nat.add(Nu.n36(), w), l, few, le)),
        K.le.trans(Ss.Call.room(Fs.Prog.blocks(Fs.Prog{st, ps}), c), Room(Fs.Prog.blocks(Fs.Prog{st, ps})), k, call.room(c, Fs.Prog.blocks(Fs.Prog{st, ps})), room))

# From one call to the next
# -------------------------

# n steps, of which p are left
def goes.up(+x: Ss.Fix, +e: Fl.Step, +n: Nat, +p: Nat, +u: Nat, +u2: Nat, +r: Nt.Res, +less: Gc.Lt(u2, u), +le: Gc.Le(n, Nat.add(3n, p)), h: Goes(x, e, p, u2, r)) -> Goes(x, e, n, u, r):
  match h:
    case Inl{Tuple{more, few}}:
      Inl{(more, K.le.lt(n, Bound(x, u, e), L.lin([n, p, u, u2, Last(x, e)], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, [L.F{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}],
        (le, (K.lt.le(p, Bound(x, u2, e), few), (K.lt.le(u2, u, less), (K.lt.le(u2, u, less), (K.lt.le(u2, u, less), Unit{}))))), {==})))}
    case Inr{g}:
      Inr{g}

def goes.eq(-x: Ss.Fix, -e: Fl.Step, -e2: Fl.Step, -n: Nat, -u: Nat, -r: Nt.Res, q: {e == e2 : Fl.Step}, h: Goes(x, e, n, u, r)) -> Goes(x, e2, n, u, r):
  %q : Goes(x, _, n, u, r)
  h

# a call that is made: r is the run of the function
def goes.made(+x: Ss.Fix, +w: Nat, +c: Ss.Call, +m: Nat, +d: Ss.Call, +j: Nat, +p: Nat, +r: Nt.Res, less: Gc.Lt(Need(d, j), Need(c, m)), over: {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool}, ww: Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w), few: Gc.Le(Load(d), Nat.add(Nu.n36(), w)), mk: Ss.Is.call(x, d, p, r), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), r):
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

def few.next(+w: Nat, +d: Ss.Call, +s: Nat, le: Gc.Le(Rd.Call.words(d), 2n+s), g: Gc.Le(s, w)) -> Gc.Le(Load(d), Nat.add(Nu.n36(), w)):
  L.lin([Rd.Call.words(d), Nat.mul(Rd.Call.rank(d), Nu.n17()), s, w], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{Nu.n36()}, L.V{3n}}, [L.F{L.V{0n}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{1n}, L.C{Nu.n34()}}], (le, (g, (mul.le(Rd.Call.rank(d), 2n, rank.two(d)), Unit{}))), {==})

# the words of the state s on the way to e, and of the rest
def rest.of(+j: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State, +a: Nat, +w: Nat, +le: Gc.Le(a, w), h: Rf.Within(a, j, bs, s)) -> Rf.Within(w, j, bs, s):
  match h:
    case Tuple{l, g}:
      (K.le.trans(Fs.State.words(s), a, w, l, le), K.le.trans(Fs.Run.words(j, bs, Fl.State.step(bs, s)), a, w, g, le))

def rest.words(+x: Ss.Fix, +w: Nat, +m: Nat, +i: Nat, +j: Nat, +t: Fl.Step, +s: Fl.State, e: {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.next{s} : Fl.Step}, q: {m == Nat.add(i, 1n+j) : Nat}, ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), t), w)) -> Rf.Within(w, j, Ss.Fix.bs(x), s):
  rest.of(j, Ss.Fix.bs(x), s, Fs.Run.words(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), w, (%q : Gc.Le(Fs.Run.words(_, Ss.Fix.bs(x), t), w); ww), Rf.within(i, j, Ss.Fix.bs(x), t, s, e))

# the state s calls d: j steps are left
def next.at(+x: Ss.Fix, +w: Nat, +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, +i: Nat, +s: Fl.State, +d: Ss.Call, +p: Nat, +g: {Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, le: Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)), +n3: Gc.Le(n, Nat.add(3n, p)), mk: Ss.Is.call(x, d, p, r),
  +over: {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c))) == True{} : Bool}, +j: Nat, +q: {m == Nat.add(i, 1n+j) : Nat}, +eq: {Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)) == Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)) : Fl.Step}, in: Rf.Within(w, j, Ss.Fix.bs(x), s), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r):
  match in:
    case Tuple{a, b}:
      goes.eq(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r, eq, goes.up(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), n, p, Need(c, m), Need(d, j), r, less.next(c, d, m, i, j, q), n3,
        goes.made(x, w, c, m, d, j, p, r, less.next(c, d, m, i, j, q), (%Equal.sym(Fl.Step, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), eq) : {Rs.Over.is(_) == True{} : Bool}; over), (%g : Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), _), w); b), few.next(w, d, Fs.State.words(s), le, a), mk, ih)))

def next.left(+x: Ss.Fix, +w: Nat, +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, +i: Nat, +s: Fl.State, +d: Ss.Call, +p: Nat, +e: {Fl.State.run(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)) == Fl.Step.next{s} : Fl.Step}, +g: {Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, le: Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)), +n3: Gc.Le(n, Nat.add(3n, p)), mk: Ss.Is.call(x, d, p, r),
  +over: {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c))) == True{} : Bool}, ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), w), h: Rf.Left(m, i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), Ss.Call.step(Ss.Fix.bs(x), d)), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r):
  match h:
    case Tuple{+j, Tuple{+q, +eq}}:
      next.at(x, w, c, m, n, r, i, s, d, p, g, le, n3, mk, over, j, q, eq, rest.words(x, w, m, i, j, Ss.Call.step(Ss.Fix.bs(x), c), s, e, q, ww), ih)

def goes.next(+x: Ss.Fix, +w: Nat, +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, h: Rd.Round.next(x, 3n, n, Ss.Call.step(Ss.Fix.bs(x), c), r), +over: {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c))) == True{} : Bool}, ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), w), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r):
  match h:
    case Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+p, Tuple{Tuple{+e, _}, Tuple{+g, Tuple{_, Tuple{le, Tuple{Tuple{_, n3}, mk}}}}}}}}}:
      next.left(x, w, c, m, n, r, i, s, d, p, e, g, le, n3, mk, over, ww, Rf.left(m, i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s, Ss.Call.step(Ss.Fix.bs(x), d), e, g, next.not(Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), over)), ih)

# Flow is where it was
# --------------------

def less.pass(+c: Ss.Call, +d: Ss.Call, +m: Nat, lt: Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c))) -> Gc.Lt(Need(d, m), Need(c, m)):
  K.le.lt(Need(d, m), Need(c, m), L.lin([Rd.Call.rank(c), Rd.Call.rank(d), m], L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}}}, L.P{L.V{0n}, L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}}, [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (K.lt.le(Rd.Call.rank(d), Rd.Call.rank(c), lt), Unit{}), {==}))

def few.pass(+w: Nat, +c: Ss.Call, +d: Ss.Call, lt: Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)), le: Gc.Le(Rd.Call.words(d), Nat.add(Nu.n17(), Rd.Call.words(c))), few: Gc.Le(Load(c), Nat.add(Nu.n36(), w))) -> Gc.Le(Load(d), Nat.add(Nu.n36(), w)):
  L.lin([Rd.Call.words(d), Nat.mul(Rd.Call.rank(d), Nu.n17()), Rd.Call.words(c), Nat.mul(Rd.Call.rank(c), Nu.n17()), w], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{Nu.n36()}, L.V{4n}}, [L.F{L.V{0n}, L.P{L.C{Nu.n17()}, L.V{2n}}}, L.F{L.P{L.C{Nu.n17()}, L.V{1n}}, L.V{3n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.P{L.C{Nu.n36()}, L.V{4n}}}],
    (le, (mul.lt(Rd.Call.rank(d), Rd.Call.rank(c), lt), (few, Unit{}))), {==})

def goes.pass(+x: Ss.Fix, +w: Nat, +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, h: Rd.Round.pass(x, 3n, n, c, r), +over: {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), w), +few: Gc.Le(Load(c), Nat.add(Nu.n36(), w)), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r):
  match h:
    case Tuple{+d, Tuple{+p, Tuple{+e, Tuple{_, Tuple{+lt, Tuple{le, Tuple{Tuple{_, n3}, mk}}}}}}}:
      %Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Ss.Call.step(Ss.Fix.bs(x), d), e) : Goes(x, Fl.State.run(m, Ss.Fix.bs(x), _), n, Need(c, m), r)
      goes.up(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), n, p, Need(c, m), Need(d, m), r, less.pass(c, d, m, lt), n3,
        goes.made(x, w, c, m, d, m, p, r, less.pass(c, d, m, lt), (%e : {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), _)) == True{} : Bool}; over), (%e : Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), _), w); ww), few.pass(w, c, d, lt, le, few), mk, ih))

# Ends
# ----

def last.more(+x: Ss.Fix, +u: Nat, e: Fl.Step) -> Gc.Le(Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Bound(x, u, e)):
  match e:
    case Fl.Step.done{+v}:
      L.lin([u, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Ds.Done.steps(Ss.Fix.max(x), v)], L.V{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.V{1n}, L.V{2n}}}, Nil{}, Unit{}, {==})
    case Fl.Step.next{_}:
      L.lin([u, Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))], L.V{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}, Nil{}, Unit{}, {==})
    case Fl.Step.stuck{}:
      L.lin([u, Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))], L.V{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}, Nil{}, Unit{}, {==})
    case Fl.Step.wrong{}:
      L.lin([u, Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))], L.V{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}, Nil{}, Unit{}, {==})

# Flow cannot end in two ways
def same.end(+x: Ss.Fix, +m: Nat, +i: Nat, +t: Fl.Step, +u: Fl.Step, +e: {Fl.State.run(i, Ss.Fix.bs(x), t) == u : Fl.Step}, no: {Rf.is_next(u) == False{} : Bool}, over: {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), t)) == True{} : Bool}) -> {Fl.State.run(m, Ss.Fix.bs(x), t) == u : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(m, Ss.Fix.bs(x), t), Fl.State.run(i, Ss.Fix.bs(x), t), u, Rf.run.same(m, i, Ss.Fix.bs(x), t, next.not(Fl.State.run(m, Ss.Fix.bs(x), t), over), (%Equal.sym(Fl.Step, Fl.State.run(i, Ss.Fix.bs(x), t), u, e) : {Rf.is_next(_) == False{} : Bool}; no)), e)

# a number that no word holds is larger than what is known of the memory
def large.fits(+w: Nat, +s: Fl.State, fits: Ss.T(Nt.Nat.fits(w)), +le: Gc.Le(Fs.State.words(s), w), h: Ss.Is.large(s)) -> Empty:
  match h:
    case Tuple{+k, Tuple{no, +g}}:
      K.ft(Empty, (%Sg.fits.less(k, w, K.le.trans(k, Fs.State.words(s), w, g, le), fits) : {_ == False{} : Bool}; no))

def full.of(x: Ss.Fix, +w: Nat, lim: Lim.room(x, w), +s: Fl.State, +le: Gc.Le(Fs.State.words(s), w), h: Ss.Is.large(s)) -> {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}:
  match x lim:
    case Ss.Fix{_, Gc.Lim.none{}, _, _, _} _:
      {==}
    case Ss.Fix{+y, Gc.Lim.most{+l, +k}, +max, +st, +ps} Tuple{_, Tuple{_, fits}}:
      Empty.absurd({Hp.Lim.is_none(Ss.Fix.q(Ss.Fix{y, Gc.Lim.most{l, k}, max, st, ps})) == True{} : Bool}, large.fits(w, s, fits, le, h))

def full.in(+x: Ss.Fix, +w: Nat, +lim: Lim.room(x, w), +j: Nat, +u: Fl.State, lg: Ss.Is.large(u), in: Rf.Within(w, j, Ss.Fix.bs(x), u)) -> {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}:
  match in:
    case Tuple{+a, _}:
      full.of(x, w, lim, u, a, lg)

def full.left(+x: Ss.Fix, +w: Nat, +lim: Lim.room(x, w), +m: Nat, +i: Nat, +t: Fl.Step, +u: Fl.State, +e: {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, lg: Ss.Is.large(u), ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), t), w), h: Rf.Left(m, i, Ss.Fix.bs(x), t, Fl.State.step(Ss.Fix.bs(x), u))) -> {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}:
  match h:
    case Tuple{+j, Tuple{q, _}}:
      full.in(x, w, lim, j, u, lg, rest.words(x, w, m, i, j, t, u, e, q, ww))

def goes.full(+x: Ss.Fix, +w: Nat, +lim: Lim.room(x, w), +m: Nat, +t: Fl.Step, +r: Nt.Res, h: Ss.Ends.memory(x, t, r), over: {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), t)) == True{} : Bool}, ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), t), w)) -> Ds.Ends.full(x, r):
  match h:
    case Tuple{g, Inl{none}}:
      (g, none)
    case Tuple{g, Inr{Tuple{+i, Tuple{+u, Tuple{+e, lg}}}}}:
      (g, full.left(x, w, lim, m, i, t, u, e, lg, ww, Rf.left(m, i, Ss.Fix.bs(x), t, u, Fl.State.step(Ss.Fix.bs(x), u), e, {==}, next.not(Fl.State.run(m, Ss.Fix.bs(x), t), over))))

# LAW: a round
def goes.round(+x: Ss.Fix, +w: Nat, +lim: Lim.room(x, w), +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, h: Rd.Round(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, c, r), +over: {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), w), +few: Gc.Le(Load(c), Nat.add(Nu.n36(), w)), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r):
  match h:
    case Inl{Tuple{+i, e}}:
      K.ff(Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r), (%same.end(x, m, i, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.wrong{}, e, {==}, over) : {Rs.Over.is(_) == True{} : Bool}; over))
    case Inr{Inl{Tuple{Tuple{+i, e}, g}}}:
      Inr{Inr{(%Equal.sym(Fl.Step, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), Fl.Step.stuck{}, same.end(x, m, i, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.stuck{}, e, {==}, over)) : Rs.Final(x, _, r); g)}}
    case Inr{Inr{Inl{Tuple{more, lt}}}}:
      Inl{(more, K.lt.le.lt(n, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Bound(x, Need(c, m), Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c))), lt, last.more(x, Need(c, m), Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)))))}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inl{goes.full(x, w, lim, m, Ss.Call.step(Ss.Fix.bs(x), c), r, g, over, ww)}}
    case Inr{Inr{Inr{Inr{Inl{g}}}}}:
      goes.next(x, w, c, m, n, r, g, over, ww, ih)
    case Inr{Inr{Inr{Inr{Inr{g}}}}}:
      goes.pass(x, w, c, m, n, r, g, over, ww, few, ih)

def last.done(+x: Ss.Fix, +u: Nat, +v: Fl.Val) -> Gc.Le(Ds.Done.steps(Ss.Fix.max(x), v), Bound(x, u, Fl.Step.done{v})):
  L.lin([u, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Ds.Done.steps(Ss.Fix.max(x), v)], L.V{2n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.V{1n}, L.V{2n}}}, Nil{}, Unit{}, {==})

def last.of(+x: Ss.Fix, +n: Nat, +u: Nat, +v: Fl.Val, +r: Nt.Res, h: Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, r), Gc.Alt(Ds.Ends.full(x, r), Ds.Ended(x, Fs.Val.turn(v), r)))) -> Goes(x, Fl.Step.done{v}, n, u, r):
  match h:
    case Inl{Tuple{more, lt}}:
      Inl{(more, K.lt.le.lt(n, Ds.Done.steps(Ss.Fix.max(x), v), Bound(x, u, Fl.Step.done{v}), lt, last.done(x, u, v)))}
    case Inr{g}:
      Inr{g}

# LAW: the last call
def goes.last(+x: Ss.Fix, +m: Nat, +n: Nat, +v: Fl.Val, +r: Nt.Res, h: Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, r), Gc.Alt(Ds.Ends.full(x, r), Ds.Ended(x, Fs.Val.turn(v), r)))) -> Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Fl.Step.done{v}), n, Need(Ss.Call.done{v}, m), r):
  %Equal.sym(Fl.Step, Fl.State.run(m, Ss.Fix.bs(x), Fl.Step.done{v}), Fl.Step.done{v}, Rf.run.end(m, Ss.Fix.bs(x), Fl.Step.done{v}, {==})) : Goes(x, _, n, Need(Ss.Call.done{v}, m), r)
  last.of(x, n, Need(Ss.Call.done{v}, m), v, r, h)
